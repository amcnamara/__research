"""Federated lexical, graph and optional local vector search. Never infers entailment."""

from contextlib import closing
import json
import re


from knowledge.library import source_url
from knowledge.store import CACHE, DIMENSIONS, manifest, open_readonly, snapshot
from search_archive import STOP_WORDS


def names(requested):
    present = {p.stem for p in CACHE.glob("*.sqlite")}
    groups = {
        "all": present,
        "public": present - {"local"},
        "libraries": {k for k in present if k.startswith("lib-")},
    }
    result = set()
    for name in requested or ["local"]:
        if name in groups:
            if not groups[name]:
                raise ValueError("no built indexes for " + name)
            result.update(groups[name])
        elif name in present:
            result.add(name)
        elif "lib-" + name in present:
            result.add("lib-" + name)
        else:
            raise ValueError(f"unknown or unbuilt index {name}")
    if not result:
        raise ValueError("build the ontology first")
    return sorted(result, key=lambda n: (n != "local", n))


def databases(uid):
    if uid.startswith("lib:"):
        return ["lib-" + uid.split(":")[1]]
    if uid.startswith("arxiv:"):
        return ["papers"]
    if uid.startswith("doi:"):
        return ["doi"]
    if uid.startswith("page:"):
        return ["reading"]
    return ["local"]


def node(row, info):
    out = dict(row)
    out.update(
        meta=json.loads(out["meta"]), index=info["name"], locator=source_url(info, out["locator"])
    )
    if info.get("repo"):
        path = row["locator"].split("#")[0]
        tools = [(k, v) for k, v in info["toolchains"].items() if k == "." or path.startswith(k + "/")]
        out["meta"]["toolchain"] = max(tools, key=lambda r: len(r[0]))[1] if tools else "unknown"
    return out


def record(uid):
    for name in databases(uid):
        path = snapshot(name)
        if not path.is_file():
            continue
        with closing(open_readonly(path)) as db:
            found = db.execute("SELECT * FROM nodes WHERE id=?", (uid,)).fetchone()
            if found:
                result = node(found, manifest(db))
                if found["kind"] == "lean":
                    mod = db.execute(
                        "SELECT b.meta FROM edges e JOIN nodes b ON b.id=e.dst WHERE e.src=? AND e.rel='declared_in'",
                        (uid,),
                    ).fetchone()
                    if mod:
                        result["meta"]["module_warnings"] = json.loads(mod[0]).get("markers", [])
                return result
    return None


def source_context(row, lines=40):
    """Read source around a Lean header, even if a textual statement ended at a let binding."""
    if row["kind"] != "lean":
        return None
    from knowledge.sources import library_path, checked
    from urllib.parse import unquote
    import tarfile

    locator, sep, line = row["locator"].rpartition("#L")
    if not sep or not line.isdigit():
        raise ValueError("missing declaration location")
    if row["index"] == "local":
        module = row["id"].split(":")[1]
        text = record(module)["body"]
    else:
        with closing(open_readonly(snapshot(row["index"]))) as db:
            m = manifest(db)
        path = unquote(locator.split("/blob/" + m["rev"] + "/", 1)[1])
        archive = library_path(m["name"][4:])
        if checked(archive) != m["sha256"]:
            raise ValueError("source archive has changed")
        with tarfile.open(archive, "r|gz", bufsize=524288) as files:
            for item in files:
                if item.isfile() and item.name.partition("/")[2] == path:
                    text = files.extractfile(item).read().decode(errors="replace")
                    break
            else:
                raise ValueError("pinned module missing")
    start = int(line) - 1
    return "\n".join(
        f"{n + 1} {content}" for n, content in enumerate(text.splitlines()[start : start + lines], start)
    )


def neighbors(uid, direction="both", relations=(), limit=25):
    keys = set(databases(uid))
    if uid.startswith(("doi:", "arxiv:", "lib:")):
        keys.update(("local", "papers", "reading", "doi"))
    for source in sorted(keys, key=lambda n: (n != "local", n)):
        if not snapshot(source).exists():
            continue
        with closing(open_readonly(snapshot(source))) as db:
            for which, side in (("out", "src"), ("in", "dst")):
                if direction not in ("both", which):
                    continue
                clause = " AND rel IN (" + ",".join("?" for _ in relations) + ")" if relations else ""
                for row in db.execute(
                    f"SELECT * FROM edges WHERE {side}=?{clause} ORDER BY rowid LIMIT ?",
                    (uid, *relations, limit),
                ):
                    yield dict(row, direction=which)
                    limit -= 1
                    if limit <= 0:
                        return


def walk(uid, depth=1, limit=25, **kw):
    if not record(uid):
        raise ValueError(f"unknown ID {uid}")
    seen = {uid}
    visited = set()
    edges = []
    frontier = [uid]
    for step in range(depth):
        other = []
        for current in frontier:
            for edge in neighbors(current, limit=limit, **kw):
                target = edge["dst"] if edge["direction"] == "out" else edge["src"]
                arc = (edge["src"], edge["rel"], edge["dst"], edge["evidence"], edge["detail"])
                if arc in visited:
                    continue
                visited.add(arc)
                info = record(target)
                edges.append(
                    dict(
                        edge,
                        depth=step + 1,
                        target=target,
                        title=info["title"] if info else "citation only",
                        status=info["status"] if info else "unresolved",
                    )
                )
                if len(edges) >= limit:
                    return edges
                if info and target not in seen:
                    seen.add(target)
                    other.append(target)
        frontier = other
    return edges


def routes(goal):
    root = "goal:" + goal.removeprefix("goal:")
    if not record(root):
        raise ValueError("unknown goal " + goal)
    plans = []
    for edge in neighbors(root, "in", ("alternative_for",), 100):
        route = record(edge["src"])
        needs = []
        for req in neighbors(route["id"], "out", ("requires",), 100):
            claim = record(req["dst"])
            needs.append(
                dict(
                    id=claim["id"],
                    status=claim["status"],
                    lean=claim["meta"].get("lean", "ungraded"),
                    source=claim["locator"],
                    grade=req["grade"],
                )
            )
        plans.append(dict(route=route["id"], source=route["locator"], all_of=needs))
    return plans


def match_scope(meta, requirements, mentions=False):
    if not requirements:
        return True
    fields = meta.get("scope") or (meta.get("mentions") if mentions else {}) or {}
    for field, value in requirements.items():
        if field not in (*DIMENSIONS, "output", "role", "distribution"):
            raise ValueError("unknown scope field " + field)
        entries = fields.get(field, [])
        if isinstance(entries, str):
            entries = [entries]
        # Match words. "uniform" must not select "nonuniform".
        if not any(re.search(r"(?<![\w-])" + re.escape(value) + r"(?![\w-])", s, re.I) for s in entries):
            return False
    return True


def keywords(query):
    skip = STOP_WORDS | {
        "any",
        "this",
        "every",
        "some",
        "does",
        "can",
        "has",
        "that",
        "given",
        "theorem",
        "lemma",
    }
    words = re.findall(r"[^\W_]+", query.casefold())
    terms = list(dict.fromkeys(t for t in words if len(t) > 1 and t not in skip))
    return (terms or list(dict.fromkeys(words)))[:24]


def lexical(
    db,
    terms,
    kinds,
    limit,
    strict=False,
    type_text=None,
    requirements=None,
    mentions=False,
    family=None,
    current=False,
    status=None,
    phrase=False,
):
    where = []
    params = []
    if terms:
        op = " AND " if strict else " OR "
        where.append("terms MATCH ?")
        params.append('"' + " ".join(terms) + '"' if phrase else op.join('"' + t + '"' for t in terms))
    if kinds:
        where.append("kind IN (" + ",".join("?" for _ in kinds) + ")")
        params.extend(kinds)
    if requirements:
        if not mentions:
            where.append("kind IN ('claim','result')")
        else:
            where.append("kind IN ('claim','result','note','section','decision','case','passage')")
        db.create_function(
            "has_scope", 1, lambda raw: int(match_scope(json.loads(raw), requirements, mentions))
        )
        where.append("has_scope(meta)")
    if family:
        where.append("json_extract(meta,'$.family')=?")
        params.append(family)
    if current:
        where.append("coalesce(json_extract(meta,'$.historical'),0)=0")
    if status:
        where.append("status=?")
        params.append(status)
    if not kinds:
        where.append("kind NOT IN ('event','commit','revision','reference','report')")
    if type_text:
        where.append("kind='lean' AND instr(nodes.body,?)>0")
        params.append(type_text)
    if not where:
        raise ValueError("use a search phrase or a filter")
    join = "terms CROSS JOIN nodes ON nodes.n=terms.rowid" if terms else "nodes"
    order = "bm25(terms,4.0,1.0,1.7),n" if terms else "n"
    sql = f"SELECT n FROM {join} WHERE " + " AND ".join(where) + f" ORDER BY {order} LIMIT ?"
    return [r[0] for r in db.execute(sql, (*params, limit))]


def search(
    query,
    *,
    sources=None,
    kinds=(),
    role="researcher",
    requirements=None,
    mentions=False,
    limit=6,
    near=None,
    strict=False,
    type_text=None,
    semantic=False,
    family=None,
    current=False,
    status=None,
):
    terms = keywords(query)
    if not terms and query.strip() and not type_text:
        raise ValueError("no searchable words, try --type for Lean symbols")
    requirements = requirements or {}
    if not terms and not (type_text or requirements or near or kinds or family or status):
        raise ValueError("provide a search phrase or filter")
    filters = bool(requirements or family)
    phrase_words = re.findall(r"[^\W_]+", query.casefold())
    phrase = " ".join(phrase_words)
    graph_ids = {}
    if near:
        if not record(near):
            raise ValueError(f"unknown ID {near}")
        graph_ids[near] = "anchor"
        for e in neighbors(near, limit=300):
            graph_ids[e["src"] if e["direction"] == "in" else e["dst"]] = e["rel"]
    hits = []
    modes = {}
    for name in names(sources):
        if filters and name != "local":
            continue
        with closing(open_readonly(snapshot(name))) as db:
            info = manifest(db)
            size = max(80, limit * 8)
            # External databases are large. Conjunction is the public default.
            args = (
                kinds,
                size,
                strict or name != "local",
                type_text,
                requirements,
                mentions,
                family,
                current,
                status,
            )
            nums = lexical(db, terms, *args) if terms or kinds or type_text or filters or status else []
            ranks = {n: {"bm25": i} for i, n in enumerate(nums, 1)}
            if 2 <= len(phrase_words) <= 10:
                for i, n in enumerate(lexical(db, phrase_words, *args, phrase=True), 1):
                    ranks.setdefault(n, {})["phrase"] = i
            modes[name] = "lexical"
            if semantic and query and not type_text and not strict:
                from knowledge.vectors import nearest, vector_path

                if vector_path(name).exists():
                    top = nearest(name, info, query, size * 3)
                    if top is not None:
                        for i, (n, sim) in enumerate(top, 1):
                            ranks.setdefault(n, {})["semantic"] = i
                        modes[name] = "lexical + vectors"
                    else:
                        modes[name] = "lexical (stale vectors)"
            if graph_ids:
                for uid, rel in graph_ids.items():
                    row = db.execute("SELECT n FROM nodes WHERE id=?", (uid,)).fetchone()
                    if row and (not terms or row[0] in ranks):
                        ranks.setdefault(row[0], {})["graph"] = rel
            for n, r in ranks.items():
                row = db.execute(
                    "SELECT n,id,title,kind,substr(body,1,950) body,locator,status,meta FROM nodes WHERE n=?",
                    (n,),
                ).fetchone()
                if status and row["status"] != status:
                    continue
                if kinds and row["kind"] not in kinds:
                    continue
                if (
                    type_text
                    and type_text not in row["body"]
                    and not db.execute(
                        "SELECT 1 FROM nodes WHERE n=? AND instr(nodes.body,?)>0", (n, type_text)
                    ).fetchone()
                ):
                    continue
                result = node(row, info)
                meta = result["meta"]
                if current and meta.get("historical"):
                    continue
                if family and meta.get("family") != family:
                    continue
                if not match_scope(meta, requirements, mentions):
                    continue
                if not kinds and row["kind"] in {"event", "commit", "revision", "reference", "report"}:
                    continue
                score = 1 / (22 + r["bm25"]) if "bm25" in r else 0
                score += 0.60 / (22 + r["semantic"]) if "semantic" in r else 0
                if "phrase" in r:
                    score += 1.25 / (22 + r["phrase"])
                    if phrase in " ".join(re.findall(r"[^\W_]+", row["title"].casefold())):
                        score += 0.03
                if "graph" in r:
                    score += 0.035
                if query and query.casefold() in {row["title"].casefold(), row["id"].casefold()}:
                    score += 0.5
                    r["exact"] = True
                if role == "supervisor" and row["kind"] in ("claim", "result", "decision", "route"):
                    score += 0.019
                if row["kind"] in ("claim", "result"):
                    score += 0.012
                if meta.get("historical"):
                    score *= 0.88
                hits.append(dict(result, rank=r, score=score))
    hits.sort(key=lambda h: (-h["score"], h["index"], h["id"]))
    return {"modes": modes, "hits": hits[:limit]}


def compare(left, right):
    """Show scope fields verbatim. No partial order on mathematical hypotheses is assumed."""
    rows = [record(key) for key in (left, right)]
    if not all(rows):
        raise ValueError("unknown record in comparison")
    result = {
        "records": [{k: r[k] for k in ("id", "title", "status", "locator")} for r in rows],
        "comparison": {},
        "edges": [],
    }
    for key in (*DIMENSIONS, "distribution", "output", "role"):
        a, b = (r["meta"].get("scope", {}).get(key) for r in rows)
        result["comparison"][key] = {
            "left": a,
            "right": b,
            "comparison": "unrecorded"
            if a is None or b is None
            else ("same text" if a == b else "inspect"),
        }
    for edge in neighbors(left, limit=300):
        if right in (edge["src"], edge["dst"]):
            result["edges"].append(edge)
    return result
