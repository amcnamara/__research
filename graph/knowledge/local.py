"""Reconstruct the local graph from the committed research register and read-only board."""

from collections import defaultdict
from contextlib import closing
import hashlib
import json
from pathlib import Path
import posixpath
import re
import sys
from urllib.parse import unquote, urlsplit

import result_catalogue as cat
import update_research_tree as tree
from search_archive import board_path
from knowledge.store import ROOT, HERE, DIMENSIONS, building, open_readonly
from knowledge.library import prefix, statements, words, warnings
from knowledge.papers import ARXIV_REF, DOI_REF

sys.path.insert(0, str(ROOT / "metrics"))
import proof_obligations as register

MD_LINK = re.compile(r"\]\(([^)\s]+)")
TICKET = re.compile(r"\br([1-9]\d{0,5})\b")
RAW_PATH = re.compile(
    r"(?:^|[\s\[(\x60])((?:experiments|branches|lean|metrics|archive)/[A-Za-z0-9_./-]+\.(?:py|lean|md|cpp|tsv|json|gz))\b"
)
GIT_LINK = re.compile(r"https://github\.com/amcnamara/__research/blob/([a-f0-9]{40})/([^#?\s)]+)")
HINTS = {
    "uniformity": {
        "nonuniform": r"\bnon[- ]?uniform\b|\badvice\b",
        "uniform": r"\buniform(?:ly)?\b|\bone fixed (?:program|machine)",
    },
    "quantifiers": {
        "all": r"(?:\b(?:for (?:all|each|every)|every|arbitrary)\b|∀)",
        "exists": r"there (?:is|exists)|∃",
        "eventual": r"sufficiently large",
        "expectation": r"\b(?:average|mean|expectation)\b",
    },
    "resources": {
        "polynomial": r"\bpoly(?:nomial)?\b",
        "exponential": r"\bexponential\b",
        "expected": r"\bexpected\b",
        "worst-case": r"worst[- ]case",
        "inverse-polynomial": r"inverse[- ]poly",
        "depth": r"\bdepth\b",
        "size": r"\bsize\b",
    },
    "access": {
        "public": r"\bpublic\b",
        "oracle": r"\boracle",
        "supplied-layout": r"(?:supplied|given|known) (?:the )?layout|layout (?:given|supplied)",
        "signed-clauses": r"signed (?:clauses|ternar|print)",
        "formal-readings": r"formal (?:pair|read|address)",
        "witness": r"\bwitness",
        "auxiliary-positions": r"auxiliary (?:position|gate)",
    },
    "model": {
        "quantum": r"\bquantum\b|\bBQP\b",
        "classical": r"\bclassical\b",
        "deterministic": r"\bdeterministic",
        "randomized": r"\brandomi[zs]ed|\bRP\b",
        "boolean-circuit": r"\bcircuits?\b",
        "communication": r"\bcommunication\b",
        "coherent": r"\bcoherent\b",
    },
}
PATTERNS = {field: {k: re.compile(v, re.I) for k, v in pats.items()} for field, pats in HINTS.items()}


def infer(text):
    """Mentions only. In particular a negated hypothesis is not a proved resource bound."""
    return {
        field: [k for k, pattern in pats.items() if pattern.search(text)]
        for field, pats in PATTERNS.items()
    }


def uid_hash(text):
    return hashlib.sha256(text.encode()).hexdigest()[:24]


def project_inputs():
    """A cache fingerprint excludes implementation-only commits and generated pages."""
    raw = cat.git(
        "ls-files",
        "--stage",
        "-z",
        "--",
        "branches",
        "archive",
        "experiments",
        "lean",
        "metrics/*.md",
        "graph/index.md",
        "graph/research-tree.jsonl",
        "graph/research-tree.html",
        "catalogue/*.tsv",
        "OBLIGATIONS.md",
        "STATE.md",
        "STRATEGY.md",
        "FRONTIER.md",
        "GOAL.md",
        "SUPERVISOR.md",
        "RESEARCHER.md",
    )
    h = hashlib.sha256(raw)
    for path in sorted(
        [
            HERE / x
            for x in (
                "local.py",
                "store.py",
                "results.json",
                "scopes.json",
                "links.jsonl",
                "corrections.json",
                "library.py",
                "papers.py",
            )
        ]
        + [HERE.parent / "lean_declarations.py", HERE.parent / "result_catalogue.py"]
    ):
        h.update(path.read_bytes())
    return h.hexdigest()


def load_board(g):
    path = board_path(ROOT)
    by_number = {}
    if not path.is_file():
        g.info["board"] = "unavailable"
        return by_number
    with closing(open_readonly(path)) as db:
        db.execute("BEGIN")
        for r in db.execute("SELECT rowid AS number,* FROM tickets ORDER BY rowid"):
            uid = "ticket:" + r["id"]
            by_number[r["number"]] = uid
            ref = "board:" + r["id"]
            body = "\n".join(r[k] or "" for k in ["family", "test", "handoff"])
            g.node(
                uid,
                "ticket",
                r["question"],
                body,
                tags=f"r{r['number']} " + words(r["id"]),
                locator=ref,
                status=r["state"],
                number=r["number"],
            )
            if r["verifies"]:
                g.link(uid, "reviews", "ticket:" + r["verifies"], ref, detail="review assignment only")
        count = 0
        for r in db.execute("SELECT seq,ticket,at,action,note FROM events ORDER BY seq"):
            ref = f"board:{r['ticket']}:{r['seq']}"
            name = g.node(
                "event:" + str(r["seq"]),
                "event",
                r["action"] + " " + r["ticket"],
                r["note"] or "",
                locator=ref,
                status="checkpoint",
                time=r["at"],
            )
            g.link(name, "part_of", "ticket:" + r["ticket"], ref)
            count += 1
        g.info["board"] = {"tickets": len(by_number), "events": count}
    return by_number


def parse_scopes(scope):
    for key in DIMENSIONS:
        if (
            not isinstance(scope.get(key), list)
            or not scope[key]
            or not all(isinstance(v, str) and v.strip() for v in scope[key])
        ):
            raise ValueError(f"missing or malformed {key} in {scope}")
    return scope


def add_claims(g, refs):
    text = next(cat.blobs([":OBLIGATIONS.md"]))
    claims, routes = register.parse(text)
    scopes = json.loads((HERE / "scopes.json").read_text())
    if scopes.keys() != claims.keys():
        raise ValueError("align scopes.json with OBLIGATIONS.md claim IDs")
    for code, claim in claims.items():
        loc = "OBLIGATIONS.md#claims"
        uid = g.node(
            "claim:" + code,
            "claim",
            code,
            claim.statement,
            locator=loc,
            status=claim.status,
            lean=claim.lean,
            scope=parse_scopes(scopes[code]),
            basis="registered",
            tags=" ".join(v for k in DIMENSIONS for v in scopes[code][k]),
        )
        for match in GIT_LINK.finditer(claim.evidence):
            rev, path = match[1], unquote(match[2])
            refs.add((rev, path))
            g.link(
                uid,
                "references",
                f"rev:{rev}:{path}",
                loc,
                grade="registered",
                detail="Evidence only. Lean coverage " + claim.lean,
            )
    for key, route in routes.items():
        loc = "OBLIGATIONS.md#routes"
        uid = g.node(
            "route:" + key,
            "route",
            key,
            route.conclusion,
            locator=loc,
            status="candidate",
            scope_type=route.scope,
        )
        target = "goal:P=NP" if "P=NP" in route.conclusion else "goal:P!=NP"
        g.link(uid, "alternative_for", target, loc, grade="registered")
        for claim in route.needs:
            g.link(
                uid,
                "requires",
                "claim:" + claim,
                loc,
                grade="registered",
                detail="all prerequisites jointly",
            )
    for key in ("P=NP", "P!=NP", "NP=RP", "NP!=RP"):
        g.node(
            "goal:" + key,
            "goal",
            key,
            locator="GOAL.md" if key.startswith("P") else "metrics/2026-12-17-rp-gap.md",
            status="open",
        )
    for r in json.loads((HERE / "results.json").read_text()):
        loc = r.pop("source")
        edges = r.pop("links", [])
        scope = {k: r.pop(k) for k in (*DIMENSIONS, "output", "role")}
        if "distribution" in r:
            scope["distribution"] = r.pop("distribution")
        uid = g.node(
            "result:" + r["id"],
            "result",
            r["title"],
            r["statement"],
            locator=loc,
            status=r["status"],
            scope=parse_scopes(scope),
            basis="curated",
            tags=r["id"] + " " + " ".join(v for k in DIMENSIONS for v in scope[k]),
        )
        if not loc.startswith("https:"):
            g.link(uid, "documents", loc.split("#")[0], loc)
        for relation, target, detail in edges:
            g.link(uid, relation, target, loc, detail=detail)
    for key, needs, source in [
        ("reader", ["claim:BIAS", "claim:EXTRACT"], "OBLIGATIONS.md#scope-checks"),
        (
            "constant",
            ["result:GAP"],
            "branches/the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair",
        ),
        (
            "signed",
            ["result:SCORE", "result:SHIFT"],
            "branches/recovering-the-old-word-from-shifted-address-pairs.md",
        ),
    ]:
        uid = g.node(
            "route:rp-" + key,
            "route",
            "NP=RP via " + key,
            "Candidate implication only",
            locator=source,
            status="candidate",
        )
        g.link(uid, "alternative_for", "goal:NP=RP", source)
        for req in needs:
            g.link(uid, "requires", req, source, detail="all prerequisites jointly")
    return set(claims)


def local_sections(g, path, text, ref, tag, family=None, historical=False):
    parts = list(re.finditer(r"^(?:#{2,5} +(.+)|\*\*([^*\n]{2,140})\*\*)", text, re.M))
    seen = defaultdict(int)
    for i, m in enumerate(parts):
        heading = m[1] or m[2]
        end = parts[i + 1].start() if i + 1 < len(parts) else len(text)
        chunk = text[m.start() : end].strip()
        if len(chunk) < 55:
            continue
        seen[heading] += 1
        key = uid_hash(path + "\0" + heading + "\0" + str(seen[heading]))
        loc = ref + "#L" + str(text.count("\n", 0, m.start()) + 1)
        uid = g.node(
            "section:" + key,
            "section",
            heading,
            chunk,
            tags=tag,
            locator=loc,
            mentions=infer(chunk[:1300]),
            basis="inferred",
            family=family,
            historical=historical,
        )
        g.link(uid, "part_of", path, loc)


def document_links(g, uid, path, body, loc, known, tickets, codes, pointers):
    links = set()
    for m in MD_LINK.finditer(body):
        href = m[1]
        target = unquote(href.split("#")[0])
        if target.startswith(("http://", "https://")):
            if ARXIV_REF.search(target) or DOI_REF.search(target):
                continue
            if pin := GIT_LINK.fullmatch(target):
                linked = pin[2]
                if linked in known:
                    links.add(("references", linked, href, "source"))
                    continue
            host = urlsplit(target).hostname
            if not host:
                continue
            key = "url:" + uid_hash(target)
            if key not in pointers:
                g.node(
                    key,
                    "reference",
                    host + " " + unquote(target[-100:]),
                    locator=target,
                    status="link only",
                )
                pointers.add(key)
            links.add(("cites", key, href, "source"))
        elif target:
            linked = posixpath.normpath(posixpath.join(posixpath.dirname(path), target))
            if linked in known:
                links.add(("references", linked, href, "source"))
    for pat, pref in [(ARXIV_REF, "arxiv:"), (DOI_REF, "doi:")]:
        for m in pat.finditer(body):
            ident = m[1] if pref == "arxiv:" else unquote(m[1]).lower().rstrip(".,;)")
            links.add(("cites", pref + ident, m[0], "source"))
    for p in RAW_PATH.findall(body):
        if p in known and p != uid:
            links.add(("references", p, p, "source"))
    for n in set(TICKET.findall(body[:1800])):
        if int(n) in tickets:
            links.add(("related", tickets[int(n)], "ticket mention r" + n, "inferred"))
    for key in set(re.findall(r"\b[A-Z]{3,12}\b", body[:1000])) & codes:
        links.add(("addresses", "claim:" + key, "name mentioned", "inferred"))
    for rel, key, detail, grade in sorted(links):
        g.link(uid, rel, key, loc, grade=grade, detail=detail)


def version_node(rev, path):
    return f"rev:{rev}:{path}"


def add_history(g, model, refs, known, moves):
    # Keep edits and deletions distinguishable. A deleted path has no blob at that commit.
    commits = {r["rev"] for r in model["commits"]}
    for c in model["commits"]:
        rev = c["rev"]
        uid = g.node(
            "commit:" + rev,
            "commit",
            c["title"] or rev,
            "\n".join(f"{s} {p}" for s, p in c["files"]),
            locator="git:" + rev,
            status="record",
            date=c["date"],
        )
        for action, p in c["files"]:
            if action != "D" and cat.section(p):
                refs.add((rev, p))
                g.link(uid, "changed", version_node(rev, p), rev + ":" + p, detail=action)
            elif moves.get(p, p) in known:
                g.link(uid, "changed", moves.get(p, p), "git:" + rev, detail=action)
    refs.update(tuple(key.split(":", 1)) for key in model["refs"])
    pins = sorted(refs)
    batch = "\n".join(rev + ":" + p for rev, p in pins) + "\n"
    rows = (
        cat.git("cat-file", "--batch-check=%(objectname) %(objecttype)", data=batch.encode())
        .decode()
        .splitlines()
    )
    for (rev, p), row in zip(pins, rows, strict=True):
        key = rev + ":" + p
        sha, kind = row.rsplit(" ", 1)
        if kind != "blob" or model["refs"].get(key, sha) != sha:
            raise ValueError("evidence digest mismatch " + key)
        uid = g.node(version_node(rev, p), "revision", p, locator=key, status="historical", blob=sha)
        if moves.get(p, p) in known:
            g.link(uid, "revision_of", moves.get(p, p), key)
        if rev in commits:
            g.link(uid, "under", "commit:" + rev, key)
    g.info.update(versions=len(pins), pinned_tree_sources=len(model["refs"]))


def index_files(g, items, bodies, members, labels, tickets, codes, pointers):
    files = sorted(p for p in items if cat.section(p))

    def spec(p):
        href = items[p].href
        m = GIT_LINK.fullmatch(href)
        return (m[1] if m else "") + ":" + p

    # Git index and archived paths, never executing proof or experiment code.
    others = [p for p in files if p not in bodies and not p.endswith(".gz")]
    lean_files = {Path(p).stem: p for p in files if p.startswith("lean/") and p.endswith(".lean")}
    texts = iter(cat.blobs(map(spec, others)))
    for p in files:
        item = items[p]
        text = bodies[p] if p in bodies else ("" if p.endswith(".gz") else next(texts))
        tag = members[p] + " " + labels[members[p]]
        historical = not spec(p).startswith(":")
        loc = spec(p) if historical else p
        title = item.title
        kind = "note" if p in bodies else "module" if p.endswith(".lean") else "experiment"
        metadata = {"family": members[p], "historical": historical}
        if kind == "module":
            metadata["markers"] = warnings(text)
        if kind == "note":
            metadata["mentions"] = infer(text[:2500])
            metadata["basis"] = "inferred"
        g.node(
            p,
            kind,
            title,
            text,
            tags=tag + " " + words(Path(p).stem.replace("-", " ")),
            locator=loc,
            status="archived" if historical else "record",
            **metadata,
        )
        document_links(g, p, p, text, loc, items, tickets, codes, pointers)
        if kind == "note":
            local_sections(g, p, text, loc, tag, members[p], historical)
        elif kind == "module":
            for num, module in enumerate(
                re.findall(r"(?m)^\s*(?:public )?import +([A-Za-z0-9_.]+)", text)
            ):
                if historical:
                    continue
                if module in lean_files:
                    dest = lean_files[module]
                elif module == "Mathlib" or module.startswith("Mathlib."):
                    dest = prefix("mathlib419", module.replace(".", "/") + ".lean")
                else:
                    continue
                g.link(p, "imports", dest, loc, detail=module, grade="inferred")
            for line, name, stmt, label in statements(p, text):
                ref = loc + "#L" + str(line)
                uid = g.node(
                    f"lean:{p}:{line}",
                    "lean",
                    name,
                    stmt,
                    tags=tag + " " + words(name),
                    locator=ref,
                    status="source only",
                    header=label,
                    family=members[p],
                    historical=historical,
                )
                g.link(uid, "declared_in", p, ref)
    if next(texts, None) is not None:
        raise ValueError("unconsumed source")


def registry(g, items, model, labels, members, evidence, refs):
    by_id = {entry["id"]: entry for entry in model["entries"]}
    legacy = {e["id"]: e for e in tree.protect_legacy(tree.HTML.read_text())}
    for key in sorted(tree.FAMILIES | {"root"}):
        g.node(
            "direction:" + key,
            "direction",
            key,
            locator="graph/research-tree.html#" + key,
            status="record",
        )

    def parent(p):
        if p.startswith("case/"):
            return p
        return "decision/" + p if p in by_id else "direction:" + p

    index_revs = {GIT_LINK.match(r.href)[1] for r in items.values() if r.section == cat.SECTIONS[2]}
    index = {rev: next(cat.blobs([rev + ":graph/index.md"])).splitlines() for rev in sorted(index_revs)}
    for key, item in sorted(items.items()):
        ref = item.href
        group = members[key]
        g.link(key, "member_of", "family:" + group, "catalogue/members.tsv", grade="registered")
        if cat.section(key):
            continue
        if key.startswith("decision/"):
            row = by_id[key[9:]]
            body = row["reason"]
            kind = "decision"
            g.link(key, "under", parent(row["parent"]), ref, grade="registered")
            for related in row.get("relates", []):
                g.link(key, "related", parent(related), ref, grade="registered")
            for value in row["evidence"]:
                refs.add(tuple(value.split(":", 1)))
                g.link(key, "references", "rev:" + value, ref, grade="registered")
        elif key.startswith("case/"):
            row = legacy[key[5:]]
            kind = "case"
            body = row["note"]
            ref = tree.LEGACY_REV + ":" + row["src"] + "#L" + str(row["line"])
        else:
            kind = "passage"
            rev = GIT_LINK.match(ref)[1]
            body = index[rev][int(ref.split("#L")[-1]) - 1]
        g.node(
            key,
            kind,
            item.title or key,
            body,
            tags=group + " " + labels[group],
            locator=ref,
            status=item.detail or "record",
            family=group,
            mentions=infer(body[:1500]),
        )
        for target in sorted(set(evidence.get(key, []))):
            if target in items:
                g.link(key, "references", target, ref, detail="catalogue link")


def annotations(g):
    for line in (HERE / "links.jsonl").read_text().splitlines():
        r = json.loads(line)
        grade = r["grade"]
        if r["rel"] == "verified_by":
            # Require the exact previously reviewed source, not just a surviving name.
            ref = r["dst"]
            name = g.db.execute("SELECT title FROM nodes WHERE id=? AND kind='lean'", (ref,)).fetchone()
            if (
                not name
                or name[0] != r["declaration"]
                or cat.git("rev-parse", ":" + ref.split(":")[1]).decode().strip() != r["blob"]
            ):
                raise ValueError("renew or retire the reviewed link to " + ref)
        if r["rel"] == "discharges" and grade not in ("checked", "reviewed"):
            raise ValueError("discharge needs independent review")
        g.link(r["src"], r["rel"], r["dst"], r["evidence"], grade=grade, detail=r["detail"])
    # Preserve original literature identifiers and expose the correction on either lookup.
    for old, r in json.loads((HERE / "corrections.json").read_text()).items():
        prior = "doi:" + old
        corrected = "doi:" + r["doi"]
        g.link(
            corrected,
            "corrects",
            prior,
            r["source"],
            detail="Bibliographic identifier only. " + r["work"],
        )
        for (src,) in list(
            g.db.execute("SELECT DISTINCT src FROM edges WHERE rel='cites' AND dst=?", (prior,))
        ):
            g.link(
                src, "cites", corrected, r["source"], detail="Corrected DOI. Original recorded as " + old
            )


def lint_local(g):
    sql = """SELECT e.src,e.rel,e.dst FROM edges e
      LEFT JOIN nodes a ON a.id=e.src LEFT JOIN nodes b ON b.id=e.dst
      WHERE (a.id IS NULL AND NOT (e.rel='corrects' AND e.src LIKE 'doi:%'))
      OR (b.id IS NULL AND e.dst NOT LIKE 'arxiv:%' AND e.dst NOT LIKE 'doi:%' AND e.dst NOT LIKE 'lib:mathlib419:%') LIMIT 10"""
    failures = list(g.db.execute(sql))
    if failures:
        raise ValueError(f"broken internal links: {failures}")


def build_local():
    fingerprint = project_inputs()
    items, bodies, evidence = cat.inventory()
    html = tree.HTML.read_text()
    model = tree.read_model(html)
    tree_rows = [json.loads(s) for s in tree.LEDGER.read_text().splitlines() if s.strip()]
    if model["entries"] != [r for r in tree_rows if not tree.publication_entry(r)]:
        raise ValueError("refresh the HTML research tree before indexing the ledger")
    memberships = list(tree.table(cat.CAT / "members.tsv", ["record", "family"]))
    members = dict(memberships)
    if len(members) != len(memberships) or set(items) != set(members):
        raise ValueError("catalogue and inventory differ. Run graph/result_catalogue.py --check")
    labels = {}
    refs = set()
    pointers = set()
    moves = dict(tree.table(cat.CAT / "archive-moves.tsv", ["previous", "current"]))
    with building("local") as g:
        g.info.update(through=model["through"], catalogue=len(items), inputs=fingerprint)
        for group, subject, title in tree.table(
            cat.CAT / "families.tsv", ["family", "subject", "title"]
        ):
            labels[group] = title
            g.node(
                "family:" + group,
                "family",
                title,
                cat.SUBJECTS[int(subject)],
                locator="catalogue/families.tsv#" + group,
                status="registered",
                subject=subject,
            )
        codes = add_claims(g, refs)
        board = load_board(g)
        registry(g, items, model, labels, members, evidence, refs)
        index_files(g, items, bodies, members, labels, board, codes, pointers)
        for p in sorted(cat.git("ls-files", "--", "*.md").decode().splitlines()):
            if p in items or p.startswith(("catalogue/", "graph/math/")) or p == "CONTENTS.md":
                continue
            if "/" in p and not p.startswith(("metrics/", "graph/index.md")):
                continue
            body = next(cat.blobs([":" + p]))
            g.node(p, "report", p, body, locator=p, status="record")
            document_links(g, p, p, body, p, items, board, codes, pointers)
            if p not in ("graph/index.md", "OBLIGATIONS.md"):
                local_sections(g, p, body, p, "")
        reports = {
            "three-failures": "choosing-a-parity-for-the-genuine-odd-power-address",
            "certificate": "using-the-unguarded-clauses-to-price-a-real-address",
            "reprints": "amplifying-a-centered-excess-across-reprinted-addresses",
            "windows": "retaining-a-signed-gap-under-random-restriction-and-isolation",
            "trajectory": "turning-the-public-address-measurements-into-a-planted-recovery-test",
            "relabel": "opposing-an-unrestricted-cut-on-the-two-real-solutions",
            "shift": "extracting-a-witness-directly-from-the-genuine-address-score",
            "substitute": "separating-the-attainable-constant-from-the-matched-synthetic-score",
        }
        for decision, slug in reports.items():
            if "ticket:" + slug in board.values():
                g.link(
                    "decision/dec17-" + decision,
                    "reports",
                    "ticket:" + slug,
                    "metrics/2026-12-17-rp-gap.md#opening-assignments",
                )
        add_history(g, model, refs, items, moves)
        annotations(g)
        lint_local(g)
        if fingerprint != project_inputs():
            raise ValueError("research inputs changed during rebuild, retry")
    print(json.dumps(g.info, indent=2))
