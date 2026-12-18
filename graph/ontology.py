#!/usr/bin/env python3
"""Index mathematical evidence, inspect dependencies and search for candidates.

Queries open snapshots read-only. No search command fetches, runs a proof or changes a ticket.
"""

import argparse
from contextlib import closing
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
import os

from knowledge.store import CACHE, HERE, DIMENSIONS, RELATIONS, manifest, open_readonly, snapshot, digest
from knowledge.sources import LIBRARIES
from knowledge.query import names, record, search, routes, walk, compare


def parser():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="action", required=True)
    get = sub.add_parser("fetch", help="explicitly download pinned public archives or vector model")
    get.add_argument(
        "sets", nargs="+", choices=[*LIBRARIES, "libraries", "model", "papers", "updates", "reading"]
    )
    refresh = sub.add_parser("discover", help="explicit update of bibliography or local arXiv delta")
    refresh.add_argument("provider", choices=["doi", "arxiv", "citations"])
    refresh.add_argument("--start")
    refresh.add_argument("--end")
    build = sub.add_parser("build", help="publish one or more new local snapshots offline")
    build.add_argument(
        "sets",
        nargs="*",
        default=["local"],
        choices=["local", "libraries", *LIBRARIES, "papers", "doi", "reading", "all"],
    )
    emb = sub.add_parser("embed", help="encode a local snapshot with pinned MiniLM")
    emb.add_argument("sets", nargs="*", default=["local", "doi"])
    lean = sub.add_parser("lean", help="current project Lean declarations with catalogue context")
    lean.add_argument("query", nargs="+")
    lean.add_argument("--semantic", action="store_true")
    lean.add_argument("--limit", type=int, default=5)
    lean.add_argument("--json", action="store_true")
    for cmd in ("search", "brief"):
        q = sub.add_parser(
            cmd,
            help="rank candidates" if cmd == "search" else "scope and candidate evidence for one claim",
        )
        if cmd == "brief":
            q.add_argument("claim", help="BIAS, SIZE, result:SCORE, etc.")
        q.add_argument("query", nargs="*")
        q.add_argument(
            "--source",
            action="append",
            help="repeat local, libraries, public, all, papers, reading, doi or any library key",
        )
        q.add_argument("--kind", action="append", default=[])
        q.add_argument("--role", choices=["supervisor", "researcher"], default="researcher")
        q.add_argument("--semantic", action="store_true", help="include vectors where fresh")
        q.add_argument("--strict", action="store_true", help="require all query terms")
        q.add_argument(
            "--mentions",
            action="store_true",
            help="also allow unverified text mentions in facet filters",
        )
        q.add_argument("--near", help="boost directly adjacent graph records")
        q.add_argument("--family")
        q.add_argument("--status", help="exact recorded status, e.g. open or conditional")
        q.add_argument("--current", action="store_true", help="exclude deleted and superseded Git paths")
        q.add_argument("--type", help="literal source signature fragment (Lean only)")
        for k in (*DIMENSIONS, "output", "distribution"):
            q.add_argument("--" + k)
        q.add_argument("--function", choices=["consumes", "produces", "obstruction"])
        q.add_argument("--limit", type=int, default=6)
    sub.add_parser(
        "routes", help="show all jointly required claims separately by alternative"
    ).add_argument("goal")
    comparison = sub.add_parser(
        "compare", help="display two scopes and direct evidence without inferring implication"
    )
    comparison.add_argument("left")
    comparison.add_argument("right")
    show = sub.add_parser("show", help="trace an ID and optionally its neighbors")
    show.add_argument("id")
    show.add_argument("--depth", type=int, default=1)
    show.add_argument("--limit", type=int, default=20)
    show.add_argument("--direction", choices=["in", "out", "both"], default="both")
    show.add_argument("--rel", choices=sorted(RELATIONS), action="append", default=[])
    show.add_argument("--full", action="store_true")
    for action in ("stats", "check"):
        a = sub.add_parser(action)
        a.add_argument("--source", action="append")
        if action == "check":
            a.add_argument(
                "--complete",
                action="store_true",
                help="also require every public library, cited paper and local board",
            )
    for cmd in ("search", "brief", "routes", "show", "check", "stats", "compare"):
        sub.choices[cmd].add_argument("--json", action="store_true")
    return p


def groups(sets):
    for key in sets:
        if key == "all":
            yield from ("local", "papers", "doi", "reading", *LIBRARIES)
        elif key == "libraries":
            yield from LIBRARIES
        else:
            yield key


def build(keys):
    from knowledge.local import build_local
    from knowledge.library import build_library
    from knowledge.papers import build_doi, build_papers, build_reading

    choices = {"local": build_local, "doi": build_doi, "papers": build_papers, "reading": build_reading}
    for key in dict.fromkeys(groups(keys)):
        if key in choices:
            choices[key]()
        else:
            build_library(key)


def check(requested=None, complete=False, verify=False):
    from knowledge.local import project_inputs, lint_local, board_path, ROOT

    indexes = names(requested or ["all"])
    if complete:
        expect = {"local", "doi", "papers", "reading"} | {"lib-" + k for k in LIBRARIES}
        if set(indexes) != expect:
            raise ValueError(
                "missing or extra indexes: " + str(sorted(expect.symmetric_difference(indexes)))
            )
    report = {}
    for name in indexes:
        with closing(open_readonly(snapshot(name))) as db:
            m = manifest(db)
            summary = dict(nodes=m["nodes"], edges=m["edges"], digest=m["digest"])
            if name == "local":
                summary.update(
                    through=m["through"],
                    catalogue=m["catalogue"],
                    board=m["board"],
                    pinned_sources=m["pinned_tree_sources"],
                    fresh=m["inputs"] == project_inputs(),
                )
                if verify:
                    from types import SimpleNamespace

                    lint_local(SimpleNamespace(db=db))
                    if not summary["fresh"]:
                        raise ValueError("research inputs changed. Rebuild the local graph")
                    if m["edges"]["member_of"] != m["catalogue"]:
                        raise ValueError("catalogue count mismatch")
                    if complete:
                        with closing(open_readonly(board_path(ROOT))) as board:
                            for key in ["tickets", "events"]:
                                if (
                                    board.execute("SELECT count(*) FROM " + key).fetchone()[0]
                                    != m["board"][key]
                                ):
                                    raise ValueError("local board has changed. Rebuild the local graph")
                        for prefix, provider in (
                            ("doi:", "doi"),
                            ("arxiv:", "papers"),
                            ("lib:mathlib419:", "lib-mathlib419"),
                        ):
                            ids = {
                                r[0]
                                for r in db.execute(
                                    "SELECT dst FROM edges WHERE dst LIKE ? UNION SELECT src FROM edges WHERE src LIKE ?",
                                    (prefix + "%", prefix + "%"),
                                )
                            }
                            with closing(open_readonly(snapshot(provider))) as refs:
                                missing = [
                                    k
                                    for k in sorted(ids)
                                    if not refs.execute(
                                        "SELECT 1 FROM nodes WHERE id=?", (k,)
                                    ).fetchone()
                                ]
                            if missing:
                                raise ValueError(f"{len(missing)} unresolved citations: {missing[:12]}")
                            summary[provider + "_citations"] = len(ids)
            elif name.startswith("lib-"):
                key = name[4:]
                summary.update(repo=m["repo"], rev=m["rev"])
                if verify:
                    from knowledge.sources import library_path

                    pin = json.loads((HERE / "checksums.json").read_text())[library_path(key).name]
                if verify and (
                    any(m[k] != v for k, v in LIBRARIES[key].items())
                    or not m["nodes"].get("lean")
                    or m["sha256"] != pin
                ):
                    raise ValueError(name + " pin or declaration mismatch")
            elif name == "doi" and verify:
                if m["sha256"] != digest(HERE / "doi.jsonl") or m["curated"] != digest(
                    HERE / "bibliography.jsonl"
                ):
                    raise ValueError("DOI metadata changed")
            elif name == "papers":
                if verify:
                    expected = json.loads((HERE / "checksums.json").read_text())
                    if expected[m["archive"]] != m["sha256"]:
                        raise ValueError("arXiv archive changed")
                    if complete:
                        for entry in (HERE / "updates.txt").read_text().splitlines():
                            uid, v = entry.rsplit("v", 1)
                            row = db.execute(
                                "SELECT json_extract(meta,'$.version') FROM nodes WHERE id=?",
                                ("arxiv:" + uid,),
                            ).fetchone()
                            if not row or row[0] < int(v):
                                raise ValueError("missing paper update " + entry)
                summary.update(
                    scanned=m["scanned"], latest_bulk_date=m["latest_bulk_date"], delta=m["delta"]
                )
            elif name == "reading":
                summary["documents"] = len(m["documents"])
                if verify:
                    planned = json.loads((HERE / "reading.json").read_text())
                    if planned.keys() != m["documents"].keys() or any(
                        v["pages"] < 1 for v in m["documents"].values()
                    ):
                        raise ValueError("full text coverage changed")
                    if complete:
                        for paper in planned:
                            if record(paper) is None:
                                raise ValueError("missing paper record " + paper)
            if verify:
                if db.execute("PRAGMA quick_check").fetchone()[0] != "ok":
                    raise ValueError(name + " failed quick_check")
                for table in ("nodes", "edges"):
                    actual = db.execute("SELECT count(*) FROM " + table).fetchone()[0]
                    if actual != sum(m[table].values()):
                        raise ValueError(name + " count mismatch for " + table)
            report[name] = summary
    return report


def concise(text, n=350):
    text = " ".join(text.split())
    return text[:n] + ("…" if len(text) > n else "")


def display(row, full=False):
    print(f"{row['id']} [{row['status']}] {concise(row['title'], 160)}")
    print("  " + row["locator"])
    if row["body"]:
        print(row["body"] if full else "  " + concise(row["body"]))
    meta = row["meta"]
    if "source_context" in row:
        print("  Pinned source beginning at the declaration (up to 40 lines)")
        print(row["source_context"])
    if "scope" in meta:
        print("  " + json.dumps(meta["scope"], ensure_ascii=False))
    if "lean" in meta:
        print("  Lean coverage", meta["lean"])
    if meta.get("historical"):
        print("  Archived version")
    if meta.get("module_warnings"):
        print("  File-level textual warnings", ", ".join(meta["module_warnings"]))
    if meta.get("toolchain"):
        print("  Toolchain", meta["toolchain"])
    if row.get("rank"):
        print("  Match", json.dumps(row["rank"]))


def execute(a):
    if not 0 < getattr(a, "limit", 1) <= 500 or not 0 <= getattr(a, "depth", 0) <= 5:
        raise ValueError("limit must be 1..500 and depth 0..5")
    cmd = a.action
    if cmd == "build":
        return build(a.sets)
    if cmd == "fetch":
        from knowledge.sources import fetch
        from knowledge.papers import build_reading

        fetch([s for s in groups(a.sets) if s != "reading"])
        if "reading" in a.sets:
            build_reading(True)
        return
    if cmd == "discover":
        from knowledge.sources import discovery, datacite, supplement, recent

        if a.provider == "arxiv":
            return recent(a.start or "", a.end or "")
        if a.provider == "citations":
            return supplement()
        discovery()
        return datacite()
    if cmd == "embed":
        from knowledge.vectors import build_vectors

        for key in a.sets:
            build_vectors(key)
        return
    if cmd in ("stats", "check"):
        result = check(a.source, getattr(a, "complete", False), cmd == "check")
    elif cmd == "routes":
        result = routes(a.goal)
    elif cmd == "compare":
        result = compare(a.left, a.right)
    elif cmd == "lean":
        from knowledge.lean import lookup

        result = lookup(" ".join(a.query), a.semantic, a.limit)
    elif cmd == "show":
        row = record(a.id)
        if not row:
            raise ValueError("unknown ID " + a.id)
        if a.full and row["kind"] == "lean":
            from knowledge.query import source_context

            row["source_context"] = source_context(row)
        if not a.full:
            row["body"] = concise(row["body"], 1400)
        result = dict(
            node=row, edges=walk(a.id, a.depth, a.limit, direction=a.direction, relations=a.rel)
        )
    else:
        if cmd == "brief":
            a.near = a.claim if ":" in a.claim else "claim:" + a.claim
            anchor = record(a.near)
            if not anchor:
                raise ValueError("unknown claim " + a.near)
            if not a.query:
                a.query = [anchor["title"], anchor["body"]]
        req = {k: getattr(a, k) for k in (*DIMENSIONS, "output", "distribution") if getattr(a, k)}
        if a.function:
            req["role"] = a.function
        result = search(
            " ".join(a.query),
            sources=a.source,
            kinds=a.kind,
            role=a.role,
            requirements=req,
            mentions=a.mentions,
            limit=a.limit,
            near=a.near,
            strict=a.strict,
            type_text=a.type,
            semantic=a.semantic,
            family=a.family,
            current=a.current,
            status=a.status,
        )
        if "local" in result["modes"]:
            from knowledge.local import project_inputs

            with closing(open_readonly(snapshot("local"))) as db:
                m = manifest(db)
                result["snapshot"] = {
                    "digest": m["digest"],
                    "through": m["through"],
                    "fresh": m["inputs"] == project_inputs(),
                }
        if cmd == "brief":
            result.update(node=anchor, edges=walk(a.near, limit=18))
    if a.json:
        print(json.dumps(result, indent=2, ensure_ascii=False))
    elif cmd == "compare":
        for r in result["records"]:
            print(r["id"], r["title"], "[" + r["status"] + "]", r["locator"])
        print("Text comparison only. Verify any implication in the cited sources.")
        for key, field in result["comparison"].items():
            print(key, "[" + field["comparison"] + "]", field["left"], " | ", field["right"])
        for e in result["edges"]:
            print(e["src"], e["rel"], e["dst"], "[" + e["grade"] + "]", e["detail"], e["evidence"])
    elif cmd == "routes":
        print("Candidate routes only. Each line requires all listed premises.")
        for item in result:
            print(
                item["route"],
                " + ".join(f"{r['id']} [{r['status']}, Lean {r['lean']}]" for r in item["all_of"]),
            )
            print(" ", item["source"])
        if not result:
            print("No registered route.")
    elif cmd in ("stats", "check"):
        for key, info in result.items():
            print(key, info["nodes"], "edges", sum(info["edges"].values()), info["digest"][:14])
        if cmd == "check":
            print("Coverage checks passed. These do not verify mathematics.")
    else:
        if result.get("snapshot", {}).get("fresh") is False:
            print(
                "Stale local graph. Refresh with python3 -B graph/ontology.py build local",
                file=sys.stderr,
            )
        if "node" in result:
            display(result["node"], getattr(a, "full", False))
            for e in result["edges"]:
                print(
                    "  " * e["depth"],
                    "→" if e["direction"] == "out" else "←",
                    e["rel"],
                    e["target"],
                    "[" + e["grade"] + "]",
                    concise(e["title"], 120),
                )
                if e["detail"]:
                    print("  " * e["depth"], concise(e["detail"], 230))
        if "hits" in result:
            print("Candidate matches only.", result["modes"])
            if getattr(a, "mentions", False):
                print("Inferred mentions can include negated hypotheses.")
            for row in result["hits"]:
                display(row)
            if not result["hits"]:
                print("No matches for these filters.")


if __name__ == "__main__":
    cli = parser()
    args = cli.parse_args()
    if (args.action == "embed" or getattr(args, "semantic", False)) and Path(
        sys.prefix
    ) != CACHE / "venv":
        python = CACHE / "venv/bin/python"
        if python.is_file():
            os.execv(python, [str(python), "-B", *sys.argv])
    try:
        execute(args)
    except (
        ImportError,
        sqlite3.Error,
        OSError,
        KeyError,
        ValueError,
        subprocess.CalledProcessError,
    ) as e:
        cli.exit(1, f"Ontology: {e}\n")
