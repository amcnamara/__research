"""Offline graph checks. Fixture data and temporary snapshots work without the full corpus."""

from contextlib import closing
import json
from pathlib import Path
import sqlite3
import tempfile
import unittest
from unittest.mock import patch

import ontology
from knowledge import query, store
from knowledge.local import infer, lint_local, parse_scopes
from knowledge.library import prefix
from knowledge.sources import LIBRARIES
from knowledge.store import DIMENSIONS, HERE, building, manifest, open_readonly


class SnapshotTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for module in (store, query):
            flag = patch.object(module, "CACHE", self.root)
            flag.start()
            self.addCleanup(flag.stop)
        with building("local") as g:
            for n in range(90):
                g.node(
                    "n" + str(n),
                    "note",
                    "Isolated example",
                    "No public oracle.",
                    locator="X",
                    family="020",
                    mentions=infer("No public oracle."),
                )
            g.node("exact", "note", "Derandomize the isolation lemma", locator="Y", family="300")
            g.node("current", "lean", "SameTheorem", "∀ α, True", locator="A")
            g.node("old", "lean", "SameTheorem", "∀ α, True", locator="B", historical=True)
            g.node(
                "claim:OPEN",
                "claim",
                "Sample",
                "isolation",
                locator="R",
                status="open",
                scope={
                    "uniformity": ["uniform"],
                    "role": "produces",
                    "access": ["public", "no-witness"],
                },
            )
            g.node(
                "result:RESTRICTED",
                "result",
                "Sample",
                "isolation",
                locator="S",
                status="conditional",
                scope={"uniformity": ["nonuniform"], "role": "consumes", "access": ["supplied-layout"]},
            )
            g.node("route:reduction", "route", "Test", locator="T")
            g.node("goal:TEST", "goal", "Test", locator="T")
            g.link("route:reduction", "alternative_for", "goal:TEST", "T")
            g.link("route:reduction", "requires", "claim:OPEN", "T")
            g.link("route:reduction", "requires", "result:RESTRICTED", "T")
            g.link("result:RESTRICTED", "compares", "claim:OPEN", "R")
            g.link("result:RESTRICTED", "requires", "claim:OPEN", "R", grade="proposed")
            g.link("claim:OPEN", "compares", "result:RESTRICTED", "S")
            lint_local(g)
        self.path = store.snapshot("local")

    def test_atomic_read_only(self):
        with self.assertRaisesRegex(ValueError, "broken internal"):
            with building("local") as g:
                g.link("absent", "uses", "also absent", "path")
                lint_local(g)
        with closing(open_readonly(self.path)) as db:
            self.assertEqual(manifest(db)["nodes"]["note"], 91)
            with self.assertRaises(sqlite3.OperationalError):
                db.execute("DELETE FROM nodes")

    def test_requires_provenance(self):
        for rel, source in [("invented", "valid"), ("cites", "")]:
            with self.assertRaises(ValueError):
                with building("invalid") as g:
                    g.link("a", rel, "b", source)

    def ids(self, text="", **options):
        return [r["id"] for r in query.search(text, **options)["hits"]]

    def test_inferred_is_opt_in(self):
        req = {"access": "oracle"}
        self.assertEqual(self.ids(requirements=req), [])
        self.assertEqual(len(self.ids(requirements=req, mentions=True)), 6)
        self.assertEqual(self.ids(requirements={"access": "witness"}), [])
        self.assertEqual(
            self.ids(requirements={"uniformity": "uniform", "role": "produces"}), ["claim:OPEN"]
        )
        self.assertEqual(self.ids(requirements={"access": "supplied-layout", "role": "produces"}), [])

    def test_comparison_keeps_unknowns(self):
        self.assertEqual(self.ids(status="open"), ["claim:OPEN"])
        pair = query.compare("claim:OPEN", "result:RESTRICTED")
        self.assertEqual(pair["comparison"]["uniformity"]["comparison"], "inspect")
        self.assertEqual(pair["comparison"]["quantifiers"]["comparison"], "unrecorded")
        self.assertEqual(len(pair["edges"]), 3)

    def test_usage_qualifiers(self):
        self.assertEqual(self.ids("isolation lemma")[0], "exact")
        self.assertEqual(self.ids("isolated", family="300"), ["exact"])
        self.assertEqual(self.ids(type_text="∀ α", current=True), ["current"])
        self.assertEqual(self.ids("SameTheorem", type_text="∀ α", current=True), ["current"])
        self.assertEqual(set(self.ids(type_text="∀ α")), {"current", "old"})
        self.assertEqual(self.ids(type_text="∀ α", kinds=["note"], near="claim:OPEN"), [])

    def test_walk_preserves_edges_and_terminates(self):
        steps = query.walk("claim:OPEN", 5)
        self.assertEqual(len(steps), 6)
        self.assertIn("proposed", {e["grade"] for e in steps})
        self.assertEqual(
            [e["status"] for e in query.routes("TEST")[0]["all_of"]], ["open", "conditional"]
        )

    def test_external_links_and_revisions(self):
        key = "mathlib419"
        path = "Mathlib/Sample.lean"
        uid = prefix(key, path)
        with building("lib-" + key) as g:
            g.info.update(**LIBRARIES[key], toolchains={".": "test"})
            g.node(uid, "module", path, locator=path)
        row = query.record(uid)
        self.assertIn(LIBRARIES[key]["rev"], row["locator"])
        self.assertEqual(row["meta"]["toolchain"], "test")
        self.assertEqual(self.ids("Sample", sources=["public"]), [uid])

    def test_readable_names_only(self):
        for item in ("", "../tmp", "a/b"):
            with self.assertRaises(ValueError):
                store.snapshot(item)
        self.assertEqual(ontology.parser().parse_args(["build"]).sets, ["local"])


class SourceTests(unittest.TestCase):
    def test_publication_classification(self):
        from update_research_tree import publication_only

        paths = {"graph/ontology.py", "skills/supervisor/SKILL.md", "graph/math/state-1.md"}
        self.assertTrue(publication_only(paths))
        self.assertFalse(publication_only(paths | {"lean/Example.lean"}))
        self.assertFalse(publication_only({"skills/supervisor/SKILL.md"}))

    def test_records(self):
        scopes = json.loads((HERE / "scopes.json").read_text())
        for record in [*scopes.values(), *json.loads((HERE / "results.json").read_text())]:
            self.assertTrue(set(DIMENSIONS) <= set(parse_scopes(record)))
        self.assertEqual(scopes["BIAS"]["role"], "produces")
        self.assertEqual(scopes["EXTRACT"]["role"], "consumes")
        self.assertIn("external-premise", scopes["PBQP"]["access"])
        with self.assertRaises(ValueError):
            parse_scopes({"uniformity": []})

    @unittest.skipUnless(store.snapshot("local").is_file(), "requires built local index")
    def test_live_scope_and_coverage(self):
        actual = ontology.check(["local"], verify=True)["local"]
        self.assertEqual(actual["nodes"]["claim"], len(json.loads((HERE / "scopes.json").read_text())))
        self.assertEqual(query.record("claim:PBQP")["status"], "external")
        self.assertEqual(query.record("result:SCORE")["status"], "open")
        edges = query.walk("claim:EXTRACT", relations=["verified_by"])
        self.assertIn("PublicExtraction.Loop.Binary.extraction", {r["title"] for r in edges})
        self.assertEqual(query.record("result:HIT")["status"], "withdrawn")
        row = query.record("lean:lean/AlternatingChordPrefixes.lean:14")
        self.assertIn("p+(p+d) = z", query.source_context(row))
        self.assertTrue(
            any(
                r["id"] == "result:SCORE" and r["status"] == "open"
                for route in query.routes("NP=RP")
                for r in route["all_of"]
            )
        )


if __name__ == "__main__":
    unittest.main()
