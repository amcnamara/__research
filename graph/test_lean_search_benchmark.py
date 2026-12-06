"""Regression checks for exact passage judgments, coverage, family splits and drift."""

from contextlib import ExitStack, redirect_stdout
import copy
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import lean_search_benchmark as bench
import search_archive


class BenchmarkTests(unittest.TestCase):
    def test_family_split_and_review_binding(self):
        original = Path(__file__).resolve().parents[1] / bench.DIR
        suite = bench.load_suite(original)
        self.assertEqual(len(suite["file_lookups"]), 86)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)
            for f in ("suite.json", "obligations.jsonl"):
                (path / f).write_bytes((original / f).read_bytes())
            (path / "judgments").mkdir()
            case = next(iter(suite["cases"].values()))
            (path / "judgments" / (case["id"] + ".json")).write_text(json.dumps({
                "id":case["id"], "query_sha256":"obsolete"}))
            with self.assertRaisesRegex(ValueError, "frozen question"):
                bench.load_suite(path)
            (path / "judgments" / (case["id"] + ".json")).unlink()
            cases = [json.loads(s) for s in (path / "obligations.jsonl").read_text().splitlines()]
            other = next(f for f,s in suite["families"].items() if s != suite["families"][case["family"]])
            cases[0]["related_families"] = [other]
            (path / "obligations.jsonl").write_text("\n".join(map(json.dumps,cases)))
            with self.assertRaisesRegex(ValueError, "split"):
                bench.load_suite(path)

    def test_attached_declaration_doc(self):
        self.assertEqual(bench.attached_doc_start(["/-- Outer /- nested -/.", "End. -/", "", "@[simp]", "theorem t"], 5), 1)
        for preceding in ["/- standalone -/", "/-! Module note. -/", "def prior := 2"]:
            self.assertEqual(bench.attached_doc_start([preceding, "theorem t"], 2), 2)

    def test_named_source_records(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Names.lean"
            path.write_text("""namespace A
/-
theorem commented : True := by trivial
/- nested -/
-/
/-- Attached to the first lemma. -/
@[simp] private theorem first (n : Nat := 0) : n = n := by
  -- proofOnly
  rfl
section Local
def text := "a /- string -/"
end Local
namespace B
/-- Same-line doc. -/ theorem first : True := True.intro
end B
example : False → False := id
axiom assumption : True
end A
""")
            rows = list(search_archive.lean_declaration_rows(path, "lean/Names.lean"))
            self.assertEqual([r[4] for r in rows], ["private theorem A.first", "def A.text", "theorem A.B.first"])
            self.assertEqual([r[2] for r in rows], ["lean/Names.lean:7", "lean/Names.lean:11", "lean/Names.lean:14"])
            self.assertTrue(all(r[2] == r[3] for r in rows))
            self.assertIn("(n : Nat := 0) : n = n", rows[0][1])
            self.assertIn("Attached to the first lemma.", rows[0][1])
            self.assertNotIn("proofOnly", rows[0][1])
            self.assertIn('"a /- string -/"', rows[1][1])
            self.assertIn("Same-line doc.", rows[2][1])

    def test_lean_cli_limits_distinct_declarations(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean").mkdir()
            path = root / "lean/SameFile.lean"
            path.write_text("".join(f"/-- Specificword -/\ntheorem t{i} : True := True.intro\n" for i in range(7)))
            subprocess.run(["git", "init", "-q", tmp], check=True)
            subprocess.run(["git", "-C", tmp, "config", "core.fsmonitor", "false"], check=True)
            subprocess.run(["git", "-C", tmp, "add", "lean"], check=True)
            def run(*options):
                output = io.StringIO()
                with patch.object(search_archive, "ROOT", root), redirect_stdout(output), patch.object(
                        sys, "argv", ["search_archive", "--source", "lean", *options, "Specificword"]):
                    search_archive.main()
                return [s for s in output.getvalue().splitlines() if s.startswith("lean/")]
            self.assertEqual(run(), [f"lean/SameFile.lean:{i}" for i in (2, 4, 6, 8, 10)])
            self.assertEqual(len(run("--limit", "7")), 7)
            self.assertEqual(len(run("--group-by-file")), 1)

    def test_ranked_passage_and_prior_corpus(self):
        path = "lean/Fixture.lean"
        with tempfile.TemporaryDirectory() as tmp, ExitStack() as cleanup:
            cleanup.callback(os.chdir, Path.cwd())
            os.chdir(tmp)
            def git(*args):
                return subprocess.check_output(["git", "-c", "core.fsmonitor=false", "-c", "user.name=Test",
                                                "-c", "user.email=test@invalid", "-c", "commit.gpgsign=false",
                                                *args], text=True).strip()
            git("init", "-q")
            Path("lean").mkdir()
            Path(path).write_text("theorem first : True := True.intro\n\n/-- Distinctiveword. -/\ntheorem second : True := True.intro\n")
            git("add", "lean")
            git("commit", "-qm", "Create fixture.")
            blob = git("rev-parse", "HEAD:"+path)
            tree = git("rev-parse", "HEAD:lean")
            rows = [("Fixture",p,f"{path}:{n}",path,"") for n,p in search_archive.passages(Path(path))]
            label = {"target": path+":4", "blob":blob}
            question = dict(id="positive", family="f", scope="local_lean", kind="lean_state", query="second",
                            provenance={"type":"ticket_issued"}, leads=[path])
            queries = dict(positive=question, wrong=dict(question,id="wrong",query="first"),
                           doc=dict(question,id="doc",query="distinctiveword"),
                           pending=dict(question,id="pending"), outside=dict(question,id="outside",scope="published"),
                           near=dict(question,id="near"), stale=dict(question,id="stale"))
            positive = dict(answerable=True, direct=[label], near_misses=[], reviewed_lean_tree=tree)
            negative = dict(answerable=False, direct=[], near_misses=[label], reviewed_lean_tree=tree)
            suite = dict(file_lookups={"second":[path]}, cases=queries, families={"f":"holdout"},
                         reviews=dict(positive=positive, wrong=copy.deepcopy(positive), doc=positive, near=negative,
                                      stale=dict(negative,reviewed_lean_tree="0"*40)))
            result = bench.score(search_archive, rows, suite)
            self.assertEqual(result["file_ranks"], {"second":1})
            answers = result["obligations"]
            self.assertEqual(answers["positive"]["first_usable"], 1)
            self.assertIsNone(answers["wrong"]["first_usable"])
            self.assertEqual(answers["doc"]["top5"], [path+":4"])
            self.assertEqual(answers["doc"]["first_usable"], 1)
            historical = SimpleNamespace(create_index=search_archive.create_index, ranked_hits=search_archive.ranked_hits,
                                         query_expression=search_archive.query_expression)
            old_doc = bench.score(historical, rows, suite)["obligations"]["doc"]
            self.assertEqual((old_doc["top5"], old_doc["first_usable"]), ([path+":3"], 1))
            self.assertEqual(answers["wrong"]["handoff_file"], {"available":True, "rank":1})
            self.assertEqual(answers["near"]["first_known_near_miss"], 1)
            self.assertEqual([answers[k]["status"] for k in ("pending","stale","outside")],
                             ["awaiting_review","source_changed","outside_index"])
            self.assertEqual(result["summary"]["human"]["usable_top5_rate"], 2/3)
            self.assertIsNone(result["summary"]["false_direct_use_recommendations"])
            previous = copy.deepcopy(result)
            previous["file_ranks"]["second"] = 6
            previous["obligations"]["positive"]["first_usable"] = None
            delta = bench.changes(previous, result)
            self.assertEqual(delta["file_lookups"]["gained"], ["second"])
            self.assertEqual(delta["human_answerable"]["gained"], ["positive"])


if __name__ == "__main__":
    unittest.main()
