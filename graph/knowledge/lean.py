"""Keep the dedicated current Lean taxonomy ranking available alongside the larger graph."""

from contextlib import closing, contextmanager
from collections import Counter
from itertools import islice
import subprocess

import search_archive as legacy
from result_catalogue import CAT, SUBJECTS, table
from knowledge.store import ROOT, manifest, open_readonly, snapshot
from knowledge.local import project_inputs
from knowledge.query import record


@contextmanager
def corpus():
    with closing(open_readonly(snapshot("local"))) as db:
        info = manifest(db)
        if info["inputs"] != project_inputs():
            raise ValueError("rebuild the local snapshot")
        indexed = {
            n: uid[5:]
            for n, uid in db.execute(
                """SELECT n,id FROM nodes WHERE kind='lean' AND id GLOB 'lean:lean/*'
               AND json_extract(meta,'$.historical')=0"""
            )
        }
    if subprocess.run(
        ["git", "diff", "--quiet", "HEAD", "--", "lean", "catalogue/*.tsv"], cwd=ROOT
    ).returncode:
        raise ValueError("finish changes to Lean sources and catalogue first")
    members = dict(table(CAT / "members.tsv", ["record", "family"]))
    families = {
        i: " ".join((i, SUBJECTS[int(s)], title))
        for i, s, title in table(CAT / "families.tsv", ["family", "subject", "title"])
    }
    with closing(legacy.create_index()) as taxonomy:
        entries = list(legacy.file_rows({"lean"}, declarations=True))
        if {r[2] for r in entries} != set(indexed.values()):
            raise ValueError("active Lean corpora differ")
        taxonomy.executemany(
            "INSERT INTO docs VALUES(?,?,?,?,?)",
            ((r[0] + " " + families[members[r[2].rsplit(":", 1)[0]]], *r[1:]) for r in entries),
        )
        yield taxonomy, indexed, info, entries


def rank(taxonomy, indexed, info, q, use_vectors, limit):
    exp = legacy.query_expression(q)
    if not exp:
        raise ValueError("provide a mathematical term")
    size = max(limit, 80)
    enriched = [r[0] for r in islice(legacy.ranked_hits(taxonomy, exp), size)]
    scores = {"taxonomy": enriched[:limit]}
    if use_vectors:
        from knowledge.vectors import nearest

        scored = nearest("local", info, q, sum(info["nodes"].values()))
        if scored is None:
            raise ValueError("build or refresh local vectors")
        semantic = list(islice((indexed[n] for n, _ in scored if n in indexed), size))
        combined = Counter()
        for items, weight in [(enriched, 1.0), (semantic, 0.6)]:
            for i, uid in enumerate(items, 1):
                combined[uid] += weight / (22 + i)
        scores.update(
            vectors=semantic[:limit], taxonomy_vectors=[uid for uid, _ in combined.most_common(limit)]
        )
    return scores


def lookup(q, use_vectors, limit):
    with corpus() as (taxonomy, indexed, info, _):
        result = rank(taxonomy, indexed, info, q, use_vectors, limit)
    method = "taxonomy_vectors" if use_vectors else "taxonomy"
    hits = [record("lean:" + uid) for uid in result[method]]
    return dict(
        modes={"local": method},
        hits=hits,
        snapshot={"digest": info["digest"], "through": info["through"]},
    )
