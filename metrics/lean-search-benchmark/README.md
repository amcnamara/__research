# Lean search accuracy

Every supervisor index rebuild retains the two exact-output replay queries and evaluates the same 86 note titles against their originally cited files. The titles and citations in [suite.json](suite.json) were frozen at `364e07bd`. The [50 proof obligations](obligations.jsonl) ask whether the displayed Lean passage identifies a declaration a researcher can actually use.

Forty questions preserve the ticket board’s wording verbatim. Each names the opening event and time, and a later Git commit from the recorded handback that changed a Lean source. The remaining ten reconstruct questions from earlier mathematical work and supervisor reuse checks. They include typed goals, paraphrases, cross-family uses, and near matches with a missing hypothesis. Six have reference outcomes checked by the Lean kernel. Four need the wider project archive or a published source. Each record identifies how it was obtained. For the 40 ticket questions the receipt also reports whether a Lean file changed in the recorded handback surfaced in the top five. Its denominator counts tickets with at least one such file present in that index. This measures recovery of project evidence; a file may supply only a supporting lemma. The provenance distinguishes reconstructed searches from recorded wording. Every initial obligation awaits individual human review.

The [six Lean controls](reference_checks.lean) check four applications and two counterexamples with Lean 4.19.0. Their source lives outside the indexed `lean/` directory. The ticket sample was selected for a pinned Lean result in its handback; its coverage is weighted toward formalization work.

## Capture before searching

`python3 -B graph/search_archive.py --source lean "gate_dual cost_dual"` returns the five highest-ranked named declarations. Each hit links to the declaration header and includes its source name. Several results can come from the same file. The index combines each theorem statement or definition with its attached docstring. Use `--limit` for a different result count or `--group-by-file` for the best passage per file. The 86 frozen title lookups use this file view. Proof obligations use the default search at the reviewed revision.

From the repository root, pass the researcher's original question or proof state on standard input. Use a new ID, the relevant family from `suite.json`, and the issuing ticket or iteration. Add a new family to the split register if necessary. The command preserves line breaks, writes the capture exactly once, then optionally runs the query.

```sh
python3 -B graph/lean_search_benchmark.py capture my-obligation \
  --family 040 --kind lean_state --source ticket/my-ticket --search < goal.txt
```

For a literature search use `--scope published` and omit `--search`. Commit the capture before recording any later judgment. Put related theorem families on the same side of the split. Use only the development families for tuning; keep the holdout families and all their variants for evaluation. The 86 lookup queries are regression diagnostics and stay out of tuning. The loader checks shared source files, related families and judged declarations for split overlap. `python3 -B graph/lean_search_benchmark.py tuning-data` exports only explicit human-labeled local development examples. The export excludes unjudged retrieved candidates, including potential hard negatives from held-out families.

## Human judgments

Open a packet for a single query, an entire split, or the whole suite. Adding the score file named by an audit includes the actual top-five passage addresses at that snapshot. The packet also contains the earlier ticket or iteration and the associated source leads. Read the top passages and the source leads; look for additional valid answers and check the hypotheses in the pinned Lean environment. A returned file can contain the wrong declaration.

```sh
python3 -B graph/lean_search_benchmark.py review-form fresh-rows-shared-column
python3 -B graph/lean_search_benchmark.py review-form --split holdout
```

To contribute a human judgment, generate the individual form into a draft outside `judgments/`. Fill in `reviewer`, `evidence` (the application, counterexample, or review record), and `answerable`. Keep the generated query digest and reviewed Lean tree. List **all known usable alternatives** in `direct` and specific confusable declarations in `near_misses`. Each local label contains `target` (file and declaration header line), `blob` (from `git rev-parse <reviewed-revision>:<file>`), `family` (the declaration’s theorem family), and `reason`. For an archive or published-source judgment, record its target, pinned `revision`, and reason. Save the completed form as `judgments/<id>.json`, then re-run `review-form` to validate it before committing. Human review is an attribution to the person who performed it.

A positive scores when a top-five result identifies a human-accepted declaration. Archives using the older passage search also receive credit when a displayed passage reaches the header or its attached Lean docstring. A different definition in the same file earns file-level credit only. The scorer retains the best rank across alternatives. Unreviewed cases, out-of-scope sources, and judgments whose source blob changed have separate counts. A no-known-answer judgment returns for review after the corpus tree changes. The local BM25 index serves candidates only. The report distinguishes a surfaced near miss from an explicit false recommendation, a metric for which this retriever produces no observations.

## Audits and replay

The dated rebuild receipt names the benchmark Git tree and scorer blob, the full content-addressed score file, the previous comparison, and per-query gains and losses. Full scores include each title’s first cited-file rank, each local obligation’s displayed top five, reviewed denominators, and both family splits. Identical score files are reused. The first evaluation of a new suite rescores the preceding corpus with that suite. Old immutable audit receipts remain citable in their original format.

```sh
python3 -B graph/search_checkpoint.py --replay 3ee8c668 --previous 0f313dec
```

The replay uses the suite at HEAD by default. Use `--suite-revision <commit>` for a historical benchmark and `--save-scores` to retain its score artifacts. Replay has no effect on the supervisor schedule or historical slot records.
