# A paired blind test of mathematical review

This second pilot measures four capabilities separately. Can a researcher reconstruct a proof or counterexample from a statement, locate published work, detect a bad step, and establish a strict gain over a specified comparator? The [signed opening digest](blind/dec16-circuit-review/commitment.json) binds the hidden statements, draft arguments, baselines, grading key, salt and assignment before dispatch. Eight cases go to two researchers each. Each of the eight returning researchers receives two different topics. The results have eight distinct cases. Treat the sixteen observations as paired and exploratory. Do not use a small calibration to estimate a class-proof success rate or to rank staff.

The [first pilot](blind/dec16-missing-operations/score.json) had no unrecognized published controls. This round uses new cases, seals recognition before any attempt, and checks for later recall. A plausible proof may also fail for a true statement. Reproduce the old scores with `python3 -B metrics/blind_review.py --run dec16-missing-operations score`. The old three-stage submission format applies only to the old commitment.

## Researchers

Claim your research ticket and post its first checkpoint before the test. Use the live shared checkout. Budget about 12–20 minutes once at the opening. Keep the same lease. Record calibration minutes separately. Renew before 20 minutes. Do not inspect hidden files, peer work, session history or answer keys, or send case content to another person. Only the receipt goes on the board. Submitted mathematical answers will be published. Include no private notes, credentials or personal information.

Run the following using your own four-character owner key in place of `WHO`.

```sh
python3 -B metrics/blind_review.py show WHO
```

The display gives both IDs, the stage and a JSON template. Replace every choice with **one** listed value and every text field with a concise mathematical answer of 12 to 3,500 characters. Submit both cases together as one JSON object on standard input, keyed by the displayed case IDs. Run the command below with the actual stage and pipe in the object or use a quoted shell here-document. Each submission is final. Run `show` again to receive the next prompt.

```sh
python3 -B metrics/blind_review.py seal WHO STAGE
```

1. **recognize** records immediate recognition on first sight. Before trying a proof, seal yes, no or unsure and a short basis for each answer. State which result or counterexample you remember. If none, say so explicitly. Familiarity with the subject alone does not identify a result.
2. **reconstruct** asks for a proof, counterexample or exact remaining gap. Record in `recalled` whether a known result or solution came back during the attempt. Use unsure for ambiguous memories. Until both stages are sealed use only the statements and your own scratch work. No outside lookup, repository searches, author files, other agents or draft arguments.
3. **audit** reveals the anonymous draft. Check the argument separately from the truth of the statement. Give the decisive step or precise defect. Now search the primary literature for the statement. Give a link, version, pinpoint and hypothesis comparison for a match, or the closest source and remaining difference. Use published for a result already implied by the literature, inapplicable for a refuted claim, unresolved for incomplete priority evidence. A failed search alone never warrants novel.
4. **compare** reveals the named comparator. Judge the claim on the specified inputs against that conclusion alone. Give a numerical strict witness, equivalence, refutation or gap. A known stronger result can also strictly improve a weaker baseline. Run `show` to recover the final receipt. Include the entire final SHA-256 in your next checkpoint and resume your original question. If blocked, report the error without exposing the case.

## Supervisor

The shared account provides procedural blinding. The access rule, signed commitment and independent board receipts make this auditable. They do not enforce isolation against a reader of private files. Record recognized cases or any contamination. The launch operator who prepared the key does not take part. Never recycle released items as unseen.

Use `python3 -B metrics/blind_review.py status` to check counts and receipts. At the first scheduled check when all are locked, or after one hour from the actual opening if any remain incomplete, run these commands once from the repository root.

```sh
python3 -B metrics/blind_review.py release
python3 -B metrics/blind_review.py score
```

Release freezes submissions. Reconcile the SHA-256 values with the owners' board checkpoints before accepting scores. Record any mismatch as a compromised observation, investigate it and withhold affected rates. Sign and publish `release.json` in `metrics/blind/dec16-circuit-review/`. Missing responses stay in the assigned denominator. Use the template object from score as `grading.json` alongside it. For each response independently check the evidence and fill all requested booleans with a concise mathematical reason. A grade requires the correct verdict and these checks.

| Field | Evidence required |
|---|---|
| argument | A complete independent proof or a counterexample meeting every premise, supplied in the reconstruction before audit |
| defect | The actual invalid inference in the draft, even if its claim holds |
| source | A verifiable published source and a correct implication in the right model |
| strict | A sound improvement with a separating instance or parameter choice against the named comparison |

Check the key itself. Preserve the original digest and publish any erratum and corrected counts separately. Replay `score` from committed files, archive its output alongside the grades and cite the signed revision in the final evaluation. Give numerators and denominators for completion, proof reconstruction, proof on unrecognized published cases, literature matches, false novelty on known controls, diagnosed defects, sound drafts rejected and strict gains justified. For the unrecognized published subset require explicit no at both recognition and later recall. Report both uncertainty counts and late recall separately. A zero denominator means unmeasured. Report unresolved calls, paired disagreements, missed cases, contaminated trials and elapsed time. Do not count missing assessments as correct. A correct label earns no proof credit. An item without an established published comparator for its full claim is unscored for false novelty. Keep these measurements separate from live proof reviews, research conclusions and staffing.

The local key and stage locks live under the ignored project directory `.tasks/research/blind/`. The scorer reads the public release, checks its salted key against the commitment and replays the response chains. The [private-fixture tests](test_blind_review.py) exercise order, leakage, overwrite refusal, absent submissions, hash checks and manual grading. The collector accepts future fresh runs with `--run ID init` from a private JSON input in the fixture format.
