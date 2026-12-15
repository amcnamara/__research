# Measuring research capacity

## December 15 baseline

Use the [signed closeout](../archive/sat-witnesses/2026-12-15-witness-counts-and-correlated-information.md#verification-and-publication-boundary) for the evidence boundary. Its seven hours of admissions ended at 13:59:59 UTC. Eight researchers returned 231 assignments. The coordinator returned another 23. One administrative correction brings the board total to 255. The main proof was unchanged.

The following commands read the primary checkout's local board and the reviewed Git interval. The board is private to the checkout. A fresh clone can reproduce the Git counts and inspect the signed register.

```sh
python3 -B metrics/research_capacity.py dec15-witness-counts-and-correlated-information --coordinator 01a24882-6d55-7e60-8383-7f101a14c344
git rev-list --count 923b5506f..eaa69f922
git rev-list --count 923b5506f..eaa69f922 -- STATE.md STRATEGY.md FRONTIER.md catalogue/members.tsv metrics/iterations.md
```

| Observation | What it measures |
|---|---|
| 849 seconds median, 2,360 maximum, zero reaching three hours | Claim to close for the eight researchers. All 231 had one claim. A line of research could span multiple tickets. |
| 6 seconds median between successive tickets | The gap from one close to the next claim by the same researcher. This omits pauses inside tickets and idle time after the last return. |
| 727 checkpoints on those assignments | Administrative load. The whole board recorded 758. |
| 32 of 35 substantive linked checks by one owner | Concentration of explicit reviews. Other reviews can occur without links. Timing, completeness and independence require separate inspection. |
| 306 of 1,157 commits touch at least one of the five shared files above | Potential contention. A path count cannot measure time lost to edits. |
| 27 minutes 22 seconds to the last return after cutoff, 56 minutes 17 seconds to the signed final commit | The last return includes the coordinator. The second interval includes the scheduled closing slot. Neither measures CPU time. |

The 249 effort estimates in the report total about 3,594.5 minutes including prior work, or 14.4 minutes per reporting assignment. Five estimates are missing. This population includes the coordinator. Claim duration, estimated effort and uninterrupted work answer different questions.

## Decision rule for staffing

Keep eight researchers for the first comparison under the revised allocation. This baseline has no controlled staffing variation, no measured fraction of wrong claims and no denominator of comparable proof obligations. Extra searchers can increase review queues. A proof whose next step depends on today's unresolved theorem can still have just one useful line of execution.

At each authorized opening freeze the candidate implications, named blockers, challenge cases, staff roles, budget and starting revision. Report at the same review horizon, carrying unresolved cases forward. Record the following in existing opening and closing receipts.

- **Effect on the proof.** Give the exact old obligation, what replaced it, new assumptions, the affected implication and independent reviewer. List consequential refutations separately. Compare changes per elapsed hour and per researcher-hour only for matched scopes. Report zero and unknown separately. Never sum fragments of one theorem.
- **Reliability.** Track time from evidence ready to independent verdict, pending reviews and age, discoveries rejected on replication, and later corrections to accepted claims. Use held-out known results and flawed variants with reviewers blind to the intended verdict. Report false acceptances among flawed controls and false rejections among valid controls with both denominators. Keep disputed cases visible. For real research report the disposition of every preselected candidate, including missed prior work and unresolved priority.
- **Capacity.** Record protected time actually received per owner, interruptions and reasons, review and formalization hours, duplicate work, integration retries, observed compute or rate-limit waits, and closeout time. Break coordinator and supervisor effort out separately. Label unavailable costs unknown.

If independent evidence or formalization regularly waits on a qualified reviewer, first separate the proof and adversarial review tasks. A later authorized trial could add one independent reconstruction and one Lean reviewer. Keep comparable mathematics, review deadline and supervisor capacity fixed. Randomize matched work across conditions when feasible. At equal wall time eight to ten gives 25% more scheduled researcher-hours. Also compare at equal total cost. Retain extra capacity only if independently surviving improvements or decisive objections arrive sooner without worsening correctness, unresolved review debt or cost per comparable change. A thin sample warrants another comparison. This rule does not open a run or authorize more sessions.
