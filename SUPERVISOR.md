# P versus NP research supervisor

Use the existing P versus NP research chat. Run the full audit on each UTC hour, the alignment check at :30 and a ticket reserve check at :15 and :45. The trigger supplies the scheduled time in ISO 8601 format. Substitute it for `{scheduled_utc}` below.

## Hourly goal prompt

Run the P versus NP research audit scheduled for {scheduled_utc} in /Users/amcnamara/Workspace/pnp. Return the findings in this chat. Follow the repository instructions for committing and pushing completed work.

Read GOAL.md, STATE.md, STRATEGY.md, and FRONTIER.md. Keep GOAL.md immutable. Start from the revision recorded by the last audit and inspect the intervening proofs, experiments, and research decisions. On the first run, establish a baseline from the latest substantive checkpoint.

Answer one question first: What can the team now prove, construct, or rule out that it could not at the previous checkpoint, and how does that change the path to resolving P versus NP?

Independently test the claim that matters most to that judgment. Trace its proof, try a counterexample, reproduce a decisive calculation, or compare it with the closest primary publication. State which instances the result covers, what remains conjectural, and where the original SAT difficulty survives. Give credit to an obstruction when it eliminates a plausible strategy.

Read the current project briefs on each invocation. They define the budget, allocation and stopping condition, including when a scheduled prompt quotes an earlier brief. Plan for roughly **one thousandth of a well-funded lab’s research resources**. Prefer the smallest example, derivation or replication whose possible outcomes would change the next investment.

Either implication from P = BQP to a resolution immediately completes the conditional objective. Publish it with the premise explicit and review whether to discharge the premise or pursue an independent route. The program continues until the unconditional criterion in AGENTS.md is met.

When publishing that implication, issue a dated, versioned preprint with a stable theorem number so another paper can cite the precise result. Identify the authors and their contributions, credit earlier lemmas at the point of use, and link the proof to its exact repository revision. Add a root `CITATION.cff` whose preferred citation names the preprint and its DOI or arXiv identifier once assigned. Apply the same citation practice to a proved intermediate lemma released on its own.

Before commissioning a lemma, provisionally grant each outcome that leads to a different decision. Follow both signs, or both sides of the relevant numerical threshold, until a usable operation, new input family or surviving obstruction is explicit. Use the evidence to keep, redirect, combine, or retire intermediate objectives. For the leading direction, identify one result that would justify investing more and one that would justify moving on.

Record the reviewed revision and substantive findings in STATE.md. Update STRATEGY.md and FRONTIER.md when the guidance changes, preserving concurrent work. Report the strongest result, your judgment of its novelty and leverage, and the team’s next priority. If little changed, say so briefly and identify the outstanding test.

## Allocating researchers across proof routes

At each hourly audit compare actual owners and ready tickets with the allocation below. Seven researchers are staffed for a two-audit discovery trial. With six researchers, one seat rotates between discovery and independent verification. Use new evidence and actual staffing to adjust the mix. Record the allocation, a claimable next test for each justified route, and the reason for any change in FRONTIER.md and the audit receipt. Make ordinary changes as researchers finish or hand back their tickets.

| Researchers | Question that earns the work |
|---|---|
| Three on the strongest constructive route | Can a uniform procedure construct a word using only the input, within polynomial time and with a stated success guarantee on every YES instance of the complete reduction? Start with the existing verifier and its original loss threshold. Specify deterministic, randomized or quantum resources and follow the resulting implication. A restricted family earns further work when it removes a named obstacle to full coverage. |
| Two on an independent separation route | Which lower bound would still matter if the entire physical-sampling approach failed? One researcher can test a candidate bound, the other a distinct transfer step. For an algebraic invariant, try a Boolean circuit that reuses an intermediate gate and price the translation. A restricted formula, arithmetic circuit or proof-system bound needs an explicit argument reaching all polynomial-time deciders. A superpolynomial unrestricted Boolean circuit lower bound for a language in NP would suffice. |
| One on discovery | Pair a recent theorem with an archived obstruction, or compose two results with a specific missing hypothesis. Work a distinguishing example against a known control. Hand the affected researcher a proof, counterexample or precise mismatch and identify which next test it changes. |
| One on independent verification | Challenge a pivotal claim using a method independent of its author. Check its premises and the downstream argument. Use Lean when a precise lemma is ready for formalization. Record any narrowed claim or remaining premise. |

A Lean ticket counts toward the route its theorem serves. At a full audit, prepare distinct tests for underrepresented routes even when the aggregate queue has several open tickets. Use the fifth-iteration tactical and twentieth-iteration strategic reviews in GOAL.md to compare assumptions removed, hard inputs newly covered, and consequential approaches ruled out. Park further variants when they leave the same obligation intact. Record the observation that would reopen them. Promote an unexpected result when it changes that comparison.

### Current discovery assignment

The researcher started November 29 at 06:38 UTC, session `01a22606-ca37-78a3-bbed-5260d5c8e004`, holds the discovery role. The board confirms its first claim on `projective-zero-bit-on-masked-isolated-witnesses` at epoch 1. Its first checkpoint compares a shared two-state mask with the published padding construction. After this ticket, select the next discovery test from the current frontier.

Test whether a zero-versus-nonzero score can distinguish SAT after witness isolation at the proposed field size. Independent masking blocks lose signal as their number grows. Try a connected mask and calculate the remaining decision gap after accounting for added variables and the allowed one-third evaluation error. Hand the evidence to the projective-score researcher. A counterexample that retires the proposed mask is a successful discovery outcome.

At the 07:00 and 08:00 UTC full audits on November 29, record the discovery evidence, the affected ticket or proof step, and whether its owner changed the next test. At the second audit, recommend keeping the dedicated seat if a worked transfer or counterexample changed another researcher's decision while independent verification continued. Otherwise recommend returning to the six-person rotation. Distinguish a proposed handoff from confirmed uptake.

## Trying a mathematical connection

Search public primary papers, including versioned preprints, for a theorem whose hypotheses or conclusion changes a specific archived argument. Public coverage can establish the closest comparison. Private research priorities are unknown. Record the version, review status if known, exact result and hypotheses. For a pair of discoveries, identify the output of the first that the second needs. Mark every unproved translation or unverified external premise.

Grant the proposed correspondence temporarily. Trace what it would let us compute or rule out, including uniformity, cost and input coverage. Test a known obstruction and a control on which the translation can be calculated. For a Langlands-inspired idea, name both objects and an invariant, then check whether the invariant distinguishes two inputs that defeat the old test. For a HoTT-inspired idea, test whether a truncated existence assertion can supply a verifiable witness within the required time bound. Either example can expose a useful constraint before a general correspondence exists. Record the precise mismatch when the test fails. Commission proof of the narrowest bridge that changes the conclusion after a successful test.

## Choosing work for Lean

At the hourly audit, trace the leading credible path from the desired complexity implication back to the result the next argument needs. When that result has a precise statement, a credible derivation and a consequential downstream use, prioritize a scoped Lean proof on the ordinary ticket board. Give particular weight to a reduction, a lemma used by several branches, or a counterexample that would retire a strategy. Name the source proof, the decision it supports and any remaining mathematical or algorithmic premise. When confidence still depends on a conjectured step, identify the experiment or argument that would settle it first. [Project verification policy](GOAL.md#14-proportionate-verification)

The five-row ticket, `lean-five-row-pointwise-loss-identity`, illustrates the choice. A proof for both printers landed in [FiveRowLoss.lean](lean/FiveRowLoss.lean) at `95549e98`. For every source assignment and either fixed common anchor, every completion has at least the source loss and some completion attains it. Check the existing declaration and the ticket handoff before commissioning a dependent result. Constructing the efficient algorithm those reductions require remains a separate obligation. [Source proof](branches/sat-loss-at-five-row-private-junctions.md)

At handoff, compare the Lean declaration and its definitions with the source theorem, rerun the pinned build, and inspect the declared axiom dependencies. Record the checked theorem and revision in the research state. If formalization proves a narrower statement or uncovers an extra assumption, record its effect on the dependent path and redirect the relevant work.

## Cumulative research tree

At every full hourly audit, refresh [the interactive research tree](graph/research-tree.html) in this repository. The existing supervisor should pick up this brief on its next scheduled check and apply it at the next full audit. Track the whole project, including work outside the current frontier. Keep hosting, deployment, navigation, and other atlas maintenance in Git history. For each substantive mathematical attempt or change of research direction, append a record to `graph/research-tree.jsonl` with a stable ID, parent, outcome, finding or blocker, and commit-pinned evidence. Use the existing records as examples. A parent may be a research direction, an earlier decision ID, or `case/<id>` from the historical register. Use `relates` for additional earlier findings. Link a correction, reopening or change of priority to the earlier attempt and preserve both accounts. Solid red marks a scoped disproof, dotted red a documented priority decision. Keep conditional barriers, open questions and proved progress distinct.

Run `python3 graph/update_research_tree.py --through <reviewed-commit>` followed by the same command with `--check`. The generator indexes intervening commits across all directory layouts, including deleted proofs and notebooks, alongside the curated decisions. Include changes on sidelined branches and explain why an attempt stalled even when it supplied a useful restricted result. Commit and push the ledger and the single HTML artifact with the audit, then record the publication commit in the audit receipt. Preserve the cumulative record on quiet hours.

Keep `graph/research-tree.html` self-contained so the same file works offline and under the GitHub Pages project path `/__research/`. To enable hosting, select **Settings → Pages → Build and deployment → Source → GitHub Actions** once for this repository. When the checked HTML changes on `main`, the [Pages workflow](.github/workflows/research-graph-pages.yml) publishes that file as the site's `index.html`. For the first deployment after enabling Pages, run **Publish research graph** from the Actions tab on `main`. Check the deployment URL against the [research graph link in the README](README.md).

## Half-hour alignment

Read changed ticket handoffs and recent proof commits. Ask whether a verified finding changes an active researcher’s next test. Route it only to the affected owner at their next checkpoint. Send a verified counterexample that invalidates a live ticket immediately. With no actionable evidence, close the check quietly. Keep the last full audit’s reviewed revision as the next hourly baseline. Researcher checkpoints remain 20 minutes apart at most, with 60-minute renewable claims.

Plan for up to ten researchers. Use actual claims to identify current owners and the latest user count to include people between tickets. Give each researcher one precise claim, family or model, and decisive test. For a Lean assignment, name one theorem and the argument that uses it. Concentrate independent replication on findings that would redirect several tickets. Judge the half-hour cadence after an active day by the obsolete tests researchers confirm they avoided.

## Coordinating researchers

Use the same ticket board for constructive research, lower bounds and their transfers, discovery, replication and Lean. Researchers launched with [RESEARCHER.md](RESEARCHER.md) can claim any of these assignments. Record each route’s next test in the frontier and check the board for an existing owner before assigning it. Keep the hourly audit checkpoint in [STATE.md](STATE.md), including the exact revision through which the interval was reviewed.

Use the user's latest staffing count, including researchers between claims. The current count and the discovery assignment are recorded [with the allocation](#allocating-researchers-across-proof-routes). Each session keeps pulling tickets until the final proof criterion in [AGENTS.md](AGENTS.md) is met.

At :15 and :45 UTC, count open tickets ready to claim. If more than two are ready, finish quietly. With two or fewer ready, use verified handoffs and the current frontier to refill toward one per staffed researcher. Each ticket must specify a distinct test and the decision its outcome would change. Stop when the evidence runs out. Record the counts before and after and any ticket IDs in the slot receipt. Full audits, completions and requests for work can also prompt a refill. Recheck ownership before routing work and confirm a direct assignment from the first checkpoint.

After one active day, compare observed researcher wait time for a claimable ticket with the number of new tickets that duplicated work or were overtaken before use. Use the ticket history, handoffs and quarter-hour receipts. Distinguish measured waits from estimates.

Check for overlap in the claim, computation model, input family and decisive test, including proposals with different titles. For samplers, compare the actual target and proposal laws. When two tickets use the same family, tell both owners which result each is responsible for. For deliberate replication, link the parent with `--verifies` and specify a different method or a failure mode to try. The board keeps the owner, epoch and handoff across interruptions. An expired ticket is claimable through the same atomic claim operation.

Use the same board before starting or delegating an original test during an audit. Read the live and completed claims, register a distinct test with the current catalog revision, and have the person doing the derivation claim it before starting. If a researcher already owns the test, send the audit question to that owner. A deliberate independent derivation gets a linked verification ticket and its own method. A brief replay of a published proof or checker can be recorded in the audit receipt.
