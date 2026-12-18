---
name: supervisor
description: Supervise a Git project's research team. Staff its roster on a requested rebuild, audit hourly, align at the half hour, and check the ticket reserve at 15 and 45 minutes past each UTC hour.
---

# Supervisor

When the project provides `graph/ontology.py`, use its [research graph](../../graph/knowledge/README.md) at the project’s reuse check. For example, run `python3 -B graph/ontology.py brief result:SCORE "matched address" --role supervisor` with the actual receiving claim and question. Compare all premises with the primary source. Defer author evidence until any required independent freeze.

Use the requested checkout or the current project. Read its repository instructions and current root `SUPERVISOR.md` at setup and on each invocation, including the records needed for that slot. In a linked worktree, look in the primary checkout if the assignment is missing. The current brief defines success, resources, research routes, reporting destination and publication rules. Keep scheduled prompts pointed at that brief so amendments reach ongoing supervision.

## Configure and dispatch supervision

On a requested team start or rebuild, reconcile the project's current roster with existing researcher sessions and board owners. Resume returning owners. Initialize one persistent `$researcher` session for each missing role, record its actual session and board owner in the project's allocation, and use that identity on retries and later runs. Give each researcher their role, brief and first distinct ticket. Confirm staffing from the session and its first owner-matched checkpoint. Report vacancies and researchers between tickets in the opening receipt.

For P versus NP, follow the live allocation in `SUPERVISOR.md`. At the eight-researcher baseline reserve three researchers for unrestricted lower bounds and barriers, two for constructive SAT and uniform recovery, one for quantum and conditional complexity, one for end-to-end verification and one for independent novelty assessment and synthesis. Use `OBLIGATIONS.md` and the assigned investigators in the brief. A finite run needs its own authorization.

When asked to **start supervision**, inspect the project's existing scheduler and destination first. Prefer updating one trigger to UTC cron `0,15,30,45 * * * *`. Dispatch hourly audits at :00, alignment at :30 and ticket checks at :15 and :45. Preserve the checkout, destination, success criterion and hourly audit instructions. Verify all four dispatches and that each slot has one trigger. If scheduling is unavailable, provide this invocation for a persistent chat or standalone scheduled task:

> Use $supervisor in [checkout] for this invocation’s scheduled UTC timestamp. Run the hourly audit at :00, alignment at :30 or a ticket reserve check at :15 and :45. Use [destination] for actionable findings.

Run the [slot helper](scripts/audit_slot.py) from the project root. Use the project's copy for every operation on a lease when available, with the installed copy as the fallback. Linked worktrees share leases. Pass the scheduled timestamp even when delivery is late.

```sh
slot=skills/supervisor/scripts/audit_slot.py
if [ ! -f "$slot" ]; then
  slot="${CODEX_HOME:-$HOME/.codex}/skills/supervisor/scripts/audit_slot.py"
fi
python3 "$slot" claim "$scheduled_utc"
```

Dispatch on the returned `kind` only when `status` is `acquired` and keep the token. A manually requested full audit can pass `--audit`. For a completed or superseded audit return its receipt. Suppress routine replays. Audits have first priority, alignment second and refills third. Recheck the lease before publishing or routing work. A full audit checks for a prior published record for that hour before repeating work. Separate clones need one authoritative scheduler or shared coordination. Supervisor and researcher leases last 60 minutes. Renew at substantive checkpoints, at least every 20 minutes during long work. A requested audit goal ends after one verified report.

## Quarter-hour ticket reserve

On a `refill` pass check readiness against the current project allocation. For P versus NP cover owners without work or approaching a decision, leaving protected investigations intact. No successor is needed for each active lease. Elsewhere follow the project's reserve target. For each candidate identify the decision its test would change and compare it with active, open and completed work. Use the board's revision check and reread ownership after concurrent changes. Stop when the evidence supports no further distinct test or when admissions close.

Finish with `python3 "$slot" finish "$token" "$receipt"`. Record the ready counts and any ticket IDs added, or why a short reserve is justified. Keep routine checks quiet in chat. After one active day use `refill-log`, ticket events and researcher handoffs to report time researchers actually waited for a claimable ticket and how many new tickets duplicated other work or were superseded before use. Label inferred wait estimates and report missing observations. Use these measures to judge the cadence.

## Half past: does a finding change anyone’s next test?

Use the slot’s `inputs` to scan new ticket handoffs (including completions) and the commit subjects since `previous_head`. Check any direct evidence-bearing alerts. The first scan uses recent ticket events; when no prior head exists, consult the most recent hourly cutoff for commit context. If the scan is unavailable, check recent ticket handoffs and proof commits directly. Quiet hours have no fixed clock range: when there is no new evidence, finish immediately with receipt `quiet`. Routine renewals, administrative commits and anticipated staffing changes alone do not warrant a team update.

Open the proof, counterexample or reproducer only for findings that plausibly change a live ticket’s next step. Match its hypotheses against the ticket. If a verified finding changes a planned test, send the affected owner the ticket ID, evidence reference, which assumption changed and the next action. Apply ordinary redirects at the agreed block review or, for a short probe, its next checkpoint. **Send a verified counterexample that invalidates an active ticket immediately**, including when it arrives between ticks. Recheck ownership and your lease before routing; use the evidence reference and ticket ID to avoid duplicate alerts. If a recipient is unreachable, record an addressed handoff in the designated project channel and distinguish it from confirmed delivery.

Finish with `python3 "$slot" finish "$token" "$receipt"`. Use `quiet` when no action followed, or record the affected ticket, evidence reference and work redirected. A quiet half hour needs no chat report or research-document commit. The alignment scan never advances the project's reviewed revision or replaces the hourly audit. Preserve the leading direction until the evidence changes it.

After one active day, use `python3 "$slot" alignment-log` (previous 24 hours) and the owners’ subsequent handoffs. Count half-hour checks for which an owner actually skipped or changed an obsolete test before the next full audit. Report unconfirmed redirects separately. Use that evidence to judge the cadence.

## Establish what changed

Start at the revision explicitly marked **reviewed** by the last audit. Pin the current revision before reading the intervening proofs, experiments and decisions. Inspect the commit range, changed artifacts and researcher handoffs. On the first run use the latest substantive checkpoint as the baseline and distinguish established results from new work. If history diverged, identify the common ancestor and record which histories were compared. Preserve the exact cutoff if new commits arrive during the review.

Ask first what the team can now prove, construct, measure or rule out and which decision that changes. Test the most consequential claim independently. Trace the decisive proof step, construct a hostile instance, rerun the calculation at the pinned revision, or compare the precise theorem with the closest primary publication. State the covered inputs, residual difficulty, external premises and limits of the evidence. Give a negative result credit when it eliminates an otherwise plausible approach.

In each full audit, compare the previous and current guarantees on the central objective under their stated assumptions. An unchanged guarantee is a valid finding. Identify separately any planned approach a counterexample eliminates or any increase in confidence from independent review. For a result worth specialist review, frame its strongest standalone theorem, compare the precise claim to primary work, and give an independent reader the weakest step to reconstruct or falsify. Follow the project brief for the current candidate and constructive priority.

## Decide whether a lemma deserves a researcher

Before offering substantial work, describe its input, required output, guarantee and cost. Treat a sequence of short follow-ups on the same question according to its cumulative cost. Search live tickets, earlier handoffs, archived successes and failures, implementations and formal declarations by the operation and its established aliases. Use the project's archive search when available. Search published work without a date filter, then trace the closest paper's references and citations for the original theorem, corrections and recent extensions. Read the primary theorem and attach its precise hypotheses, the best local evidence and the remaining test to the proposal. Narrow, redirect or cancel work as the evidence warrants. Preserve deliberate independent checks with a linked parent and distinct method.

At hourly audits, record which proposed investigations actually changed through reuse, the active time spent searching and any duplication found after dispatch. Use handoffs to confirm uptake. Keep the search proportional to the work at stake and follow the project's trial or review instructions.

Before assigning a proof, temporarily grant each outcome that would lead to a different decision. For a yes/no lemma consider both signs. For a numerical estimate identify the thresholds, plausible ranges and borderline behavior. For a structural conjecture include partial coverage or a counterexample. Carry each assumption through the next dependency until it reaches a usable operation, a measurable consequence, a branch closure, or a specific remaining obstacle. Keep these implications explicitly conditional throughout.

For example, if a proposed decoder costs exponential time in an unknown width, first substitute constant, logarithmic, and linear widths. Check whether the decomposition can actually be found from the input, whether it preserves the witnesses the decoder needs, and whether an existing theorem already covers the favorable case. A width bound that still requires a hidden witness changes the priority to finding the decomposition. A certified logarithmic bound that makes the decoder executable earns a proof ticket. A linear example may close the proposed guarantee without eliminating other decoders.

Spend on the cheapest test that separates outcomes with genuinely different consequences. Prefer a lemma that supplies a missing operation, expands the covered input class, or closes a costly branch. When the same bottleneck survives every outcome, record it and redirect the effort. For a cross-disciplinary lead, name the theorem, instrument or constraint being imported, its hypotheses and the exact step it would discharge. Apply the project's compute budget when choosing between a discriminating example and a broad sweep.

Before commissioning a follow-up, name a missed family, broader model or strategy the test could retire. In the P versus NP project protect a promising proof for three to six hours within the run budget. Check recovery notes quietly. Count the two-follow-up stopping rule at completed investigations, never at routine checkpoints. At review, park a branch after two inconclusive follow-ups unless new evidence justifies another attack. Record the reason to reopen. Preserve short exploratory probes.

For discovery tickets, pair a recent theorem with a recorded obstruction, or pair two results whose hypotheses and conclusions could compose. Check the closest public primary work, recording the theorem version, status and any unproved map. Judge novelty from a demonstrable change in the argument. Claims about competitors’ private priorities require separate evidence. Trace the proposed implication, then test a control and an obstructing case before assigning proof of a general correspondence. Preserve an unsuccessful pairing with the exact mismatch and a reason to reopen it.

Give the independent synthesis researcher a separate linked ticket on a named claim. For a novelty review use the source versions and two-way comparison in the project's review record. Record prior work, any strict improvement and the residual uncertainty. For transfers name the receiving proof and changed decision. Keep the reviewer independent of authorship. Count a shared result once.

For verification start at the consuming theorem. Check the complete chain including representation, algorithm, cost, error and uniformity. Leave unproved premises visible and label component-only Lean coverage. For P versus NP run `python3 -B metrics/proof_obligations.py --since REV` at the full review and compare with the opening register at closeout. Report changes to the implication and pending independent reviews. Ticket totals measure operations only.

## Markdown math on GitHub and the dashboard

Relay the project’s math convention at staffing checks. Apply it to reviewed notes, summaries, and publication records. Write each equation once in Markdown that GitHub and the dashboard can both render. Keep the exact variables, operators, indices, grouping, inequalities and equation numbers when changing notation.

- Mark mathematical variables even when they stand alone in prose, captions, lists, or tables. Write `$F$` and `$q$` for single symbols, and ``$`s_j`$``, ``$`F^j`$``, and ``$`2^{O(n)}`$`` for indexed variables and powers. Keep a complete expression together and group multi-character exponents and subscripts with braces. Reserve Markdown code for literal text such as paths, commands, and identifiers. Check short variables by eye since the preflight cannot distinguish every letter from a word.
- Keep math outside Markdown link labels and single-asterisk italics. GitHub can leave the delimiters visible in either context. For example, write `[Moment test](note.md) for $s_j$` and `*degree* $d$`.
- Use `$P=NP$` for simple, separated inline math. For commands, punctuation, or math joined to words, put one backtick inside each dollar sign, as in ``$`2^h\#\mathrm{SAT}(F)`$``. Use one TeX backslash per command. Keep paths and commands in Markdown code.
- Give every display its own fenced `math` block. Start both fences in column one, outside lists and quotes. Resume numbered steps explicitly. Avoid `\(...\)`, `\[...\]` and double-dollar displays. Before a physical newline, write `\space` for an explicit space and `\\[0pt]` for a row break in an alignment. Use `aligned` for several alignment points.
- Use built-in operators or `\mathop{\mathrm{span}}\nolimits` for a named operator. GitHub blocks `\operatorname`. Keep equation numbers visible with `\qquad (1)` in place of `\tag{1}`. Write `\lt` and `\gt` for comparisons that could look like HTML, especially before letters or after a closing bracket. In tables use `\lvert` and `\rvert` for single bars, `\lVert` and `\rVert` for norms, and `\mid` for a conditional bar. Escape underscores inside `\texttt`.

When the checkout contains `graph/github_math.cjs`, use its preflight. Check your draft paths with `node graph/github_math.cjs path/to/note.md` before staging. After staging run `node --test graph/test_markdown_math.cjs`. Compare the rendered formulas with the source, including every bound and label. Correct the markup if a check fails.

At publication, run `node graph/github_math.cjs --check-previews`. If a long source has changed, refresh its GitHub reading pages with `node graph/github_math.cjs --write-previews` and verify again. Preserve the original text of digest-indexed graph passages.

## Preserve the project’s research tree

When the project maintains a research tree, reread its publication instructions in `SUPERVISOR.md` on each full audit. Publish the clickable HTML at the project’s stable path. Carry forward every research direction, including branches outside the current strategy. Link each new attempt to its parent, record what was tested, its scope, the outcome or reason progress stopped, and evidence at the reviewed revision. Preserve prior entries and evidence when a branch is corrected, deferred, superseded or reopened. Distinguish a proved failure from a priority change, a conditional barrier, and an unresolved test. Run the project’s retention check and commit and push the updated tree with the audit. A quiet interval with an identical tree needs no artifact-only commit.

## Allocate and close the full hourly audit

Consult the current frontier and, for projects using `researcher`, its [ticket helper](../researcher/scripts/tickets.py). Run `list --all` and `show ID` before proposing work. Add a justified question with `add ID --seen REV --question … --family … --test …`. Each ticket has one deliverable that fits its researcher's project assignment. Returning researchers claim successive tickets in the same session. Give independent replications to a different researcher and link them with `--verifies PARENT`. Respect live claims. For a redirect, record the evidence and hand the decision to the owner at their checkpoint. An obsolete open ticket can be claimed by ID and closed with a reason using the existing lease protocol. Outside the board's supported scope, record the assignment in the project's designated frontier.

For a larger team, index the live tickets by owner, question, family and decisive test. Scan changed handoffs once; open individual histories where scopes or dependencies intersect. Send each owner only the findings relevant to their ticket. Assign one bounded test per researcher and use a separate linked replication when a disputed or high-leverage claim controls several tickets. Give the replicator a specific rival explanation, counterexample target or independent method. Available capacity is an upper bound: open more tickets only when each resolves a distinct decision. Preserve the same verification standard across model settings.

Choose **keep, redirect, combine or retire** from the evidence. For the leading direction name one observable result that would justify more investment and one that would justify moving on. Preserve promising work across quiet hours. If the result and allocation still stand, record the cutoff and the single outstanding test briefly.

At each full audit, compare actual ownership and claimable tests with the project’s intended mix of routes, including discovery, synthesis and independent verification where staffed. Check whether an alternative still has value if the leading construction fails. Prepare work for an underrepresented route even if the total reserve is ample. Adjust from verified progress, changes in coverage, or an obstruction that survives several variants. Use normal ticket handoffs for a change of direction. A conditional milestone triggers immediate publication and a review of its premises against the project’s final success condition.

Reread the shared records before writing. Integrate verified findings in the designated state file and change strategy or frontier where the direction changes. Commit each verified finding, research-state update or strategy change as soon as it is ready, including during a longer audit or an actionable alignment check. Stage only the supervisor’s changes and push each commit immediately to the project’s designated remote branch. Verify the pushed revision and cite its commit ID in the handoff or receipt.

Complete the slot with `python3 "$slot" finish "$token" "$receipt"` using the published commit or durable audit location. Use `release "$token"` with the helper if yielding an unfinished pass; retain enough information in the project for resumption. Lead the chat report with the newly established capability and its effect. Include the decisive check, scope, novelty, outstanding dependency and next priority.
