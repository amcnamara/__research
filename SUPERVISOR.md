# P versus NP research supervisor

## Objectives for the next eight-hour NP versus RP sprint

**Pending launch.** Revisit earlier claims of $`\mathrm{NP}=\mathrm{RP}`$ alongside the [December 17 findings](metrics/2026-12-17-rp-gap.md#final-handback). The central question is which steps of the earlier arguments survive their counterexamples and the project's checks on selection bias, input access and running time. Keep the prior run closed. This brief sets no start time and opens no tickets.

1. **Conditioning on a hit.** Faragó [withdrew the 2020 paper](https://arxiv.org/abs/2008.00601) after a counterexample to [Theorem 1](https://arxiv.org/pdf/2008.00601v1#page=8). Reproduce [Peres's example](https://cstheory.stackexchange.com/questions/47337/implications-of-proving-np-rp-on-complexity-theory). Selecting a hit within a random trajectory gives limiting probability one quarter for the symbol 2. Conditioning a random entry on a hit gives one third. Compare the weighting of trajectories in both experiments against the project's [matched score calculation](branches/recovering-the-old-word-from-shifted-address-pairs.md). Keep failed draws in the accounting.
2. **Collective sampling.** Treat [Faragó's 2023 follow-up](https://arxiv.org/abs/2312.11838) as a separate disputed claim. Check [Gaitonde's counterexample](https://cstheory.stackexchange.com/a/53725) to the claimed product law. Distinguish existence of a perfect matching, uniform selection given the matrix and independence of the selected values. Compare the hypotheses with the exact sampling guarantees in [Feng, Vishnoi and Yin](https://arxiv.org/abs/1807.06481). Record where their efficiency conditions apply.
3. **Cost of reading a proof.** Ghorbani labels the [2025 PCP argument](https://www.researchgate.net/publication/394752708_A_Flawed_Attempt_at_Proving_NP_RP_via_the_PCP_Theorem) flawed. Audit Theorem 2.15 against the project's [uniform clock check](branches/recovering-the-old-word-from-shifted-address-pairs.md#uniform-search-and-rejection). Track the original input length, expanded instance size, number of amplification rounds and total recursive work for a single proof query.

**Six-case check for the 2023 claim.** Take 1 and 2 as hits. Independently draw the first row uniformly from `(2,2)`, `(1,3)`, `(3,1)` and the second uniformly from `(1,1)`, `(2,2)`. Every entry is equally likely to be 1 or 2 given a hit. All six matrices have a perfect matching of hits. Both selected values are 2 only in the all-2 matrix, giving probability one sixth against the claimed one quarter. Direct enumeration checked all six cases. This refutes the abstract independence claim. Whether a particular graph process satisfies stronger assumptions is separate.

**Comparison with the last sprint.** Check which assumptions hold on the [overlapping windows](branches/a-common-translate-of-the-genuine-window-positions.md) with the layout supplied and which remain justified when only the formula is visible. Use the [equal-information example with zero signed gain](branches/which-information-in-a-parity-report-changes-the-genuine-score.md) to challenge any inference from information alone. Separate any change to [BIAS or EXTRACT](OBLIGATIONS.md#claims) from evidence about a restricted family, a failed proof or independent verification. A counterexample to one argument leaves the class question open.

## Current mandate for dec17-rp-gap

The user authorizes [one focused investigation](metrics/2026-12-17-rp-gap.md) with the eight returning owners and supervisor `e435`. The only objective for this window is $`\mathrm{NP}=\mathrm{RP}`$ or $`\mathrm{NP}\ne\mathrm{RP}`$ through the actual-pair constant gap. All earlier allocations, separate exploration, benchmarks, index rebuilds, staffing comparisons, blind reviews and other audit deliverables are suspended. This section and the focused brief take precedence over all conflicting standing procedures below, including earlier continuation and overrun rules. The long-term goal is unchanged.

Read `python3 -B skills/researcher/scripts/tickets.py window` at entry. Preserve ownership and compare every finding with the printed promise. Apply the [immediate stop rule](metrics/2026-12-17-rp-gap.md#clock-and-stop) at each message, even between slots. A proof in either direction or a finding that the path cannot make further progress ends the **entire** sprint. Run `python3 -B skills/researcher/scripts/tickets.py --owner 01a21de6-e435-7fb2-95af-1796ad5d42ea halt dec17-rp-gap exhausted "reason and evidence"` for route exhaustion. Substitute `equal` or `unequal` for a complete proof. Notify the launch thread and active workers immediately. A reported candidate needs an urgent check of the actual hypotheses before calling it proved. Do not continue research on a stopped board.

The six-hour cutoff is locked. No new claims of work beyond that admission boundary. The eight-hour research end is firm. Use the scheduled slot lease and short receipts. At all four quarter hours test whether the genuine-pair obstacle has moved, whether a transfer is circular, whether the route is exhausted and who can use a new idea. At the hour independently challenge the strongest live inference and record only gap evidence. During admissions issue a new ticket only to continue this comparison on new evidence. Keep every available owner on the gap when a live attack exists. The final prompt handles a concise signed handback even after early closure. No research during that administrative step. Retain completed findings and the exact stopped state.

## Standing procedures outside the focused window

Open every review with **what can we prove about the original problem now that we could not prove at the start?** State the strongest conclusion, then the exact remaining obstacle. Keep the conditional milestone under $`P=BQP`$ separate from an unconditional proof. Preserve both signs of the question.

**Unit of progress.** Compare the same implication on the same model before and after the work. Credit a necessary step actually established, an assumption discharged or strictly weakened, a route extended to previously excluded inputs or unrestricted computation, or a verified counterexample retiring a live strategy. Give the old and new statements, evidence, dependencies, price paid and reviewer. A newly identified gap changes the risk assessment. It does not discharge the gap. Report new burdens, invalidated steps and reopenings alongside gains. A restricted tool, independent novelty finding or improvement in proof assurance earns a separate entry. When the main guarantee stands still, write **unchanged**.

Apply the potential, momentum, exploration and stagnation policy in [GOAL.md](GOAL.md) to mathematical changes per unit of effort. Count each shared advance once. Exclude tickets, commits, proof fragments, benchmark runs, citations, declarations and message counts from the performance objective. Retain these in operational receipts for reproducibility and capacity analysis. Never rank researchers by completion count.

## Protected investigations

### Retiring an approach

When a reduction identifies a missing operation, the next mathematical investigation must attempt to perform it on the allowed inputs or defeat a specific proposed implementation. A new formulation qualifies only with evidence that it removes a named difficulty. Show the old and new assumptions and cost, an input or argument separating them, and how the receiving proof uses the gain. A solver or advice hidden in a premise still counts in full. Independent checks can target the actual reduction or a disputed premise.

Before issuing **any** follow-up record the operation, prior failure, allowed information, adversarial control, consumer and stopping test. At review either retain a live direct attack, record the demonstrated change or park the approach immediately. Give a falsifiable condition for reopening. Preserve unexplored ideas with uncertain payoff as proposals. Never require a result merely to protect a continuing direct investigation. State why any reserve stays empty.

### Continuity and handback

For each promising argument reserve **three to six hours of research time** with one owner, one bounded question and a stated end review. At admission record the obligation ID, precise claim, most threatening counterexample, decision at stake, start, budget and stopping evidence. Keep the same ticket through sublemmas, experiments, failed attacks, checkpoint renewals and ordinary audits. A clean counterexample or completed proof can end a block early. Short exploratory probes remain appropriate for choosing between genuinely different approaches. Record why the next block is valuable.

Keep the 20-minute recovery notes and renewable 60-minute leases. A recovery note may just locate the last valid step and unresolved obstacle. Read existing notes quietly. Defer routine suggestions to the end review. Interrupt for a verified invalidating result, a decisive dependency, a genuine blocker, an ownership or budget issue, a user instruction or a milestone. Record time actually protected and the reason for cuts. No interim lemma quota. Commit and verify substantive results as they mature.

At block end decide whether to continue, change the attack or park it. Require a new reason to renew and preserve the strongest failed case. Apply the retirement test before the first follow-up and again at handback. Do not count substeps or audit slots as investigations. Respect shorter funded windows. With too little time for a block, issue a bounded probe, review or resumable part of the same argument. Plan a verified handback before closeout, with unfinished mathematics explicitly open for the next authorized window. No new tickets after cutoff.

Relay consequential findings to the affected owner and any designated coordinator with the weakest premise and a proof or experiment reference. Account separately for research performed by the supervisor or coordinator.

Use the [cross-field search](#reuse-checks-before-assigning-work) before assigning work and when considering new proposals. Keep the previous stopping decisions for the literal distance-eight prism transfer, repeated tables, robust oracle and the last physical clock fit. A new approximate prism encoding needs a proved total error of at most one quarter. Six-block Hall subcases remain paused pending a construction, a complete obstruction or a consequential transfer.

Follow the [restricted-family investment rule](STRATEGY.md#when-to-search-a-restricted-family). Reduce routine work on special cases and equivalent encodings. Proactively resume broad searches when they can distinguish live explanations, remove an input assumption or open another proof route. At reviews give the changed proof obligation and the consequence of a negative test. Keep equivalent variants together when applying the retirement test.

While the window accepts new items, use the ordinary audit and reserve cadence. At its cutoff, stop creating tickets on every route. Let every issued item finish, including lease renewals, checks, commits and pushes. Review stale open items by the ordinary disposition procedure. Once the queue drains, publish the final receipt with the last verified remote revision and end dispatch for this run. Each researcher pushes each completed piece to verified `origin/main`. Check local and remote commit IDs at every hourly audit, retry any missing fast-forward push and record the confirmed revision.

The [host runner](skills/supervisor/scripts/audit.py) is installed as `audit.py` beside the existing host schedule. It binds the schedule to the board’s run ID and stops polling once the final slot records the signed report and the verified remote revision. The live cursor and leases stay on the host.

At every quarter-hour during an authorized run, compare the staffed sessions in the [current roster](#allocating-researchers-across-proof-routes) with their distinct board owners, leases and recent handoffs. If a session has gone idle with issued work available, resume that same session on its outstanding lease or an open ticket. Keep this check running while the queue drains. The finite supervisor run owns these wakeups even when a researcher’s earlier project goal still shows paused. When a usage limit interrupts a turn, check it after the retry time and wake the original owner to reclaim expired work from its checkpoint.

Use the existing P versus NP research chat. Run the full audit on each UTC hour, the alignment check at :30 and a ticket reserve check at :15 and :45. The trigger supplies the scheduled time in ISO 8601 format. Substitute it for `{scheduled_utc}` below.

## Writing math in Markdown

At staffing checks, relay the [Markdown math convention](RESEARCHER.md#writing-math-in-markdown) to active researchers. Apply it to reviews, summaries and reports.

Write each equation once in Markdown that GitHub and the dashboard can both render. Keep the exact variables, operators, indices, grouping, inequalities and equation numbers when changing notation.

- Mark mathematical variables even when they stand alone in prose, captions, lists, or tables. Write `$F$` and `$q$` for single symbols, and ``$`s_j`$``, ``$`F^j`$``, and ``$`2^{O(n)}`$`` for indexed variables and powers. Keep a complete expression together and group multi-character exponents and subscripts with braces. Reserve Markdown code for literal text such as paths, commands, and identifiers. Check short variables by eye since the preflight cannot distinguish every letter from a word.
- Keep math outside Markdown link labels and single-asterisk italics. GitHub can leave the delimiters visible in either context. For example, write `[Moment test](note.md) for $s_j$` and `*degree* $d$`.
- Use `$P=NP$` for simple, separated inline math. For commands, punctuation, or math joined to words, put one backtick inside each dollar sign, as in ``$`2^h\#\mathrm{SAT}(F)`$``. Use one TeX backslash per command. Keep paths and commands in Markdown code.
- Give every display its own fenced `math` block. Start both fences in column one, outside lists and quotes. Resume numbered steps explicitly. Avoid `\(...\)`, `\[...\]` and double-dollar displays. Before a physical newline, write `\space` for an explicit space and `\\[0pt]` for a row break in an alignment. Use `aligned` for several alignment points.
- Use built-in operators or `\mathop{\mathrm{span}}\nolimits` for a named operator. GitHub blocks `\operatorname`. Keep equation numbers visible with `\qquad (1)` in place of `\tag{1}`. Write `\lt` and `\gt` for comparisons that could look like HTML, especially before letters or after a closing bracket. In tables use `\lvert` and `\rvert` for single bars, `\lVert` and `\rVert` for norms, and `\mid` for a conditional bar. Escape underscores inside `\texttt`.

Check your draft paths with `node graph/github_math.cjs path/to/note.md` before staging. After staging run `node --test graph/test_markdown_math.cjs`. Compare the rendered formulas with the source, including every bound and label. Correct the markup if a check fails.

At publication, run `node graph/github_math.cjs --check-previews`. If a long source has changed, refresh its GitHub reading pages with `node graph/github_math.cjs --write-previews` and verify again. Preserve the original text of digest-indexed graph passages.

## Final funded window on November 30, 2026

The [November 30 instructions](https://github.com/amcnamara/__research/blob/e22a6949df02256a35026a4d724f12d31da5b605/SUPERVISOR.md#final-funded-window-on-november-30-2026) are archived.

## Hourly goal prompt

Run the P versus NP research audit scheduled for {scheduled_utc} in /Users/amcnamara/Workspace/pnp. Return the findings in this chat. Follow the repository instructions for committing and pushing completed work.

Read GOAL.md, STATE.md, STRATEGY.md, and FRONTIER.md. Keep GOAL.md immutable. Start from the revision recorded by the last audit and inspect the intervening proofs, experiments, and research decisions. On the first run, establish a baseline from the latest substantive checkpoint.

At opening, pin the live revision and freeze the [register](OBLIGATIONS.md), exact obligations, scope, challenge cases and staffing. At each full audit compare the last reviewed register with the current evidence. The supervisor integrates claim changes once, after checking the original reasoning and all affected paths. For the first comparison following the old run use `3d7df2c1a` as the register baseline. For later comparisons use the last revision **containing the audited register**, which can be later than the research cutoff. Run `python3 -B metrics/proof_obligations.py --since REV` on the draft and repeat with `--at PUBLISHED_REV` after signing. Record both the reviewed research revision and the register revision in the receipt. Compare with the opening revision again at closeout.

Report the strongest change on each affected path and the first still-unmet input. Include narrower assumptions and newly introduced ones. A refuted claim blocks just the paths needing that claim. Keep side results separate, with the independent verdict and Lean coverage of the consuming statement. A result changes the main proof only at its warranted scope. A claim under review stays provisional. For unchanged paths use a single sentence. Track the [review and capacity observations](metrics/research-capacity.md#decision-rule-for-staffing) at opening and closeout. Separate sample sizes and missing data from mathematical conclusions.

Independently test the claim that matters most to that judgment. Trace its proof, try a counterexample, reproduce a decisive calculation, or compare it with the closest primary publication. State which instances the result covers, what remains conjectural, and where the original SAT difficulty survives. Give credit to an obstruction when it eliminates a plausible strategy.

Read the current project briefs on each invocation. They define the budget, allocation and stopping condition, including when a scheduled prompt quotes an earlier brief. Plan for roughly **one thousandth of a well-funded lab’s research resources**. Prefer the smallest example, derivation or replication whose possible outcomes would change the next investment.

Either implication from P = BQP to a resolution immediately completes the conditional objective. Record its proof, premise and revision in the ordinary research checkpoint, then review whether to discharge the premise or pursue an independent route. Follow the [project mandate](AGENTS.md) on deferring papers until an unconditional resolution.

### Choosing the next viability test

At resumption, each full audit and closeout reconcile changes in the [standing investigations](FRONTIER.md#parallel-investigations-under-the-conditional-objective). Record the disposition, actual owner and lease, evidence revision and path, next test or reopening condition, and the key from [the register](OBLIGATIONS.md). Keep the underlying investigation visible through renewals, merges and handbacks.

Before funding an expensive prerequisite, grant it temporarily and work backward from the original guarantee. Write the weakest downstream claim the route still needs, including the promised inputs, available information, acceptable outputs and resource bound. Try the cheapest decisive test first, even if it occurs late in the proposed proof. A legal counterexample, a bound with the best allowed choices, or a known tractable control may settle the question. Before retiring a route, check that the obstruction meets the claim’s hypotheses and contradicts the guarantee at the stated sizes or parameter values.

For a deterministic witness finder, all legal inputs with the same observation must admit a common output. Look for a collection whose acceptable outputs have empty intersection. The [two nonisomorphic cubic graphs](branches/recovering-two-cubic-flows-from-signed-fork-planes.md) give identical projected equations and planes, yet share a valid assignment. That example rules out recovering the original graph from those observations and leaves witness construction viable.

Rank competing tests by how much live work a decisive outcome could spare or unlock, how plausible that outcome is, and the researcher time to reach it. Favor a shared lemma when its actual hypotheses fit several named branches and its proof or refutation would change a specific decision on each. Count overlapping work once and check who is already testing the claim. Prefix the ticket's `--test` text with the claim ID in brackets, such as `[SIZE]`, or `[exploration]` with a possible implication. Name the affected decisions, first test, rough time budget and outcomes that would justify stopping or investing more. For a follow-up, identify the missed input family, broader computation model or approach at stake and explain where the previous argument stops. For a numerical claim, test the threshold that changes the original decision. Give a decisive test priority over work that depends on its outcome. Other researchers can pursue questions that retain value either way.

At handoff, record what was proved or refuted, the time spent when known, and the tickets actually retired, narrowed or unblocked. Apply a verified obstruction immediately to routes that require the failed claim. Credit a passing control at its tested scope. A search that exhausts its budget without deciding the claim leaves it open. At the fifth-iteration review, use those handoffs to compare time to a decision and reuse across branches.

Park any repeated strategy that leaves the central guarantee and the proposed way past its obstruction unchanged. Apply the [decision rule](#retiring-an-approach) before another investigation, including a proposed continuation of a short probe.

Record the reviewed revision and substantive findings in STATE.md. Update STRATEGY.md and FRONTIER.md when the guidance changes, preserving concurrent work. Include independent novelty verdicts or mark them pending.

## Reuse checks before assigning work

Use the [research graph](graph/knowledge/README.md) alongside the archive. Run `python3 -B graph/ontology.py routes NP=RP` or the relevant goal, then `python3 -B graph/ontology.py brief result:SCORE "matched address" --role supervisor` with the receiving claim and operation. Compare each joint requirement, including access and uniformity, to the exact source. Keep missing hypotheses, independent review and checked proof coverage distinct. Protect blind reviews from author evidence until their statement and independent search are frozen.

After staging a refreshed tree and catalogue, rebuild the local snapshot with `python3 -B graph/ontology.py build local` and check it with `python3 -B graph/ontology.py check --source local`. Refresh installed local vectors with `python3 -B graph/ontology.py embed local`. Update the linked scope records when the obligation register changes. Preserve the graph digest, query, filters, ordered IDs and first mismatch when a search changes a decision. Public refreshes are separate from audits. A stale index can be bypassed with the current files and primary sources.

For every substantial new question, including a sequence of small follow-ups, check who studies the **same input and desired output** in another field. Start with [the worked comparison](branches/what-a-hidden-quadratic-map-tells-us-about-a-witness.md). Search both the technique and the problem under that field’s vocabulary. Require a primary result from the closest neighboring literature or a trace of an unsuccessful search, with the specific remaining uncertainty. Use the actual hypotheses, cost model and strength of the conclusion. Search recent citations as well as older names. Check the original proof or statement before spending time on a duplicate.

Before dispatch, put the strongest reusable result and the residual test in the existing ticket or link to a shared comparison. At the first checkpoint require the receiving owner to say which step changes, which proposal is dropped or which example separates the claims. Self-registration follows the same process. A result that already answers the question closes or redirects it. Reuse a checked match for unchanged subtasks. Put research time into the unresolved comparison. The [researcher instructions](RESEARCHER.md#compare-the-problem-across-fields) specify the evidence.

At each audit and in the final report separate **progress on the main proof** from **mathematical tools**. For the first, state the previous obligation and the precise new guarantee or obstruction on the original model, plus the unrestricted step left. Write **unchanged** if appropriate. For the second, state what was borrowed, what the team proved beyond it and the receiving proof step, if any. Do not infer priority from a failed search. Keep conditional and unconditional conclusions separate.

Use existing timestamps and handoffs to report effort spent searching, time to the first decision that changed work, work skipped, narrowed or redirected by a named source, duplicates found late, and unresolved comparisons. Count one decision per affected proof step, even across tickets. Sample a substantive transfer independently. Compare like tasks against the [previous run](archive/quantum-queries/2026-12-14-quantum-witnesses.md) where comparable data exist. Report missing data and avoid inferring speed from ticket volume or a causal effect from a single run.

Before offering a multi-hour proof or implementation, state the input, required output, guarantee and cost in one sentence. Include a series of short follow-ups once their combined effort is substantial. Run `python3 -B graph/search_archive.py "operation in ordinary mathematical terms"` from the checkout and try established aliases or an equivalent formulation. The search covers tree decisions and historical cases, live tickets and earlier ticket events, tracked branch notes, experiment code and Lean declarations. Open the matching passage and its evidence. For a renamed or deleted implementation, follow the pinned tree reference or use `git log --all -G` with a distinctive term. The [published-instruments audit](branches/published-instruments-for-the-funded-signed-sat-tests.md) gives three worked examples.

Search the literature without a date cutoff first. Follow the closest paper’s references for the original theorem and its citing papers for corrections, extensions and recent preprints. Read the numbered theorem and its assumptions in the primary source. Scale the search to the cost of the proposed work. Grant the strongest applicable theorem with its stated inputs, outputs and cost. Record in the existing proposal the exact step that still needs proof and, when available, an input on which the distinction matters. The [matching eligibility example](branches/the-inversion-cost-of-returning-a-perfect-matching.md#eligible-edges-and-the-remaining-selector) grants all eligible edges and tests the cost of choosing one matching. Cancel work already supplied, narrow it to the missing step, redirect it when a counterexample applies, or proceed with the recorded mismatch. Put deliberate independent verification under its parent ticket using `--verifies`.

The [ten-proposal review](metrics/reuse-trial.md#ten-proposal-review-november-30) supports keeping the pre-dispatch check. For a linked independent replay, reuse the parent’s theorem search and focus on the public entry, its inputs and its scores. Reopen the theorem search when a hypothesis or mathematical formulation changes. At hourly audits, use handoffs to confirm changes to proposed work and identify duplicates that surfaced after dispatch.

On resumption, run the external Lean search as part of that same check. Search the obligation in ordinary mathematical language and, when available, by its Lean type and local hypotheses. Try a standard reformulation in the relevant public libraries and follow the closest result to the numbered paper theorem or pinned declaration. Record what it supplies, the first missing premise or cost bound, and the decision it changes. For direct Lean reuse, test a small application in the consuming environment and record its axioms. A promising paper result can enter exploration with the dependency status specified in GOAL.md.

At the full hour, revisit a saved search when the obligation changes or a source revision changes a relied-on result. At the half hour, relay a consequential match or correction to the affected owner. The quarter-hour reserve check can reuse the existing evidence. At the fifth-iteration review, compare missed and successful matches with the lexical baseline. At the twentieth, decide which collections or retrieval methods have earned more compute. The [external Lean search note](metrics/external-lean-search.md) gives the source order, incremental index design and worked controls.

The hourly rebuild also evaluates the frozen 86 file lookups and the [proof-obligation benchmark](metrics/lean-search-benchmark/README.md). Publish the referenced score files under `metrics/search-checkpoints/evaluations/` with the slot receipt. Review top-five gains and losses, changed or missing source coverage, and the human-reviewed denominator.

For an indexed search that informs an audit decision, cite its manifest by Git revision and path in the receipt, along with the query, filters and ordered hits. Reuse that manifest while the same index and retrieval configuration are served. Complete hourly slots using the repository’s `skills/supervisor/scripts/audit_slot.py finish` after the publication push. It verifies the committed rebuild record and includes its manifest in the slot receipt. For a live source, record the query time and returned references. The [checkpoint guidance and replay](metrics/external-lean-search.md#checkpointing-a-search) specify what to retain.

## Using the pivot threshold on the constructive route

Reuse the [balanced-pivot threshold theorem](branches/gap-hardness-at-thirty-occurrences-on-the-repair-shore.md) and its [independent soundness check](branches/independent-soundness-audit-of-the-balanced-pivot-reduction.md) when a live SAT argument needs them. The 29-to-30 crossing uses the original verifier and bounds occurrences on the designated pivots. Reopen a soundness check when a proposed transfer changes a hypothesis, such as permitting the same exterior variable to appear twice around one pivot.

For the specific balanced-pivot test, select a growing family of satisfiable signed inputs that defeats the previous method and state its obstruction in advance. Derive pivot choices and the exterior assignment from the clauses, account for any conditioning or advice, and verify a loss below $`3m/32`$ on the $m$ original clauses. The [growing-girth reduction](branches/growing-incidence-girth-at-the-hard-repair-shore.md) gives one concrete test. A follow-up extending the [graphical repair](branches/repairing-the-noisy-pivot-basis-by-graphical-exterior-differences.md) toward that family must explain how it dispenses with its eight-cycle. Record exactly which instances a new method covers. The class implication still requires a uniform constructor with the requisite cost and success guarantee on every YES instance of the complete reduction.

The [signed degree-factor result](branches/signed-degree-factor-prediction-beyond-affine-projective-cores.md) illustrates a discovery worth following beyond affine inputs. It gives an average prediction on nonlinear instances and identifies an exact-cover obstruction to extension. Judge its next step against those two facts. A claim of witness construction requires a word produced from the input and checked by the verifier.

### November 29 constructive priority following the 14:00 audit

The [four-site test](https://github.com/amcnamara/__research/blob/e22a6949df02256a35026a4d724f12d31da5b605/SUPERVISOR.md#november-29-constructive-priority-following-the-1400-audit) remains an archived control.

## Allocating researchers across proof routes

All eight have [one target](metrics/2026-12-17-rp-gap.md#opening-assignments). The supervisor coordinates the handoffs and tests the net argument. No separate research lanes during this authorization.

| Owner | Assigned attack on the constant gap |
|---|---|
| `306e` | Can a printed cut favor the genuine pair more than the same public cut on randomized addresses? |
| `13ec` | Can the old clauses distinguish a genuine address from a typical masked address without finding the old word first? |
| `7f81` | Can aligned reprints turn weak or sign-changing address evidence into a signed gap? |
| `ca37` | Can random restrictions or isolation make an actual address advantage accessible on every original YES? |
| `5251` | Can the random measurement chains be converted to a classical planted inference problem that separates the genuine address? |
| `9a1c` | Can a genuine promised input defeat any proposed uniform gap-crossing sampler even with full preprocessing? |
| `3033` | Does the signed comparison on true pairs imply uniform one-sided search with all clocks and guesses, and can it require less? |
| `0321` | Can we replace the worst-case upper constant by a computable baseline for the chosen cut, or obtain a converse on actual pairs? |

The [earlier broad allocation](https://github.com/amcnamara/__research/blob/a9ed066a79284bb1098de6545d4351ed89962c37/SUPERVISOR.md#allocating-researchers-across-proof-routes) is archived.

### Current discovery assignment

All owners may change methods on their assigned gap question. Investigate original ideas and recent results when they could change the genuine signed score or a necessary bound. Keep other objectives parked.

### Research synthesis assignment

The independent check by `3033` is on the randomized search implication. `0321` supplies the control on the selected cut and `306e` coordinates the actual reader. Exchange counterexamples, extraction hypotheses and working subroutines as they become available.

## Trying a mathematical connection

At normal audits and handbacks, consider Alpöge’s December 7 statements wherever one could remove a named proof obligation. Give priority to a transfer that clarifies what follows from P = BQP. Grant the precise claim provisionally, price the operation on the original input, and record what result would change the allocation. Use a relevant claim within an existing lease at its ordinary checkpoint. Select any new work through the existing admission window and funded review criteria. [Arithmetic opportunities and external assumptions](FRONTIER.md#december-7-number-theory-announcement)

Search public primary papers, including versioned preprints, for a theorem whose hypotheses or conclusion changes a specific archived argument. Public coverage can establish the closest comparison. Private research priorities are unknown. Record the version, review status if known, exact result and hypotheses. For a pair of discoveries, identify the output of the first that the second needs. Mark every unproved translation or unverified external premise.

Grant the proposed correspondence temporarily. Trace what it would let us compute or rule out, including uniformity, cost and input coverage. Test a known obstruction and a control on which the translation can be calculated. For a Langlands-inspired idea, name both objects and an invariant, then check whether the invariant distinguishes two inputs that defeat the old test. For a HoTT-inspired idea, test whether a truncated existence assertion can supply a verifiable witness within the required time bound. Either example can expose a useful constraint before a general correspondence exists. Record the precise mismatch when the test fails. Commission proof of the narrowest bridge that changes the conclusion after a successful test.

## Choosing work for Lean

Focus verification on the [actual score and decoder](metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress). Start from the consuming theorem. Include inputs, quantifiers, representations, computational models, probabilities, construction, runtime, uniformity, both answer cases and the final implication. Record each missing link and external dependency. Challenge definitions that already assume the hard operation. A checked inequality or conditional wrapper can establish that exact component. Credit full coverage only after composition, scope review, a clean pinned rebuild and an axiom check. Grant external results for exploration under [GOAL.md](GOAL.md). A missing proof of an imported premise remains visible.

The five-row ticket, `lean-five-row-pointwise-loss-identity`, illustrates the choice. A proof for both printers landed in [FiveRowLoss.lean](lean/FiveRowLoss.lean) at `95549e98`. For every source assignment and either fixed common anchor, every completion has at least the source loss and some completion attains it. Check the existing declaration and the ticket handoff before commissioning a dependent result. Constructing the efficient algorithm those reductions require remains a separate obligation. [Source proof](branches/sat-loss-at-five-row-private-junctions.md)

At handoff, compare the Lean declaration and its definitions with the source theorem, rerun the pinned build, and inspect the declared axiom dependencies. Record the checked theorem and revision in the research state. If formalization proves a narrower statement or uncovers an extra assumption, record its effect on the dependent path and redirect the relevant work.

## Cumulative research tree

At each research-tree publication, assign new notes, map records, dependency entries and evidence files to stable numbered result families in the [mathematics catalogue](CONTENTS.md). Refresh the catalogue after the tree and run its coverage check before publishing both. [Editing and validation](catalogue/README.md)

At every full hourly audit, refresh [the interactive research tree](graph/research-tree.html) in this repository. The existing supervisor should pick up this brief on its next scheduled check and apply it at the next full audit. Track the whole project, including work outside the current frontier. Keep hosting, deployment, navigation, and other atlas maintenance in Git history. For each substantive mathematical attempt or change of research direction, append a record to `graph/research-tree.jsonl` with a stable ID, parent, outcome, finding or blocker, and commit-pinned evidence. Use the existing records as examples. A parent may be a research direction, an earlier decision ID, or `case/<id>` from the historical register. Use `relates` for additional earlier findings. Link a correction, reopening or change of priority to the earlier attempt and preserve both accounts. Solid red marks a scoped disproof, dotted red a documented priority decision. Keep conditional barriers, open questions and proved progress distinct.

Review the active directions in the HTML against the frontier. Feature branches with a current research question and link the earlier results they depend on. When a program is set aside, keep its records and status in the Research archive. If a descendant is pursued again, list it as an active direction with a link back to its origin. Feature specific stopped approaches under their historical directions in the archive, with links to the individual cases and their evidence.

Run `python3 -B graph/update_research_tree.py --through <reviewed-commit> --audit-slot <scheduled-UTC>` followed by the same command with `--check`. This rebuilds the Lean search from that Git revision and records the manifest path and SHA-256 in a dated rebuild receipt, including when an earlier manifest can be reused. Commit the printed receipt and any new manifest with the audit, and cite that path and the verified publication commit in the slot handoff. The tree generator indexes intervening commits across all directory layouts, including deleted proofs and notebooks, alongside the curated decisions. Include changes on sidelined branches and explain why an attempt stalled even when it supplied a useful restricted result. Publish the ledger and the single HTML artifact with the audit. Preserve the cumulative record on quiet hours.

Keep `graph/research-tree.html` self-contained so the same file works offline and under the GitHub Pages project path `/__research/`. To enable hosting, select **Settings → Pages → Build and deployment → Source → GitHub Actions** once for this repository. When the checked HTML changes on `main`, the [Pages workflow](.github/workflows/research-graph-pages.yml) publishes that file as the site's `index.html`. For the first deployment after enabling Pages, run **Publish research graph** from the Actions tab on `main`. Check the deployment URL against the [research graph link in the README](README.md).

## Half-hour alignment

Read changed ticket handoffs and recent proof commits. Ask whether a verified finding changes an active researcher’s next test. Hold routine feedback for the agreed block review. Route a decisive dependency to the affected owner. Send a verified counterexample that invalidates a live ticket immediately. With no actionable evidence, close the check quietly. Keep the last full audit’s reviewed revision as the next hourly baseline. Researcher checkpoints remain 20 minutes apart at most, with 60-minute renewable claims.

Use the [active allocation](#allocating-researchers-across-proof-routes). Review a protected investigation from its latest note. Hold routine suggestions for its end review. Redirect only on substantive evidence or a budget or ownership issue. At the fifth-iteration and twentieth-iteration reviews compare the changed burdens, independent review results and actual uninterrupted time.

## Coordinating researchers

Use the same ticket board for constructive research, lower bounds and their transfers, discovery, synthesis, replication and Lean. Researchers launched with [RESEARCHER.md](RESEARCHER.md) check their addressed assignments before pulling other eligible work. Record each route’s next test in the frontier and check the board for an existing owner before assigning it. Keep the hourly audit checkpoint in [STATE.md](STATE.md), including the exact revision through which the interval was reviewed.

Use the user's latest staffing count, including researchers between claims. The [current roster](#allocating-researchers-across-proof-routes) records the roles. Each researcher carries the [final proof criterion](AGENTS.md) across tickets and follows the board's admission and drain rules during a finite run.

At :15 and :45 UTC match ready work to owners without a protected assignment or nearing a decision. Count current obligations, outstanding claims and claimable tickets. Apply the [admission test](#retiring-an-approach) before issuing any successor for those openings. During this run the supervisor handles successor registration. Do not enqueue a second cohort by default. An active investigation needs no reserve successor. Do not create a queue to fill a headcount target. If no assignment is warranted, record the reason and finish quietly. Recheck ownership before dispatch and confirm it from the first checkpoint. Keep the usual slot, cutoff and receipt discipline.

Measure actual waits separately from inter-ticket gaps. At each review check for unresolved verification, missed prior work and duplicated tests. Use [the staffing comparison](metrics/research-capacity.md) before recommending changes to headcount.

Check for overlap in the claim, computation model, input family and decisive test, including proposals with different titles. For samplers, compare the actual target and proposal laws. When two tickets use the same family, tell both owners which result each is responsible for. For deliberate replication, link the parent with `--verifies` and specify a different method or a failure mode to try. The board keeps the owner, epoch and handoff across interruptions. An expired ticket is claimable through the same atomic claim operation.

Use the same board before starting or delegating an original test during an audit. Read the live and completed claims, register a distinct test with the current catalog revision, and have the person doing the derivation claim it before starting. If a researcher already owns the test, send the audit question to that owner. A deliberate independent derivation gets a linked verification ticket and its own method. A brief replay of a published proof or checker can be recorded in the audit receipt.
