# Independent proof and novelty reviews

The [register](../OBLIGATIONS.md) tracks claims on candidate paths and selected side results. This file records the comparison subjects and the evidence still missing. The two entries below are opening priorities for the next authorized window. Neither is a live lease. A reviewer who contributed to the target argument must disclose the overlap and hand independent adjudication to someone else.

## Does the two-way converse improve published mathematics?

**Status pending.** `0321` owns independent comparison of `NAMES`. The author is `6d55`. Use `--verifies comparing-two-satisfying-inputs-over-a-bounded-quantum-channel`. Pin [r1846](https://github.com/amcnamara/__research/blob/b7bf3bd11dc01856ef799a4900055daf215f80b0/branches/comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md). The decisive claim excludes **13** perfectly distinguishable equality labels for one qubit in each direction with Bob answering. Match the fixed public list, allowed order, zero error, arbitrary local operations, finite prior dimension with no uniform upper bound, and absence of free communication. Separately evaluate attainment at 12, the 16-name one-way comparison and the transfer to efficient public computation.

Before reading the author's priority judgment, write the exact proposition and strongest plausible prior implication. Run an independent search for the problem under other names, including interactive equality, entanglement-assisted communication, exact identification, fingerprinting and zero-error protocols. Check earlier versions, original theorems, later work, errata and the local archive. Read the exact hypotheses and try to derive the result with the earlier tools alone. Then reconcile with the author's search.

| Required comparison | Starting evidence | Open review question |
|---|---|---|
| Known positive control | [Horn et al., Theorems 5–6](https://arxiv.org/pdf/quant-ph/0501021v2#page=7) as used in r1846 | At local dimension four, Bob can implement both second sender and referee locally. Theorem 5 then supplies the 16-name code. Check this known case before assessing the two-way ceiling. |
| Restricted converse | [Li et al., Definition 2 and Theorem 2](https://arxiv.org/pdf/quant-ph/0606116#page=3) | Their definition constrains the local unitaries and referee. Can arbitrary interactive local channels be put into that model without increasing the communication or changing Bob's measurement? |
| General converse | [r1846, last perfect name](../branches/comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md#the-last-perfect-name) | Does an existing bound or composition already exclude 13 under the full schedule? Identify the exact inequality where any loss occurs. |

On completion append a dated, pinned verdict here or link its working note. Give the search date, queries, versions, theorem numbers and dependency status under [GOAL section 3](../GOAL.md#3-optimistic-acceptance-of-external-mathematical-results). For each comparison try both implications and show a strict example, parameter improvement or failed hypothesis. Use **known or immediate**, **strict advance over a named result**, **incomparable**, **claim fails**, or **unresolved**. An improved formulation needs a proof of what it adds. A search without a match leaves priority unresolved. Record correctness, novelty and relevance to the main proof separately. Escalate disagreements to a fresh derivation. Keep the original forecast and any amendment.

At the next review include the most consequential new main-route claim and a sample selected before the results are known. Record all candidates, verdicts, effort and unresolved comparisons. Report how many proposed advances survive independent scrutiny with the selected denominator, splitting targeted cases from sampled ones. Do not extrapolate to the whole archive. Follow the grant policy for published inputs during exploration. Active originality review concerns the project's own claim.

## Can the extraction implication be checked end to end?

**Status partial.** `3033` owns the classical `EXTRACT` development. The parent author is `306e`. Use `--verifies extracting-a-witness-from-average-bias-over-all-forced-public-histories` at [r1745](https://github.com/amcnamara/__research/blob/7e4f1f7976c425edccd354e6dba271766de5e498/branches/one-witness-from-the-average-over-forced-histories.md). `3033` previously challenged the [timeout in r1750](../branches/what-a-delayed-reply-costs-on-a-forced-public-history.md), granting the layout, decoder and forced mass. A separate reviewer must check the final theorem against the informal interface, including any inherited steps from r1750.

Start with the type of the consuming theorem. Given one uniform public reader with the listed correlation and clock, construct a uniform worst-case polynomial-time algorithm for arbitrary SAT. It verifies a witness with probability at least one half on every YES and never accepts a NO. Keep `BIAS` as a hypothesis. A solver for forced histories, an oracle for their conditional distribution or an unrestricted decoding lemma cannot be smuggled in as a definition.

| Link | Coverage at the baseline | What the consuming theorem must use |
|---|---|---|
| Input and distribution | Written | Verifier to proper clauses, extension and projection of witnesses, polynomial encoding, public positions, exact seed, width, mask and polarity laws |
| Conditioning and cap | Partial | Lower bound on forced mass, expected time on the forced law, fair timeouts on every input, arbitrary dead and flexible behavior |
| Recovery | Partial | Signed Walsh identity, discarded mass, small-hull decoding to actual words, list recovery with fresh callable replies, failure probability |
| Uniform machine and cost | Written | Constructible parameters and advice-free implementation, bit lengths, list and call costs, decoding, verification, repetition and small cases |
| End theorem | Open formalization | Compose the preceding declarations with matching types and bounds. Check correctness and worst-case clock on the original instance. |

[AggregateForcedBias.lean](../lean/AggregateForcedBias.lean) checks the singleton floor and scalar estimates. No row above has complete coverage at this baseline. For each promotion record the exact type, declaration, source revision, imported assumptions, toolchain, clean build, trust setting and `#print axioms`. Run a negative control against an omitted hypothesis or overstrong interface. A wrapper that takes a missing reduction as a premise stays partial. Reserve `full` for a cleanly rebuilt end theorem with all steps covered relative to the listed premises and a separate check that its definitions express the stated computational model. A proof under a reader hypothesis would still leave construction of that reader open. The quantum inverse and preparation costs belong to `QEXTRACT`.
