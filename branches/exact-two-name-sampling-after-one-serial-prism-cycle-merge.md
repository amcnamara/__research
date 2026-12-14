# Exact two-name sampling after one serial prism cycle merge

[Fresh noisy decisions](exact-merged-prism-pairs-from-fresh-noisy-viability-bits.md) on the same input now suffice. The equivalence includes any inverse-polynomial gain over the constant-count midpoint on each promised subfamily. The exceptional correction retains the true positive-temperature law.

[The mixed-start reader](recovering-mixed-fork-starts-after-a-serial-prism-cycle-merge.md) recovers a viable group even when both uniform trials below fail. A doubly zero fork can be raised in the feasibility calculation, then the unmodified paid scan retains all choices. The test applies to exact affine groups after the signed projection.

**Result.** On the [single last-to-first transposition](a-single-merged-cycle-at-the-original-serial-prism-tap.md) of an unpadded serial six-use guard, one correct bit suffices for an exact classical draw of the two unobserved names in expected polynomial time. The bit says whether **a nonconstant primary word survives the edit**. The existence promise alone therefore suffices on the positive class. There is an automatic procedure on a growing class below. Both conclusions include the registered positive temperature.

The [old search](paying-for-unknown-blue-forks-from-one-viable-prism-core.md) advances a lower bound on the marked count and pays for an exponentially long scan only on rare outcomes. The weight of a surviving core can change here. A single swap can both eliminate some cores and change the two pool counts within others. The calculation below refines a core by the actual values used in the two signals. No total count, satisfying assignment, extension oracle or path through a prescribed core is supplied.

## Recover two small tests

Use [ReadOneSix](../experiments/one_coalesced_cycle_at_the_original_serial_prism_tap.py) on the original numbered prism with shuffled observations, fixed tap and fourteen within-bundle checks. The promise includes the slot order and a single last-to-first swap respecting the independent default. It replaces two sets of thirty between-bundle checks. There is one six-cycle. The two first-class positions $s,t$ in that cycle identify the images to exchange back. The old exact covers survive precisely when $s$ and $t$ have the same membership. This inverse is for the floor only. Keep the edited observations for drawing hot words.

[MergedMarker](../experiments/exact_pair_after_one_transposed_serial_prism_successor.py) applies the [signed inverse](recovering-the-signed-cnf-of-a-guarded-prism-from-its-numbered-rows.md) to the recovered precursor. For each tested slot read its labelled triple $(x,y,z)$. With zero-based indices its membership is the bit in row $`\lfloor x/3\rfloor`$, position $`(y-x)\bmod 3`$ of the ordered exact-one guard. This cyclic shift is the first split's lift rule, including the two nonzero tags. Repeated copies retain their original labels.

Force activation using the recovered sign. The [gate printer](../experiments/two_unmeasured_sat_names_in_a_parsimonious_prism.py) uses three exact-one relations with triples $`(p,q,a),(r,o,\neg a),(q,o,\neg b)`$ for $`o=a\land b`$. Setting $o=1$ forces both inputs to one. Thus the final successful conjunction propagates through every prefix to each clause's failure value zero. The circuit's signed rails express complements using the forced zero. Cut at these fixed names and the two orientations of each primary input. Every remaining connected part is private to one clause or one input guard. Every original serial clause here has three distinct underlying sites.

For each of the two signals enumerate at most eight assignments to the incident primaries. Pin both rails accordingly. Forward propagation evaluates the gates uniquely on legal inputs. Indeed when $a=1$ it forces $p=q=0,o=b$, and when $a=0$ it forces $r=o=0,q=b$. Omit inconsistent local assignments. Fixed names have empty support. Use the union of the two supports, evaluating common coordinates just once. Keep the complete patterns for which both outputs exist and agree. This gives at most 64 disjoint cases, including a possible empty pattern. Count the accepted all-zero and all-one primary words separately, obtaining $`c\in\{0,1,2\}`$. The inactive guard default is one further word even when no constant primary word passes the new test.

## Project a pattern with exact weights

Use [the recovered route core](which-prism-guard-words-use-the-same-two-paths.md) $V$, its four lock completions at $AB=10$, the two fixed rails and the pools with ordinary values zero and one. For one retained pattern, keep the $l$ compatible locks and reject inconsistent rails. If $l=0$ skip this case. The four lock choices give identical residual constraints. Keep the indicated pool values, set all other pool sites to their ordinary value and append the indicated core pins. This gives the exact projection onto $V$.

To see this, fix a complete core. The observed ones in the first pool and zeros in the second are called switches. The [serial constraints](a-single-merged-cycle-at-the-original-serial-prism-tap.md#why-preserving-a-nonconstant-assignment-changes-the-conclusion) allow independent subsets of the eligible switch sites. Eligibility depends on the core. The exit requires the first site ordinary, consecutive switches are forbidden, and inactive heads require at least one ordinary successor. Clearing untested switches always works. Conversely, a passing projected word already furnishes an extension with these sites ordinary. In particular we never require that a tested site be eligible when the pattern prescribes its ordinary value.

For the actual count, restore the two pools and use the folded strip counter with one unit for each prescribed pool bit. These units introduce no longer-range interaction. Multiply the two restricted counts by $l$. The implementation divides the augmented counter's result by four before applying $l$, since that counter already includes every lock. Each full word has exactly one pattern and one core. The **same** core can occur under different patterns.

[MergedPrismSignals.clear and MergedPrismSignals.weight](../lean/MergedPrismSignals.lean) check this projection and weighted disjoint sum for a fixed core. If $U$ is eligible and $T$ is tested, the possible intersections $`S\cap T`$ are exactly the independent subsets of $`U\cap T`$. For an arbitrary predicate on the observed lock signature and this intersection, the theorem sums the product of the two preimage sizes over the accepted signatures. Write $I$ for the independent subsets of $U$, $J$ for those of $`U\cap T`$, $K$ for the locks and $g$ for their tested coordinates. At fixed core the count passing a predicate $H$ is
```math
 \sum_{\substack{a\in g(K),\ A\in J\\ H(a,A)}}
    \left|\{\ell\in K:g(\ell)=a\}\right|
    \left|\{S\in I:S\cap T=A\}\right|.
```
The predicate in the sampler requires equality of the two local outputs. The lock map may identify different fillings. These are finite statements conditional on the switch representation.

## Pay for the empty masks after the swap

Write $b$ for the number of blue forks and $L$ for the number of shared literal sites, both recovered from the signed rows. For each pattern and each assignment to the smaller private start of every blue fork, enumerate all remaining projected core solutions with polynomial delay. The old projection fixed both pools at ordinary values. Here the pinned switches can expose further constraints. Inspect [the actual heads](../experiments/two_directed_choices_at_a_six_regular_mixed_prism_guard.py).

* A pool head has at least one fixed rail target. Its other target is a rail or one core site. This follows from the sorted deficit list, whose first half still lies on the rail. Holding all pool bits fixed can therefore add only a unit or contradiction there.
* An inactive head has two pool targets, both fixed in the projection. The residual head is fixed or a unit. Chain rows use just pools and the lock.
* On the two original routes the exit has its ordinary value in every possible solution. The red rows have at most one negative literal. Only a blue fork can still have two negative literals in the core, and one of those has just been assigned.

This is dual Horn. We grant polynomial-delay enumeration as in [Créignou and Hébrard, 1997, §3 and Theorem 4.10](https://www.numdam.org/item/ITA_1997__31_6_499_0.pdf). The [implemented search](../experiments/paying_for_blue_fork_search_in_a_serial_prism.py) repeatedly forces zeros to find the greatest extension, then splits on the first differing bit. It keeps every unconstrained name. A core that witnesses several paths appears just once for its pattern. No viable group is enumerated by two masks.

For each live group, the [original core bound](paying-for-unknown-blue-forks-from-one-viable-prism-core.md#every-active-core-pays-for-all-masks) gives at least $`2^{b+1+\lfloor L/5\rfloor}`$ primary words at that core before the pins. Keeping one allowed lock costs a factor of four at most. For up to six tested pool sites the [closed-neighborhood repair](../lean/SerialPrismContactPins.lean) loses at most $`2^{36}`$, since each has closed neighborhood size at most six. Apply it only to eligible tested sites, using any surviving switch pattern as witness. Thus each live group has weight at least
```math
 D=\max(1,2^{b+1+\lfloor L/5\rfloor-38}).
```

Let $W$ include all retained primary words, with the $c$ constants. The inactive default has weight one separately. A correct negative decision returns a coin with mean $c/(1+c)$. For a positive decision start with total $T=1+c+D$ and deduct $D$ precisely once from the first group encountered. Alternatively, with an acquired group of exact mass $M$, start with $T=1+c+M$ and skip that group **by pattern and core together**.

Return XOR one unless a random integer in $`[0,T)`$ is zero. On zero, inspect the remaining weighted groups. For each weight $h$ return one with probability $h/(T+h)$ and otherwise increase $T$ by $h$. Return zero only on exhaustion. Just before each test the probability of still running is $1/T$, since a rejection changes it to $1/(T+h)$. Hence the unmarked probability is exactly $1/(1+W)$. This uses the [first replacement rule](how-often-a-guarded-prism-sample-needs-the-last-assignment.md) with an advance.

The search with at most $`64\cdot 2^b`$ masks, including failed searches and any final gap, is entered with probability at most $1/D$. Its expected charge is at most $`2^{43-\lfloor L/5\rfloor}`$ mask visits. After $`j\ge 1`$ live groups the total includes all those groups, even if the acquired one is among them. The probability of paying for the next output is at most $1/(jD)$. There are at most $2^n$ live groups on $n$ primary variables, so summing this harmonic bound gives $O((n+1)/D)$ expected visits. The delay, integer bit lengths and preprocessing are polynomial in the received input size. Worst-case delay can be exponential.

## Restore positive temperature on the edited measurements

Use the original [common multiplicities](two-directed-choices-at-the-six-regular-guarded-prism.md#transfer-to-the-signed-pair). For $m$ service blocks let $v=9m$, $U$ count spare edges, $N$ count logical spins and $f=N-4v-2$. There are $2^f$ compatible logical seeds, $a2^v$ floor completions per surviving primary word or default with $`a=3^{3+U}`$, and $`2^{29f-14}`$ named lifts per logical word. The recovered tap inversion cancels the offset on membership in the marked first-class slot. The first free name is fair given the XOR.

Use the [registered restart](paying-for-unknown-blue-forks-from-one-viable-prism-core.md#original-signs-and-thermal-normalization) with $R=2N+31$ and $`q=(524643/2^{27})^R`$. Choose the floor arm with probability $a/(1+a)$ and draw the corrected floor coin there. On the other arm require $7R+v-f$ fair zeros, a fresh floor result zero, and $R$ independent successes at $`524643/2^{20}`$. Draw a uniform logical seed compatible with the **edited** comparisons. Reject gap zero. At positive gap $d$ accept with probability $`q^{d-1}`$ and read its original signed probe. Restart on any rejection. The single-trial weight of each accepted positive-gap seed is
```math
 \frac{2^{-(7R+v-f)}(524643/2^{20})^R q^{d-1}}{(1+a)(1+W)2^f}
 =\frac{q^d}{(1+a)(1+W)2^v}.
```
The total for each primary floor word or default has $a2^v$ times this unit at $d=0$, as required. The common named lift count cancels. Acceptance is at least one half, giving exact expected-polynomial joint sampling including retries. Only the two-name marginal is returned.

## A growing automatic case and a failed trial

With no decision supplied, try both uniform assignments on the smaller blue starts in each retained pattern. A feasible greatest extension certifies a particular group and pays its exact mass. An empty list of projected cases certifies a negative answer. Otherwise the implementation can decline.

Take the [amplified switched construction](reading-a-serial-prism-branch-with-two-unobserved-names.md#the-weighted-test) for any nonempty ternary SAT input of $`m_0`$ clauses and $`k\ge1`$ appended variables, retaining the original primary order. Its first binary clause is $`(\neg z,x_1)`$ on the switch and the first fresh variable. In the zero-ordinary pool $P$ take the contact of the $`x_1`$ occurrence. The [sorted rank](reading-a-serial-prism-branch-with-two-unobserved-names.md#where-the-shared-occurrences-land) is $`k+4m_0+3`$ with zero-based indexing, since the red route has $`k+4m_0`$ forks and this is the second occurrence site. Exchange the incoming image of the tap with the image of that primary bit, using the complementary rail on the inverted tap. Both use the same default value. The activation condition is now that this contact be one.

The all-one source assignment sets the $`x_1`$ occurrence to one, so this single switch is eligible. Set it and leave all others ordinary. This is a surviving nonconstant word. The smaller private start of each fork is the positive start in this numbering and has value one in that witness. Thus the all-one trial always succeeds, with no formula or satisfying assignment given to the receiver. The original ordinary filling of this same core fails the test. Its unfiltered mass would overcount at every size. This supplies a genuine exact correction even when the old source has arbitrary satisfiability.

In contrast, the activated equality to the negative start $y$ of the old switch can encode SAT feasibility. On the repeated 141-site control neither uniform trial works there, even though 717,120 nonconstant words survive. This failure concerns the stated automatic method. The [earlier one-swap reduction](a-single-merged-cycle-at-the-original-serial-prism-tap.md#the-original-two-name-law) still applies without a decision promise. Deciding post-edit nonconstant survival under the image promise is NP-hard by that reduction. A primary-word certificate is verifiable in polynomial time. A bounded-error decision is insufficient for the exactness proof. This argument supplies neither a general such decision nor a resolution of the conditional objective under $P=BQP$.

## Reproduction and limits

As in the [three original swaps](a-single-merged-cycle-at-the-original-serial-prism-tap.md#the-three-choices-of-equality), $A$ and $B$ are the lock terminals. The switch slack is the input-guard slack for the positive start of the source switch. The [checker](../experiments/check_a_merged_prism_marker_with_pinned_pool_choices.py) first branches directly on the numbered primary clauses with unit propagation and memoization. It packs truth columns for every accepted assignment. On the repeated and contradictory switched controls this gives respectively 1,611,074 and 155,522 complete words in 128 and 30 diagram states. For each tap sign it checks all 5,217 guard equations on those columns, using 1,693 fixed, 423 one-input and 2,256 three-input signal tables. At each swap it tests the two output columns, checks that the computed groups are disjoint and exhaustive on their survivors, and compares each group's integer mass. Every first replacement and the exhausted default are tested.

| Equality on activation | Repeated $W$ | Contradictory $W$ |
|---|---:|---:|
| Switch slack equals $A$ | 864,576 | 0 |
| Activation equals $y$ | 717,121 | 1 |
| $B$ equals positive switch start | 864,578 | 2 |
| Slots 7,263 and 12,708 agree | 805,538 | untested |
| Activation equals primary 3 | 402,769 | untested |
| Activation equals primary 83 | 145,153 | untested |

Slots use zero-based indices. Primaries are one-based. The fourth test uses the two disjoint supports $(19,56,83)$ and $(33,115,132)$. Its 26 locally consistent patterns give nine nonconstant groups across seven original cores, with two constants retained. The core of mass 165,888 contributes 51,840 and 31,104 under separate patterns. The core of mass 248,832 contributes 82,944 and 41,472. Site 3 fixes one of four lock options. Site 83 is a pool switch. It keeps one constant and two groups of masses 62,208 and 82,944, reduced from 165,888 and 248,832.

In separate signed-row trials on two opposite satisfiability outcomes the automatic growing test succeeded at $k=1,4,16,64$. At 3,979 primaries with 68 blue forks, the first masses have bit lengths 494 and 496. The growing check evaluates the acquired unit predicate directly on the signed rows.

Run from the repository root in the Python 3.14 project environment with NumPy and NetworkX.

```sh
PYTHONPATH=experiments python3 experiments/check_a_merged_prism_marker_with_pinned_pool_choices.py --heat
```

With **--heat**, the two edited 46,953-block programs for site 83 each give 16,057,964 logical spins and 50,709,314 measured pairs in predecoded bundle coordinates. The ordinary taps are 41,416,333 and 41,416,334. On the inverted print they are 41,414,323 and 41,414,324.

For each sign, lift both the default and the all-one constant and flip the endpoints of one of the exchanged comparisons. The resulting logical word satisfies the entire edited record and violates both displaced comparisons in the predecessor. Only two distinct interior edge words change. Their actual local energies give gaps 2 and 4 for returned XORs 0 and 1 respectively, reversed on the inverted print. A forced rejection followed by this compatible seed checks the original numerator and exponent, the full floor scan ending at 145,154 and the signed XOR. These are deterministic random tapes. The trace uses the evaluated energy at the specified seed and the identity of the uniform projection there. The repeated clauses of the two layouts stay implicit, with the original local completion tables checked.

For the finite count identities use Lean 4.19.0 and mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. From the lean directory with that mathlib environment active, the clean build uses

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in PrismDeficit SixUsePrismDeficit MergedPrismSignals
do
  lean --trust=0 -o "$m.olean" "$m.lean" || exit 1
done
```

Both new axiom reports contain only propext, Classical.choice and Quot.sound. The signal recovery, structural hypotheses, physical normalization and running time are mathematical arguments with executable checks. The formal statements cover the two fixed-core identities.

The next acquisition question is how to find a surviving pattern on signed images with neither uniform blue assignment feasible. A comparison must specify what avoids the SAT reduction on arbitrary mixed starts. This result keeps the original marker and assumes exactly one merged cycle.
