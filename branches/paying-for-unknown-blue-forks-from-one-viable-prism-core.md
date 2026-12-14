# Paying for unknown blue forks from one viable prism core

[Moving the readout to a blue start](reading-a-serial-prism-branch-with-two-unobserved-names.md) changes the sampling problem even on the always viable switched family. The alternative branch can outweigh the acquired completion exponentially. The two physical constructions require changing observations.

December 13 UTC. Family 947. [Receiver](../experiments/paying_for_blue_fork_search_in_a_serial_prism.py) · [Count and print checks](../experiments/check_exact_prism_sampling_across_late_sat_branches.py) · [Positive heat](../experiments/check_registered_positive_heat_after_blue_fork_search.py) · [Lean](../lean/BluePrismForkCharge.lean)

**Result.** On the [serial six-use image](two-directed-choices-at-the-six-regular-guarded-prism.md), **one correct decision** about existence of a nonconstant primary word suffices for an **exact expected-polynomial draw of the two measured names**. The algorithm needs no witness or extension oracle after this decision. The same conclusion holds on the promise of existence alone. Alternatively one can check an actual active core and use its exact number of completions. No extra padding, path weights or small component hypothesis is needed.

The automatic entry tries two paths obtained from the signs. It works on a family for which fixing a single other recovered bit can encode arbitrary SAT. All accepted assignments and the default retain the [original positive-temperature law](two-directed-choices-at-the-six-regular-guarded-prism.md#transfer-to-the-signed-pair). These conclusions concern the two addresses. Producing the entire weighted word is a separate task. The general test for a nonconstant word on this image is NP-complete. The automatic entry can decline, and a decision with a nonzero error bound alone does not give an exact draw.

## A disjoint list of core assignments

Start with the [numbered comparison receiver](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) and the [signed guard inverse](recovering-the-signed-cnf-of-a-guarded-prism-from-its-numbered-rows.md), including the alternative front rail. The [signed route decoder and pool counts](which-prism-guard-words-use-the-same-two-paths.md) read the two path graphs, lock and two pools. No generator roles are supplied. The construction promises the serial image with independent default and both constant primary assignments. Only the signed clauses are used for the remaining search.

Call the two lock terminals $A,B$. A nonconstant word has $AB=10$. All four lock completions have the same remaining constraints. Substitute one of these, the fixed rail values and the canonical blue and red pool values 0 and 1. This projects exactly onto the feasible assignments of the core $V$ by [canonical completion](a-single-viable-pair-in-an-unpadded-six-use-prism-guard.md#recovered-input-and-the-two-pools). A complete assignment $v$ in this projection has a computable number $M(v)$ of full primary words, including the four lock options. Use the folded strip counter on the two pools for this integer. Its running time is polynomial even if the number itself is exponential.

A red head has one negative literal. A blue head with one route continuation has a second target on the pinned rail and retains at most one negative literal. Inactive heads see an already correct pool target. The remaining rows with two negative literals are precisely the blue forks. There are $b$ such rows. Their pairs of private starts are disjoint. Read $L$ as the number of common vertices of the two route DAGs, counting the shared literal sites once each. Both counts are acquired without labeling the source variables.

Choose the smaller numbered start in each pair. Enumerate its value, giving $2^b$ masks. Two zeros at a fork give **one** mask, and every projected word has only one mask, even if many path pairs witness it. Each residual is dual Horn. To test extension, fix the prefix being tested and initially set every remaining name to one. Once all positive literals in a clause have become false, its sole remaining negative literal forces a zero, or the clause is impossible. Every change is necessary, so the result on success is the greatest extension. This retains unconstrained bits.

Output that maximum. Partition the remaining extensions by the first site differing from it in the unfixed suffix. Keep the preceding sites as in the maximum and set that one site from one to zero. Apply the same test in each child. The depth and the work between outputs **within** a mask are polynomial. An empty mask or finishing a mask costs another polynomial allowance. A sequence of empty masks can be exponentially long.

## Every active core pays for all masks

Let $a$ be the number of private positions in each route graph after equalization, so $`a\ge4b`$. The [incoming contact bound](a-single-viable-pair-in-an-unpadded-six-use-prism-guard.md#many-completions-of-every-such-core) at any fixed $v$ gives $u$ switchable pool sites with
```math
 L+5b\le L+5a/4\le 2u+4 .
```
A site can switch because a fixed core neighbor has its requested value. Excluding the first site of each pool keeps both exits. Each remaining conflict forbids switching both initially true targets. The conflict graph has degree at most four. Every independent set gives different pool bits and hence four extensions including the lock. The [degree-five count](logarithmic-clause-deficits-without-a-seventh-occurrence.md#count-both-orientations) already gives $`I^6\ge 7^u`$ for its number $I$ of independent sets. This uses all sets. One maximal independent set by itself would give a weaker bound.

Set $`r=b+\lfloor L/5\rfloor`$. The following integer comparison gives an advance $D$ available at **every** viable core.
```math
 D=2^{r+1},\qquad
 D^{30}\le2^{60+12u}\le4^{30}7^{5u}\le(4I)^{30}\le M(v)^{30}.
```
Indeed $`5r\le 2u+4`$ and $`2^{12}\le7^5`$. In particular $`D\ge2^b`$. [BluePrismForkCharge.budget](../lean/BluePrismForkCharge.lean) derives this from the incidence and independent-set hypotheses using the earlier formal counts.

## Exact draw with delayed search

Write $`W=2+\sum_v M(v)`$. After the two splits all $W$ primary words have the same ground multiplicity as the one independent default. Start with total $T=3+C$, where the marked weight is $2+C$ and the only unmarked weight is one.

* A proved negative uses $C=0$ and stops with this coin.
* If a viable $`v_0`$ is known, use $`C=M(v_0)`$. Omit exactly the assignment $`v_0`$ from the later traversal.
* With only a correct positive decision, use $C=D$. Deduct $D$ from the first group that the traversal finds. This group exists and has at least that weight.

Return marked unless a uniform integer below $T$ is zero. Only on this last event do we start the search. For each remaining weight $`h>0`$ return marked with probability $h/(T+h)$, otherwise add $h$ to $T$ and continue. On exhaustion return unmarked. This is the [first replacement rule](reading-the-guarded-sat-marker-after-both-prism-splits.md) with the [late inspection cost](how-often-a-guarded-prism-sample-needs-the-last-assignment.md#which-inspections-are-compulsory). The survival probability at each boundary equals $1/T$, since
```math
 \frac1T\left(1-\frac h{T+h}\right)=\frac1{T+h}.
```
In particular the debit from the first group changes its survival probability from $1/(3+D)$ to $1/(3+M(v))$. The final unmarked probability is exactly $1/(1+W)$.

In the positive case the expected number of masks begun is at most $`2^b/(3+C)\le2^{-1-\lfloor L/5\rfloor}`$. This charges every empty search, including the initial wait for the first successful mask and the final wait for exhaustion. If there are $J$ core assignments, the first output costs a visit with probability at most $1/D$. Before asking for output $j+1$, the total includes all $j$ previous masses, even if the known group has already appeared. The probability of that visit is at most $1/(jD)$. Thus the expected number of outputs visited is at most $`(1+H_J)/D`$, where the harmonic number $`H_J`$ is at most $`1+\log J`$. The per-visit delay and integer bit lengths are polynomial. Worst-case delay remains exponential. The advance depends on the signed serial construction and cannot be inferred from an unstructured list with unknown length.

## Original signs and thermal normalization

Use $N$ logical spins, $F=2^f$ compatible logical words, $`D_0=c2^t`$ logical floor choices per primary word or default, and the common number of named lifts from the [service calculation](two-directed-choices-at-the-six-regular-guarded-prism.md#transfer-to-the-signed-pair). The integer $c$ is odd. The first-stage membership bit is the accepted status XOR the known inversion. The measured pair's offset cancels this inversion. The floor coin above thus gives physical XOR one on an accepted primary word. A fair first name determines the second from the XOR.

The [thermal restart](how-often-a-guarded-prism-sample-needs-the-last-assignment.md#the-restart-at-positive-temperature) can be implemented directly with the factored registered ratio. Define
```math
 R=2N+31,\qquad q=(524643/2^{27})^R,\qquad e=7R+t-f>0.
```
On each trial choose the floor with probability $c/(1+c)$ and on this event use a fresh floor coin. On the other proposal require $e$ fair zeros, an independent floor coin equal to zero, and $R$ successes of a coin with probability $`524643/2^{20}`$. Then choose a uniform compatible logical word. For energy gap $d$ above the floor, require $`d>0`$ and accept with probability $`q^{d-1}`$. Return the logical probe with its signed offset. Restart if any requirement fails.

For a particular hot logical word of positive gap $d$, the single-trial mass is
```math
 \frac{2^{-e}(524643/2^{20})^R q^{d-1}}{(1+c)(1+W)F}
 = \frac{q^d}{(1+c)(1+W)2^t}.
```
A particular primary word or default has trial mass $c/((1+c)(1+W))$, giving $`D_0`$ times the same unit. The common named lifts cancel. Acceptance probability is at least $1/2$. Every floor call has expected polynomial cost and the logical seed and energy check use polynomial work. No estimate of $W$ is input to this procedure.

Use **draw_registered** only with the original printed strength. It works directly with the base and exponent. **draw** reads the actual rational weight, dispatches power-of-two denominators by the same argument and retains the earlier rational restart otherwise. In particular $`2^{-7R}`$ alone is only an upper bound for $q$. The extra numerator coin is necessary. Sampling bounded blocks of the repeated tests avoids reducing a fraction with a denominator of hundreds of millions of bits in the registered replay.

## One acquired core with arbitrary SAT behind a single pin

Take a nonempty instance of ordinary three-literal SAT. For each clause $(a,b',c')$ use a fresh $`t_j`$ and the same fresh switch $z$ throughout. Emit
```math
 (z\lor a\lor\neg t_j),\qquad (t_j\lor b'\lor c').
```
Apply the actual serial compiler with no extra variables or guard padding. At $z=0$ each pair extends exactly the satisfying inputs of its original disjunction. At $z=1$, all $`t_j=1`$ work with every input. In the serial numbering the larger private successor visits the negative occurrences, forbidding them by a zero path. Giving every source variable value one therefore gives an acquired disjoint pair by the all-larger trial. The actual reader tries the smaller and larger paths and validates the full core. It does not receive a switch label.

In contrast, impose zero on the positive-occurrence private start of $z$ in the active projection. The [two-path decoder](two-directed-choices-at-the-six-regular-guarded-prism.md#the-two-paths) now returns $z=0$, including the case where both starts have value zero. Conversely a satisfying original assignment extends through this pin. Thus deciding whether this **single** pin on a known viable image can extend is NP-complete. This is an extension query with the active lock fixed. The sampler never assumes it. One may additionally add $`(\neg z\lor x)`$ for each source name other than $z$, including every auxiliary. This leaves a unique easy **source** assignment at $z=1$ and preserves the hard branch. It does not make the physical completion unique.

### Why the earlier entries stop

First use the version without the additional binary rows. Suppose the input has $m$ clauses and at most $3m$ variables. Each first red fork has a new split and merge. Both are optional path sites. Every ternary row retains a connection from its first occurrence to one split and from the split to the second and third occurrences after all mandatory sites are fixed. Every blue arm connects its private start and all its literal occurrences even after deleting its mandatory junctions. In particular the $m$ positive $z$ occurrences remain on a common chain. Thus the [small-component test](a-single-viable-pair-in-an-unpadded-six-use-prism-guard.md#all-small-core-components) can exceed its logarithmic cap on a growing connected residue. Here each connection is an actual surviving clause. When a red split points to two occurrences its head and both targets are optional. The red head with outgoing fork has its mandatory value one and still needs a target. The private blue arm and its next occurrence have a binary implication. These claims refer to graph dominators as used by that test.

The [earlier late test](how-often-a-guarded-prism-sample-needs-the-last-assignment.md#an-exponential-last-gap-and-an-inexpensive-comparator) tries fixing one recovered exact-one name. It needs one side with only binary equations and free choices after propagation, describing an affine set over $`\mathbb F_2`$ of size $H$, and at most $H$ possible strings on the other side. It therefore requires $`2H\ge W`$. Grant even any one-name side with an affine solution set and this size. Here is a direct obstruction.

1. On the active lock the possible $XYZ$ words are $001,010,011,101$. They are not affine since the XOR of the first three is missing. Each is compatible with every active core and all pool assignments allowed for that core.
2. In the first switched clause the red split and red merge have exactly the pairs $00,01,11$. A live split needs a live second or third literal, forcing the merge. To get $00$ or $01$, take $z=1$, all $`t_j=1`$, and make $a$ false. The first literal suffices, both later occurrences are zero, and the merge is free since the next entrance is one. To get $11$, make $a$ true. This projection has size three, hence is not affine.
3. With the guard marked and $AB=10$, every one of the candidate cycle names depends either only on $XYZ$ or only on the remaining choices. Indeed every primary clause touching $XYZ$ uses only the lock and the first two fixed rails. A name in a local conjunction, its slack or its complementary rail depends only on that clause. All successful clause values are fixed, so the outer conjunction and its helpers are constant. The remaining input guards copy or complement individual bits. The [signed gate definitions](recovering-the-signed-cnf-of-a-guarded-prism-from-its-numbered-rows.md) exhaust the names.

If a one-name side containing an active word were affine, intersect it with $AB=10$. A pin independent of the lock leaves the entire first projection, and a pin depending only on the lock leaves the entire second projection. Both contradict preservation of affineness under intersection with coordinate pins and projection. A side with no active word has at most two constants, whereas $`W>4`$. This also covers moving the complementary rail to the front. The comparison is to that specified single-switch operation. Other logical decompositions are not excluded.

## Signed controls and scope

In a clean archive run Python with the experiments directory on the module path. The [count and print checker](../experiments/check_exact_prism_sampling_across_late_sat_branches.py) at e27701bc takes the two flags **--count** and **--prints** separately. [The positive-heat check](../experiments/check_registered_positive_heat_after_blue_fork_search.py) and the final rate code are at 5dacbaeb. The large controls use predecoded bundles and original local verifier tables on both layouts, with the repeated rows implicit.

* The two old 107-name examples still have weights $`W=11{,}234`$ and $`6{,}806`$ despite isomorphic viable paths. The 267-name parity cell still has 48 active groups with $`W=595{,}060{,}390{,}658`$. A contradictory 73-name pair has $W=2$. In a sparse 164-name example, four, four and one core assignments have zero, one and two forks with **both** arms zero. The algorithm keeps all nine, giving $`W=16{,}139{,}522`$. The checker forces traversal to exhaustion as well as first and last replacement in the witnessed and decision procedures.
* Independent unit-restriction enumeration agrees on 56 renumbered tests with 805 active cores and 315 empty masks. On 12 viable tests the two automatic paths both fail. For example, compile the units $`(x_1)`$ and $`(\neg x_2)`$ in that order. This 121-name print needs opposite fork choices. The two trials decline. With a correct positive bit the advance is eight, the single active group has 60,480 words and $`W=60{,}482`$ by direct core enumeration. This is a genuine missing step on the unrestricted received family.
* With the extra binary restrictions and contradictory source clauses $`(x,x,x),(\neg x,\neg x,\neg x)`$, the sole easy source assignment remains. At 32 original variables the actual 2,095-name guard has $`2^{35}`$ masks. The one recovered core has a 262-bit count. The check takes the first return and never visits that many masks.

### Same-size comparison without the binary restrictions

Take the first source clause $(x,x,x)$, and vary the second as in the table. In the known branch the larger blue successors suffice. The automatic reader can also succeed on its first trial. The rows below are exact core counts and the primary masses **excluding** both constants until the last column.

| Second clause | Cores at $z=0,1$ | Mass at $z=0$ | Mass at $z=1$ | $W$ |
|---|---:|---:|---:|---:|
| $`(\neg x,\neg x,\neg x)`$ | 0, 328 | 0 | 35,070,928,934,976 | 35,070,928,934,978 |
| $`(x,\neg x,\neg x)`$ | 24, 348 | 219,620,865,024 | 37,927,694,617,344 | 38,147,315,482,370 |

Each case has 267 primary names, four blue forks, 12 shared occurrences and an advance of 128. The automatic first weights are 7,074,542,592 and 3,340,756,224. The old core component has 28 sites against cap 26. The visible-effects entry declines on both recovered systems before and after mandatory active pins with unit propagation. The [common Horn extension](../experiments/a_common_horn_orientation_on_many_prism_selectors.py) from 983aae0e gives the same four refusals. To repeat this last comparison use **HornExtension** on each **real_pair** object with its primary count and original rows, then on the closure after **pin_rails** and **forced**.

The worklist version of the earlier affine-half test examines 10,146 oriented pins per case. There are 22 conflicts, two fully fixed outcomes and surviving ternary rows everywhere else. The checker also takes the 12 combinations of four active locks and three split/merge projections and verifies the one-coordinate dependence at all 8,278 cycle names. The general argument above handles all orientations.

The double-split service uses 88,911 blocks and 30,407,600 logical sites. The two polarities have address pairs starting at 78,423,289 and 78,421,279. Each of the four replays checks the default, both constants and two different active representatives against 96,023,954 measured pairs. For the second source the two active words use different $z$ values. These 20 tests check the required marker polarity after the private completions. The additional forced restart in this suite uses the power-of-two **envelope** to check that branch in isolation.

### Positive gap at the registered strength

The 107-name tests use both marker signs across the two prints with $`N=12{,}185{,}840`$, $`R=24{,}371{,}711`$ and 38,481,554 comparisons each. For each sign and both XORs, start with an actual optimal logical word. Its occupied sites are independent, as checked on every edge type. Clear one occupied original vertex. This vertex has no measured contact, so the result is compatible, has the same probe and has gap exactly one. A compatible word is fixed by the uniform logical projection on the identical bit seed. The checker forces that seed, survival through the entire floor list, and all required successes at the **registered** numerator. These are deterministic branch tests. They give no lower estimate of how often such a return occurs. Separate finite rational checks of the accepted law use 2,270 grouped histories at a power-of-two rate and 74 with nonunit numerator.

### Formal boundary

At Lean 4.19, mathlib c44e0c8e, build PrismDeficit, SixUsePrismDeficit, SerialPrismPoolMoves and [BluePrismForkCharge](../lean/BluePrismForkCharge.lean) in that order, using the local module directory on the mathlib search path and **lean --trust=0 -o Module.olean Module.lean** for each basename. The price, budget and debit reports use only propext, Classical.choice and Quot.sound. The path projection, clause-specific conflict hypotheses, sampler and thermal transfer are mathematical proofs with executable controls. This settles the exact pair on the stated positive promise. The conditional complexity objective still requires a uniform decision or a different argument.
