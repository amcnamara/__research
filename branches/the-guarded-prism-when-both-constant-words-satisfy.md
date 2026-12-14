# The guarded prism when both constant words satisfy

[Two directed choices](two-directed-choices-at-the-six-regular-guarded-prism.md) now give the same one-sixth threshold on connected simple guards with exactly six occurrences per primary. Their two constant assignments each survive only one way when the extra variable arms are added.

December 13 UTC. Family 947. [Pair reader and reduction](../experiments/two_constant_words_at_the_signed_prism_marker.py) · [Original controls](../experiments/check_the_one_sixth_guarded_prism_marker.py) · [Two cyclic orders in Lean](../lean/TwoConstantPrism.lean)

**Decision.** On the genuine signed guard with both constant primary words satisfying, the two physical names have a uniform classical polynomial-time sampler with total variation strictly below $1/6$ on each finite input. The slack can be exponentially small. Improving the worst-case error to $1/6$ minus a positive inverse polynomial would put SAT in BQP for a uniform quantum sampler, even for connected, simple, seven-regular mixed ternary guards. Conversely SAT in BQP suffices for arbitrary inverse-polynomial error here. At most five occurrences per primary give arbitrary inverse-polynomial accuracy classically. These degrees are on the recovered proper clauses. The physical readout has the original, much larger incidence counts.

This leaves the unrestricted conditional objective open. Under the external premise P = BQP the improved uniform sampler on the hard class would imply P = NP. We have no such construction on that class.

## What the pair sees

Use the [signed inverse](recovering-the-signed-cnf-of-a-guarded-prism-from-its-numbered-rows.md) on the ordinary double split, also allowing the [rail-first tap](finding-balanced-branches-in-a-signed-prism-guard.md#which-choices-must-be-computed). The input consists of numbered signed rows, their calibrated frame, the measured pairs and outcomes in any order, and the two requested names. The pair reader is given no primary assignment or sector count. It recognizes a nonempty list of $n$ primary bits and checks the signed clauses on both constants. In the executable entry every surviving clause must be a proper triple with both signs. Tautologies removed by the parser cause no restriction. For the basic bound alone, arbitrary recovered clauses true at both constants suffice.

Let $W$ count the satisfying primary words, including any declared free bits. There is one additional default. Every accepting word and the default give exactly one labelled cover apiece. A complemented rail reverses membership of the measured edge, and the measurement offset reverses it back. With $N$ logical spins, $T$ full links, and $`q=(524643/134217728)^{2N+31}`$, use the [unchanged calibration](reading-the-guarded-sat-marker-after-both-prism-splits.md#draw-the-pair-before-knowing-the-count). If $D$ denotes the common logical multiplicity per cover and $`h_j`$ the logical thermal weights above the floor in XOR sector $j$, the true XOR-one probability is
```math
 p=\frac{DW+h_1}{D(1+W)+h_0+h_1},
 \qquad h_0+h_1\le 2^{N-T}q .
```
The common exterior multiplicity $`2^{29(N-T)-14}`$ cancels. Since $`D\ge1`$, $`n\le N`$ and $`q<2^{-7(2N+31)}`$, the change from $W/(1+W)$ is less than $`\delta=2^{-n-4}`$. At either XOR value the first name is independently fair. A coin for the XOR and a fresh fair bit therefore incur joint total variation exactly the absolute XOR error. For a lower bound on arbitrary pair outputs, projection to XOR can only reduce the error.

For any certified $`2\le B\le W`$, use
```math
 L=\frac{B}{1+B},\qquad U=\frac{2^n}{1+2^n},\qquad
 c=\delta\left\lfloor\frac{L+U}{2\delta}\right\rfloor .
```
The reader needs $n+4$ fair bits for this coin. The absolute error is at most $`(U-L)/2+2\delta`$, strictly below $1/(2(1+B))$ since $`1-U\ge8\delta`$. Two solutions suffice. The [earlier first-solution procedure](reading-the-guarded-sat-marker-after-both-prism-splits.md) has a quarter guarantee when only one is known.

## Free primary choices below degree six

Among the $2n$ possible single-bit changes about the two constants, each mixed proper triple blocks exactly one. It must lose its unique true literal at one of the constants. For $m$ rows at least $2n-m$ changes are legal, counted with their centers. Choose the constant with more legal moves. Thin its available sites greedily in the primal graph so that no two share a clause. Every subset of the retained changes works simultaneously, since each clause sees at most one change. The reader does this at both constants and retains the larger size $k$. Use $B=2^k+1$ if $`k\lt n`$, counting the other constant as well, and $B=2^n$ otherwise.

At degree at most five, $`3m\le5n`$ and each name has at most ten neighbors. This gives $`k\ge n/66`$. The certified error is less than $`2^{-k}`$ and less than $1/8$. For the exceptional case $n=k=1$, $L=U=2/3$ and the bound $`2\delta=1/16`$ suffices.

For error $`2^{-s}`$, the refined reader takes the short coin whenever the certificate allows it. Otherwise $`n\le66(s+1)`$. Count directly, use a rational coin with mean $W/(1+W)$, and apply [the exact thermal restart](reading-the-guarded-sat-marker-after-both-prism-splits.md#draw-the-pair-before-knowing-the-count) with a fresh default test on its second arm. This takes expected time polynomial in the print length and $2^s$. For a fixed time budget one may target half the error and stop after a polynomial multiple of the expectation by Markov's inequality. This procedure does not promise logarithmic cost in inverse error.

### Counting only dangerous pairs

The [conflict reader](../experiments/counting_legal_moves_on_two_mixed_prism_constants.py) improves this guarantee. At each constant discard every site whose single flip is blocked. For each triple initially having exactly two true literals, put an edge between those two sites when both remain. No triple can reject a move on any independent set of this graph. At least one of the two originally true literals stays true. Some moves outside this certificate may still work by turning on the third literal.

Let $U$ be the surviving vertex count across both graphs, $E$ the total distinct edge count. A triple blocks at most one previously unblocked vertex on one side and contributes at most one edge on the other, so $`U\ge2n-m`$ and $`E\le m`$. Repeatedly select a minimum-degree vertex and remove its closed neighborhood. The potential $`\sum_v 1/(1+\deg v)`$ drops by at most one per selection, since every removed neighbor has degree at least that of the selection and surviving summands can only grow. Cauchy–Schwarz and retaining the larger of the two results give
```math
 2k(U+2E)\ge U^2 .
```
The maximum-degree-five estimate improves to $`k\ge n/36`$ since the degree in each graph is at most five. For any $`m<2n`$, at least one move survives, giving error strictly below $1/8$. At $`m\le(2-\alpha)n`$ with fixed $`0<\alpha\le2`$, we have $`k\ge\alpha^2n/12`$ with no maximum-degree assumption. The same direct small-case enumeration therefore gives inverse-polynomial accuracy in that range. More generally the observed $U,E$ suffice whenever $U^2/(U+2E)$ grows faster than $`\log n`$.

## Amplify only the nonconstant sector

[Creignou and Hébrard, Proposition 4.7](https://www.numdam.org/article/ITA_1997__31_6_499_0.pdf#page=8) give the NP-completeness criterion for existence of a solution different from both constants. The two mixed-sign clause types already realize it. For $`x\vee y\vee\neg z`$, the words $101,011$ lose under meet and together with $000$ lose under majority. The three words $100,010,111$ lose under ternary XOR. Complementing the relation gives the join obstruction. Here the reduction needs control over every extra solution, repeated scopes, occurrence counts and the single physical default.

Take a proper 3-CNF $F$ on $s$ bits. Standard clause padding gives this SAT input format. Introduce anchors $a,b$, a positive and negative proxy for each variable, and $`h\ge1`$ further bits. For every nonanchor $v$ use
```math
 (\neg a\vee\neg b\vee v),\qquad (a\vee b\vee\neg v).
```
For the last further bit $z$ use both $`\neg a\vee b\vee z`$ and $`\neg a\vee b\vee\neg z`$. Thus equal anchors force the corresponding constant word and the only unequal orientation is $a=0,b=1$. For each proxy pair $u,v$ use $`\neg u\vee\neg v\vee a`$ and $`u\vee v\vee\neg b`$. At the unequal orientation these force exactly one true proxy per variable. With $l(p)$ the proxy of a signed literal $p$, encode a clause on $p,q,r$ by
```math
 l(p)\vee l(q)\vee\neg l(\neg r).
```
Every clause is proper and mixed. At unequal anchors it has exactly the original meaning and the $h$ extra bits are free. Consequently the number is $`W=2+2^h\#\mathrm{SAT}(F)`$. These are ordinary controlled primary bits. Giving the outer guard $h$ unconditional padding bits would multiply the two constants as well and spoil the comparison. The outer padding count is zero.

## Make every occurrence count exactly seven

Give each row six copies and each occurrence in the copies its own new name. For each original name the resulting bank has length $`l\ge6`$. On its labels take two cyclic orders $f,g$. The first is ordinary order starting at zero. The second takes all even labels in order and then all odd labels. For every label $i$ write
```math
 (\neg x_i\vee\neg x_{f(i)}\vee x_{f^2(i)}),
 \qquad
 (x_i\vee x_{g(i)}\vee\neg x_{g^2(i)}).
```
Each order contributes three occurrences per site, with opposite balances of the two signs. Including the external row gives exactly seven uses, split three and four. Every bank's internal rows have distinct unsigned scopes. Consecutive triples in one cyclic order cannot repeat at these lengths. For even $l$ the $g$-order has only one consecutive pair in the ordinary cyclic adjacency, the wrap from $l-1$ to zero. No three-term run has two such pairs. For odd $`l\ge5`$ the order is step two and each triple has at most one ordinary adjacency. An external row touches three different banks and its sites occur on no other external row. The incidence graph is connected via the anchor rows and the two internally connected orders.

Any adjacent ones on $f$ propagate to the whole bank, and any adjacent zeros on $g$ do the same. Otherwise the two sums of adjacent bits at each starting point satisfy
```math
 x_i+x_{f(i)}\le1\le x_i+x_{g(i)}.
```
Summing over $i$ gives equality throughout by permutation. Thus the word alternates on both cycles. But $g(0)=f^2(0)$, a contradiction. Conversely either constant bank works. [TwoConstantPrism.equality](../lean/TwoConstantPrism.lean) proves this argument for arbitrary full permutations having one such crossing. Thus every old satisfying word extends in exactly one way and every new satisfying word decodes by taking the common value in each bank. No orientation of an anchor or inconsistent private copy contributes another mark.

If there were $m$ rows before replication, there are now $18m$ names and $42m$ rows. They go through the [ordinary compiler with both splits](reading-the-guarded-sat-marker-after-both-prism-splits.md), of polynomial print size including the registered repetitions. The count identities apply before the common multiplicities of all their physical lifts. The reduction never gives the reader the banks.

## The separating precision

Suppose the sampler on every such signed input of printed length $S$ has error at most $`1/6-\varepsilon(S)`$ for a known positive inverse-polynomial lower bound on the improvement. Choose $h$ polynomial in the starting length, for example the length plus a fixed constant. Since $S$ is polynomial in the starting length, $`2^{-h}`$ and the heat error are each smaller than $`\varepsilon(S)/4`$ for sufficiently large cases. Finitely many smaller cases can be handled directly. Unsatisfiable inputs give $`p\le2/3+\varepsilon(S)/2`$. Satisfiable inputs give $`p\ge1-\varepsilon(S)/2`$. The sampled XOR means are therefore at most $`5/6-\varepsilon(S)/2`$ or at least $`5/6+\varepsilon(S)/2`$. Independent repetitions of order $`\varepsilon(S)^{-2}`$ distinguish the two with bounded error by the variance bound for a bit. This uses only the two output names. The certificate [TwoConstantPrism.gap](../lean/TwoConstantPrism.lean) checks the rational separation, and the same interval argument applies to real sampling probabilities.

Conversely, with SAT in BQP one can read the signed clauses and find up to $`\lceil 8/\eta\rceil`$ distinct satisfying words by prefix queries and blocking each found word. A blocked-prefix instance is a polynomial-size SAT question. Amplify the calls so their total failure probability is below $`\eta/4`$. If the list is exhausted, use the exact floor probability rounded within $`\eta/4`$. If the cap is reached, output XOR one. Its floor error is below $`\eta/8`$. In either case draw the first name fairly. For inverse-polynomial $`\eta`$ the heat contribution is eventually below $`\eta/4`$. The finite exceptions can use the complete rational printed weights with the resulting probability rounded to the same precision. This establishes the reverse implication without a relative counting assumption. A free subcube certificate already handles some classes with no SAT calls.

## Literal controls and scope

[The checker](../experiments/check_the_one_sixth_guarded_prism_marker.py) runs with **--small --numbered --bundles --physical**. [The conflict comparison](../experiments/counting_legal_moves_on_two_mixed_prism_constants.py) takes no options. [TwoConstantPrism](../lean/TwoConstantPrism.lean) checks under Lean 4.19.0 and mathlib c44e0c8e with trust zero. Its four declarations use only standard axioms. The formal results cover propagation and equality on the two cyclic orders, the midpoint budget and the scalar gap. The reduction, original inverse, physical estimates and cost bounds are the arguments above.

* All 131,040 cyclic words through length 16 starting at five gave just the two constants at each length. All 558 accepting intermediate words on 27 cases extended to the repeated clauses. There were 835 simultaneous moves in the degree-five check.
* In the five-site order, changing the first literal of the first clause gives two extra words numbered 19 and 27, with site one least significant. Both tap signs gave $W=2,4$ on 1,665 service labels. The existing propagation sampler succeeds with 10 pins against 11 on these small systems.
* For the seven-regular control, take every signing of a single proper triple. For the second input repeat the second signing in place of the first. These starting formulas have zero and one satisfying assignments respectively. Replicate with $h=1$. Both final guards have 540 sites, 1,260 distinct scopes and 207,360 labels. The ordinary and inverted cases check the full recovered signed lists, every labelled cover predicted by the reduction and the unique default. Their odds against the default are two and four. Neither admits a q-Horn chart or balanced split. The checks at this size start at the final service triples. The growing statement follows from the compiler and the common lift proof.
* On the 270 small conflict tests, 2,335 legal moves yielded 28,495 tested words. The improved rule gave a strictly larger simultaneous set in 206 cases. The simple connected 1,009-site example has maximum degree 1,510 and returns 756 simultaneous changes. Every one of 54 one-row deletions on three cyclic inputs leaves one individually legal change. That test certifies a lower bound and need not find every additional word.
* A nonempty proper mixed clause $`x_1\vee\neg x_2\vee x_3`$ was checked at both polarities on predecoded bundles with 216 blocks, 73,948 spins, 233,354 shuffled observations and $`2^{1918916}`$ named lifts per compatible logical word. All seven marks and the default were lifted. The baseline dyadic mean $13/16$ has certified error $97/1152$. The conflict procedure gives $55/64$ with bound $43/1152$. This same instance is small enough for exact search.

**Original two-word calibration.** The full-file control uses the tautology $`x\vee\neg x`$ on one primary. It has exactly the two constant words after flattening. Each layout supplies one 63-block numbered file, 1,942,560 pins and 68,114 comparisons with a second set of comparisons for the opposite tap. Both cases have 21,584 spins and $`2^{560092}`$ named lifts per logical word. The dyadic mean $21/32$ and bound $1/24$ include the heat allowance. For each orientation we checked the default and both marks on the measured names. The table independently completes one representative on the default for the ordinary tap and one on a mark for the inverted tap, before and after [deterministic repair](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md). Both names and all measurements are held fixed during each repair.

| Layout | Signed rows | Tap | Original cost | Repaired cost |
|---|---:|---|---:|---:|
| Bare | 79,968,720 | Ordinary | 9,231,679,347 | 676,808,581 |
| Bare | 79,968,720 | Inverted | 9,184,938,029 | 677,283,770 |
| Decorated | 105,222,000 | Ordinary | 9,197,335,392 | 666,310,474 |
| Decorated | 105,222,000 | Inverted | 9,198,501,765 | 665,921,683 |

These are registered repeated costs at the strict cutoff $146857050360/16$. All four original representatives exceed it. All four repaired words pass. This is a separate witness check. Deterministic repair has no role in the two-name distribution. The signed-file calibration uses a tautology, the predecoded control a proper mixed triple, and the seven-use controls the labelled service layer. The three comparisons exercise different stages of the same construction.
