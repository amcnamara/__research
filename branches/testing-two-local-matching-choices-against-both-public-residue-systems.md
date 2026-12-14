# Two local charges and equal matching laws on separate public projections

**Two choices per matching component already suffice for NP-complete joint feasibility.** On either outcome there is a deterministic polynomial procedure that reads the shuffled signed triples and returns six solutions of the entire ternary projection and six of the entire quinary projection. In each component **each of its six perfect matchings occurs exactly once in each list**. This gives the same law on every whole local assignment. All local choices have actual extensions at either prime.

On a hard negative family every coupling of *any* two laws supported on solutions of the respective projections has linear Hamming distance on their common variables, for every sampled pair. Agreement on separate local distributions leaves a global obligation. With one attainable residue per component the joint test reduces to summation, given the local image promise.

## Source and earlier tests

Use the [signed token clauses and charge tori](reading-a-public-pair-through-signed-destinations-and-unequal-charge-rows.md#the-actual-input) with arbitrary renaming, bit flips and shuffling. Remove the global table cap. Keep the pinned marker and offset, both zero in the printing coordinates. A projection retains the header, the token constraints, all common controls and every torus of one prime, including its internal gates.

The [small-cut reader](joining-public-token-matchings-across-small-residue-intersections.md) at `93026440` already recovers full witnesses from small spans in a good acquired order. Its one-component negative comparison has large attainable image. The [three parity profiles](three-attainable-matching-profiles-encode-cubic-edge-coloring-on-signed-sat-inputs.md) at `b3dcf30b` encode cubic edge coloring on a different matching projection. Another [convex-hull comparison](joint-matching-and-parity-hulls-after-row-decisions.md) matches free-row means across groups of parity checks. Here we price whole local permutations and both entire prime systems. We do not require an arbitrary set of mixed checks to agree.

For the hardness input take three shores $X,Y,Z$ of size $n$ and a set of triples $E$ of degree three at every vertex. We may assume the $XY$ projection simple and connected. Grant [Ostrovsky and Rosenbaum, Theorem 2.2 and Appendix A](https://arxiv.org/pdf/1412.1130#page=5) for the perfect versus constant-deficit gap with degrees **at most** three, and the [exact regularization](rainbow-matchings-on-the-two-pure-shores-of-the-compact-sat-source.md#preserving-the-exact-matching-deficit-at-degree-three) at `d6a01542`. The latter preserves the absolute matching deficit and enlarges a shore by at most thirteen times. Thus on the gap negatives the maximum matching size $`\nu`$ satisfies $`n-\nu\ge\delta n`$ for a fixed $`\delta>0`$. The regularization permits repeated pairs in $YZ$ and $XZ$.

## One switch per triple

For each of the $3n$ triples give three tokens the same three private sites. Print all exclusions at each site and no exclusions between sites. Token one requires a one wherever assigned. Token zero requires a one at site zero and zero elsewhere. Token two requires zero everywhere. A permutation gives sum $`1+z_e`$ at the three sites, where $`z_e`$ records token zero going to site zero. Four permutations give the lower sum and two the higher. The leaves and all running prefix gates are forced by the permutation.

Make one independent charge torus per original vertex. It reads all nine sites at the incident triples. At $X$ use prime three with the two complemented constants. At $Y$ and $Z$ use prime five and one complemented constant. Writing $h$ for the number of active switches in that row, the respective tests are

```math
      3+h+2=0\pmod 3,\qquad 3+h+1=0\pmod 5.
```

For $`0\le h\le3`$ either demands exactly one. Hence the active set is a perfect three-shore matching if and only if all tests pass. The [torus elimination and lift](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md#input-and-comparison) gives all original clauses, since only the shared controls couple private alphabets. All rows have constant-size printers. The number of names and clauses is linear in $n$.

This property survives factoring matching incidence. Each of the two local options has a fixed vector of contributions on the uncompressed rows, up to the constant offsets due to signs. Their difference is nonzero at every incident row. If the options collapsed on the retained equations, their difference would vanish on every uncompressed row too, since each dropped row differs from a linear combination of retained rows by vertex potentials. Thus the two options remain distinct. Each component has span of order fifteen. The ternary rank is $n$ since switches on different $X$ rows can be varied independently. The quinary incidence has rank $2n-c$ where $c$ counts components of the $YZ$ bipartite multigraph. After negating one shore it is an ordinary oriented incidence matrix, whose only row dependences are constants on components. Hence the joint group is exponential even after reduction. The width cap of the previous method is not imposed here.

If there is only **one** possible contribution in every block, use any perfect matching on every allowed component. Every other selection has the same sum. For each possible marker check the target directly and restore the witness as before. Even deciding that all images are singletons is polynomial by testing zero local spans after the potential subtraction of `93026440`.

## Two separate lists from the actual print

[Margins](../experiments/two_public_matching_charges_at_each_three_shore_contact.py) at `6da3ef99` reconstructs the pads, alphabets, gates, signed site links and original field equations with `Charges`. It obtains the allowed components and groups all six local permutations by their centered contribution on the retained rows. It uses the original field equations before row deletion for the next step. Their supports are public after private elimination. In the binary construction a torus touches three components. In each, the fitted contribution has one value twice and a second value four times. The less frequent value is the active option. Evaluate all eight choices against the actual right side and require exactly the one-active assignments to pass. This works under individual bit reversals and nonzero row scalings. Each active option occurs on one ternary row and two quinary rows. The latter two define its endpoints in the recovered $YZ$ graph. No order or bipartition of that graph is supplied.

On prime three, order the three contacts of each row arbitrarily. Use the first in every row, then the second, then the third. On prime five, two-color the recovered endpoints. Extract three successive perfect matchings retaining the selected parallel labels. Hall's condition follows by counting the $`d|S|`$ edges incident at each tested set $S$ against its at most $d$ edges per neighbor, for $d=3,2,1$ in turn. Every switch is active once in either schedule. Double each of the three rounds. On the two active occurrences take the two different active permutations, and on the four inactive occurrences use all four others.

Back-substitution is done separately for each projection. The remaining prime's alphabets and gates are filled and all retained clauses are checked. Choosing uniformly among the six words gives exactly the same distribution at any one component, including the prefix bits and site values. This is a list of witnesses with equal local weights. No uniformity over all solutions of a projected system is asserted. Constructing the lists, including recognition on the stated promise, takes polynomial time on both outcomes. No joint assignment is used.

## Agreement costs on a negative print

Take any actual projection solutions, with active sets $S$ at three and $T$ at five. Each has size $n$. Their intersection uses each $X$ at most once by the first solution and each $Y,Z$ at most once by the second. Thus it is a matching, giving

```math
        |S\triangle T|=2(n-|S\cap T|)\ge 2(n-\nu).
```

At any switched component a permutation changed. Two different permutations differ in at least two token destinations. This changes at least four distinct leaf bits, since the leaf records are one-hot. The sum of the site values changes too, so at least one site bit differs. Fixed raw flips preserve these distances. The two partial solutions differ on at least $`10(n-\nu)`$ **shared original variables**. The gap holds pointwise for all pairs and therefore also in expectation for any coupling. It does not claim a gap when arbitrary source clauses, including the common header, can simply be violated.

The true single-component distribution can even be made to agree jointly across every variable of that component under the two six-word laws above. Over the whole instance on gap negatives, every pair still differs in at least $`10\delta n`$ places. Any algorithm treating consistency of those local laws as a certificate of satisfiability would accept these negatives.

## Comparison with three options

One can use a smaller print if three contribution values per component are allowed. Put one complete block of side three at each $X$, one site for each incident triple. Token zero demands a one everywhere, and the other two tokens demand zero. This chooses exactly one incident triple. Use a ternary torus per $Z$ reading the three corresponding slots plus the two complemented constants. It tests exact one.

At each $Y$, for each incident triple use the complements of the two *other* sites at that $X$. Their sum is one plus the indicator of the specified triple. Simplicity of $XY$ ensures all six sites are distinct. One complemented constant gives the same quinary test as before. Distinct options in a block change distinct $Y$ coordinates, and each has two permutations. For each prime separately the incidence between $X$ and the tested shore is cubic bipartite. The two decompositions into three matchings, doubled, again give uniform permutations.

In the reader an $XZ$ pair can occur twice or three times. The actual number of slots read in that component is $j$. The selected contribution then has multiplicity $2j$ rather than two. Even $j=3$ gives the correct all-active constant. Retain each option label separately and verify the exact-one test on the product of the relevant option lists. This comparison pays for three local options but only $n$ blocks and $2n$ tori. The binary construction pays for $3n$ blocks and $3n$ tori. Both have the same underlying matching decision.

## What an address producer would have to do

On these polynomial-size printed images a joint word is an NP witness, and a reduction from the cited regular matching problem gives NP-completeness, even under the two-option promise. There is a polynomial procedure producing the separate lists on either outcome. A solver given the lists in addition to the print would still have to find a joint word on general YES instances. On the covered low-width inputs the [earlier join](joining-public-token-matchings-across-small-residue-intersections.md#pricing-the-join-and-finding-the-order) does this directly.

Use the [canonical split](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md#the-two-verifier-calls-and-the-first-rows) for the same public input and either forcing sign. Its two incident verifier calls cost at most $`649B/2^{20}`$ each in half-chain units. Full deterministic expansion has the established polynomial bound. Conversely any method returning **any** accepted address pair with inverse-polynomial probability on every YES in these images, with polynomial clock also on NO, would yield [SAT in RP or BQP](verifying-a-public-pair-without-a-supplied-lift.md#which-verifier-to-run) in the respective classical or quantum models. Run the reduction, verify both addresses and amplify successful trials. No witness on a NO can pass. With the external premise $P=BQP$ the latter would imply $P=NP$. The separate lists do not supply this procedure.

## Reproduction

Run the [two signed cases](../experiments/check_equal_permutation_marginals_on_two_signed_charges.py) at `7923e794` directly and again with `physical`. The negative triples, using positions starting at zero, are

```math
          000,\ 010,\ 021,\ 101,\ 111,\ 122,\ 202,\ 212,\ 220 .
```

Interchange the third entries at positions zero and three. This gives a unique solution, selecting positions two, three and seven. The printers use seed 1347 in the two-choice case and 1348 in the comparison, retaining the permutations within each YES and NO pair. Neither the signed gauge nor the edge labels go to the receiver. Each cell of the following table counts profiles before multiplying by local permutations or private alphabet lifts.

| Options | Outcome | Ternary | Quinary | Joint | Minimum number of different choices | Maximum acquired group at a cut |
| --- | --- | --- | --- | --- | --- | --- |
| 2 | NO | 27 | 6 | 0 | 2 | 1875 |
| 2 | YES | 27 | 6 | 1 | 0 | 375 |
| 3 | NO | 9 | 6 | 0 | 1 | 75 |
| 3 | YES | 8 | 6 | 1 | 0 | 225 |

Each two-choice input has 17820 variables and 180305 clauses, with 15065 and 165575 clauses retained on the respective projections. The comparison has 10164 variables and 96983 clauses, retaining 14669 and 82433. All 48 separate assignments were verified on the retained numbered clauses. All local permutations appeared once per list. The binary tests checked the common-variable distance on all 36 pairs per input. The two full positive words passed in both public and printing coordinates. Both negatives exhausted the images. The small global group orders, 84375 and 225, also lie within the old clause cap on these finite controls. No efficiency gain over that test is inferred.

For the two full positives, values of $P(2)$ from actual lead rows at both forcing signs were 103411421127 and 4373197163 on the binary family and 267415057316 and 18458491158 on the comparison. Nonconstant directions passed. The respective recovered marker values zero and one also drove the shortened public verification control on 3144952 rows. All eight individual calls accepted, with maximum weight 371202 at threshold 393119. The giant full pair uses the analytic bound above.

[SeparateTripleMarginals](../lean/SeparateTripleMarginals.lean) at `6da3ef99` checks `vacancy_gap` from the two cardinalities and the common matching bound, and `active_charge` for $`0\le h\le3`$. With Lean 4.19 at Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, run `lake env lean --trust=0 -DwarningAsError=true SeparateTripleMarginals.lean`. Both report `propext`, `Classical.choice` and `Quot.sound`. The source reduction, common-variable interpretation, label acquisition and lifts are separate from these two lemmas.
