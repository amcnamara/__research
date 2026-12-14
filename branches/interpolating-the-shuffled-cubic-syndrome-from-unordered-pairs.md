# Interpolating a protected cubic syndrome from unordered pairs

**One interchange bit per pair suffices, even though keeping only the sum can lose rank.** The bit must act on every coefficient of the affine function, including the constant. On two independently shuffled regular matrices with 15172976 columns, all the active positions come in unresolved pairs. The new test returns the correct one and zero. A rank-one weight projection already suffices on those two small kernels. The growing comparison concerns the method of acquiring the tensor.

## Shared equations and physical certificate

Keep the [two-shore parser](reading-the-prescribed-prism-bit-after-permuting-both-shores.md), [partial orders](interpolating-the-prescribed-tensor-from-fixed-ranks.md) and [incomparability intervals](interpolating-the-prescribed-cubic-tensor-from-unordered-interval-sums.md). The input is the original shuffled row and column weight-three binary matrix $M$, moved syndrome $s$ and actual column $p$. Every solution of weight at most $t=N/8$ must have the same bit there. Extract witnessed affine expressions in one common binary parameter space. Combine copies with the same linear part, counting each constant. Read strict majorities and erase the whole pair in case of a tie.

Trial orders are closures of the parity paths in either direction. Restrict to the labels with measured repetitions, with the candidate ordered list of nonomitted positions. This allows a trial to have the wrong order. Incomparability components are intervals because a position outside the component must compare in the same direction to every label joined by an incomparability edge. Hence their order gives the positions **as sets**.

At a trial with $`r=\binom{L+2}{3}`$ symmetric slots, a position has the known trilinear evaluation row $a$ on these slots. The slot table $T$ has $w$ columns representing all binary affine coefficients. For an unordered pair with rows $a,b$ and full measured words $u,v$ use the equations

```math
 aT=u+\eta(u+v),\qquad bT=v+\eta(u+v),\qquad \eta\in\mathbb F_2 .
```

For $u=v$ omit the switch. Otherwise once $T$ is given the switch is unique. The two possible choices give exactly the two allowed bijections, so Gaussian elimination is exact. Use ordinary equations for singleton rows. Missing groups can be ignored for reconstruction. For $B$ dense positions the number of binary equations is at most $Bw$, with at most $rw+B/2$ unknowns. A polynomial list allowance can be used for a small residual nullity. If there are more solutions, a particular solution can still be tried without any completeness guarantee. The [implementation](../experiments/reading_permuted_cubic_checks_with_one_swap_per_pair.py) declines above the list cap, set to 64 on the small instance.

Grant the collapsed equation of [Abbasi, Tasissa and Aeron, v4 Section III-A (8)](https://arxiv.org/pdf/1911.06382v4#page=4) and its [binary application](interpolating-the-prescribed-cubic-tensor-from-unordered-interval-sums.md). Here the additional equation for the first member of a pair is linear because the two candidate values are already given. This uses the binary field and **one** permitted transposition. The observations are from the recovered partial order. No general assignment or unlabeled sensing algorithm is claimed.

Require zero on the omitted cells, and apply the [affine deficit test](reading-a-protected-syndrome-bit-from-unordered-affine-forms.md). The loss $`\Delta`$ counts requests for copies unmatched to distinct sites having exactly that affine form, including their constants. Retain the erased cells in the inventory. With $N=kB+8D$, $`128D\le kB`$ and $`\Delta\le kB/32`$, each short solution satisfies

```math
 k|E^{\otimes3}T|\le |z|+\Delta\le21kB/128 < (3/2)(63/128)^3 kB .
```

Hence the [original capacity test](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md) applies to each proposed chart and actual affine mark. Reject a bit if any verified chart excludes it. No wrong choice can reject an existing short solution. Return the only surviving value or decline. The cost is polynomial at the parent trial bounds. As there, reversible compute, conditional sign and uncomputation work on the certified addresses.

## Exact ambiguity at four slots

Use all two-bit scalar masks $0,1,2,3$, the last varying fastest. Omit zero in the first factor. Pair final masks $0,1$ and $2,3$ for each fixed first and second mask. The four symmetric slots are $A,B',C,D'$ in order $111,112,122,222$. Pair sums read the first three slots because both final differences are one. No sum sees the fourth slot.

Two different solutions therefore differ only by changing $D'$ by a nonzero affine vector $d$. Only the pairs with final masks $2,3$ and both outer masks in $2,3$ change. Both members acquire $d$. This preserves their multiset exactly when $d$ equals their difference. In outer order $22,23,32,33$ these differences are

```math
 C,\quad C+B',\quad C+B',\quad C+A .
```

Thus all ambiguity consists of $A=B'=0$, $`C\ne0`$, with the two fourth slots $D'$ and $D'+C$. In particular $(0,1,0,1)$ is isolated, while $(0,0,1,0)$ and $(0,0,1,1)$ cannot be distinguished this way. On every short solution the cube test forces $C=0$ after evaluation, since the evaluated $111$ entry is zero. The ambiguity does not give different protected answers.

There is a second restriction on this ambiguity. On the original four-form printer with complete observed pairs, every homogeneous difference has identical bits on all $k$ copies of each repeated coordinate. For either candidate the first two evaluated homogeneous slots vanish. The last two binary slots $00,01,10,11$ have dense weights $0,8,16,16$. If the physical mark were free, take a changing homogeneous vector and zero its independent, unmarked circulant. The weight would be at most $`16k+D=16.5k<17k=2t`$, contrary to the protected promise. This argument needs exact agreement on all paired linear parts and the unmodified independent padding. It does not extend to arbitrary erasures.

[AffinePairsAtTheProtectedPin](../lean/AffinePairsAtTheProtectedPin.lean), `ambiguous`, proves the necessary equalities from the three translated pair tests using `Quot.sound`. The declaration `unprotected` counts all 48 cells with the first two slots zero and applies the outside budget, using `propext` and `Quot.sound`. Both passed Lean 4.19.0 at trust zero. The link from the physical kernel to the slots uses the copy argument above.

## Acquiring the pairs on growing inputs

Reuse the [transversal basis construction](interpolating-the-prescribed-cubic-tensor-from-unordered-interval-sums.md#a-full-basis-with-the-required-comparisons). Use both signs of the same guarded pigeon control, $u$ appended free binary pairs, $L=63366+2u$, $Q=2^m$ the least power of four at least $64L$, $B=Q^6$. Index the final masks in their ordinary binary order. The initial zero strip $G$ of length $Q^4$ and its six anchors remain. Take the final **two** positions as the last interval $F$. Divide the entire intervening range into aligned pairs. There are no singletons among the active positions.

In each of three disjoint bands of $L$ first-mode field points avoiding the first and last points, choose the last-mode masks $`1,2,4,\ldots,Q/2`$ in every run. These occupy distinct pairs and span all masks. The transversal in each band thus spans the dual of the dense homogeneous space $U$ by scalar root counting and the full second and third modes. Correct checks in a skipped band by elimination.

For each band and each of four choices of an index in the even pairs and an index in the odd pairs, include the six anchors, a private zero in $G$, both members of $F$ and the chosen member of every intervening pair outside the band. Correct in that band. All twelve rows are independent by their private zeros. Extend to an independent parity basis of $`U^\perp`$ as in the parent. Explicitly, generate anchor units by the six complements of a singleton among the anchors. Include the anchor set with each other candidate. Generate relations in the first transversal, correct each outside column using this transversal, and correct the remaining columns of its band using the second. This spans by reducing those remaining columns first, then every outside column, leaving only a relation on the first transversal and anchors. Greedy extension uses no row meeting a middle pair twice. The last two positions always tie when both occur. Varying outside corrections on independent extra rows before completion gives the same superpolynomial template count as in the parent.

Every path shares strict comparisons on at least five of the six anchors with each comparison row. For two successive middle pairs, some band meets neither. Its four paths compare every member of the earlier pair strictly to every member of the later. The two terminal positions keep the last of the middle positions away from the end tie. The same paths place that pair below both terminal positions. No within-pair comparison is generated. Restricting to the measured positions deletes only whole pairs. Reversal still leaves precisely the aligned pairs. This is ambiguity under the extracted path evidence. Additional incidences could supply other tests.

For the growing interpolation step use the separate [shared-mask rigidity check](../experiments/testing_rigidity_of_paired_affine_observations.py) at `7b9c977e` and the [growing rank proof](testing-rigidity-of-paired-affine-observations-on-growing-cubic-charts.md) at `c31feefc`. Here are the hypotheses needed for this transfer. For fixed outer scalar rows $x,y$ with independent restrictions to the free choices, a chart difference in the final mode maps the masks at each point into the binary line of that point's observed mask-one difference. Two independent output coefficient polynomials $P,R$ would give $PR(P+R)$ vanishing at all field points despite degree at most $`3(L-1)\lt Q`$. Thus a nonzero difference has one constant output direction. That direction would equal the observed difference at $Q-L+1$ or more points. Restrict to genuine assignments on which the two outer forms equal one. The mask-one restrictions on the free bits would coincide modulo the span of two vectors on that many points. Full-degree field points give at most $4m$ such coincidences by the disjoint Frobenius orbits of their recurrence sequences on $`u\ge2m`$ consecutive pairs. At most $`2\sqrt Q`$ other points remain. This contradicts the count for large $m$. The exceptional dependent outer rows have vanishing fraction by the same degree count, below the two-mode distance $(63/128)^2$. Hence the difference vanishes. The argument needs the actual full affine functions, which remain correct at the inherited perturbation budgets. All active pairs required by this test were recovered.

For $`m=2\cdot3^j`$ growing and $L=Q/64$, the synthesis comparison uses the basis modulo $`X^{2s}+X^s+1`$ with $s=3^j$. The order of two modulo $`3^{j+1}`$ is $2s$ by cubing from $2^2=1+3$, increasing the three-adic valuation of the difference from one by one each time. Thus this is the irreducible cyclotomic polynomial. The constant bit of powers is one precisely at residues $0,2s$ modulo $3s$, both fixed by multiplication by four. Consequently $X^4+X$ is invisible under every mask-one scalar row. Its tensor cube witnesses deficient rank of all sums in both orders. This last rank comparison by itself concerns the unrestricted symmetric slot matrix. The separate rigidity check strengthens it by taking third differences of true assignments in the pinned source space. The parent protection, reached-address margins and false-pin argument are unchanged under the new parity basis.

## Actual tests

The [pair census and printed comparison](../experiments/check_affine_swap_bits_on_both_prescribed_syndrome_values.py) checks every slot vector over four affine values. Unordered pairs give 244 singletons and six doubletons. Allowing separate switches for each coefficient gives 196 singletons, 28 doubletons and one fourfold class. Sums give 64 fourfold classes. The solver recovers exactly all 250 true fibers. On the small linear kernel both signs still give full slot rank after erasing the pair containing any one of the 48 positions.

Five independent length-26 parity rows on the active positions realize the 24 unordered pairs, completed to a basis by short checks. The mirrored paths reveal ten length-26 supports. The active order has $`2^{24}`$ extensions in either direction. Each input has $N=15172976$, $k=223132$, $t=1896622$, and the marked column moves to one. At the second sign exactly half the copies of position 21 change along with the marked bit.

| Trial | Weight | Opposite lift | Erased pairs | True rank | Deficit | Returned |
|---|---:|---:|---:|---:|---:|---:|
| Original | 1789158 | 3130906 | 0 | 26 of 26 | 0 | 1 |
| Shifted | 1677591 | 3019341 | 1 | 37 of 37 | 111566 | 0 |

The reverse system is inconsistent. Active singleton rank is zero and aggregate rank three on both orders. The restored ordered capacity test returns one then declines. The restored nonlinear reader returns both bits. The rank-one projection using just the traced copies gives lower costs for pins zero and one of $(3123848,1785056)$ and $(1673490,3012282)$ respectively, already deciding both. The growing incidence and rank arguments are analytical. No general reached-address method or P versus NP result follows.

```sh
python3 -Bu experiments/check_affine_swap_bits_on_both_prescribed_syndrome_values.py
lean --trust=0 -DwarningAsError=true lean/AffinePairsAtTheProtectedPin.lean
```
