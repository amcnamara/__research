# Reading a path and a closed orbit at the same prism marker

Family 947. December 13 UTC, flexible pilot d06c9aea.

**Claim.** In the [one-exceptional-triangle image](one-exceptional-triangle-at-the-degree-six-prism-marker.md) let all open paths together meet at most four distinct surviving closed orbits. The simple residual graph has maximum degree at most six. At an ordinary triangle with one moving path position and one surviving orbit, query whether both are absent, or query the opposite bit. There is a classical polynomial sampler for the two physical names with total variation below $0.24519$. Repeated contacts anywhere along the paths are allowed.

Here the measured label concerns the fixed flag or the corresponding right-cell choice. In the recovered rotation system a singleton at the fixed source is used precisely when one of the two moving flags is active. The silent choice means both vacant. Their union of active flags cannot have size two. The marked occurrence and its exterior XOR orientation come from the [received signed program](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md). In particular a silent label can be read with inverted orientation.

The [path-only method](cancelling-four-prism-vacancies-at-one-exceptional-triangle.md) refuses when a legal suffix key admits both answers. That happens at the default key here, as it permits both the empty independent set and the singleton marked orbit. The [one fixed contact per triangle](independent-sets-on-one-moving-cycle-of-prism-triangles.md) method requires every triangle to have a fixed contact. The [exact method](counting-switch-positions-by-their-first-tight-prism-bounds.md) applies efficiently at a small cut to one-path trees. This estimate uses no such cut. It concerns the two exposed bits at this type of measured contact, leaving full output, high precision and other combinations of contacts separate.

## One denominator for all inactive settings

The [implementation](../experiments/reading_a_path_and_a_closed_orbit_at_the_same_prism_marker.py) uses the earlier numbered parser and recovers the paths, single exceptional boundary, closed graph $G$, all repeated exclusions and marked contact from labelled triples. It deletes disabled orbits, checks distinct degree and the four-orbit condition, and identifies the marked surviving orbit $v$ and the particular path position. A key gives the boundary choice and the suffix lengths of the open paths. Keep exactly the keys passing returns and path exclusions. No residual choices need to be supplied.

For a key $i$ let $`F_i`$ be all orbits forbidden by any active path positions. Put $`D_i=F_i\cup\{v\}`$ and $`b_i=Z(G-D_i)`$, where $Z$ counts independent sets. In code the local state with $v$ off enumerates the keys exactly once. Let $I$ be the keys using the marked position and $J$ the rest. Every key in $I$ has $`v\in F_i`$. The all-off key belongs to $J$.

For every inactive key $`i\in J`$ define an occupied-to-vacant odds $`q_i`$ as follows.

* If $`v\in F_i`$, take $`q_i=0`$. This is possible even if the marked path position is off. Other positions may already forbid $v$.
* Otherwise $`q_i`$ is the ordinary hard-core odds at $v$ in $`G-F_i`$ at activity one. It lies in $`[0,1]`$ by deletion of $v$ from occupied sets.

Let $A$ be the total path-active mass, $B$ both-vacant and $C$ orbit-active, omitting the common lift factor. Then

```math
 A=\sum_{i\in I} b_i,\quad
 B=\sum_{i\in J} b_i,\quad
 C=\sum_{i\in J} b_i q_i,\qquad
 P(\text{both vacant})=\frac1{1+A/B+C/B}.
```

In particular the averaging weights for $C/B$ are $`p_i=b_i/B`$ over **all** of $J$. The implementation can group repeated $`D_i`$ but separately keeps the number of live rows in each group. A live and a forced row may have identical $`D_i`$.

## Coupled interval

Use [three rounded layers](cancelling-four-prism-vacancies-at-one-exceptional-triangle.md#one-root-at-three-layers), with vacancy ratio $`R=14483/8390<7/4`$. Put $K=R^3$. Any two $`D_i`$ contain $v$, so their symmetric difference has size at most three. Ordered deletion after cancelling common vertices bounds every $`b_j/b_i`$ with upper-to-lower ratio at most $K$. Summing over $`j\in J`$ and taking the reciprocal now gives a lower bound $`w_i`$ on $`b_i/B`$ with upper bound $`K w_i`$. In particular

```math
 x\le A/B\le Kx,\qquad
 x=\sum_{i\in I}w_i.
```

For the live rows obtain odds endpoints $`l_i,u_i`$ by applying the same vacancy routine at $v$ in $`G-F_i`$ and inverting. For forced rows use $`l_i=u_i=0`$. Hence $`1+u_i\le R(1+l_i)`$ even at a forced row. Write $`y=\sum_{i\in J} w_i l_i`$. Because $`\sum_{i\in J}p_i=1`$ exactly,

```math
 y\le C/B\le \min(1,R-1+RKy)
 \le \frac{6}{7}+Ky .
```

For the last step combine the bound 1 with weight $1-1/R$ and the affine bound with weight $1/R$. The intercept is $`2-2/R\le6/7`$. The implementation also intersects with the direct upper sum obtained using each upper weight and upper odds.

Let $a=1+x+y$ and let $c$ be the computed upper bound on that denominator. For $t=227/100$ and $H=t^2-1-6/7$,

```math
 a\le c\le 1+6/7+K(a-1)\le t^2 a-H.
```

Apply [`SpacedPrismFlags.spaced_width`](../lean/SpacedPrismFlags.lean) to get

```math
 1/a-1/c \le (t-1)^2/H=112903/230703.
```

The proof of that inequality clears denominators and uses $`(c-ta)^2\ge0`$. The input to it here is the coupled upper bound, including the forced zero rows. Complement the interval if the labelled event uses the singleton and apply the receiver's orientation separately. Use the earlier [dyadic signed coin](../experiments/two_route_marker_odds_without_counting_prism_completions.py), with one additional independent fair bit for the two names. Its total variation at the registered temperature is bounded by half the last width plus $2/4096$, below $0.24519$. The allowance covers both the cold tail and midpoint rounding. Uniform complementation within each XOR sector is part of the calibrated image.

After polynomial acquisition there are up to four boundary choices and at most three suffixes of length at most the number of flags. Testing exclusions per tuple by a scan is polynomial. Each $`D_i`$ uses a subset of three further names besides $v$. Thus there are at most eight different deletion sets, with polynomial multiplicities. Every local tree has bounded size. Endpoints of short ratios have constant bit length and the sums use a constant number of grouped terms. The rounded physical draw uses a linear number of fair bits in the number of cells. The algorithm needs no counter for the entire residual partition.

## Tests

The [three-mass check](../experiments/check_inactive_suffixes_of_a_mixed_prism_marker.py) makes the path contacts explicit. For three boundary flags in order use the return transposition of the [one-exception construction](one-exceptional-triangle-at-the-degree-six-prism-marker.md). Name the three paths $X,Y,W$, read the first position of $W$, and list each path's orbit contacts in forward order.

| Closed graph | $X$ | $Y$ | $W$ | $(A,B,C)$ | Inactive keys forcing the marked orbit off |
| --- | --- | --- | --- | --- | ---: |
| Triangle | 2 | 1 | 0,2 | (3,10,5) | 0 |
| Triangle | 2 | 1 | 0,2,0 | (3,14,3) | 4 |
| Two isolated vertices | 0 | 1 | 0,1 | (2,7,4) | 2 |
| Two isolated vertices | 0 | 1 | 0,1,0 | (2,10,3) | 5 |

All four examples were checked directly through the four possible activations per triangle before collapsing any orbits. The exact counter gave both labelled sectors, with and without inversion. On the two 486-label examples in the [four-orbit test](cancelling-four-prism-vacancies-at-one-exceptional-triangle.md#checks-and-scope), the mixed rule reads another 144 of the 384 refused positions exactly, 96 silent and 48 singleton.

There is a large error from dropping all forced zeros before averaging $C/B$. Use one isolated orbit, one contact on each of $X,Y$ and $n$ repeated contacts on $W$. The unselected boundary gives the empty set and the singleton orbit. Either of the first two boundary choices forces the orbit off and permits all $n+1$ suffixes of $W$. The last choice cannot return. Thus $(A,B,C)=(2,2n+1,1)$. Averaging the odds over live rows alone gives 1 in place of $1/(2n+1)$. The resulting absolute error on the absence probability tends to $1/2$ and is $`0.48111888\ldots`$ at $n=64$. A comparable repair cannot simply keep the global unconditioned orbit vacancy.

The check also compared with 1,167 weighted examples by direct independent-set enumeration on graphs through six vertices. Four six-branch rooted trees with height three and three meetings at the tap gave 73,062 labels. The exact forest calculation returned $`0.77475870\ldots`$ inside the computed $`[0.5943497,0.8389976]`$ with outward decimal rounding. All three other deletions were charged.

The [physical comparison](../experiments/check_signed_prism_names_at_a_repeated_orbit.py) on the last row of the table used a decoded frame with 110,884 logical bundles and 349,994 shuffled observations. The first test expectation reversed the default. Ordinary marker 4 reads the singleton, inverted marker 1 reads silence and complements the result. The corrected expectations are $(10,5)$ versus $(5,10)$ in labelled order, giving physical XOR one with probability $1/3$ at the floor in either case. The default gives XOR zero. Taps were $(178769,178770)$ and $(176759,176760)$. The common physical factor, cold margin and dyadic coin were checked. For both sectors under both signs a full lifted exterior passed all observations, the XOR and the floor energy check. These are conditional sector witnesses on a predecoded carrier. This run grants the earlier print acquisition.

[MixedPrismTap.lean](../lean/MixedPrismTap.lean) proves the weighted upper bound, interpolation and calibrated width, applying the exact `spaced_width` declaration at `53005aae`. With Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, use `lake env` from the adjacent `math` repository. In the following command templates let `D` denote the absolute path of this archive's `lean` directory and `OBJ` an empty temporary directory first in `LEAN_PATH`. Compile `lean --trust=0 -DwarningAsError=true --root="D" -o "OBJ/SpacedPrismFlags.olean" "D/SpacedPrismFlags.lean"` then `lean --trust=0 -DwarningAsError=true --root="D" "D/MixedPrismTap.lean"`. The declarations `mean`, `cap`, `width` and the imported lemma use `propext`, `Classical.choice` and `Quot.sound`. The combinatorial reduction and parser are separate.
