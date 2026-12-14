# An adaptive record reader can keep missing the common integer

**A growing number of record trials can miss a forced sign.** On both signings below there is one online reply strategy against every sequence of at most $`\lfloor k/4\rfloor`$ queries. A query can expose a whole variable or clause block, including its private indicators. Every transcript along the way has witnesses for the [binary and Gram tests](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md), the [numbered modular transports](recovering-a-modular-charge-without-the-clause-chart.md) and the [exposed integer tables with recomputed rejection equations](when-recomputing-the-rejected-sat-projections-preserves-a-wrong-pin.md). Yet the marker on that path is wrong.

On a supplied description the answer follows immediately by applying both residues to **one bounded integer**. This is a lower bound on adaptive record depth for the stated tests. It gives no running time lower bound for an unrestricted reader. In particular the two congruences can be used together without trying every tuple of local labels.

## Enforcing an interval without exposing its prefix counts

Take a positive multiple $k$ of fifteen. Set

```math
 n=2k+13,\qquad t=\lfloor k/4\rfloor,\qquad
 h=2\lceil 3(t+3)/2\rceil .
```

Use the two [odd charge graphs](thirteen-shared-demands-survive-every-single-record.md) of side $h$ with the same physical controls in both, now in the order $`b,x_1,\ldots,x_n,\kappa`$. Two padded implications identify marker $y$ with $b$. One signed clause fixes $`\kappa`$. For demand $j$ counted from zero, put $`r=j\bmod h`$ and use the vertex

```math
       (r,\,2\lfloor j/h\rfloor+(r\bmod2),\,r\bmod2)
```

as its source. This vertex has role zero. Shift the outgoing edge to its role-three neighbor. These edges have distinct ends, and at most four demands occupy any one row since $`2k+15\le4h`$. In each field, local conservation with that shift means that the real outgoing flow minus incoming flow equals the demand. Unmarked vertices have demand zero.

For each Boolean sign $s$, add $k$ distinguishable tokens, each choosing a single site of sign $s$. For each token form an exactly-one list of its $n$ choice bits using the disjoint running OR clauses of the [constructor](../experiments/two_injections_for_growing_cubic_charge_demands.py). Include a padded implication from a choice at site $i$ to $`x_i=s`$. Exclude each pair of same-sign tokens from choosing the same site, one padded clause per pair and site. There is no running count down a column. A prefix bit belongs to only one token.

Retain $t+4$ disjoint swapped free segments before the tokens and duplicate a padding exclusion if necessary for odd block count. Each segment uses $4M$ bits with $`M=32+4\cdot\mathrm{bitlength}(k)`$. This suffices for the [free-bit argument](integer-marginals-and-every-rejected-cubic-sat-address.md#why-all-the-actual-rejection-equations-hold). Indeed $`h\le 2k`$, $`n\le 3k`$, $`M\le4k`$. The constructor uses fewer than 500 variables plus clauses per torus vertex, at most $8M(t+4)$ segment entries counting variables and clauses, and at most $14kn+nk^2$ token entries. Thus the number $L$ of diagonal labels is below $`2^{18}k^3`$ and the even field degree for $`Q\ge64L`$ fits $M$. The pair exclusions alone give $`L=\Theta(k^3)`$.

Exactly the following totals are possible for the tokens. Each sign must have enough sites, and any such sites admit injections. Summing the flow equations in both graphs then requires

```math
          k\le w=\sum_i x_i\le k+13,\qquad
          b+\kappa+w\equiv0\pmod{15}.
```

Consequently $`b=\kappa`$ and $`w=k+13\kappa`$. A spanning tree in each graph realizes these demands. At the opposite mark the total is strictly between $k$ and $k+15$. As in the [thirteen-site construction](thirteen-shared-demands-survive-every-single-record.md#one-common-source-for-the-two-moduli), the prescribed syndrome of the regular three-check print is reached at budget $N/8$ and its marked kernel distance exceeds $N/4$.

## Responding before the next question is known

Keep the wrong mark, a word of weight $k+6$, legal tokens, and arbitrary free bits. In each graph keep a provisional flow satisfying the prescribed demands except for a compensating excess at a movable vertex. When $a$ owners have been opened, untouched rows and columns in one graph cover at least $2(h^2-a^2)$ vertices in one component. This exceeds half the graph even for $a=2t+6$. The component larger than half is unique and nested as more owners are removed. A defect can be moved along a path in it without changing any incidence at a removed owner.

Before opening a graph owner, move the defect to an untouched row that also avoids the new owner. Use the old component for the move. Reveal a complete local reading, including incident colors and the shifted symbol when applicable. The tested record is now legal. Keep every row touched by a graph owner in **either** graph reserved for both. In the example the two defects use the same new location. They need not do so.

Respond to a token query by keeping the entire destination of each involved token, and the site sign if the queried implication mentions it. An exclusion reads at most two destinations. An implication reads one destination and one site. An internal OR clause reads just one destination. A direct demand query fixes at most one site. A free-bit or constant query needs none. Opening a block determines all its individual positive and negative answers.

After $u$ graph queries and $v$ other queries the number of reserved sites is at most

```math
                       4u+2v\le4t\le k .
```

This proves a common extension property for the transcript. One can fill the remaining signs to **any** weight in the interval, then place all unreserved tokens injectively in their sign classes. No changed demand is in a touched row. Route the difference inside each remaining large component by tree elimination toward its compensating vertex. All earlier incidences are unchanged. At weight $k+2$ the graph of order three is entirely satisfied, and at $k+4$ the graph of order five is entirely satisfied. Each completion has one residual defect on the other graph.

More generally take all readings realizable with any weight in the interval, legal tokens and both excesses in their remaining large components. Allow zero excess. This invariant is closed under forgetting observed owners by nesting. Every such reading extends to the next query by the same move. It follows that a reader choosing the next label from earlier answers still has a surviving path. This is stronger than choosing a separate transcript once each set of queries is known.

## Why the same tests still pass

Apply the [conditioned construction](thirteen-shared-demands-survive-every-single-record.md#a-common-local-law-after-conditioning) at the current transcript. In each of the two completions fix the entire balanced graph. On the other graph use the uniform affine law with **all** previously observed incidences fixed and the defect outside the additional owners read. The tree repair shows nonemptiness. Moving the defect in the large component gives a probability-preserving translation. Restriction to fewer owners therefore gives consistent distributions. The token positions and remaining controls are deterministic within each completion.

* Up to three extra supported trial readings may be fixed by freezing complete local colors. Three further readings suffice for the normalized binary cubic, by reduction of odd denominators. The bound on omitted owners covers all these readings. Each supplied pattern is supported by a provisional flow of the invariant just described, and restriction to any smaller queried set stays in the invariant.
* Four additional owners read at most twelve field coordinates. The common signed table uses the same Bézout combination of the two laws as in the [single-record proof](thirteen-shared-demands-survive-every-single-record.md#a-common-local-law-after-conditioning). It obeys the partition, implication and product identities over the integers. Their positive mixture supports its entries. The [Gram construction](thirteen-shared-demands-survive-every-single-record.md#the-real-matrix-after-a-pin) remains valid since the frozen incidence equations have identical homogeneous parts at every choice of the defect location. The two Gram witnesses can be averaged.
* Recomputing an individual trial cannot remove a value from this invariant whenever one further query fits. The same reasoning by induction applies to nested trials with at most $t$ simultaneous openings. The witnesses only need to agree on the retained transcript. A different completion may witness a different trial. The integer rejection calculation on the supplied chart still has a wholly free segment after $t$ openings and three extra pins. Unmentioned free bits can be fixed to zero for this calculation. Both possible values of each such bit extend the retained transcript.
* In the [numbered layout comparison](a-moving-charge-survives-every-numbered-cubic-layout.md#no-other-tested-layout-recovers-the-sign) the last free pair in the regular print is unchanged. The wrong normalized lift and the honest lift differ at the first label, and the swapped free segment against a constant padding label still spans the field. Hence the comparison forces the same encoder up to zero padding. The binary, modular and real witnesses apply on every admitted layout. The separate rejection test uses the actual named blocks.

Thus no fixed list of hidden individual labels, even revisited adaptively within this budget, guarantees elimination by these tests on the growing family. The depth bound is $`\Omega(L^{1/3})`$. The provisional flows are devices for constructing local witnesses. They fail a physical clause at any nonzero defect.

## Replays

* The [signed test](../experiments/check_growing_pins_on_two_cubic_charge_graphs.py), a58db191, uses $k=15$, $h=18$, $t=3$ and both signs. Each formula has 15,100 variables, 122,315 clauses and 886,405 labels. Its honest word passes every clause. For the fixed responder the 17,820 token variable and clause blocks give 1,500 reservation types. The census covers 317,552,400 ordered block pairs per sign, with 71,057,070 reserving four destinations. The census concerns the replies of this particular strategy. All 32,764 numerical extension tests through twelve reserved slots passed.
* Two exclusions force four distinct destinations. A separate adaptive prefix run reads private OR flags, and a third run chases the previous defect three times, reserving eight sites across rows zero through two. Full clause and earlier-answer checks on both completions found exactly the predicted residual failures. The new test and the two thirteen-site regressions passed from the clean signed archive under `python3 -Bu`. No giant regular matrix was printed.
* [MovingChargeReservations.lean](../lean/MovingChargeReservations.lean), bea23e10, checks the numeric transcript bound including arbitrary deletions, sign-string extensions, the two separate targets and the joint implication. Lean 4.19 with `--trust=0 -DwarningAsError=true` reports at most `propext`, `Classical.choice` and `Quot.sound`. The routing and distribution arguments above are separate.
