# Counting through proper induced graphs at a silent prism rotation

The [single-rotation reduction](counting-independent-sets-through-one-silent-reciprocal-prism-rotation.md) works even when every vertex already emits two arcs. Here is a shorter reduction at error $1/4$. The part of each probe drawn from the original graph is **always a proper induced subgraph**. There are at most $n-1$ marginal estimates for a nonempty graph on $n$ vertices. Counting every disjoint copy, the amplification factor is $`O(\tau^{-\log_3 73})`$ for resolution $`\tau`$, with exponent below four.

The assumed oracle samples the physical XOR of the two unused names on the registered measured reciprocal programs with exactly two nominations per cell. The mark is the silent rotation. Each endpoint has at most four other live neighbors. This is a local cap. The [contact compiler](../experiments/outdegree_two_conflicts_on_reciprocal_prism_cells.py) turns an orientation of maximum outdegree two into these programs when the designated edge has that cap. With the empty default, one minus the XOR reads joint vacancy at the floor. I use the parent proof of equal lift counts and its total thermal correction bound $`2^{N-t}w^{2N+31}<1/1000`$ for $`w<2^{-7}`$. The reverse direction, from approximate counts to the full conditional sample, is already there.

## When no spare outward slot remains

Write $Z(G)$ for the number of independent sets of the simple underlying graph, and $`p_u(G)`$ for the uniform occupation of $u$. Choose $u$ in a terminal strongly connected component. Every neighbor can reach $u$. This is direct for incoming edges, and an outgoing edge stays in the component. Order the neighbors arbitrarily as $`v_1,\dots,v_d`$. Form

```math
H_i=G-\{u,v_1,\ldots,v_{i-1}\},\qquad
b_i=1-p_{v_i}(H_i)=\frac{Z(H_i-v_i)}{Z(H_i)}.
```

On a simple directed path from $`v_i`$ to $u$ in $G$, stop immediately before the **first** deleted vertex. The endpoint of the surviving prefix has lost an outgoing edge. Reverse that prefix in $`H_i`$. The queried vertex now has a slot, internal vertices preserve their degrees and the other endpoint emits at most two arcs. An empty prefix already exposes the slot. Retain just the undirected component of the query. The independent set count factors across components, so this leaves its marginal unchanged. Discard the orientation changes after this probe.

Let $`J=G-N[u]`$. The vacancies telescope, and the two possibilities at $u$ give

```math
B=\prod_i b_i=\frac{Z(J)}{Z(G-u)},\qquad Z(G)=(1+1/B)Z(J).
```

Recurse only on $J$ with its inherited orientation. An isolated anchor contributes two. Each other vertex appears as a query at most once. Neither fresh orientations computed by global search nor root exposures in the original saturated graph are needed.

For example, direct the two arcs from $i$ to $i+1,i+2$ modulo five. Replace the arc from zero to one by $`0\to5,5\to1,5\to2`$. All six vertices emit two arcs. With anchor zero, deleting neighbors $3,4,2,5$ gives vacancies $3/4,2/3,3/4,2/3$. At the last step $`5\to1\to3\to0`$ first meets a deletion at **three**. Reverse $`5\to1`$. The product is $1/4$ and the residual singleton has two choices, giving ten.

### Cross-check of the opened-edge proof

If instead one opens $`u\to v`$ on a directed cycle, call the resulting graph $H$. Reversing the complementary path exposes $v$ and remains valid after deleting $u$ or its closed neighborhood. Set $`a=p_u(H)`$, $`b=p_v(H)`$, $`c=p_v(H-u)`$ and $`d=p_v(H-N_H[u])`$. The two calculations of joint occupation agree.

```math
1-\frac{Z(G)}{Z(H)}=b-(1-a)c=ad,\qquad
\frac{Z(G)}{Z(G-u)}=1+\frac{a(1-d)}{1-a}.
```

Thus a two-query alternative is also available. The joint event has probability at most $1/4$ by the four choices of which endpoints to erase. Errors at most $`2\tau`$ in the first three estimates cost at most $`6\tau`$ in joint probability and $`8\tau`$ in log ratio after clipping to $`[0,1/4]`$. The parent sink step costs at most $`4\tau`$ in log ratio. With at most $3n$ vertex and edge deletions its $`\tau=\epsilon/(256n)`$ suffices.

These equalities and each slot were checked by subset enumeration on both cycle directions and every rooted directed simple cycle. There were 90 openings of the regular five-vertex orientation, all with joint probability $1/7$, and 138 of the six-vertex orientation with eight distinct tuples of marginals and joint probability.

Forced dummy endpoints require their own evaluation. After deleting all forced vertices, remove the $r$ surviving marked endpoints. For each, let $`a_j`$ be the probability all its other neighbors are vacant in this residual graph. Joint vacancy has probability $`1/(1+\sum_j a_j)`$ by extension. Erasing up to four neighbors gives $`1/16\le a_j\le1`$. For two live endpoints the interval is $`[1/3,8/9]`$, for one it is $`[1/2,16/17]`$, and for zero the answer is one. Overlap of the neighborhoods is allowed. The test reconstructs the signed tap in both polarities, including a contact from the dummy to itself.

## One comparison with all bias trees charged

Compare a marginal $p$ with $`z\in[0,1/2]`$, requiring the right sign only when $`|p-z|\ge\tau`$. A rooted child multiplies its parent's occupied-to-vacant ratio by its vacancy. Direct all attachments from child to parent. Use the inverse-interval idea of the [earlier two-route tuner](../experiments/unit_degree_seven_at_a_both_absent_prism_rotation.py) with the following fixed trees.

Approximate the target ratio $1/(23(1-z))$ to error $`\tau/256`$. Double it until it lies in $`[1/3,2/3]`$, saving a leaf for each doubling. For $w$ among $1/2,3/5,2/3,4/5,1$, the images of this interval under $`x\mapsto w/(1+x)`$ are $`[3w/5,3w/4]`$ and cover it. Pick a covering image, take the exact inverse and repeat. Terminate with ratio $1/2$ after $k$ steps where $`(9/16)^k/3\le\tau/256`$. Reassemble in reverse order by adding the previous root as a child of a tree of ratio $w$, then add the saved leaves. Approximate intermediate ratios $y$ stay in $`[1/4,1]`$. With exact child $x$ the error multiplier is at most

```math
\frac{w}{(1+x)(1+y)}\le \frac{2/3}{1+1/4}=\frac{8}{15}<\frac9{16}.
```

This uses only logarithmically many bounded trees. Attach the exposed query vertex as a child. For exact ratio $t=1/(23(1-z))$ the new occupation is $t(1-p)/(1+t(1-p))$. It equals $c=1/24$ at equality, its slope magnitude in $p$ is at least $23/625$, and the ratio approximation costs at most $`\tau/256`$ in occupation. The resulting occupation is therefore at distance at least $`\tau/32`$ from $c$ in the opposite direction on decisive comparisons.

For one layer put 73 disjoint copies under the root of the [rational tree](../experiments/charging_a_uniform_independent_set_count_to_one_silent_prism_rotation.py) of odds $`b=24^{73}/23^{74}`$. This fixed tree uses 832 vertices. The decreasing map

```math
f(x)=\frac{b(1-x)^{73}}{1+b(1-x)^{73}}
```

fixes $c$. On $`[c-10^{-4},c+10^{-4}]`$ the slope magnitude exceeds three even with the smallest derivative numerator and largest denominator. Monotonicity keeps points outside this band outside, on alternating sides. Take the least even $h$ with $`3^h\tau/32\ge10^{-4}`$. Eight further layers, rounding both bounds toward the center at grid spacing $`10^{-8}`$, give $`x\le10^{-7}`$ for high $p$ and $`x\ge49/100`$ for low $p$.

Give each endpoint of a fresh edge four children, each with twelve fresh copies of the final tree of graphs. Set $`\alpha=(1-x)^{12}`$. The two endpoint ratios before joining are $`(1+\alpha)^{-4}`$, so the floor probability of joint vacancy is

```math
P=\frac{(1+\alpha)^4}{2+(1+\alpha)^4}.
```

For high $p$ this exceeds $11/18+271/1000$. For low $p$ it is below $11/18-271/1000$. After the thermal and quarter-error allowances the gap from $11/18$ still exceeds $1/50$.

### Accumulated error and explicit input size

For relative accuracy $`0<\epsilon<1`$ and failure probability $`0<\xi<1`$, use $`m=\max(1,n-1)`$ and $`\tau=\epsilon/(8m)`$. Bisect $`[0,1/2]`$ down to width at most $`\tau`$. Even if the answer within the slack band depends on the entire history, the retained interval enlarged by $`\tau`$ on both sides contains $p$ whenever all decisive answers were right. Its midpoint therefore has error at most $`3\tau/2`$. Both vacancies are at least $1/2$, so each log vacancy costs at most $`3\tau`$ in error. Since $`s\mapsto\log(1+\exp(-s))`$ is 1-Lipschitz, the total log error is at most $`3m\tau<\epsilon/2`$, sufficient for relative error $`\epsilon`$.

There are at most $`C=m\,\mathrm{bitlength}(\lfloor4m/\epsilon\rfloor)`$ comparisons. For each one compare the mean of $`1250\,\mathrm{bitlength}(\lfloor C/\xi\rfloor)`$ fresh complemented XOR samples with $11/18$. Given the history, the bounded independent trial bound gives error at most $`\exp(-\mathrm{shots}/1250)\le\xi/C`$ for any decisive query. A union bound suffices. Dyadic bisection and the fixed rational fractional-linear inverses have polynomial bit cost.

Let $`s_0`$ count the component and tuning tree. The graph sizes before and after the terminal construction obey

```math
s_{i+1}=832+73s_i,\qquad M=10+96s_{h+8}
=O\left((n+\log(1/\tau))\tau^{-\log_3 73}\right).
```

The ten vertices include the edge and its eight children. The compiler uses at most $2M+2$ Latin cells. Usual padding has linearly many free spins in that size and quadratically many registered pivots, each contributing 570 or 750 clauses. The exponent below four concerns the copy factor alone. No compressed access to an oracle is used.

## Reproduction and limits

Run the [independent checker](../experiments/check_saturated_graphs_and_the_silent_prism_comparison_budget.py) with Python assertions enabled. The [reduction](../experiments/probing_only_proper_induced_graphs_at_the_silent_prism_rotation.py) accepts a physical sampler callback on explicit programs. The following results use exact subsets and rational intervals.

* All 205 admitted atlas graphs through six vertices passed the induced schedule. Five controls at $`\epsilon=1/16`$ gave 286 decisive and 66 ambiguous bisection states. Both allowed branches of every ambiguity were propagated to the extremal final counts. Both extreme conventions passed the earlier and current counting interfaces. There were 50 signed endpoint checks and 513 dyadic tuning targets.
* For the first query of the six-vertex example, $z=1/4$, $`\tau=1/640`$, the five-vertex component plus 58 tuning vertices gives $`s_0=63`$ and ten layers. The explicit count is 30,759,540,605,131,596,612,010 vertices. The earlier probe at the same pivot, slack and local cap with margin $1/36$ costs 107,330,852,961,510,669,473,636,534,976,522 vertices. Both diagnostic expansions rejected the million-vertex cap.
* The first full layer was built. Its 5,431 vertices, 5,722 edges and 10,864 cells gave 97,776 exchanged triples. Two separate terminal tests substituted occupations $1/2$ and $`1/(1+2^{24})`$, giving respectively 106 and 2,410 vertices, 214 and 4,822 cells, and 1,926 and 43,398 triples. Each recovered graph and silent mark passed both empty and occupied endpoint round trips. The 106-vertex case also checked the service ordering and inversion. These are logical constructions. Only the parent has the cited original signed-file replay. No full-size query or hypothetical sampler was run.
* The [Lean checks](../lean/SilentRotationComparisonBudget.lean) run with Lean 4.19.0, `--trust=0 -DwarningAsError=true`. The path degree identities and exposed slot use `propext` and `Quot.sound`, the integer telescoping uses `propext`, and the four cleared field, slope, iteration and terminal comparisons have no axioms. Graph assembly, error propagation and the oracle reduction remain mathematical arguments.

The approximation problem on the entire orientation class stays open. This verification gives no unconditional decision algorithm or separation.
