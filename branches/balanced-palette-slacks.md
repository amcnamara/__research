# What linear reweighting and syndrome conditioning can recover on the coloring residual

Take the projected active graph encoding of the marked three-coloring source. Keep its one-hot vertex rows and the three proper edge-color rows per graph edge, each with its private slack. Color names are free. Choose any read-two subset of the rows after inspecting the full graph. The palette vertex $B$ has even degree $D$, linear in this reduction. Every active YES has the following bound on the fraction of fully satisfying words in a reweighted proposal.

* Impose all the retained rows. One can additionally impose every omitted row away from the palette hub exactly.
* On the omitted rows require the correct total load. Even the separate correct total for each of the three colors of the omitted hub rows can be imposed.
* Condition on $k$ binary linear tests of the omitted row parity defects taking their values at zero defect. Give every surviving word positive weight $`\exp(\theta\cdot r)`$, where $r$ is the real vector of omitted loads minus one and $`\theta`$ is an arbitrary instance-dependent real vector.

The resulting valid-word probability is at most $`\min(1,2^{k+4-D})`$. This holds for every such selection, tests and tilt. It also applies to mixtures of the resulting laws. More generally replace $k$ by the total multilinear degree of binary polynomial tests **of the parity defects**. The result bounds positive sampling weights and shows a short hash cannot isolate zero on this slice. Choosing a word by a different method, including optimizing it after further existential projections, remains possible. [Marked construction and simultaneous matching marginals](common-matching-marginals.md) · [Scalar coefficient and syndrome isolation](parity-rank-of-omitted-clauses.md)

## Paired colorings with opposite real errors

In any proper coloring the neighbors of $B$ consist of the other two palette vertices and complementary literal pairs. Exactly $D/2$ have each of the two colors different from that of $B$. Associate to this coloring its twin by globally interchanging just those two other color names. This is a fixed-point-free involution on the fully valid words. Each coloring uniquely determines all edge slacks in the projected representation.

For either non-hub color $c$, the $D$ hub slack bits of that color have $D/2$ zeros and $D/2$ ones, and they all reverse at the twin. At most two of the $D$ edge-color rows can be retained since they read the same hub color site. Among the omitted rows list the zero and the one slack positions separately in increasing order and zip the two lists up to the shorter length. Reversing all slacks gives the same unordered pairs. Taking both colors supplies $`d\ge D-4`$ disjoint pairs, entirely within colors. For any subset of these pairs flip both bits in each pair at the original and at the twin. All unmentioned rows remain exact, every imposed total stays correct, the two real residuals are opposites, and their binary parity defects are identical. The words in the cubes are distinct because the vertex colors can still be read.

The binary syndrome on each cube is linear in its $d$ switches. The tests select a kernel of size at least $`2^{\max(0,d-k)}`$. For binary polynomials instead, the indicator that all tests agree with their values at zero is a nonzero Boolean polynomial of degree at most the degree sum. It is one at the zero switch. A polynomial of degree at most $k$ which is nonzero on $d$ bits has at least $`2^{d-k}`$ ones when $`k\le d`$: outside the variables of any highest-degree monomial, each fixing leaves that monomial present. The same switches pass for both twins because their binary syndrome is identical. On any passing switch, the two positive weights sum to $`e^a+e^{-a}\ge2`$. Summing within a twin pair and then over all true words proves the bound, since every original true word has weight one. If only the linear hash is used, even before assigning weights each true coloring has at least $`2^{d-k}-1`$ false completions sharing its hash and load totals when $`k\lt d`$. [Native polynomial filtering and its scope](native-defect-sketches.md)

The full statement keeps the reference law uniform on surviving words before tilting by their residuals. A raw site bias encoding one named coloring would change the relative weights of the true twins. Pinning actual palette names and eliminating their incident tests also removes the geometry used in the pairing. In that gauge all $B$-incident slacks are uniquely recovered from the literal colors.

## Exact elimination with a nonlinear energy

Give each edge-color row of the projected system weight $`\lambda^{(x+y+z-1)^2}`$ for $`0<\lambda\le1`$, enforcing one color at each vertex. Summing its private slack gives $`1+\lambda`$ for endpoint bit sum zero or one, and $`\lambda+\lambda^4`$ for endpoint bit sum two. Thus after summing all slacks on a graph edge the multiplier is $`(1+\lambda)^3`$ times $`t^{[c_u=c_v]}`$, with
```math
                 t=\frac{\lambda+\lambda^4}{1+\lambda}
                   =\lambda(1-\lambda+\lambda^2).
```
This is exactly the antiferromagnetic three-state Potts law on the given coloring graph. Each slack can be regenerated independently by normalizing its two weights at the actual endpoints. At zero temperature the minimizing choice $z=(1-x)(1-y)$ makes the total excess load the number of monochromatic edges. This elimination handles every coloring, including those which can never extend to an exact word.

The three private vertices of each NAE triangle can next be summed at arbitrary fixed neighboring colors. Sum $t^j$ over their 27 choices, where $j$ counts monochromatic edges on the three internal and the three incident literal edges. The coefficient rows from degree zero through six are
```
all three literals equal       0  12   6   8  0  0  1
exactly two literals equal     2   7  11   4  2  1  0
three different literals       2   9   6   7  3  0  0
```
These tables remove all the private triangles from the full color law, and their 27 conditional weights restore actual triangle colors. In the sector where the palette is proper and literal pairs have opposite truth colors, only the first two rows occur. Writing their polynomials as $`P_{\rm same}`$ and $`P_{\rm mixed}`$ gives
```math
          P_{\rm mixed}(t)-P_{\rm same}(t)
                =(1-t)^3(2+t)(1+t^2).
```
Thus each failed Boolean NAE clause has the same effective activity $`P_{\rm same}/P_{\rm mixed}`$, and the contrast vanishes cubically near $t=1$. If internal triangle edges are imposed exactly, summation over the six permutations instead gives $6t$ on a failure and $2(1+t+t^2)$ otherwise. Conditional on the neighboring Boolean sites both descriptions have exact constant-size samplers. The joint law on those Boolean sites is still required. The algebra identifies a way to sum the private defects even though simultaneous linear reweighting and short syndrome conditioning fail.

The checks used 24 rational reweightings on degree-eight hubs, 1,664 surviving pairs of opposite weights, and all 320 binary two-bit hashes on three or four switches. Direct enumeration also verified the full three-color local tables, the proper-triangle sector, and the edge-slack ratio. [Exact control](../experiments/balanced_slack_filters.py)
