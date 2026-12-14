# Every marker on one prism triangle with four closed contacts

Family 947. Flexible choice 19bfa7f9, December 13 UTC.

**All-mark result.** On the [numbered three-cycle input](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md), grant the [paired triangle image](one-exceptional-triangle-at-the-degree-six-prism-marker.md) with exactly one triangle having no fixed opposite request. After disabling closed orbits with self-conflicts and collapsing parallel conflicts, require maximum degree six. Assume the open paths together touch at most four distinct surviving closed orbits. Then **every** labelled marker admits a classical polynomial-time draw of the two named bits with total variation below $0.2495$ in the calibrated thermal law. The new bound for a joint vacancy at two closed endpoints is below $0.2493$.

Thus four contacts suffice for arbitrary taps, while the [five-root construction](one-exceptional-triangle-at-the-degree-six-prism-marker.md#decision) at boundary activation makes a uniform quantum quarter sampler on the five-contact class equivalent to $`\mathrm{NP}\subseteq\mathrm{BQP}`$. Under the external premise $`\mathrm{P}=\mathrm{BQP}`$ the latter sampler would imply $`\mathrm{P}=\mathrm{NP}`$. There is no assumption here that the sampler exists at five. This comparison concerns the linear service image, two observed output names and fixed tolerance. Full draws, the more restrictive guarded image and the project objectives remain separate.

## Dispatch from the received labels

The [algorithm](../experiments/two_closed_orbits_beside_four_prism_contacts.py) takes the receiver's labelled triples and marker. Its `draw_numbered` entry accepts the ordinary numbered print, pins, observations and tap. Grant the signed receiver, including the calibrated shore, common factor, sign and temperature. The [paired decoder](../experiments/fixed_pairs_and_cycle_routed_singletons_in_the_measured_prism.py) translates a label on either shore to a tied source $u$ and a mode. Write $y,z$ for the target pair of $u$.

* If $u$ is active, the mode is 2. One of $y,z$ must be active.
* At an inactive $u$, one target active gives mode 0. No active target gives mode 1. Two active targets are forbidden.

The [geometry](../experiments/pricing_open_implication_paths_at_a_numbered_prism_marker.py) recovers the exceptional boundary, the up to three paths and their returns, the closed successor orbits and every exclusion. A legal key fixes the exceptional setting and the suffixes of the paths. The remaining choices are the independent sets of $`G-F_i`$, where $G$ is the simple closed graph and $`F_i`$ consists of orbits forbidden by key $i$. The all-off key is always present. Each independent set gives one labelled selection for that key.

The following cases exhaust the translated marks.

1. At a source in an open path or on the exceptional boundary the targets are a fixed flag and the next path position, or an exceptional pair. Those modes are decided by the key. Use the [path rule](cancelling-four-prism-vacancies-at-one-exceptional-triangle.md).
2. At a closed source the successor is in its own orbit. The other target is fixed off. An active orbit gives mode 2 and an inactive orbit gives mode 1. This needs at most the solo rule below.
3. At a fixed source the targets are the two moving positions of its ordinary triangle. When both are determined by the key or disabled, use the path rule. With a path and a surviving orbit use the [mixed rule](reading-a-path-and-a-closed-orbit-at-the-same-prism-marker.md). With two closed positions use the surviving endpoints. A repeated orbit here is disabled. Two surviving endpoints are distinct and adjacent. Mode 1 asks simultaneous vacancy and mode 0 asks its complement.
4. An impossible mode is constant, as are any remaining cases in which all relevant orbits are disabled.

The previous path test detects a differing answer on the same key and declines in the new cases. The mixed rule requires an open position. The [weighted two-route rule](covering-degree-six-weighted-rotation-odds-at-the-two-name-prism-marker.md) handles a single graph, whereas the suffixes can change the graph and the weights together.

## Count once at the common vacancy

Let $E$ consist of the one or two live endpoints. Take only the parser rows with all marked orbits off. This reads every legal key once, since the empty closed set works and the key determines the other probe states. Write

```math
 b_i=Z(G-(F_i\cup E)),\qquad
 q_{i,v}=
 \begin{cases}
  0 & v\in F_i,\\[0pt]
  \text{occupation odds at }v\text{ in }G-(F_i\cup(E\setminus\{v\})) & v\notin F_i .
 \end{cases}
```

Here $Z$ counts independent sets. With two marked orbits, exclusion makes their occupied cases disjoint. Thus for either size the probability of vacancy is

```math
 P=\frac{1}{1+\sum_i p_i\sum_{v\in E}q_{i,v}},
 \qquad p_i=\frac{b_i}{\sum_j b_j}.
```

A repeated forbidden set $`F_i`$ gets its full key multiplicity. In particular a forced endpoint has zero odds for that key and the other endpoint still receives that key's share.

Let $C$ be all surviving contacts outside $E$, $`h=|C|\le4`$, and normalize every mass by the **same geometric mean**

```math
 M=\sqrt{Z(G-E)Z(G-(E\cup C))}.
```

Compute intervals for $`b_i/M`$ by multiplying its two ordinary partition ratios to the two references and taking a square root. After common deletions cancel, the first ratio uses $`|F_i\setminus E|`$ vacancies and the second uses exactly the remaining $`h-|F_i\setminus E|`$. Use the [depth-thirteen ordered ratios](one-inactive-distribution-at-five-closed-prism-contacts.md#the-two-bounds-needed-at-any-one-vertex) with factor $R=1.6522$. Each weight interval has high-to-low factor at most $`R^{h/2}`$ before rounding.

All vacancy endpoints lie in $`[1/2,1]`$. Hence the unrounded square roots lie in $`[1/4,4]`$. Round outwards to multiples of $`2^{-18}`$ by integer square root. Multiplicities can be restored afterwards. If every ratio to the first reference is exact, simply use those exact weights. For any two choices of normalized weights $`p_i,r_i`$ in the resulting box, the spread of $`t_i=p_i/r_i`$ is bounded by

```math
 \frac{\max t_i}{\min t_i}
 \le R^h\left(\frac{2^{18}+4}{2^{18}-4}\right)^2
 < K,\qquad
 K=\begin{cases}31/4 & h=4,\\14/3 & h\le3.\end{cases}
```

Indeed the ratio of the normalizing sums is common to every $`t_i`$. Using just one reference without exactness can cost the square of the desired factor.

## Two-endpoint inequality

Set $L=0.063$, $U=0.738$, $A=(9/4)^2$ and $`\delta=0.461`$. With both endpoints live, each endpoint has lost its neighbor before its occupancy odds are computed. In every key where it is unforced the interval $`[x,y]`$ for its odds satisfies

```math
 \frac1{32}\le x\le y\le 1,\qquad
 y L\le x U,\qquad (1+y)(1+L)\le(1+x)(1+U).
```

Use [Weitz, Lemma 4.2 and the project power proof](covering-degree-six-weighted-rotation-odds-at-the-two-name-prism-marker.md#sharp-continuous-bound). Truncate the ordered recursion with at most five children per vertex. For depth sixteen the regular endpoints $a,b$ from sixteen iterations of $`(a,b)\leftarrow((1+b)^{-5},(1+a)^{-5})`$ starting at $(1/32,1)$ are approximately $0.063108,0.737733$. The unrounded bounds hold with $a,b$ in place of $L,U$. The lower bound $1/32$ follows directly from five vacancy factors, each at least a half.

Here is the rounding check in `certificate`. With regular endpoints rounded outwards to $`a_-,b_+`$ use $`e=10^{-24}\sum_{i=0}^{16}5^i`$. Each product derivative in a child argument has absolute value at most one. Hence the error per endpoint is at most $e$. Set $`f=b_+/a_-`$ and $`g=(1+b_+)/(1+a_-)`$. The checks $`U/L-f\ge32e(1+f)`$ and $`(1+U)/(1+L)-g\ge e(1+g)`$ absorb both rounded errors, after clipping the lower endpoint to $1/32$. One can stop earlier when the resulting interval already meets these tests on $x,y$.

With $h=4$ neither endpoint is touched, so these bounds apply in every key. With $`h\le3`$ admit also the point $(0,0)$ for a forced absence. Each endpoint's new mean obeys

```math
 \sum_i r_i y_i\ \le\ A\sum_i p_i x_i+\delta .
```

Here is the finite proof. Let $`s=\min t_i`$, so $`s\le1\le Ks`$. For any positive $z$ the largest $y-Azx$ in the interval region occurs at one of the corners

```math
 \left(\frac1{32},\frac{U}{32L}\right),\quad
 (L,U),\quad \left(\frac{2(1+L)}{1+U}-1,1\right),
```

or the origin when admitted. These are the left ends and bends of the upper boundary. Test all ordered pairs of admitted corners $(x,u),(y,v)$ for the inequality

```math
 (Ks-1)(u-Asx)+(1-s)(v-AKsy)\ \le\ (K-1)s\delta .
```

The coefficients on both evaluations are nonnegative, so these tests permit arbitrary points of the region on each side.

Each corner satisfies $`u-Ax\le\delta`$. For $`x\le y`$ multiply the diagonal inequalities by $Ks-1$ and $1-s$. The additional slack is $`A(Ks-1)(1-s)(y-x)\ge0`$.

For $`x>y`$ the right side less the left is $a s^2+b s+c$, where

```math
 a=AK(x-y),\qquad b=(K-1)\delta-Ku+v-Ax+AKy,\qquad c=u-v.
```

All nine strict-order tests across the two choices of $K$ have $`a>0`$ and $`b^2\le4ac`$, checked as rational inequalities.

To pass from pairs to sums, take the maximum at $s$ and the maximum at $Ks$, possibly on different keys. Their two coefficients in the inequality are the sums of $`Ksr_i-p_i`$ and $`p_i-sr_i`$. Use those nonnegative weights with the two evaluations at each key. Their contribution is exactly

```math
 (Ksr_i-p_i)(y_i-Asx_i)+(p_i-sr_i)(y_i-AKsx_i)
 =(K-1)s(r_i y_i-Ap_i x_i).
```

Sum and divide by $(K-1)s$ to obtain the asserted bound. No agreement of the extreme root configurations between the two endpoints is required.

## Return probabilities and complexity

For a single endpoint its unforced odds lie in $`[1/64,1]`$, since at most six neighbors remain. Every $`t_i\ge1/K\ge4/31`$. Thus for unforced odds $`y_i\le 4t_i x_i+123/124`$. This holds for the forced zero too. Averaging gives the single-end comparison.

At each key add the lower odds for the endpoints. Use the [sorted prefix calculation](one-inactive-distribution-at-five-closed-prism-contacts.md#scale-by-active-mass-and-keep-the-same-inactive-weights) with constant term zero to minimize one plus the weighted mean of these sums. Use the upper odds to maximize. Both ends use all the keys with the same weight interval at a key in every term, including forced zeros. Let $a,c$ be the minimizing and maximizing denominators. By the respective comparisons and the [spaced reciprocal inequality](../lean/SpacedPrismFlags.lean),

| Live endpoints | Comparison | Bound on $1/a-1/c$ | Final total variation below |
| --- | --- | --- | --- |
| Two | $`c-1\le A(a-1)+2\delta`$ | $`(9/4-1)^2/(A-1-2\delta)`$ | 0.2493 |
| One | $`c-1\le4(a-1)+123/124`$ | $1/(3-123/124)$ | 0.2495 |

The floor vacancy interval is $`[1/c,1/a]`$. Apply the mode's complement if necessary, then the original labelled orientation. As in [the four-contact calculation](cancelling-four-prism-vacancies-at-one-exceptional-triangle.md), take $b=12$ times the cell count plus twelve. The common positive lift factor cancels. The receiver checks $`q<2^{-N-b}`$ at $N$ bundles, so the all-off floor witness bounds the thermal error by $`2^{-b}`$. The dyadic midpoint has rounding error at most $`2^{-b}`$. The first output bit is independently fair within each XOR sector. Thus half the interval width plus $2/4096$ suffices. The path and mixed guarantees are below $0.24923$ and $0.24519$, respectively.

At $n$ flags the scan takes up to four boundary choices, three suffix lengths and $O(n)$ contact tests per key. After grouping there are at most sixteen forbidden sets. Local trees are bounded by depth thirteen for the ratios and sixteen for the odds. This is a polynomial bound with large constants. A full depth-sixteen five-child tree alone has $`\sum_{i=0}^{16}5^i`$ vertices. All rounded products have bounded bit length. Multiplicities cost $`O(\log(n+1))`$ bits, the orientation and midpoint calculation has polynomial bit complexity, and $b+1$ fair bits suffice. Malformed contacts are rejected by the geometric tests. This guarantee is conditional on the stated received image.

## Signed tests and scope

[The census](../experiments/check_every_marker_at_four_prism_contacts.py) runs the actual labelled entry for each marker, then compares the answer with the [exact cut and forest counter](counting-switch-positions-by-their-first-tight-prism-bounds.md). The old two 486-label files have no edge between distinct closed orbits. The remaining 240 refused positions there need the single-orbit rule. Adding an actual edge yields 54 two-end tests in the new pair of files. Counts below are **per file**, with one transposition and one three-cycle of boundary returns for each size.

| Labels | Path rule | Mixed | Solo | Two closed |
| ---: | ---: | ---: | ---: | ---: |
| 486 | 294 | 72 | 120 | 0 |
| 540 | 279 | 54 | 180 | 27 |

All 2,052 labelled intervals covered the exact probability. Both previous readers declined every case in the last two columns. The test also covers a disabled self-conflict and a live endpoint meeting a disabled one.

At edge 01 let both endpoints meet vertex 2, or instead let 0 meet 2 and 1 meet 3. The remaining vertices in the following path lists are isolated. For each placement and both label signs, the three exact masses in order are both vacant, 0 active, 1 active.

| Path orders $X,Y,W$ | Shared neighbor | Private neighbors |
| --- | --- | --- |
| 2345, 23, 452 | 31, 23, 23 | 31, 23, 23 |
| 2345, 34, 542 | 29, 19, 19 | 29, 19, 21 |
| 2301, 31, 012 | 13, 5, 2 | 13, 5, 2 |
| 230, 03, 032 | 13, 2, 10 | 13, 2, 11 |

Direct independent-set enumeration also checked 1,380 edge and weight cases on graphs through six vertices. On a strip of 64 six-cliques, the two ends of a central bridge each have degree six. Four other vertices are touched. The recovered cut to forests has size 256. A two-state transfer with the strip supplied gives $`0.7336928179\ldots`$, within $`[0.677216,0.915897]`$ on 55,674 labels. This input required only depth two in both recursions.

[The two measured cases](../experiments/check_the_two_prism_names_on_an_edge_between_closed_orbits.py) use decoded carriers, 184,756 bundles and 583,274 shuffled observations each. Use private neighbors and path orders 23, 1, 023. Nine keys include a key forcing both endpoints. The three ground masses are 16, 9 and 6 up to the common lift. The two labelled count pairs at taps $(295409,295410)$ and $(293399,293400)$ are $(16,15)$ and $(15,16)$. Both physical XOR probabilities are $15/31$ at the floor. The rounded coin gives approximately $0.52903226$, with an error certificate below $0.045162$. Conditional exact selections from both sectors passed all signed measurements, the actual floor and the original tap. The entry through printed clauses reuses earlier decoding. These controls begin after that decoding and do not regenerate all microscopic clauses.

[TwoClosedPrismOrbits.lean](../lean/TwoClosedPrismOrbits.lean) checks the ordered corner and quadratic cases, passage from pair tests to the mean, and both final widths. Compile [SpacedPrismFlags.lean](../lean/SpacedPrismFlags.lean) to a fresh directory on `LEAN_PATH`, then run Lean on the new file under `lake env` from `../math`, each with `--trust=0 -DwarningAsError=true`. Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The five declarations `pair`, `ordered`, `mixture`, `width` and `single` use `propext`, `Classical.choice` and `Quot.sound`. The finite rational tests in `certificate`, Weitz enclosure, geometric mean normalization, label interpretation and heat comparison remain external to the declarations.
