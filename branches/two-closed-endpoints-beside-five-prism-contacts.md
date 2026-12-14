# Two closed endpoints beside five prism contacts

Family 947. December 13 UTC. [Sampler](../experiments/two_closed_endpoints_beside_five_prism_contacts.py) · [Checks](../experiments/check_the_two_unit_layers_at_five_prism_contacts.py) · [Signed names](../experiments/check_two_named_endpoints_and_five_prism_contacts.py)

## Result

Use the [numbered three-cycle prism](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) and the [paired triangle representation](one-exceptional-triangle-at-the-degree-six-prism-marker.md), with exactly one exceptional triangle. Disable closed orbits that conflict with themselves and collapse parallel exclusions. Assume maximum degree six in the resulting simple graph. The paths together may touch **five distinct surviving closed orbits** any number of times. At an ordinary fixed flag whose two moving targets lie on distinct surviving closed orbits, the two exposed physical names have a classical polynomial sampler within total variation **0.2497** at the calibrated temperature. This includes either occurrence reading simultaneous vacancy or its complement, with either inversion.

This extends the [four-contact rule](every-marker-on-one-prism-triangle-with-four-closed-contacts.md) at this location. The [mixed rule](one-inactive-distribution-at-five-closed-prism-contacts.md) needs a path at the mark. The [five-root counting comparison](one-exceptional-triangle-at-the-degree-six-prism-marker.md#exact-marker-identity) reads boundary activation. The [six-contact comparison](a-passive-star-at-a-six-contact-prism-marker.md) reads a path and a closed orbit together. The marker location matters even on the same set of permitted paths. This result makes no claim about general labels at five, six-contact closed pairs, high precision or full output. Both project objectives remain open.

## A single measure for the two adjacent endpoints

Grant the [geometric decomposition and the vacancy normalizer](every-marker-on-one-prism-triangle-with-four-closed-contacts.md#count-once-at-the-common-vacancy). In the surviving closed graph $G$ let $`E=\{v,w\}`$ be the two targets. Their common ordinary triangle makes them adjacent. A legal key is the exceptional choice and all suffix lengths. Let $`F_i`$ consist of the surviving closed orbits forbidden by key $i$, and $C$ be the surviving orbits touched by any path. Thus $`F_i\subseteq C`$ and $`|C|\le5`$. The number of independent sets on a graph $H$ is $Z(H)$.

Set $`b_i=Z(G-(F_i\cup E))`$. This is positive for every legal key. Compute $`q_{i,v}`$ as zero when $`v\in F_i`$. Otherwise it is the occupied to vacant odds at $v$ in $`G-(F_i\cup\{w\})`$. Use the corresponding rule at $w$. Exclusion makes the occupied cases disjoint. The total number of labelled selections at $i$ is $`b_i(1+q_{i,v}+q_{i,w})`$. Each selection has the same number of service completions and physical lifts. The floor probability of simultaneous vacancy is

```math
 P=\left(1+\frac{\sum_i b_i(q_{i,v}+q_{i,w})}{\sum_i b_i}\right)^{-1}.
```

Enumerate with both targets vacant to include each key once. The empty residual independent set always works. When two keys have the same $`F_i`$ their multiplicities add, including keys that force only one of the two vacancies.

Let $`h=|C\setminus E|`$. Use the same reference $`M=\sqrt{Z(G-E)Z(G-(C\cup E))}`$ for every key. The first ratio below uses $`|F_i\setminus E|`$ ordered vacancies. The second uses the remaining $`h-|F_i\setminus E|`$.

```math
 \frac{b_i}M=\sqrt{\frac{b_i}{Z(G-E)}
                  \Big/\frac{Z(G-(C\cup E))}{b_i}}.
```

Use the [depth-thirteen vacancy bound](one-inactive-distribution-at-five-closed-prism-contacts.md#the-two-bounds-needed-at-any-one-vertex) with factor $R=1.6522$ on every deletion. Intervals for a single $`b_i/M`$ have spread at most $`R^{h/2}`$ before rounding, and both ends lie between $1/8$ and $8$ by the crude unit vacancy interval $`[1/2,1]`$ and $`h\le5`$. Round the square root outwards by integer square root at grid $`D=2^{18}`$. If the first ratios are all exact, use them without the second reference. For any two normalized choices $`p_i,r_i`$ from the weight intervals, including multiplicities, $`t_i=p_i/r_i`$ satisfies

```math
 \frac{\max_i t_i}{\min_i t_i}\le R^h\left(\frac{D+8}{D-8}\right)^2\lt K,\qquad
 K=\begin{cases}
 23/5&h\le3,\\[0pt]
 15/2&h=4,\\[0pt]
 62/5&h=5 .
 \end{cases}
```

This uses cancellation of the common normalization on each side of the spread.

## Where the previous estimate fails

For either unforced endpoint there are at most five remaining neighbors. Grant the old [ordered tree estimator](every-marker-on-one-prism-triangle-with-four-closed-contacts.md#two-endpoint-inequality), using the regular comparison of [Weitz, Lemma 4.2](https://www.drorweitz.com/ac/pubs/ind_from_tree.pdf#page=12) and the [power argument](covering-degree-six-weighted-rotation-odds-at-the-two-name-prism-marker.md#sharp-continuous-bound). Its endpoints $l,u$ obey

```math
 \frac1{32}\le l\le u\le1,\qquad u\le Sl,\qquad 1+u\le Q(1+l),\qquad
 L=0.063,\quad U=0.738,\quad S=\frac UL=\frac{82}7,\quad Q=\frac{1+U}{1+L}.
```

A test with just two keys shows why these bounds alone are insufficient. Use high key mass $r$ for the upper odds, and $p=r/(r+R^h(1-r))$ for the lower odds. The remaining mass goes to the low key. The two density ratios have spread $R^h$. The table gives aggregate lower and upper odds for each key and the resulting difference in vacancy estimates.

| $h$ | $r$ | High key | Low key | Difference |
| ---: | ---: | --- | --- | ---: |
| 4 | 0.886 | $(2L,2U)$ | $(1/32,S/32)$ | 0.500622 |
| 5 | 0.691 | $(2(2/Q-1),2)$ | $(1/16,S/16)$ | 0.508241 |

At four outside contacts the low key has one forced endpoint. At five outside contacts neither endpoint is forced. These are counterexamples to an inference from the **relaxed bounds**. Realization by a graph is unnecessary for that conclusion.

## The two extra unit layers

We can enforce two further inequalities at each unforced endpoint.

```math
 u\le \tfrac45 l+\tfrac{71}{100},\qquad u\le224 l^2 .
```

Use the old interval if it already passes both. Otherwise expand two more levels, intersecting with the old interval at each level. Use the old estimator at grandchildren. Every recursive call removes its parent and earlier siblings, so the five-child cap and the input bounds above are valid at all three levels. Each real vertex has unit activity. Pad with missing children having odds zero.

Here is the product argument. Let $`x_i,y_i`$ be the child lower and upper odds, $`p_i=1/(1+y_i)`$ and $`q_i=1/(1+x_i)`$ the corresponding vacancy bounds in increasing order. In this paragraph only, the indices run over five children. Then

```math
 \frac{q_i}{p_i}+(S-1)q_i\le S
```

by $`y_i\le S x_i`$. Write $w,z$ for the arithmetic means of $`q_i`$ and $`q_i/p_i`$ respectively. For the uncut parent interval $`l=\prod_i p_i`$ and $`u=\prod_i q_i`$, AM-GM gives

```math
 z+(S-1)w\le S,\qquad u\le w^5,\qquad u\le l z^5.
```

1. Set $`t=l^{1/5}`$. Both $w$ and $tz$ are at least $`u^{1/5}`$. Their weighted mean with weights $(S-1)t,1$ is at most $St/(1+(S-1)t)$. Hence

```math
 u\le\left(\frac{St}{1+(S-1)t}\right)^5\le \tfrac45 t^5+\tfrac{71}{100}.
```

2. Set $`t=u^{1/5}`$. Then $`w\ge t`$ gives $`t^5\le l(S-(S-1)t)^5`$. Therefore

```math
 (1+u)^2=(1+t^5)^2
 \le \tfrac{59}{20}\left(1+\left(\frac{t}{S-(S-1)t}\right)^5\right)
 \le \tfrac{59}{20}(1+l).
```

Use the second comparison on the children of the marked endpoint. It remains true after intersection and for an empty child. Multiplying five factors gives the second extra inequality there since $`(59/20)^5<224`$. Use the first comparison directly at the marked endpoint. Both survive intersection because larger lower odds and smaller upper odds only help.

There are two independent certificates for the scalar comparisons on $`0\le t\le1`$. In `certificate` divide the unit interval into 512 equal closed tiles. In each displayed comparison test the increasing left side at the right edge and the increasing right side at the left edge. This suffices by monotonicity, with exact fractions. The [polynomial certificate](../lean/UnitPrismPowerCaps.lean) instead clears denominators and writes $t=n/d$. For the first comparison the homogeneous difference is

```math
 (80n^5+71d^5)(7d+75n)^5-100d^5(82n)^5.
```

Substitute $(n,d)=(5b,8(a+b))$ or $(5a+8b,8(a+b))$ for nonnegative $a,b$. For the second comparison the homogeneous difference is

```math
 59\big((82d-75n)^5+(7n)^5\big)d^{10}
 -20(d^5+n^5)^2(82d-75n)^5.
```

Use $(n,d)=(9b,10(a+b))$ or $(9a+10b,10(a+b))$. Each pair covers the entire interval by splitting at $5/8$ and $9/10$ respectively. All four expansions have nonnegative coefficients.

## Passing to shared weights

On $`[1/32,S/224]`$ bound the convex quadratic by its secant. Then use $Sl$ up to $L$, followed by $Q(1+l)-1$, then $4l/5+71/100$, then $1$. These bounds suffice for an upper estimate. Thus the maximum of $u-z l$ for any $`z>0`$ is bounded above by the maximum taken over these five points.

```math
 \left(\tfrac1{32},\tfrac7{32}\right),\space
 \left(\tfrac S{224},\tfrac{S^2}{224}\right),\space
 (L,U),\space
 \left(\tfrac{1139}{12680},\tfrac{4957}{6340}\right),\space
 \left(\tfrac{29}{80},1\right).
```

For a key, sum the lower odds at the two endpoints as $x$, and the upper odds as $y$. To bound $y-zx$, the same maximizing point works for each unforced endpoint. Therefore take the doubled list, with these additions before discarding points below the upper convex chain.

* When $h=5$ neither endpoint can be forced. Use only the doubled list.
* When $h=4$ one endpoint may be forced off. Include the original five points to represent just one unforced endpoint.
* When $`h\le3`$ allow zero as well as both live. Half the sum of zero and a doubled point already covers the single-live case.

Let $A=(11/5)^2$ and $B=19/20$. We use the [finite comparison of normalized mixtures](every-marker-on-one-prism-triangle-with-four-closed-contacts.md#two-endpoint-inequality) on **aggregated** corners, with the same distributions $p,r$ for both endpoints. It gives

```math
 \sum_i r_i y_i\le A\sum_i p_i x_i+B.
```

Here are the tests that imply this. Set $`s=\min_i p_i/r_i`$, so $`s\le1\le Ks`$. For any two aggregated corners $(x,u),(y,v)$ require

```math
 (Ks-1)(u-Asx)+(1-s)(v-AKsy)\le (K-1)sB .
```

For $`x\le y`$ the diagonal checks $`u-Ax\le B`$ and $`v-Ay\le B`$ suffice. For $`x>y`$ the right side minus the left is

```math
 A K(x-y)s^2+(B(K-1)-Ku+v-Ax+AKy)s+u-v.
```

The leading coefficient and constant are positive. The [checker](../experiments/two_closed_endpoints_beside_five_prism_contacts.py) verifies a nonpositive discriminant or a nonnegative middle coefficient. For $`h\le3,4,5`$ respectively the upper chains have $4,5,5$ points. Of the 26 strictly ordered pairs, 25 pass by discriminant. The other pair has positive middle coefficient. The corresponding [Lean mixture lemma](../lean/TwoClosedPrismOrbits.lean) uses the two nonnegative weights $`Ksr_i-p_i`$ and $`p_i-sr_i`$ at each key. Their totals are the two coefficients of the tested corner values. Summing and dividing by $(K-1)s$ proves the claimed estimate.

Use the [sorted weight optimization](one-inactive-distribution-at-five-closed-prism-contacts.md#scale-by-active-mass-and-keep-the-same-inactive-weights) with zero constant numerator to minimize one plus the lower mean and maximize one plus the upper mean. For the resulting $a,c$ we have $`1\le a\le c`$ and $`c-1\le A(a-1)+B`$. The [reciprocal inequality](../lean/SpacedPrismFlags.lean) gives

```math
 \frac1a-\frac1c\le\frac{(11/5-1)^2}{A-1-B}=\frac{144}{289}.
```

## Original draw and cost

`draw_numbered` takes the numbered clauses, pins, disjoint comparisons, queried names and random bits. Reuse the [signed receiver](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) and its original weight convention. Its labelled triples, location and inversion suffice after decoding. `FiveClosed` checks the geometric promise and uses the common vacancy interval $`[1/c,1/a]`$. Orient according to label and physical inversion. Round the midpoint down to $b=12k+12$ bits for $k$ Latin cells. Draw the resulting XOR, draw a fresh fair first bit and use the XOR to set the second. Simultaneous complementation is the symmetry giving uniform orientations in each sector. The previous temperature check $`0\lt q<2^{-(N+b)}`$ with $N$ free bundles and the default witness bound the thermal contribution by $`2^{-b}`$. Rounding costs at most as much. Total variation is at most $`72/289+2/4096<0.2497`$.

The work beyond signed decoding is polynomial on all covered inputs. At $n$ flags the four possible boundary states and at most three suffix lengths cost $O((n+1)^3)$ keys and at most linear contact checks per key. There are at most 32 grouped deletion masks. For each the ordered vacancy calls use depth at most thirteen. The unit bounds use the old depth at most sixteen with at most two further levels. This is a large constant, up to a sum of powers of five through level eighteen per endpoint, with a constant multiplier for shorter trials. The two extra levels use exact rational arithmetic on the returned endpoints. The bit lengths of these local products are bounded independently of $n$. The key multiplicities require $`O(\log(n+1))`$ bits, and the signed coin uses $b+1$ fair bits. Rejection of an out-of-scope shape does not entail anything about its true probability.

## Checks and scope

Signed source `c8c3e472`, graph controls `6ac361f9`, independent polynomial inequalities `9f603fd0`. Run `check_the_two_unit_layers_at_five_prism_contacts.py` and `check_two_named_endpoints_and_five_prism_contacts.py` under `experiments/` with NetworkX and NumPy. Both signs went through the actual interval reader. The four-contact dispatcher refused the five-contact cases and the mixed method required a moving position at the mark.

| Labels | Outside contacts | Both vacant | First only | Second only | Vacancy interval, rounded out |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 540 | 4 | 33 | 23 | 22 | [0.36635, 0.42397] |
| 486 | 3 | 24 | 14 | 8 | [0.45449, 0.52199] |
| 648 | 5 | 48 | 30 | 32 | [0.33801, 0.44478] |
| 756 | 4 | 42 | 34 | 13 | [0.40470, 0.48533] |

Direct enumeration in these controls uses the empty setting or one of two full paths together with any suffix of the third. Each allowed closed set is counted separately. The [independent exact cut recurrence](counting-switch-positions-by-their-first-tight-prism-bounds.md) agrees at both label choices. There were 2,541 further comparisons on atlas graphs through order six, with arbitrary multiplicities. On each of the 1,043 nonempty-edge atlas graphs of order seven the checker chose an edge of maximum degree sum and tested all 32 masks on its other five vertices in one weighted distribution. These arbitrary distributions test the formula, with no realization requirement.

**Both extra tests matter to the code.** A doubled tree has 2,700 labels. After deleting the second endpoint the five children at the first have 0, 2, 4, 4, 4 leaves. At the second endpoint there are two leaf neighbors outside the marked edge. At the all-off key the original stopping intervals were approximately $`[0.038524,0.333483]`$ and $`[0.25,0.940312]`$. The first violates the new quadratic estimate. The second violates the line. Refinement gives exactly $8192/24565$ and $1/4$. The run used seven endpoint refinements. The exact ground counts for the singleton label were 456,620 absent and 302,571 present. This exhibits both stopping-rule changes without asserting that the original final midpoint is wrong there.

**Growing grids.** Start with an $n$ by $n$ square grid in row-major order and add both adjacent diagonal steps through an interior vertex. Mark edge $(0,1)$ and put five distinct path contacts on the boundary outside this edge, repeating one of them. The graph has degree six at the middle vertex. Each disjoint two-by-two square needs its own hit in any cut to a forest. In particular at least $`\lfloor n/2\rfloor^2`$ cuts are necessary. The sufficient cuts used by the exact recurrence and the new measurements were as follows.

| Side | Labels | Sufficient cut | Vacancy by row transfer | New interval, rounded out |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 2,646 | 8 | 0.446234 | [0.37471, 0.51858] |
| 6 | 3,726 | 12 | 0.450836 | [0.38155, 0.52549] |
| 9 | 8,262 | 25 | 0.451488 | [0.38249, 0.52563] |
| 12 | 14,742 | 44 | 0.451958 | [0.38249, 0.52563] |
| 20 | 41,526 | 127 | Unevaluated | [0.38249, 0.52563] |

For each key the row computation sums independent predecessor masks, requiring vertical exclusion and both extra diagonal exclusions. Its cost is exponential in side length. The exact orbit method was run through side six. The grid implementation first checks the actual edge index, since the first edge in the generator's enumeration can be vertical. Every side had six endpoint refinements. These are original labelled systems. The old degree-five residual draw also refused them. A large cut alone says nothing about the complexity of unrelated methods.

**Named positions.** For the 540-label input use edges $(0,1),(1,2),(3,4)$ and path lists $(0,3,5),(2),(4,5)$ with mark on the first edge. Only the first endpoint is touched. Seven keys give six distinct masks. On two signed decoded frames, each with 184,756 bundles and 583,274 comparisons, the two ground counts for physical XOR were $(33,45)$ times the common factor. The taps were $(295409,295410)$ and $(293399,293400)$, with opposite label conventions. The signed coins both gave approximately $0.60484007$ for XOR one with a certificate below $0.028805$. The actual ground value is $45/78$. Forced lifts from both sectors on each frame passed the signed observations, floor energy and named XOR checks. The test starts after clause parsing and does not regenerate the full microscopic file.

**Lean boundary.** In the pinned `../math` environment use Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. From `lake env` with a temporary directory on `LEAN_PATH` compile [SpacedPrismFlags](../lean/SpacedPrismFlags.lean) then [TwoUnitPrismLayers](../lean/TwoUnitPrismLayers.lean) into that directory. Check [UnitPrismPowerCaps](../lean/UnitPrismPowerCaps.lean) with the same `--trust=0 -DwarningAsError=true` flags. The new declarations `factor`, `upper`, `lower`, `quadratic`, `width`, `linearCap` and `squareCap` use `propext`, `Classical.choice` and `Quot.sound`. They check the five-factor inequalities, both polynomial estimates, the quadratic product step and final probability bound. The geometric interpretation, tree enclosure, finite aggregated-corner tests, passage between these lemmas and the named lift remain mathematical arguments with the separate checks above.
