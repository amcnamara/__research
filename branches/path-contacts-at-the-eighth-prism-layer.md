# Path contacts at the eighth prism layer

Family 947, December 13. [Reader and reduction](../experiments/keeping_the_paths_away_from_the_prism_marker.py) · [Arithmetic and incidence](../experiments/check_the_eighth_layer_switch_at_a_prism_marker.py) · [Named controls](../experiments/check_the_distant_prism_contacts_on_original_names.py) · [Suffix ring in Lean](../lean/PrismSuffixRing.lean)

## How far must every path stay?

Use the [numbered three-cycle receiver](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) at the registered temperature and the [paired triangle decomposition](sampling-switch-positions-on-open-paths-of-prism-triangles.md). Delete disabled closed orbits and collapse parallel exclusions. The remaining simple graph $G$ has maximum degree six. At an ordinary fixed flag the indicated alternatives are two distinct surviving closed orbits, adjacent in $G$. Use the label for their joint vacancy or its complement. A contact is a surviving orbit meeting any open path. Measure its distance in $G$ from the nearer marked endpoint, taking infinity off their component.

* If every contact has distance **at least nine**, there is a uniform polynomial-time classical sampler for the two original bits to total variation below $1/4$. It allows arbitrarily many exceptional triangles and arbitrarily many contacts.
* At distance **at least eight**, existence of a uniform polynomial-time quantum sampler to total variation $1/4$ on every promised input is equivalent to $`\mathrm{NP}\subseteq\mathrm{BQP}`$. The same holds for the XOR alone, for either orientation. Already one exceptional triangle suffices for necessity. The constructed service graph is connected. The closed graph has other components.

The construction concerns the measured service family. Membership in a more restrictive guarded SAT image or a coupled edge coloring class is unproved. Under the external premise $`\mathrm P=\mathrm{BQP}`$ a positive answer at eight would prove $`\mathrm P=\mathrm{NP}`$. Existence is open, as are both project objectives.

## The eight-layer interval applies to all surviving keys

`FarContacts` uses only the recovery part of `PathGeometry`. It does not enumerate boundary choices or suffixes. The [ordered eight-layer interval](connected-unit-counts-from-a-prism-edge-with-equal-neighborhoods.md) at `92bd2e2f` already gives the key local estimate. For any legal key the remaining closed choices are all independent sets of $G-F$, where $F$ is a subset of the contacts. Every such graph has the identical induced marked ball through radius eight. Keep the order of the recovered vertices in all recursive deletions. In particular a shorter path cannot appear when vertices are removed, and every path of length at most eight starting from the pair survives.

Fix one endpoint vacant, compute odds at the other, and reverse the roles. With odds $x,y$ the occupied probability is $(x+y)/(1+x+y)$. In the ordered neighbor recursion stop at depth eight with odds between $1/32$ and $1$ since every call has at most five available children. With outward rounding to multiples of $1/4096$, the earlier integer census bounds the probability width by $`5885952/11803207<.499`$ for every ordered pair. The same bounds apply to the actual mixture over all keys, even if its normalizer cannot be computed efficiently.

Use the sign of the label, then the physical inversion. Apply [the dyadic coin](../experiments/two_route_marker_odds_without_counting_prism_completions.py) at $12s+12$ bits for $s$ received cells. The rounded midpoint and thermal mass together cost at most $`2^{1-(12s+12)}`$ beyond half the width. The calibrated bound follows from $`q<2^{-7(2N+31)}`$ with $N$ the number of free bundles. A fresh fair first bit completes the pair by the orientation symmetry. The nonempty all-singleton default avoids empty conditioning. The computation after acquisition is polynomial with a fixed depth-eight traversal. The work depends on the number of keys only through the explicitly printed input.

## A cycle of exceptional triangles

Grant the [ordinary suffix rule](one-exceptional-triangle-at-the-degree-six-prism-marker.md#exact-marker-identity). Take $`p\ge1`$ exceptional triangles, with positions $`A_i,B_i,C_i`$ and indices modulo $p$. Each ordinary meeting uses its own triangle and a self-opposite flag. Its two remaining positions are incompatible. At each exceptional triangle use these paths.

* $`A_i`$ leads to the pair $`A_{i+1},C_{i+1}`$. For $i=0$ this is a nonempty path $X$ of prescribed contacts. Every other such request is direct.
* $`B_i`$ starts a path $`Y_i`$ of $`t_i+2`$ positions ending at $`B_i,C_i`$. The first and last positions meet.
* $`C_i`$ starts a path $`W_i`$ of $`t_i\ge1`$ positions ending at $`A_i,B_i`$. Pair its positions in order with the middle of $`Y_i`$.

Each destination pair is used once. In every ordinary triangle a singleton points to the opposite of the mover being required. All moving successors are in different triangles, including the two ends of the self-conflict where there is a nonempty middle. Each closed orbit visits its occurrences cyclically. The constructions below give each orbit at least two occurrences. Thus these are legal permutations with the stated exceptional triangles.

$`B_i`$ cannot be active since it would fill $`Y_i`$. Active $`C_i`$ would fill $`W_i`$ and require one of two conflicting alternatives at its end. So both are inactive and $`Y_i`$ is empty. An active $`A_i`$ now requires an active $`A_{i+1}`$. Going once around the ring forces a common bit. At zero all paths are empty. At one, $X$ is full, forcing precisely its contacts vacant, and all lengths on each $`W_i`$ work independently. The multiplicity of the active mode is

```math
 K=\prod_{i=0}^{p-1}(t_i+1).
```

At $p=1$ this is the [single-path construction](seven-prism-contacts-with-one-target-untouched.md) with the tail length variable. At $`p>1`$ the extra direct requests prevent partial activation. Every choice specifies a unique labelled selection given the closed independent set. The [Lean declarations](../lean/PrismSuffixRing.lean) check the local implication, the cyclic step, both suffix modes and the product of choices. In `ok` a suffix of $Y$ of length at least two forbids nonempty $W$ by their last paired positions. Any $Y$ of length two or more already fails the other conditions. Lean grants the extraction and incidence interpretation.

## The eighth layer switches a true probability

Join two full rooted trees of height eight by the marked edge, giving every internal vertex five children. Make every one of the $`2\cdot 5^8=781250`$ leaves a contact on $X$. Add forty disjoint copies of the [calibrated root graph](one-exceptional-triangle-at-the-degree-six-prism-marker.md#a-degree-six-threshold-with-one-measured-pair), making each root one further contact on $X$. Each closed orbit has at least two meetings. Even a tree leaf has its edge and its contact. No closed degree exceeds six. Each component meets $X$. The incidence graph including the open paths is connected, and all contacts are used once. Number the fixed flag on the tree pair first among the ordinary meetings.

Write $`(a_h,b_h)`$ for the two tree counts with the root vacant and occupied. Define $`Z_h`$ for the marked pair and $`P_h`$ for the probability that one endpoint is occupied. These are the old [height-seven and height-eight fans](connected-unit-counts-from-a-prism-edge-with-equal-neighborhoods.md), here used in two modes of a single graph.

```math
 (a_0,b_0)=(1,1),\qquad
 (a_{h+1},b_{h+1})=((a_h+b_h)^5,a_h^5),\qquad
 Z_h=a_h(a_h+2b_h),\quad P_h=\frac{2b_h}{a_h+2b_h}.
```

The inactive case retains the full trees. The active case deletes every leaf and leaves precisely the height-seven trees. For a root graph of total count $Z$ and root vacancy $u$ the two labelled weights are $`Z_8 Z^{40}`$ and $`K Z_7 (uZ)^{40}`$. Every selection has the same measured service and named multiplicity, including the default. Thus with $`K=2^{654117}`$ the probability of physical XOR one at the floor in both signed constructions is

```math
 T=K Z_7/Z_8,\qquad
 f(u)=\frac{P_8+T u^{40} P_7}{1+T u^{40}}.
```

In particular the switching probability cannot be set arbitrarily. $`Z_7`$ and $`Z_8`$ have bit lengths 163525 and 817625. Exact integer comparison gives $`186956\lt T<186957`$. One active suffix would instead have relative weight below $`2^{-654099}`$ even at $u=1$. The inactive and active conditional means are $`P_8=.6025324707\ldots`$ and $`P_7=.1023153065\ldots`$.

The [direct outward calibration](calibrating-the-six-closed-prism-contacts-at-the-true-temperature.md) at `86b2a27a` compares source vacancy $`q_0`$ with threshold $z$ at tolerance $`\tau`$. Outside the ambiguous interval the final 80 levels give root odds $`r\le.063817`$ for $`q_0\le z-\tau`$ and $`r\ge.733908`$ for $`q_0\ge z+\tau`$. Since $u=1/(1+r)$ and $f$ decreases, the floor XOR is at most $.102347081$ in the former case and at least $.602506776$ in the latter. With thermal error below $`10^{-6}`$ and sampler total variation $1/4$, the correct sides of $.352427$ retain margin $.000078$. The sign is reversed relative to [the seven-contact comparison](seven-prism-contacts-with-one-target-untouched.md). A low empirical mean selects the lower half.

### Charges and scope

Grant the [three-vacancy insertion argument](one-exceptional-triangle-at-the-degree-six-prism-marker.md#relative-counts-and-the-conditional-implication), including the square at the second endpoint, clipping and the gray interval. For $m$ inserted edges, relative error $`\epsilon`$ and failure $`\delta`$, take $`\tau=\epsilon/(200m)`$ and $`J=3m\cdot\mathrm{bitlength}(\lceil1/\tau\rceil)`$ for $`m>0`$. Return the empty count directly. Use $`4110\cdot20000\cdot\mathrm{bitlength}(\lceil J/\delta\rceil)`$ calls per decision. Since $`4110(.000078)^2\ge (1/200)^2`$, this preserves the old conditional Hoeffding guarantee, including adaptive thresholds. No answer is imposed in the gray interval.

For a root graph with $E$ edges the number of paired triangles is

```math
 t=976561+781250+40(1+E)+
 \begin{cases}
 1+2^{654117} & \text{one exceptional triangle},\\[0pt]
 3\cdot654117 & \text{short tails}.
 \end{cases}
```

The first two terms count tree edges including the mark and the meetings with leaves. The single exceptional triangle uses $`t_0=2^{654117}-1`$. The second construction has $654117$ exceptional triangles, each with $`t_i=1`$. The product of choices is identical. Each triangle contributes $54$ labelled triples and $486$ service variables. For $`N=76\lfloor(3\cdot486 t+8)/6\rfloor`$ the registered pivot count is $N(7(2N+31)+6)/2$. Both formulas use only fixed constants apart from the polynomial-size tuning graph. The first additive constant exceeds any practical list length. Its bound uses an abstract uniform constructor with integer counters, and the tested implementation computes its cost symbolically.

By [Sly and Sun, Theorem 1 and Section 4](https://arxiv.org/pdf/1203.2602#page=20), the relative estimate on the same six-regular graphs gives the [previous NP containment transfer](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md#original-size-and-complexity-claim) at unit activity. Conversely NP containment in BQP gives the earlier [affine hashing construction](testing-a-degree-seven-ceiling-on-the-entire-two-route-prism-conflict-graph.md#complexity-consequences-and-converse) for both labelled sector counts. Their deterministic polynomial verifier does not enumerate exceptional settings. Normalize after the zero test, make the conditional orientations fair and include the registered thermal allowance. Both physical signs use the same named XOR after accounting for the inverted label.

## What is the shortest tail budget for this test?

Hold the two complete trees and the two certified odds fixed. Allow $m$ disjoint identical copies of the root signal on the forced path and any positive tail lengths in the ring. Charge $`B=\sum_i(t_i+2)`$ triangles beyond the trees, contact meetings and signals. For the two endpoint means to differ by more than half, **at least 35 copies and 1,635,286 tail triangles are necessary**. A single choice achieves both, even allowing $`10^{-6}`$ heat. This is a bound on this specific envelope test. It places no lower bound on unrestricted comparisons, other root calibrations or other compilers.

Indeed set $`\alpha=1/1.063817`$, $`\beta=1/1.733908`$ and $`\Delta=P_8-P_7`$. With $`x=T\alpha^m`$, $`y=T\beta^m`$, the gap is

```math
 \Delta\frac{x-y}{(1+x)(1+y)}.
```

For positive $m$ the maximum over $`T>0`$ occurs at $xy=1$, since the derivative has sign $1-xy$. Thus up to 34 copies the gap is at most $`\Delta(r-1)/(r+1)<1/2`$ with $`r=(\alpha/\beta)^{17}`$. Zero copies give no change.

The [Lean price](../lean/PrismSuffixRing.lean) $`(t+1)^5\le4^{t+2}`$ for each $t$ gives $`K^5\le4^B`$. At $`B\le1635285`$ this implies $`K\le2^{654114}`$ and $`T<23370`$. For $`35\le m\le39`$ the derivative stays positive up to $23370$, and direct substitution at that bound gives less than half for each $m$. For all larger exponents use $`\Delta x/(1+x)`$ at $`x=23370\alpha^{40}`$, also below half. The [rational check](../experiments/pricing_the_short_tails_on_the_eighth_prism_layer.py) bounds $`P_7,P_8`$ and $`2^{654114}Z_7/Z_8`$ outward to $`10^{-12}`$.

Pay for 327056 tails of length three and one of length four. Then $B=1635286$ and $`K=5\cdot 4^{327056}`$. At 35 copies the two endpoints are at most $.102464522$ and at least $.602469556$. Cut at $.352467$ with net margin $.0000014$ and $12755103$ times the old trials. The original 40-copy calibration uses more triangles and far fewer calls.

## Replays and limits

* [Incidence and exact arithmetic](../experiments/check_the_eighth_layer_switch_at_a_prism_marker.py) reruns 495616 ordered interval pairs. The short and long implementations have the same six counts by mode and endpoint at unary heights one, eight and nine, with totals $68,58068,152024$. At five children and depth one the common total is $4424$. Direct ternary elimination kept the first three boundary bits and both endpoints. All 68 small words per size-one unary case also passed direct signed service lifting. A degree-six example with twelve exceptional triangles and eleven contacts, each met once or twice, returned the same valid interval without visiting $`4^{12}`$ boundary states.
* [Full singleton permutations](../experiments/packing_the_full_eighth_layer_prism_switch.py) were built at the actual eight layers, 654117 exceptional triangles and forty copies of $`K_{2,5}`$. The two choices of root have vacancies $33/35$ and $19/35$. For each permutation all 11161806 singleton targets and source conflicts were checked. The code tests six representative complete flag selections on each, including mixed active suffix choices. Only 120 singleton images changed. Using the proved mode counts gives $`.1023434617\ldots`$ and $`.6025301887\ldots`$, separated by more than $.50015$. These are labelled contact tests. The calibrated reduction uses different root graphs.
* [Signed observations](../experiments/check_the_distant_prism_contacts_on_original_names.py) start after frame decoding with 572584 free bundles, 1807994 comparisons per sign and two exceptional triangles at unary height nine. The raw taps $(907769,907770)$ and $(905759,905760)$ give the same physical floor counts $`67984:84040`$ up to a common positive factor. The labelled counts reverse as required. The estimated XOR mean is $.5527406878$ within $.000196$ including rounding and heat. Two exact-sector lifts per sign check all comparisons, the energy and both taps. These tests use the supplied frame and omit microscopic clause printing.
* Synthetic threshold replies on $`K_7`$, $`K_{6,6}`$ and two disjoint $`K_7`$ graphs exercised 546, 1008 and 1176 actual insertion decisions on each 40-copy schedule. Symbolic call totals are $583455600000$, $1160006400000$ and $1353340800000$. The 35-copy schedule returned $8.00448$ against $8$ on the first control. The tested three-vertex cycle probe at depth 100 has pivot bit lengths 1308266 and 521 in the two 40-copy schedules. No quantum oracle was run or assumed available.
* [Lean 4.19.0](../lean/PrismSuffixRing.lean), trust zero with warnings as errors. The six declarations use only `propext`, `Classical.choice` and `Quot.sound`. Their scope is local suffix feasibility, ring transport, cardinality and the triangle price. The count reduction and incidence interpretation are mathematical arguments outside Lean.

Ordinary flexible-seat handback, starting from `61d2ce63`. The prior search for matched balls, ordered vacancy intervals and hard-core boundary influence took about two active minutes. Weitz's [tree recursion](https://www.drorweitz.com/ac/pubs/ind_from_tree.pdf) and the prior matched-layer proof were granted. The missing test was a legal mixture on the same network, since mere disagreement between two conditional intervals need not survive their weights. The first genuine separation took about forty seconds after claiming. The full signed comparison, size checks and archives used about seventeen minutes altogether.
