# One inactive distribution at five closed prism contacts

Family 947, December 13 UTC. Flexible choice 92153a0f.

**Claim.** In the [one-exceptional-triangle image](one-exceptional-triangle-at-the-degree-six-prism-marker.md) of the [received three-cycle program](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md), suppose the simple surviving closed graph has maximum degree six. Let the open paths meet at most five distinct surviving orbits, with any repetitions. At a fixed flag where a moving path position meets a surviving closed orbit, the joint absence marker and its complement admit a classical polynomial draw of the two physical bits within total variation $0.2493$ at the calibrated temperature. This requires neither a small cut through the closed graph nor an independent-set counter.

The earlier [four-contact estimate](reading-a-path-and-a-closed-orbit-at-the-same-prism-marker.md) grants the geometry, named lift and counting convention. Its straight substitution at five contacts loses the target bound. The new calculation scales all inactive weights by one reference mass, then uses those same weights in the occupied and vacant contributions. The [five-root counting implication](one-exceptional-triangle-at-the-degree-six-prism-marker.md) queries the exceptional boundary. Moving the tap to an ordinary path contact substantially changes its law. This result gives fixed accuracy at the latter tap. General high precision, full words and the conditional objective remain open.

## The measured location matters

Use the five copies in that comparison with four free positions. In each copy write $Z$ for the independent-set count and $D$ for the count missing the root. Read the first position on $X$ and its root orbit. Write $A,B,C$ for the masses of path active, both vacant, orbit active. Those three alternatives exhaust the possibilities. The five legal signal suffixes have the path active and forbid all roots. At the default all copies are free. Thus

```math
 (A,B,C)=(5D^5,DZ^4,(Z-D)Z^4),\qquad
 P(\text{both vacant})=\frac{D/Z}{1+5(D/Z)^5}.
```

For a repeat control retain the $X$ meetings and the return transposition, replace the other path interiors by one contact at that first root on $Y$ and four at the same root on $W$. Now the second boundary choice is legal. It has $X$ empty, $Y$ full and any of the five $W$ suffixes. All five forbid that root. The first boundary still has exactly five settings and the third cannot return. Thus $B$ increases to $6DZ^4$ with $A,C$ unchanged.

| Five copies | Additional contacts | $A$ | $B$ | $C$ | Joint absence |
| --- | --- | ---: | ---: | ---: | ---: |
| Triangle | No | 1215 | 768 | 256 | 0.343010 |
| Triangle | Yes | 1215 | 4608 | 256 | 0.758019 |
| Seven-vertex wheel, central root | No | 9447840 | 2345778 | 130321 | 0.196728 |
| Same wheel | Yes | 9447840 | 14074668 | 130321 | 0.595052 |

## The two bounds needed at any one vertex

Use the ordered independent-set recursion in the [power comparison](covering-degree-six-weighted-rotation-odds-at-the-two-name-prism-marker.md#sharp-continuous-bound), including its comparison with Weitz, Lemma 4.2. At unit activity the occupancy odds are the product of reciprocal one-plus-child-odds. Each child loses the parent and earlier neighbors. For an enclosure take opposite ends in each product. Use six children at the root, five elsewhere, padding missing children with zero activity. At the truncation use $`[1/32,1]`$ at each real leaf. Thus one bound applies to arbitrary induced graphs, including those with cycles.

Set

```math
 R=1.6522,\qquad T=2.73,\qquad K=T^2\ge R^4,\qquad \delta=0.433.
```

For any root, an outward odds interval $`[l,u]`$ at depth at most thirteen satisfies

```math
 0\le l\le u\le1,\qquad
 1+u\le R(1+l),\qquad u\le K l+\delta .
```

Here is the rational certificate. For the ideal, unrounded recursion start $a=1/32,b=1$ and repeat $`(a,b)\leftarrow((1+b)^{-5},(1+a)^{-5})`$ twelve times. Put $`L=(1+b)^{-6}`$ and $`U=(1+a)^{-6}`$. The power comparison at a six-child root gives $`u/U\le(l/L)^\theta`$ for every $`\theta`$ from $a(1+b)/(b(1+a))$ to one. The lower limit is at most $1/7$, and $`1/7\le KL/U\le1`$.

* Use $`\theta=1/7`$ with the tangent at $z^7$, for $z=1.092$. Then $`u\le 6Uz/7+Ul/(7Lz^6)`$. Both $1+6Uz/7$ and $U/(7Lz^6)$ are below $R$.
* Use $`\theta=KL/U`$ with the tangent at one. Then $`u\le U-KL+Kl`$, with $`U-KL<\delta`$.

The [executable certificate](../experiments/one_inactive_distribution_at_five_closed_prism_contacts.py) rounds each product outwards by less than $`10^{-24}`$, leaving short exact fractions unchanged. Each partial derivative has magnitude at most one. The error is bounded by the number of tree vertices times that precision. For the regular child endpoints use $`e_0=10^{-24}\sum_{j=0}^{12}5^j`$ and for the root use $`e=6e_0+10^{-24}<1.832\cdot10^{-15}`$. The regular outward pair $`a_-,b_+`$ gives $`a\le a_-+e_0`$ and $`b\ge b_+-e_0`$ for the lower limit on $`\theta`$. The certificate uses both ends, checks the first intercept with slack $(1+R)e$ and the second with $(1+K)e$, and uses the unfavorable slope in each comparison. The implementation stops at the first depth passing both actual tests. The full fallback is a large constant. The tree at depth thirteen has at most $`1+6\sum_{j=0}^{12}5^j`$ vertices, before counting shallower trials.

## Scale by active mass and keep the same inactive weights

Let $G$ be the simple residual graph of surviving orbits. The [parser](../experiments/reading_a_path_and_a_closed_orbit_at_the_same_prism_marker.py) enumerates the exceptional boundary choice and the lengths of the up to three suffixes, checking their returns and exclusions. Pin the marked orbit $v$ vacant while doing this. Each legal key occurs once, including all forced vacancies. Partition the keys by whether the particular marked path position is active. For a key $i$ write $`F_i`$ for the forbidden orbits, $`D_i=F_i\cup\{v\}`$ and $`b_i=Z(G-D_i)`$. Every active key has $`v\in F_i`$. Write $J$ for the inactive keys. For $`i\in J`$, let $`q_i=0`$ when $`v\in F_i`$, and otherwise take the occupied odds at $v$ in $`G-F_i`$. In full,

```math
 A=\sum_{i\notin J} b_i,\quad
 B=\sum_{i\in J} b_i,\quad
 C=\sum_{i\in J} b_iq_i,\quad
 H=\frac{A+B+C}{B}.
```

The all-off key lies in $J$. Set $M=A$ when any active key exists. Otherwise take $`M=Z(G-\{v\})`$ from the default key. The integer $m=A/M$ is known, either one or zero. For $`i\in J`$ let $`w_i=b_i/M`$. Thus

```math
 H=1+\frac{m+\sum_i w_iq_i}{\sum_i w_i},
```

where both sums use the same weights on $J$.

To bound $`M/b_i`$ sum the individual ratios to $`b_i`$ for the reference keys. Cancel common deletions in each comparison and use ordered vacancy products on the remaining vertices, inverting the product on one side. There are at most four differing vertices since both deletion sets include $v$. Each ratio has high-to-low factor at most $`R^4\le K`$. Summation and inversion give a positive interval of factor at most $K$ for each $`w_i`$. Use the odds intervals above or zero for the $`q_i`$.

Group inactive keys with the same $`D_i`$. Multiply their common weight by the number of such keys and their common live odds by the fraction of them that are live. This preserves both weighted sums and $`u_i\le K l_i+\delta`$, including the case of no live keys. Group active keys for the reference sums as well. There are at most sixteen deletion sets containing $v$.

The algorithm computes the exact range $`[a,c]`$ of $H$ on the box of these grouped intervals. Set all odds to their lower ends for the minimum. At the minimizing quotient $a-1$, every weight below the threshold in odds should take its high endpoint, and each above its low endpoint. Indeed the sign of $`q_i-(a-1)`$ determines whether increasing that weight would increase or decrease the quotient. Equalities may take either endpoint. Sort by increasing odds and check every prefix of high weights, the rest low. Reverse the order and use the upper odds to maximize. Return the probability interval $`[1/c,1/a]`$.

## Why the resulting interval suffices

Put primes on a maximizing choice, leave the minimizing one unprimed, and set $`d=K\sum w'_i/\sum w_i`$. Then $`1\le d\le K^2`$. The crucial comparison centers each local contribution at one. Its sign is now known, even at a forced zero. Since $`K w'_i\ge w_i`$,

```math
\begin{aligned}
 d(c-2)\sum_i w_i
 &= Km+\sum_i K w'_i(q'_i-1)\\[0pt]
 &\le Km+\sum_i w_i(q'_i-1)\\[0pt]
 &\le \big(K(a-1)+\delta-1\big)\sum_i w_i.
\end{aligned}
```

This comparison uses $`q'_i\le Kq_i+\delta`$. Separately maximizing $A/B$ and $C/B$ discards the common weights used in its first line.

* If $`c\ge2`$, then $`c\le T^2 a-(T^2-1-\delta)`$. The [reciprocal inequality](../lean/SpacedPrismFlags.lean) obtained from $`(c-Ta)^2\ge0`$ gives $`1/a-1/c\le(T-1)^2/(T^2-1-\delta)<99/199`$.
* If $`c<2`$, then $`K^2(c-2)\le K(a-1)+\delta-1`$. As $`a\ge1`$, this gives $`c-a\le1-(1-\delta)/K^2<99/100`$, hence $`1/a-1/c\le99/199`$.

Complement the interval for the singleton label. Apply the measured orientation separately and use the [dyadic midpoint coin](../experiments/two_route_marker_odds_without_counting_prism_completions.py) with one independent fair anchor. The calibrated common physical factor cancels, and the two names are conditionally fair within either XOR sector. With $s=12$ times the number of Latin cells plus twelve, the receiver checks that the thermal parameter is below $`2^{-N-s}`$ for $N$ logical bundles. The thermal contribution and rounding are at most $`2^{-s}`$ each. Thus the total variation bound is $`99/398+2/4096<0.2493`$. This is a marginal draw.

There are at most four boundary choices and polynomially many suffix triples. Each legality check takes polynomial time by the existing parser. Only a bounded number of grouped ratios with bounded recursion depth are required. Each truncated endpoint has bounded bit cost after rounding. Products and interval comparisons involving multiplicities have polynomial bit cost, and the final dyadic coin uses linearly many bits in the number of cells.

## Replays

* [Graph and interval tests](../experiments/check_one_inactive_distribution_at_five_prism_contacts.py) compare 1,167 vertex cases on graphs through six vertices with direct counts, including 215 with $A=0$. The sorting step matches 256 box extrema. For a scalar control take $m=1$, weight intervals $`[1/5,7.4/5]`$ and $`[2/5,14.8/5]`$, and odds zero and $`[0.036,0.696]`$. The two separate extrema give diameter $0.509775$ while the shared box gives $0.481075$. These intervals meet the scalar bounds. This tests the relaxation only. A graph realizing these exact endpoints is not assumed.
* On the [clique strips](cancelling-four-prism-vacancies-at-one-exceptional-triangle.md) take five spaced interior contacts on $X$, mark the first and allow three signal suffixes. A direct two-state transfer computes $B/(Z(G)+3Z(G-F))$ where $F$ consists of all five contacts and $B$ counts sets missing the first. At 5, 20 and 80 cliques the deletion costs to forests were 20, 80 and 320. The last input has 69,552 labels, probability $`0.3644719755\ldots`$ in $`[0.261328,0.436291]`$ and 119 recursive calls across five local roots. The two-state transfer uses the supplied strip.
* The [two signed checks](../experiments/check_the_two_prism_names_with_five_mixed_contacts.py) use a decoded frame with 221,692 logical bundles and 699,914 shuffled observations. The paths meet five isolated orbits in orders $(0,1,2,3,4)$, $(1,2)$ and $(0,3,4,0)$. The first $X$ contact has five active keys, six inactive, only two live. One deletion set occurs on both live and forced rows. The singleton tap at $(353729,353730)$ has label-sector counts $(28,25)$. The inverted silence tap at $(351719,351720)$ gives $(25,28)$. Both have physical XOR probability $25/53$ at the floor, and the actual dyadic and thermal allowance is below $`4\cdot10^{-264}`$. Both sectors at both signs passed the named pairs and energy checks on lifted selections. This replay grants the decoded carrier. It does not repeat microscopic print decoding.
* [FivePrismContacts.lean](../lean/FivePrismContacts.lean) proves the common-weight comparison and final error, with the geometry, local odds and thermal law as external inputs. Compile [SpacedPrismFlags.lean](../lean/SpacedPrismFlags.lean) into a fresh directory on `LEAN_PATH`, then check the new file, both under `lake env` from `../math` with `--trust=0 -DwarningAsError=true`. At Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` the declarations `shifted` and `width` use `propext`, `Classical.choice` and `Quot.sound`.

## Why go beyond three layers

The [depth test](../experiments/check_the_depth_needed_for_five_mixed_prism_contacts.py) changes the five-root control by letting the first copy have odds $s$ while the other four have odds $t$. With $k$ legal signal suffixes the vacancy probability becomes

```math
 f_k(s,t)=\frac{1}{1+s+k/(1+t)^4}.
```

Indeed the ratio of active to both-off mass cancels the first root vacancy completely, and the occupied ratio is just $s$. Put four trees of height $h$ and four of height $h+1$ in the same closed graph, each with six children at the root and five at every other interior vertex. Double every edge for valid leaf orbits. Add one disabled orbit by placing two of its positions in a single triangle, separated in its cyclic order by contacts to the trees. It meets a leaf of each tree once. This keeps the full input connected even with three untouched trees and contributes exactly one choice. Collapse parallel exclusions and remove the disabled orbit as in the ordinary reader.

The two root odds are exactly the two regular radius-$`h`$ bounds $`L_h,U_h`$, since a leaf has odds one and its one-layer extension has odds $1/32$. Use the first position on $X$ with one tree giving $`L_h`$ and the other four giving $`U_h`$, then exchange their roles. Both have the same paths and the same five rooted induced radius-$`h`$ neighborhoods after the collapse, including the same ordered vacancy enclosures from the three-layer routine when $h=3$. The statement grants only these rooted views without external degrees or identifiers into the full graph.

At $h=3$ and $k=3$ the exact probabilities are $`0.75064529\ldots`$ and $`0.22263937\ldots`$. At $h=8$ and $k=2$ the difference still exceeds $0.50278$. These gaps survive the two thermal tails. One common probability based only on those views misses quarter accuracy on at least one member. At $h=9,k=2$ the same comparison drops below $0.49841$. The last two are rational recurrence checks, with no large files materialized.

For $h=3$ the two connected 485,676-label inputs were built. The exact forest competitor has empty cut and gets both answers. The five-contact procedure distinguishes the placements by depth five. This prices the observation restriction only. The whole forest and its assignment of heights to path contacts are visible in the labelled input.
