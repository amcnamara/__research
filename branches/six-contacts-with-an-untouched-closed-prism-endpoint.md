# Six contacts with an untouched closed prism endpoint

Family 947, December 13 UTC. [Reader](../experiments/six_contacts_with_an_untouched_closed_prism_endpoint.py) · [Rational certificates](../experiments/vacancy_intervals_with_an_untouched_prism_endpoint.py) · [Lean inequalities](../lean/UntouchedPrismWeights.lean) · [Label checks](../experiments/check_six_contacts_with_an_untouched_closed_prism_endpoint.py) · [Two physical orientations](../experiments/check_an_untouched_endpoint_on_two_signed_prism_frames.py)

## Result and scope

Use the [numbered three-cycle marker](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) on the [paired prism triangles](one-exceptional-triangle-at-the-degree-six-prism-marker.md) with one exceptional triangle. As in the [five-contact theorem](two-closed-endpoints-beside-five-prism-contacts.md), discard disabled orbits and collapse parallel exclusions, leaving a simple closed graph $G$ of maximum degree six. The marked fixed flag addresses two distinct surviving closed orbits. Let $C$ be the distinct surviving orbits touched by a path, including all repeated visits only once.

**If $`|C|\le6`$ and at least one target is outside $C$, there is a classical polynomial draw of the two named bits within 0.2497 total variation at the registered temperature.** Either sign is allowed. This covers both a single touched endpoint and two untouched endpoints. It concerns the two names only. It does not produce full samples or estimates to arbitrary precision.

The complementary [six-contact construction](six-path-contacts-at-two-closed-prism-endpoints.md) touches both endpoints. On that promise a uniform quantum quarter draw would give NP containment in BQP. The [independent endpoint check](calibrating-the-six-closed-prism-contacts-at-the-true-temperature.md) sharpens the deep calibration there. In particular the $1/4096$ heat allowance fails to certify the original **coarse** endpoint calculation but suffices with the sharper 80-level endpoints. There is no complexity separation claimed between these promises. The unconditional and conditional project objectives remain open.

## Leave one endpoint free

Write $v$ for an untouched endpoint, $w$ for the other. They are adjacent because they meet in the marked ordinary triangle. Use the [suffix enumeration with both targets vacant](every-marker-on-one-prism-triangle-with-four-closed-contacts.md#count-once-at-the-common-vacancy). A legal key $i$ records a boundary choice and every open path's suffix length. Its set of forced vacancies is $`F_i\subseteq C`$. Every legal key admits the all-vacant closed set. Keep repeated keys with the same deletion set at their true multiplicity.

For independent set count $Z(H)$, define

```math
 H_i=G-F_i-w,\qquad c_i=Z(H_i),\qquad
 x_i=\frac{Z(H_i-v)}{Z(H_i)}.
```

Let $`y_i`$ be occupied to vacant odds at $w$ in $`G-F_i-v`$ if $`w\notin F_i`$, and zero otherwise. There are $`c_i x_i`$ sets with both endpoints vacant and $`c_i`$ with $w$ vacant. As $w$ excludes $v$, exactly $`c_i x_i y_i`$ sets contain $w$. The joint vacancy probability is

```math
 T=\frac{\sum_i c_i x_i}{\sum_i c_i(1+x_i y_i)} .
```

The earlier reference counted only simultaneous vacancies. Leaving $v$ free absorbs its contribution in every denominator, including those keys where $w$ has no occupied alternative.

At fixed positive weights the quotient increases with each $`x_i`$ since $`1-Ty_i\ge0`$, and decreases with $`y_i`$. Given enclosures $`[p_i,q_i]`$ for $`x_i`$ and $`[l_i,u_i]`$ for $`y_i`$, take $`(q_i,l_i)`$ for the upper bound and $`(p_i,u_i)`$ for the lower bound. For either quotient, with row terms $`a_i,b_i`$ and independent positive intervals on the weights, maximize by sorting decreasing $`a_i/b_i`$, starting with all weights low and taking each prefix high. At the optimum $t$, the linear functional with coefficients $`a_i-tb_i`$ must also be maximal, proving this rule. Reverse the order and take the minimum for the other end. Aggregating equal masks before sorting simply multiplies both weight bounds by the positive number of keys.

### Local vacancy bounds

The [previous tree comparison](covering-degree-six-weighted-rotation-odds-at-the-two-name-prism-marker.md) uses [Weitz, STOC 2006, Lemma 4.2](https://www.drorweitz.com/ac/pubs/ind_from_tree.pdf#page=12). We need a tighter polygon at unit activity. The following elementary verification uses only ordered neighbor deletion and rational inequalities. It assumes no decay at degree six.

At a vertex, the occupied to vacant odds are the product of the neighbors' vacancy probabilities after deleting the vertex and all earlier neighbors. This follows by successively imposing the required vacancies. Every child loses at least its parent. At truncation a real child therefore has odds in $`[1/32,1]`$ and vacancy in $`[1/2,32/33]`$. Use a dummy vacancy $(1,1)$ to pad arity to five below the root. With child vacancy intervals $`[a_i,b_i]`$, let $`X=\prod a_i`$ and $`Y=\prod b_i`$. The parent has odds in $`[X,Y]`$ and vacancy endpoints

```math
 (p,q)=\left(\frac1{1+Y},\frac1{1+X}\right).
```

More depth can only narrow the intervals. After 35 levels with arity at most five we will have

```math
 \tfrac12\le p\le q\le\min(Dp+B,1-z+zp),\qquad
 D=13/5,\quad P=.57655,\quad Q=.94013,\quad
 B=Q-DP,\quad z=(1-Q)/(1-P).
```

To verify this, start with breakpoint $(P,Q)=(1/2,32/33)$ and update the two lines as follows. The [certificate](../experiments/vacancy_intervals_with_an_untouched_prism_endpoint.py) uses rational grid $`10^{-10}`$.

* For the new steep line take the maximum of $q-Dp$ over all 21 unordered five-tuples drawn from the old three upper vertices $(1/2,B+D/2),(P,Q),(1,1)$. Round upward to obtain $`B'<0`$. Increasing any $`b_i`$ worsens the desired bound, so take each on the old upper boundary. After clearing denominators the inequality is $`1+Y-D(1+X)-B'(1+X)(1+Y)\le0`$. On either affine segment of one input it is convex, since both slopes are nonnegative and $`B'<0`$. Thus the corner tests suffice.
* For the second line we need $`X/Y+(1-z')X\ge z'`$. Put $`w_i=\max(0,1-a_i/P)`$, $`w=1-\prod(1-w_i)`$, $`d=DP/Q-1>0`$, and $J(t)=1+dt+d(1+d)t^2/2$. Below $P$ the steep line gives $`b_i/Q\le1-(1+d)w_i`$, hence $`a_i/b_i\ge(P/Q)J(w_i)`$. Above $P$ the shallow line gives the same with $`w_i=0`$. Also $`J(a)J(b)\ge J(a+b-ab)`$ on the unit square. Consequently $`X/Y\ge (P/Q)^5 J(w)`$ and $`X\ge P^5(1-w)`$. Choose a positive grid value $`z'<1`$ and check the resulting sufficient quadratic

```math
 (P/Q)^5 J(w)+(1-z')P^5(1-w)-z'\ge0
 \qquad(w\ge0)
```

by its constant term, slope at zero and discriminant. Intersect the two new lines for the next breakpoint. The computed 35th breakpoint is approximately $(.5765834101,.9401222187)$. The actual bounds on $z'$ and $B'$ imply the stated two lines. The Lean lemmas `one_factor` and `ratio_product` give the two inequalities for $J$.

Depth 36 suffices in three roles. The algorithm stops as soon as the corresponding test passes.

1. For a contact deletion, use six padded children. The upper to lower vacancy ratio is at most $R=1.631$. Check $`1+Y\le R(1+X)`$ at all 28 unordered six-tuples of vertices of the depth-35 polygon. The inequality worsens with each upper endpoint and is affine on each segment in each child separately.
2. For the second endpoint $w$ after removing $v$, there are at most five children. Its unforced odds endpoints $(l,u)$ are dominated by the upper convex chain of the 21 product pairs of old vertices, by separate affinity. Dominance here means permitting a smaller lower bound and a larger upper bound. Include $(0,0)$ separately if forced.
3. For the untouched $v$ after removing $w$, retain the two lines from depth 35 by nesting. We also have $`q\le32/33`$ and require the extra cap $`q\le .8728+.12p`$. To prove it, the two old lines give $`b_i/Q\le (a_i/P)^{51/32}`$ by the tangent at one. Indeed $`DP/Q\ge51/32`$ and $`zP/Q<1`$. Hence $`Y^{32}\le Q^{160}(X/P^5)^{51}`$. Starting at $1/32$ use tiles $`[x,x+2^{-15}]`$. With $`q_*=1/(1+x)`$, stop when $`q_*\le .8728+.12/2`$. On each of the preceding 1,337 tiles verify

```math
 Q^{160}\left(\frac{x+2^{-15}}{P^5}\right)^{51}
 \le\left(\frac{.12}{q_*-.8728}-1\right)^{32}
```

with positive base on the right. This proves the cap. The intersections of the steep, shallow, extra and flat lines, starting at $p=1/2$, give four upper vertices. The last one dominates the horizontal tail.

### Weight uncertainty

Put $`h=|C\setminus\{w\}|`$ and $`M=\sqrt{Z(G-w) Z(G-C-w)}`$. Each key uses

```math
 \frac{c_i}{M}=\sqrt{
    \frac{c_i}{Z(G-w)}\Big/\frac{Z(G-C-w)}{c_i}
 } .
```

The numerator is an ordered vacancy product deleting $`F_i\setminus\{w\}`$. The denominator deletes the remaining contacts from $`H_i`$. Together they use $h$ deletions, each enclosed within factor $R$. With all individual intervals in $`[1/2,1]`$ the square roots are in $`[1/8,8]`$. Use outward integer square root at scale $`A=2^{18}`$. When all numerator ratios are exact the reader simply uses them with a common change of scale.

Take any two admissible weight lists $`m_i,n_i`$ including multiplicities. Rescale the second list to make the ratios $`s_i=n_i/m_i`$ lie in $`[1,K]`$, possible since the ratio of the largest to smallest such quotient is at most

```math
 R^h\left(\frac{A+8}{A-8}\right)^2\le K
 =\begin{cases}1.6311^5&h\le5,\\1.6311^6&h=6.\end{cases}
```

Here $h=6$ precludes a forced vacancy of $w$ because $`|C|\le6`$. We use this restriction on the corners below.

### Compare any two choices of weights

Take $`m_i`$ achieving the upper estimate $r$ and $`n_i`$ achieving the lower. Put $W=.4993$. It suffices to handle $`r>W`$. For each possible row consider

```math
 A_i=q_i-r(1+q_i l_i),\qquad B_i=p_i-(r-W)(1+p_i u_i).
```

Then $`\sum_i m_i A_i=0`$. We exhibit a common $`a\ge0`$ with $`aA_i\le sB_i`$ simultaneously for every row and $`s\in[1,K]`$. This proves $`\sum_i n_i B_i\ge0`$, hence a lower estimate at least $r-W$. Lean `transport` checks this summation, allowing even a nonnegative first sum.

The difference $`aA_i-sB_i`$ increases with $q,u$ and decreases with $p,l$. It is affine in each endpoint pair holding the other pair fixed. Test the four vacancy and 21 occupied-odds vertices independently, adding the forced pair when $`h\le5`$. For each such row let

```math
 f=\frac q{1+ql},\qquad g=W+\frac p{1+pu},\qquad
 t=\frac{1+pu}{1+ql}.
```

All satisfy $`f\lt g`$. If $`r\lt f`$ we need $`a\le t(g-r)/(f-r)`$, and if $`r>g`$ we need $`a\ge Kt(r-g)/(r-f)`$. Between them any nonnegative $a$ works. A lower requirement from $(f,g,t)$ and upper from $(f',g',t')$ can meet only for $`g\lt r\lt f'`$. For each such pair check

```math
 t'(r-f)(g'-r)-Kt(r-g)(f'-r)\ge0
 \qquad(g\le r\le f').
```

The endpoints are positive. For a convex quadratic with interior minimum, check its discriminant. This succeeds for all 796 relevant pairs among 88 rows with $`h\le5`$ and 668 among 84 rows with $h=6$. Taking the largest lower requirement or zero proves the common-slope assertion and the width bound.

### Input, cost and temperature

The public entry `draw_numbered` applies the [ordinary numbered receiver](../experiments/receiving_colored_prism_joins_from_numbered_measurements.py) to the signed clauses, pins, measured pairs and tap. It needs no graph, key list, target names in graph coordinates or old assignment. The borrowed parser and the bounded-arity promise checks price acquisition. Outside the promise the tests may reject. No sampler for coupled edge colorings or unrestricted signed instances is implied.

There are at most four exceptional settings and at most three polynomial-length open paths. After the polynomial suffix scan there are at most 64 masks. Per mask use at most six contact calls and two endpoint calls. A depth-$`d`$ tree has at most $`1+6\sum_{j=0}^{d-1}5^j`$ nodes. Even trying every depth through 36 and using exact fractions inside each tree has constant overhead as a function of input length, albeit extremely large in the worst case. The bit lengths in a product or cleared sum are at most additive up to constant terms. The remaining multiplicities, parsing and coin precision cost polynomially many bits.

Use the same [signed coin](../experiments/two_route_marker_odds_without_counting_prism_completions.py) as at five contacts. Floor multiplicities of the service and free named lanes are common to all selections. Membership is simultaneous vacancy or its complement according to the addressed label. The receiver applies the specified inversion. For $`b=12t+12\ge24`$ with $t$ Latin cells, calibrated $`q_{\rm heat}<2^{-N-b}`$ gives tail at most $`2^{-b}`$ by bounding all logical states by $2^N$ and using one feasible floor state. Round down a midpoint to $b$ bits and use an independent fair first bit. The XOR specifies the second bit. The first bit is fair at fixed spins by the free tap. The two-name total variation is therefore at most $`W/2+2^{1-b}<.2497`$.

## Verification and limits

At `b67f7e44` run the rational certificate and check `lean/UntouchedPrismWeights.lean` with Lean 4.19.0 and mathlib `c44e0c8e` from the pinned mathlib workspace via `lake env lean --trust=0 -DwarningAsError=true` and the source path. All three declarations use `propext`, `Classical.choice` and `Quot.sound`. The finite polygons and corner comparisons are checked in Python with integers and fractions. The combinatorial and cost arguments above are separate.

At `25c17c29` run the two Python checks linked above with NumPy and NetworkX.

* **Initial obstruction.** With one or neither endpoint touched, the old two-row relaxation gave widths $0.507998$ and $0.503419$. Imposing the same spread cap on the separate occupied alternative in that calculation removes those two examples. Another relaxed width $0.501513$ survives. These are interval calculations only. The first comparison took 31 seconds. The free-endpoint certificate was found about nine active minutes into the test.
* **Separate counts.** On 648 and 702 labels the counts for both vacant, first occupied and second occupied were $(56,38,38)$ and $(94,56,67)$. Each control used nine keys with eight different deletion masks. On a wheel with one removed edge the corresponding triples were $(89,10,38)$ and $(75,14,38)$. The exact reader agreed on both label choices. The earlier five-contact reader refuses all four placements.
* **A large true gap can be easy.** Modify the [two-target test](six-path-contacts-at-two-closed-prism-endpoints.md) to use five passive centers and just one touched target. Use five copies below each target and six below each passive center. Take $`K_{2,5}`$ with root vacancy $u=33/35$ or $19/35$. Relative to the 40 child partition factors, the two possible paths contribute joint vacant weights $1$ and $(1+u^6)^5$. Their weights with a target occupied are $u^5$ and $2u^5(1+u^6)^5$. Exact counts on 24,354 labels give joint vacancies $0.40957305$ and $0.93265882$. This gap exceeds half even with room for heat. The inputs are distinguishable locally, with certified intervals $`[0.37680,0.49748]`$ and $`[0.66247,0.93998]`$. A pair of separated inputs does not suffice to transfer the deep counting comparison.
* **Size checks.** Independent sums over 12,342 marked atlas edges through order seven enclosed the true probability, allowing arbitrary positive mask multiplicities in these tests. On a growing square grid with two extra diagonals the previous cut size reached 127 at side 20 and 41,580 labels. The new reader made 306 recursive visits there. Strip counts through side 12 agreed. In this check the edge list explicitly starts with $(0,1)$ so the independent strip comparison uses the actual marked pair.
* **Named observations.** The 648-label test starts from decoded frames with $N=221692$ bundles and 699,914 shuffled pairs in each orientation. The taps were $(353729,353730)$ and $(351719,351720)$. The two physical XOR sectors had weights $56$ and $76$ times the same service and lane factor. On both signs the dyadic probability of XOR one was $0.60070638$ with certified error below $0.041362$. A full exterior from the exact control in each sector on each sign satisfied all observations, the requested XOR and the registered energy floor. These checks used the measured inputs after frame recovery. We did not materialize the corresponding microscopic prints.
