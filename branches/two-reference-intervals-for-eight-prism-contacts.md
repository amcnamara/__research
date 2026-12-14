# Two reference intervals for eight prism contacts

Family 947, December 13. Pilot `ccf7707d`. [Reader](../experiments/intersecting_closed_prism_probabilities_at_eight_contacts.py) · [Rational certificate](../experiments/two_reference_width_at_eight_prism_contacts.py) · [Incidence and grid controls](../experiments/check_intersections_of_two_eight_contact_prism_intervals.py) · [Two signed lifts](../experiments/check_intersected_intervals_on_eight_numbered_prism_contacts.py) · [Lean](../lean/IntervalSwitchAtEightContacts.lean)

## Guarantee

Use the [numbered three-cycle input](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) with [one exceptional triangle](one-exceptional-triangle-at-the-degree-six-prism-marker.md), closed degree at most six after disabling self-conflicts and merging parallel exclusions, and at most eight distinct surviving closed orbits touched by paths. At the marked fixed flag the two alternatives are adjacent, distinct surviving closed orbits, **neither touched**. There is a classical polynomial-time sampler for the two original bits on either sign to total variation less than $.24991$. No lower bound on distance beyond missing the two endpoints is needed.

[Seven such contacts](two-untouched-targets-at-seven-prism-contacts.md) already allow a classical sampler. [Seven including a marked orbit](seven-prism-contacts-with-one-target-untouched.md) support the independent-set counting comparison. The present result uses the original accuracy and temperature. It does not provide arbitrary-precision sampling, recover the full exterior law or resolve the coupled edge coloring question or either project objective.

## Why four on each side falls short

Each marked endpoint has five other neighbors. Put the same independent rooted signal on each of these ten branches, with vacancy $u$ at its root before attaching to the endpoint. A single path visits four of the five roots on each side. Use [one self-conflict and a free tail](path-contacts-at-the-eighth-prism-layer.md#a-cycle-of-exceptional-triangles) of length $k-1$, giving $k$ ways to force those contacts vacant. Allowing any real $`k\ge0`$ only broadens this test.

Normalize by the product of the ten signal counts. With neither endpoint occupied the inactive and active weights are $1$ and $ku^8$. With the left endpoint occupied they are $u^5$ and $ku^9$, and the right endpoint gives a second copy. The ninth vacancy in the latter term matters. The probability of exactly one occupied endpoint is

```math
 f(u,k)=1-\frac{1+ku^8}{1+2u^5+ku^8(1+2u)}.
```

Use $u=1/(1+r)$ at the two [80-level signal boundaries](calibrating-the-six-closed-prism-contacts-at-the-true-temperature.md). The derivative with respect to $k$ is $a/(b+ck)^2$ with $a=2(u-u^5)u^8$, $b=1+2u^5$, $c=u^8(1+2u)$. The ratio of the larger-vacancy derivative to the smaller-vacancy derivative decreases since $c/b$ is larger at the former. It straddles one at $k=1,2$. Thus the best integer is determined by these two values. The maximum occurs at $k=2$. At odds $.063817,.733908$ it gives $.62884853$ versus $.13204066$. Even using the sharper outward recurrence the gap is $.49680865$. On $`[1,2]`$ use the upper tangent at $8/5$ for the first concave function and the lower chord for the second. The resulting difference at both ends is below $.498$. The comparison therefore fails before charging heat, even allowing fractional multiplicity.

Two concrete root graphs can give a larger difference. With $`K_{2,5}`$ rooted on opposite sides, their vacancies are $33/35$ and $19/35$. At $k=2$ the measured floor probabilities are $.6309803182$ and $.0983035512$. Direct ternary elimination of width eight on both 6588-label files gives those values. The reader sees the graph and returns a different estimate on each file. This finite separation does not certify the unknown threshold signals.

## Two prices of the same key

Keep every compatible key of the [earlier path reader](six-contacts-with-an-untouched-closed-prism-endpoint.md#leave-one-endpoint-free). Let $G$ be the surviving closed graph, $C$ its contact set, $v,w$ the marked pair. Group keys by the subset $F$ they delete, with multiplicity $`n_F`$. Deleting $v,w$ is always compatible. Write $Z$ for independent-set count, and set

```math
 b_F=Z(G-F-v-w),\quad T_F=Z(G-F),\quad
 T_F/b_F=1+x_F+y_F .
```

Here $`x_F`$ is the occupation odds at $v$ with $w$ removed and $`y_F`$ reverses the roles. The required vacancy is $`\sum_F n_F b_F/\sum_F n_F T_F`$.

Apply the [two deeper unit caps](two-untouched-targets-at-seven-prism-contacts.md#why-another-depth-helps) separately to both odds. Denote by $(l,u)$ the average of their lower and upper endpoints, respectively. Both odds pairs satisfy the eight-vertex upper concave chain `ODDS` and so does their average. Then $`L=1+2l\le T_F/b_F\le 1+2u=U`$.

Estimate two lists of weights $`M_F`$ independently, one with $`M_F=b_F`$ and one with $`M_F=T_F`$. In each estimate use the ordered contact-removal ratios to bracket $`M_F/M_\varnothing`$ and $`M_C/M_F`$. Their quotient estimates $`M_F^2/(M_\varnothing M_C)`$. The contact roots have at most six remaining neighbors, so the certified ratio spread per deletion is at most $1.631$. The two sequences together delete at most eight contacts. Taking the square root, rounding outward to multiples of $1/S$ for $`S=2^{18}`$, then multiplying by $`n_F`$ gives a positive weight interval. Before rounding either square-root endpoint lies between $1/16$ and $16$, by the unit-root vacancy bounds $`[1/2,1]`$. Relative ratios of any two weight choices in a list can therefore be rescaled by one common positive constant into $`[1,K]`$ where

```math
 1.631^8\left(\frac{S+16}{S-16}\right)^2\lt K=1.6311^8 .
```

For the vacant list bound the desired probability by the extremes of $`\sum a_F/\sum a_F d_F`$ for $`L\le d_F\le U`$, where $`a_F`$ ranges over its weight interval. For the total list use $`\sum a_F/d_F`$ divided by $`\sum a_F`$. All terms are positive. Set every $`d_F`$ to its lower endpoint for the maximum and upper endpoint for the minimum. The existing [sorted ratio scan](../experiments/six_contacts_with_an_untouched_closed_prism_endpoint.py) over one interval endpoint change at a time is exact, since at an optimum each weight moves toward its upper bound precisely on the improving side of the resulting quotient. Both lists include the true probability up to their separate normalizations. Return the intersection.

## Which estimate controls the width?

Let $r$ be the upper end of the intersection and $W=.4998$. For $`r\le W`$ the conclusion follows from positivity. Use the vacant interval for $`W\le r\le .89`$ and the total interval for $`.89\le r\le1`$. In the chosen list, take weights $`a_i`$ attaining its maximum, which can exceed $r$. Take any lower-choice weights, rescaled to $`a_i h_i`$ with $`1\le h_i\le K`$. Define upper and lower residuals as follows.

| Reference | $`X_i`$ | $`Y_i`$ |
| --- | --- | --- |
| Vacant | $`1-rL_i`$ | $`1-(r-W)U_i`$ |
| Total | $`1/L_i-r`$ | $`1/U_i+W-r`$ |

The upper residual has nonnegative sum with weights $`a_i`$. Seek a number $`\lambda\ge0`$ with $`\lambda X_i\le h_iY_i`$ on every row. Then summation proves that the lower choice is at least $r-W$. This proves the width bound since the intersection is contained in the chosen interval. The choice of reference depends on $r$ alone. No joint optimizer of the two estimates is assumed.

**Vacant rows.** The two residuals are affine in $(l,u)$, and a larger $u$ makes the comparison harder. Use the eight vertices of the upper odds chain. After dividing each row by its own positive $L$, the residual pair has the form

```math
 (q-r,\ t(s-r)),\qquad
 (q,s,t)=(1/L,\ 1/U+W,\ U/L).
```

**Total rows.** Put $q=1/L,p=1/U$. We require $(q-r,p+W-r)$, so decreasing $p$ is conservative. On an upper odds segment $u=a l+b$ one has

```math
 p(q)=\frac{q}{a+cq},\qquad c=1+2b-a.
```

Both $a$ and the denominator are positive. For $`c\ge0`$ bound the function below by the endpoint chord. For $`c<0`$ split the $q$ interval into eight equal pieces and use the tangent at each midpoint $m$. The exact remainder is $-ca(q-m)^2/((a+cm)^2(a+cq))$. Checking the two ends of every resulting affine bound gives 42 triples $`(q,p_{\rm lower}+W,1)`$. In both references the same slope thus suffices for the entire continuous region if it works at the listed rows.

**Finite test.** Each triple has $`s>q`$, so a nonnegative upper residual poses no negative lower residual. Only a strictly negative lower residual at one row $(q,s,t)$ and strictly positive upper residual at another $(f,g,v)$ can conflict. Compare the most stringent lower and upper limits on $`\lambda`$, using $K$ and $1$ respectively. This gives

```math
 v(r-q)(g-r)-Kt(r-s)(f-r)\ge0
```

on $`[s,f]`$ intersected with the relevant range of $r$. If there is no strictly negative lower residual take $`\lambda=0`$. Otherwise choose the maximum of the lower limits. [Exact arithmetic](../experiments/two_reference_width_at_eight_prism_contacts.py) checks the endpoints and any interior minimum of all 12 and 365 relevant quadratics. The smallest values exceed $.00363$ and $.000207$ respectively. The [Lean checks](../lean/IntervalSwitchAtEightContacts.lean) prove the common-slope step for scaled rows, the summation, the tangent inequality and the final intersection bound.

The switch has a measurable role. With zero-based vertices of `ODDS`, let the two rows have upper-choice relative reference weights $1,m$ and lower-choice weights $`1/1.631^4,m\cdot1.631^4`$. With the vacant reference take vertices $0,2$ and $m=.4$. With the total reference take $2,7$ and $m=.03$. The single-reference relaxations have respective widths $.5087015$ and $.5088660$, at upper values $.9250294$ and $.8708603$. Each misses on the side where we use the other reference. These are relaxed witnesses. No graph realizing either extreme is asserted.

## Original output and checks

The [entry](../experiments/intersecting_closed_prism_probabilities_at_eight_contacts.py) reads numbered clauses, pins, observations and the tap pair. On the stated promise the old receiver supplies the labelled join and sign. With one exceptional triangle there are at most three suffix lengths, each bounded by the printed network size. The scan is polynomial including incompatible choices. Grouping retains at most 256 masks. Each ordered contact search uses depth at most 36 from the old depth-35 child bound and each endpoint uses depth at most 37. The fixed-degree recursion and rational arithmetic have polynomial cost. A misplaced mark, overfull support or wrong degree can be rejected. Apply the label sign and the physical inversion to the intersection. The old dyadic midpoint and fresh fair first bit give total variation at most $`W/2+2/2^{24}<.24991`$ including the thermal contribution.

* The [measured replay](../experiments/check_intersected_intervals_on_eight_numbered_prism_contacts.py) gave four contacts and a fifth neighbor on each side. The latter has a duplicate exclusion to realize a valid orbit. With free leaves the two joint-vacancy weights are 1024 and $`2\cdot4`$, while the occupied weights are 64 and $`2\cdot4`$. Both measurements have physical counts $`1032:72`$ up to their common positive factors. The old seven-contact entry declined. Both new intervals were exact before rounding. At 443308 bundles and 1399754 comparisons the two orientations used taps $(703649,703650)$ and $(701639,701640)$. All four exact-sector lifts passed the original measured equations, spins and taps. The dyadic error certificate including heat is $`2^{-1739}`$. The comparison starts from the decoded frame and does not expand microscopic clauses.
* [Independent counts and masks](../experiments/check_intersections_of_two_eight_contact_prism_intervals.py) include two nine-key cases with eight deletion masks. The joint-vacant and separate occupied counts were $(147,100,106)$ and $(192,124,116)$. All 256 masks with unequal test multiplicities agreed with direct enumeration on 20 degree pairs. Grid comparisons used the exact strip count through side twelve. Side twenty reached a 129-vertex deletion set in the old forest routine. The new intervals ran directly there, with no exact count claimed.
* [Lean](../lean/IntervalSwitchAtEightContacts.lean) version 4.19.0 at trust zero with warnings as errors. The four results use `propext`, `Classical.choice` and `Quot.sound`. The finite quadratic enumeration and local recursion are checked separately in Python.

The integer trial failed seven seconds after claiming. The two restricted ranges passed rational comparison about 129 seconds in. The signed replays, proof and archive checks took about ten active minutes in total, including one on the existing unit caps and threshold calibration. At nine contacts the first open comparison has five meetings on one side and four on the other.
