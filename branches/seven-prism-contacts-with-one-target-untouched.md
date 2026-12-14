# Seven prism contacts with one target untouched

Family 947, December 13 UTC. Dated comparison `9e132e74`. [Construction](../experiments/seven_prism_contacts_with_one_target_untouched.py) · [Checks](../experiments/check_seven_prism_contacts_with_one_target_untouched.py) · [Named orientations](../experiments/check_one_free_target_at_a_numbered_seven_contact_prism.py) · [Lean](../lean/OneFreePrismEndpoint.lean)

## The change from six to seven

Use the [numbered three-cycle prism](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) with [paired triangles](one-exceptional-triangle-at-the-degree-six-prism-marker.md), one exceptional triangle, and closed degree at most six after disabling orbits with self-conflicts and collapsing parallel exclusions. A fixed ordinary flag addresses two distinct surviving closed orbits. At least one is untouched by any open path. Count **distinct surviving closed orbits touched by paths**.

* At most six contacts allow a [classical polynomial two-name draw](six-contacts-with-an-untouched-closed-prism-endpoint.md) within total variation $0.2497$.
* At most seven contacts admit a uniform polynomial-time quantum draw within $1/4$ **if and only if** $`\mathrm{NP}\subseteq\mathrm{BQP}`$. The same equivalence holds for the XOR alone. Necessity already holds with seven contacts all visited once on one path, exactly one endpoint touched, and either fixed sign of the physical measurement.

The [other seven-site comparison](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md) counts a vertex's neighbors. Here the simple graph has maximum degree six throughout. Also, the [two-touched construction](six-path-contacts-at-two-closed-prism-endpoints.md) forces both marked endpoints vacant on the active path. In the new comparison the untouched endpoint can always contribute to the observed occupation. Dropping that contribution would change the statistic.

Under the external premise $`\mathrm P=\mathrm{BQP}`$, a sampler at seven would imply $`\mathrm P=\mathrm{NP}`$. We do not have such a sampler. The result uses the measured service family. The coupled edge coloring promise and both project objectives remain open.

## The four suffix choices

Take one degree-five rooted signal with independent-set count $Z$ and root-vacant count $D$. Use $u=D/Z$. Each attachment joins a fresh disjoint copy by its root to one center. Join the two marked centers by an edge and give each five attachments. Give six other centers six attachments each. There are 46 copies in total. An occupied center with $j$ copies contributes $D^j$, a vacant one $Z^j$. Mark the first ordinary triangle, encoding the edge between the two targets.

Use exceptional positions $A,B,C$ and paths $X,Y,W$ of lengths $7,4,2$ ending at pairs $(A,C),(B,C),(A,B)$. Each position of $X$ shares a triangle with one of the seven touched centers, comprising the second target and all six others. These meetings do not affect the degree in the closed graph. Pair the first and last positions of $Y$ together and pair the middle two with $W$ in order. Each closed orbit uses its own cyclic order of appearance. Every successor lies in a different triangle. The system is connected, as every closed component meets $X$ and all three paths meet the exceptional triangle.

In the [ordinary suffix rule](one-exceptional-triangle-at-the-degree-six-prism-marker.md#exact-marker-identity), at most one of $A,B,C$ is active. A selected position forces its own path full. Any nonempty suffix needs a selected terminal neighbor. These conditions exclude $B$ by the conflicting ends of $Y$ and $C$ by the end of $W$. If none is selected all suffixes are empty. If $A$ is selected, $X$ is full and $Y$ is empty. All three suffix lengths of $W$ are then feasible and force precisely the same seven vacancies. The first target stays free.

| Boundary | Occupation of the targets | Total weight |
| --- | --- | ---: |
| Empty | Neither | $`b=Z^{10}(Z^6+D^6)^6`$ |
| Empty | First only | $d=Z^5D^5(Z^6+D^6)^6$ |
| Empty | Second only | $d$ |
| $A$ | Neither | $`3a=3Z^{46}`$ |
| $A$ | First only | $`3c=3Z^{41}D^5`$ |

The singleton and the negated silent bit both read either target occupied. Each permitted flag pattern has its forced completion to the ordinary labelled selection. The common service and lane multiplicities cancel. The floor probability of XOR one on either sign is

```math
 f(u)=\frac{3c+2d}{3a+b+3c+2d}
     =\frac{t(u)}{1+t(u)},\qquad
 t(u)=u^5\left(1+\frac1{1+3(1+u^6)^{-6}}\right).
```

In particular $t$ and $f$ are increasing. The first $u^5$ counts the free target's odds even under the full restriction. The second contribution applies only under empty boundary.

## Calibration and original cost

Grant the [one-root comparison](one-exceptional-triangle-at-the-degree-six-prism-marker.md#a-degree-six-threshold-with-one-measured-pair) and [direct rational refinement](calibrating-the-six-closed-prism-contacts-at-the-true-temperature.md) at `86b2a27a`. When testing source vacancy $q$ against $z$ with tolerance $`\tau`$, the tuned root odds $r$ satisfy $`r\le.063817`$ for $`q\le z-\tau`$ and $`r\ge.733908`$ for $`q\ge z+\tau`$ after the final 80 levels. Thus $u=1/(1+r)$. Substitution at the two certified endpoints gives

```math
 f(1/1.063817)=0.58056306696\ldots,\qquad
 f(1/1.733908)=0.07620439558\ldots .
```

Keeping just one active key in the scalar calculation would give a gap of $`0.49956302\ldots`$ at these endpoints. This fails the comparison, with no impossibility claim. Using all three gives $`0.50435867\ldots`$. The [temperature allowance](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md#original-mass-and-sampling) is below $`2^{-13N-217}<10^{-6}`$. After both heat and a quarter of sampling error the respective means remain above and below $0.3284$ by more than $0.0021$.

Use the [three-vacancy insertion algorithm](one-exceptional-triangle-at-the-degree-six-prism-marker.md#relative-counts-and-the-conditional-implication). Starting with a spanning union of cycles on the simple six-regular input, insert its remaining $m$ edges. Before each insertion, estimate the vacancies at the two endpoints and at the first endpoint upon attaching the square at the second. Both endpoints have room for the new edge before insertion. For these vacancies $q,s,t$ the edge ratio is

```math
 q+s-\frac{(5+2s)t-5q}{2}.
```

Use the same clipping and multiplication as before. For relative error $`\epsilon`$ and failure $`\delta`$ take $`\tau=\epsilon/(200m)`$ for nonempty inputs and at most $`J=3m\cdot\mathrm{bitlength}(\lceil1/\tau\rceil)`$ decisions. Select the lower half at empirical mean at least the given cut. Use six times the old number of trials with margin $1/200$ per decision. Since $`6(.0021)^2>(1/200)^2`$, the conditional Hoeffding bound at each separated decision is preserved. Replies where $`|q-z|<\tau`$ may still be arbitrary. This gives a polynomial relative estimate on the same six-regular graphs, with the empty input evaluated exactly.

An alternative uses 64 final levels. Apply the [outward rounding recurrence](../experiments/check_the_margin_at_six_prism_contacts_by_direct_elimination.py) from start values $.283,.2874$, respecting parity of the exponent. This gives floor bounds at least $.57832752$ versus at most $.07776433$. Cut at $.328046$ with net margin $.00028$. Here $`319(.00028)^2>(1/200)^2`$, and the terminal count in each tuned signal drops by $`5^{16}`$. Through 63 levels even the favorable endpoints of these two outward intervals differ in this comparison by less than half. That last observation applies to the stated envelope and three suffixes.

The [parent transfer from relative estimates](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md#original-size-and-complexity-claim) uses [Sly and Sun, Theorem 1 and Section 4](https://arxiv.org/pdf/1203.2602#page=20) at hard-core activity one, above $5^5/4^6$. Thus the uniform quantum draw yields NP containment in BQP by the same amplified reduction. Conversely under that containment the [parent hashing argument](one-exceptional-triangle-at-the-degree-six-prism-marker.md#relative-counts-and-the-conditional-implication) applies to both labelled sectors. Its polynomial verifier, zero test, normalization, small-input handling and fair orientation do not depend on the number of contacts.

For a single signal with $E$ edges, the query uses $T=58+46E$ triangles. They comprise the exceptional triangle, one target edge, seven contacts, three triangles for $Y,W$ and $46(E+1)$ for the interiors and bridges. The [same physical accounting](one-exceptional-triangle-at-the-degree-six-prism-marker.md#size-of-the-actual-query) gives

```math
 V=486T,\qquad M=6\lceil(3V+3)/6\rceil,\qquad
 N=38M/3,\qquad P=N(7(2N+31)+6)/2 .
```

The common factor on ground weights is $`2^V3^{M-3V}2^{29(N-2-4V)-14}`$. Each independent comparison draw sees only the $570P$ or $750P$ numbered clauses, $90N$ pins, $30(2+4V)+14$ observations and the two named addresses. The [physical wrapper](../experiments/one_open_triangle_at_the_degree_six_prism_marker.py) supplies these from the signed program and reads their XOR. The old polynomial bound on the full signal size in input length and inverse precision applies. There is no hidden query at an unprinted exponential size in this reduction. Its explicit polynomial has large constants and powers.

## Checks

* Lean `3794fa9a` checked `modes`, `normalize`, `increases`, `high_input` and `low_input` under 4.19.0 with mathlib `c44e0c8e`. Use `lake env lean --trust=0 -DwarningAsError=true` and the path to `lean/OneFreePrismEndpoint.lean` from the pinned mathlib workspace. All five declarations use `propext`, `Classical.choice` and `Quot.sound`. This covers the suffix constraints, normalization, monotonicity and the 80-level cut given the endpoint inequalities. Construction, signal bounds, shorter schedule and complexity transfer have separate arguments.
* At `b440ea3d` the label checks use the [direct incidence elimination](../experiments/check_the_margin_at_six_prism_contacts_by_direct_elimination.py) from `65e446ae`. Width five on each of three systems left exactly the five cells above. The exact path method reproduced each class separately at each of the three suffix lengths on both signs. The tiny graph on eight vertices used 864 labels, with the five masses $3,30,3,15,30$. All 81 covers were independently recovered and lifted on both signs. With $`K_{2,5}`$ attached at its high-degree and low-degree sites, 27,972 labels per setting gave XOR probabilities $0.5848098471$ and $0.0568889309$. Both signs were checked against the default and all nine suffix and occupation representatives on each system. These finite graphs also permit exact computation.
* Using synthetic closest-decision replies with alternating choices in the slack band, both schedules gave the same relative estimates on $`K_7,K_{6,6}`$ and two copies of $`K_7`$. The answers were about $7.99288,127.00618,63.96836$ versus $8,127,64$ after 546, 1,008 and 1,176 decisions. At $`\epsilon=.2,\delta=.1`$ the full-depth schedule prices 851,760,000, 1,693,440,000 and 1,975,680,000 independent draws. The shorter schedule prices 45,285,240,000, 90,034,560,000 and 105,040,320,000 respectively. No such sampler was run. The depth-100 triangle query costs about $`7.192\cdot10^{156}`$ pivots symbolically.
* At `f2ce1520` the tiny named test starts with decoded frames of 295,564 bundles and 933,194 shuffled pairs per sign. Addresses $(470369,470370)$ and $(468359,468360)$ both give ground XOR counts $33,48$ times the common factor. Both sector lifts and one positive-temperature draw per sign passed every observed equation and the floor test. The microscopic files were not generated.

The initial endpoint calculation took about 11 seconds and the first actual decomposition about 25 seconds. The comparison leaves open the placement in which neither endpoint is ever touched.
