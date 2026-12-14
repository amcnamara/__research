# Six path contacts at two closed prism endpoints

Family 947. December 13. Opening pilot `aa19a93c`. [Constructor](../experiments/six_path_contacts_at_two_closed_prism_endpoints.py) · [Sector and insertion checks](../experiments/check_six_path_contacts_at_two_closed_prism_endpoints.py) · [Measured names](../experiments/check_named_targets_at_six_closed_prism_contacts.py) · [Lean](../lean/SixClosedPrismContacts.lean)

## Change at six

Keep the [numbered three-cycle input](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) with its original temperature. Use [paired triangles](one-exceptional-triangle-at-the-degree-six-prism-marker.md), exactly one with no self-opposite request. The closed graph has maximum degree six after forced vacancies and parallel exclusions are consolidated. Query a fixed ordinary flag whose two moving targets are in distinct surviving closed orbits.

* At five or fewer distinct surviving path contacts the [previous classical sampler](two-closed-endpoints-beside-five-prism-contacts.md) has total variation below $0.2497$.
* At six a uniform polynomial-time quantum sampler within $1/4$ on every instance exists if and only if $`\mathrm{NP}\subseteq\mathrm{BQP}`$. This holds for the two exposed names and for their XOR alone. Necessity already holds when all six contacts are on one path, each occurs once and **both targets are touched**.

Thus under the external premise $`\mathrm P=\mathrm{BQP}`$, constructing the sampler at six would establish $`\mathrm P=\mathrm{NP}`$. The sampler remains open. This is the measured linear service family. The argument needs no assertion that these measurements arise from translating an auxiliary SAT instance by a specific guard. The [passive star](a-passive-star-at-a-six-contact-prism-marker.md) has a path position at the marker itself, a different promise.

## Initial comparison

In the five-contact proof let $h$ count touched orbits other than the targets. Retain its two weight choices with high-key probabilities $r$ and $p=r/(r+R^h(1-r))$ respectively, $R=1.6522$. The high key has summed endpoint interval $(0.126,1.476)$ throughout. The table uses the old allowed corners and **only** its spread bound.

| $h$ | $r$ | Low key interval | Relaxed width | Separate wheel counts, vacant and each endpoint |
| ---: | ---: | ---: | ---: | ---: |
| 4 | .8869 | $(0,0)$ | .506238 | 100, 10, 30 |
| 5 | .9015 | $(1/32,7/32)$ | .507998 | 89, 10, 38 |
| 6 | .9244 | $(1/16,7/16)$ | .503419 | 75, 14, 38 |

The wheels are actual repeated-contact checks on 1,134 indexed triples each. Their common vacancy, first endpoint and second endpoint counts agree with direct enumeration, with either sign. None asserts that the adjacent relaxed width is realized. The first row suggests testing an empty key against one deleting every contact.

## Two realizable keys

Take a simple connected graph with degrees two through six, one distinguished root of degree at most five, $Z$ independent sets and $D$ avoiding the root. Set $u=D/Z$. Make six centers and an edge between the first two. At each of those endpoints attach five fresh copies of the rooted graph by bridges to the roots. At each other center attach six copies. Use **34 disjoint copies** in total. All centers now have six closed neighbors. The closed graph has five components, joined by the path construction.

Use boundary flags $A,B,C$ with paths $X,Y,W$ of lengths $8,3,1$ returning to pairs $(A,C),(B,C),(A,B)$. Apply the [ordinary triangle convention](one-exceptional-triangle-at-the-degree-six-prism-marker.md#exact-marker-identity) to each closed edge, starting with the one between the first two centers. Give each center another meeting with its own position among the first six on $X$. This adds no edge in the closed graph. Pair the first and last positions of $Y$ together. Pair its middle position with the seventh on $X$, and the only position of $W$ with the eighth. Close each orbit in cyclic order of appearance. Every moving position has exactly one predecessor in a different triangle and every boundary pair is used once. The contact system is connected.

If the boundary is empty, no path can have a nonempty suffix. Selecting $B$ forces both ends of $Y$ on. Selecting $C$ forces $W$ on with an empty terminal pair. Only $A$ remains. It forces all of $X$, hence vacancy at all six centers, and forbids $W$. The terminal pair of $Y$ is then empty too. The empty suffix pattern splits by endpoint occupation. Its last row counts either occupied endpoint.

| Boundary | Occupied endpoint count | Labelled weight |
| --- | ---: | ---: |
| $A$ | 0 | $`a=Z^{34}`$ |
| empty | 0 | $`b=Z^{10}(Z^6+D^6)^4`$ |
| empty | 1 | $c=2Z^5D^5(Z^6+D^6)^4$ |

Here a vacant center with $j$ branches contributes $Z^j$, an occupied one $D^j$. The targets cannot both be occupied. The fixed flag at their ordinary triangle reads the singleton for the direct sign or negated silence for the inverted sign as in `signed`. Both physical XORs therefore have ground probability

```math
 f(u)=\frac{c}{a+b+c}
     =\frac{2u^5}{1+2u^5+(1+u^6)^{-4}}.
```

This is increasing on the unit interval. Relative to $2u^5$ the remaining denominator $`1+(1+u^6)^{-4}`$ is decreasing. In particular, the same unknown root affects both the two marked occupations and the relative mass of the common forced-vacancy key. This dependence supplies the gap.

## Transfer at the actual temperature

Grant the [calibrated comparison of one vacancy](one-exceptional-triangle-at-the-degree-six-prism-marker.md#a-degree-six-threshold-with-one-measured-pair). It supplies root odds at most $0.065$ on the low-vacancy side of a query and at least $0.73$ on the high side. The low side gives $`u\ge200/213`$, the high side $`u\le100/173`$. Consequently

```math
 f(200/213)=0.56498570245\ldots,\qquad
 f(100/173)=0.06476440827\ldots .
```

The gap $`0.50022129417\ldots`$ leaves too little room for two allowances of $1/4096$ after the two quarters. Use the true [thermal bound](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md#original-mass-and-sampling) below $`2^{-13N-217}<10^{-6}`$. With a quarter of sampler error in addition, the two XOR-one means lie above and below $2519/8000$ respectively by more than $1/10000$.

In the [three-vacancy insertion procedure](one-exceptional-triangle-at-the-degree-six-prism-marker.md#relative-counts-and-the-conditional-implication) use this threshold to select the lower or upper half, retaining the same square tilt, clipped estimates and arbitrary replies inside the slack band. Multiply the previous number of fresh independent trials at each decision by $2500$, the square of the change from $1/200$ to $1/10000$. The conditional Hoeffding bound at each separated decision is therefore unchanged. `estimate` wraps the old controller with the thresholded decision and `physical(draw,...)` from the parent supplies the original clauses, pins, signed observations and tap names to the proposed sampler. It reads only the returned XOR.

This gives uniform quantum relative estimates with inverse-polynomial accuracy and amplified confidence on simple six-regular graphs. Use the [established application](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md#original-size-and-complexity-claim) of [Sly and Sun, Theorem 1 and section 4](https://arxiv.org/pdf/1203.2602#page=20), arXiv v1, March 2012. Their gap reduction to the regular hard-core model applies since $`1>5^5/4^6`$. Composing their randomized gap reduction from cubic Max-Cut with the amplified quantum estimates puts NP in BQP. In the other direction grant the [parent affine hashing and sign transfer](one-exceptional-triangle-at-the-degree-six-prism-marker.md#relative-counts-and-the-conditional-implication). Under the containment it estimates both verified labelled counts including a zero-sector test. The common service and exterior multiplicities cancel, and a fair bit supplies the first name given the XOR. This covers the whole stated promise.

For a signal of $E$ edges the triangle count is $T=45+34E$. Count one exceptional triangle, the endpoint edge, six path contacts, three path-pair meetings, and $34(E+1)$ internal or bridge edges. There are $54T$ labels. Use the [full price](one-exceptional-triangle-at-the-degree-six-prism-marker.md#size-of-the-actual-query)

```math
 V=486T,\quad M=6\lceil(3V+3)/6\rceil,\quad N=38M/3,\quad
 P=N(7(2N+31)+6)/2 .
```

Each sector acquires the multiplier $`2^V3^{M-3V}2^{29(N-2-4V)-14}`$. A comparison prints $570P$ or $750P$ clauses, $90N$ pins and $30(2+4V)+14$ observations. The parent bounds $E$ polynomially in original size and inverse precision. At depth 100 on its triangle fixture the exact price is approximately $`3.92905\cdot10^{156}`$ pivots. We computed this inventory symbolically.

## Reproduction

At `0cf1f4d5` run both Python checks linked above with NetworkX and NumPy.

* Attach the same graph $`K_{2,5}`$ at a degree-five vertex and then at a degree-two vertex. The two child vacancies are $33/35$ and $19/35$. On 20,790 labelled triples each, the separate signed sector counts give $0.57113792989$ and $0.04718786434$ for XOR one. We verified the default and one full service word from each sector on each sign. The old five-contact and degree-five solvers decline. The exact backend works when the bridge and all edges of its copy have contiguous first appearances. A first order exposing the 34 bridge endpoints before the interiors caused rapid state growth and was interrupted. This pair tests the transfer on tractable graphs.
* For $`K_7`$, $`K_{6,6}`$ and two disjoint $`K_7`$ graphs, use the true source counts and outward-rounded scalar amplifier, with simulated choices in the gray band. The old and new controllers returned about $8.00437$, $126.99984$ and $64.01901$ respectively, against $8,127,64$. The three runs used 546, 1,008 and 1,176 decisions, pricing 354.9, 705.6 and 823.2 billion draws. These are charges for the hypothetical sampler.
* On three disjoint edges with the six centers on $X$, the same placement has 702 labels and counts $10,18$. The measured replay started at decoded frames with 240,160 bundles and 758,234 shuffled pairs for each inversion. It recovered taps $(382889,382890)$ and $(380879,380880)$. Both conditional exteriors and one positive-temperature draw per sign passed every observation and the ground energy test. The full microscopic files at that size were not generated.
* At `5453c2f6` check `lean/SixClosedPrismContacts.lean` with Lean 4.19.0 and mathlib `c44e0c8e` via `lake env lean --trust=0 -DwarningAsError=true` from the pinned mathlib workspace with the source path. `modes`, `normalize`, `increases`, `high_input` and `low_input` use `propext`, `Classical.choice` and `Quot.sound`. They check the two suffix alternatives, normalization, monotonicity and threshold margins. The combinatorial encoding, sample cost and complexity transfers are mathematical arguments.

The first repeated masks were checked after 32 seconds. The simultaneous six-contact separation was reported after 84 seconds. The whole promise changes at six. A direction left open by the construction is to spare at least one endpoint.
