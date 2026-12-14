# One exceptional triangle at the degree-six prism marker

Family 947 · December 13 UTC · [Constructor and reduction](../experiments/one_open_triangle_at_the_degree_six_prism_marker.py) · [Calibrations](../experiments/check_one_open_triangle_at_the_degree_six_prism_marker.py) · [Name checks](../experiments/check_the_two_names_of_a_prism_with_one_open_triangle.py) · [Lean](../lean/OnePrismTriangle.lean)

## Decision

Use the [numbered three-cycle prism input](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md), including the measured frame, disjoint pair observations, and two unobserved physical names. Promise the [paired-contact triangle representation](reading-the-sat-marker-on-disjoint-triangles-of-paired-prism-contacts.md#exact-model-after-the-signed-read). **Exactly one triangle has no self-opposite request. Every other triangle has one.** The simple graph on the remaining closed implication orbits, after forced loops, has maximum degree six.

For any fixed $`0\lt e<1/2`$, a uniform polynomial-time quantum sampler for the two bits within total variation $e$ on every such input exists if and only if $`\mathrm{NP}\subseteq\mathrm{BQP}`$. This holds also for the XOR alone. At $e=1/4$ the hard comparisons use only **five** contacts between open paths and closed orbits. There are no closed loops, and each attached closed vertex has at most five closed neighbors. These are measured inputs in the linear service compiler. Membership in the image of any more restrictive guarded SAT translator is not assumed.

The [unbroken degree-six case](independent-sets-on-one-moving-cycle-of-prism-triangles.md) has a classical quarter-error coin. The [degree-five sampler](sampling-switch-positions-on-open-paths-of-prism-triangles.md) handles growing numbers of broken triangles. The [exact interval method](counting-switch-positions-by-their-first-tight-prism-bounds.md) allows higher degree with a small cut. The [older bounded vacancy census](one-bounded-vacancy-census-at-the-degree-six-prism-threshold.md) uses a majority on many supplied outputs. Here the sampler sees one ordinary measured pair. Under the external premise $`\mathrm P=\mathrm{BQP}`$, a sampler with the asserted guarantee would prove $`\mathrm P=\mathrm{NP}`$. Its existence remains open.

## Exact marker identity

Give the three boundary flags names $A,B,C$. In each ordinary triangle route the singleton of its fixed flag to the opposite pair. This flag is forced vacant. Its other two flags exclude each other. To point a predecessor at one of them, send its singleton to the pair of that flag with the forced vacancy. Thus the active positions on a directed open path form a suffix. A selected source forces the whole path active, and any positive suffix needs one of the terminal pair selected. These rules also follow from the [shared decomposition](../experiments/pricing_open_implication_paths_at_a_numbered_prism_marker.py).

Start with $h$ disjoint copies of a rooted simple connected graph $G$ with degrees two through six. Write $Z$ for the number of independent sets and $D$ for the number missing the root. Form a triangle for each edge, with the two moving positions in the orbits of its endpoints. Add one triangle per copy with one position in that root orbit, the other in path $X$. Direct each orbit cyclically through all its positions. **No edge joins distinct copies.** The full contact construction is connected through $X$.

Use these three open paths, for $`h,L\ge1`$.

| Source | Path | Number of positions | Required pair at return |
| --- | --- | ---: | --- |
| $A$ | $X$ | $h$ | $A,C$ |
| $B$ | $Y$ | $L+2$ | $B,C$ |
| $C$ | $W$ | $L$ | $A,B$ |

The first and last positions of $Y$ are the two moving flags of one ordinary triangle. Match its $L$ middle positions in order against $W$ using one triangle per match. Consecutive positions are in different triangles, including at the ends and the cyclic orbit joins. Every moving target has one incoming singleton. The three returns use the three boundary pairs exactly once. This is a permutation with no repeated contact. All assignments induce a unique labelled selection by [rotation recognition](rotation-covers-for-prism-matchings-with-reciprocal-color-exchanges.md), with the all-singleton default.

| Selected boundary | Possible suffix lengths $(x,y,z)$ | Count |
| --- | --- | ---: |
| None | $(0,0,0)$ | $Z^h$ |
| $A$ | $(h,0,z)$, every $`0\le z\le L`$ | $(L+1)D^h$ |
| $B$ | $Y$ must be full, conflicting at its two ends | 0 |
| $C$ | $W$ must be full, but its terminal pair is empty | 0 |

In particular no partial suffix is lost. With $A$ occupied, $Y$ has empty terminal pair. Every prefix of vacant positions on $W$ is possible. Each root on $X$ must be vacant, independently. The first displayed counts are exact including all closed-orbit choices. The [Lean calculation](../lean/OnePrismTriangle.lean) formalizes the four cases for arbitrary outside vacancies.

Mark use of the tied rotation at $A$, or complement its singleton. Silence there is impossible, since the first position of $X$ is occupied precisely when $A$ is. In `signed` the first exact-one row has default at position zero and the tied label at position one. Use `Split` in three-color order. The ordinary marker reads position one and the inverted marker negates position zero. The two physical XORs therefore agree in their floor law. For root occupation odds $r=(Z-D)/D$, the probability of XOR one is
```math
 p(r)=\frac{L+1}{L+1+(1+r)^h}.
```
The formula uses the actual normalized joint law. Sampling $h$ independent approximate outputs and postselecting them would not justify this identity.

## A degree-six threshold with one measured pair

Grant [the square tuning, five-child amplifier and three-vacancy insertion proof](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md#compare-one-vacancy), signed `81061718`. Given a vacancy $q$ at a site of degree at most five, threshold $`z\in[1/2,1]`$ and tolerance $`0<\tau\le1/8`$, the [same probe](../experiments/degree_six_counts_from_prism_flags_four_steps_apart.py) tunes occupation odds close to $`\xi q/z`$ where $`\xi=(1+\xi)^{-5}`$. Use its even number of five-child levels including the final eighty. Stop there. The output graph has degrees two through six and the exposed root has degree five. It obeys
```math
 q\le z-\tau\ \Longrightarrow\ r\le 0.065,\qquad
 q\ge z+\tau\ \Longrightarrow\ r\ge 0.73.
```
This drops the old twenty layers with degree-seven vertices. For $h=5,L=4$ the monotonicity of $p$ gives a lower bound $`5/(5+1.065^5)>0.784`$ on the first side and an upper bound $`5/(5+1.73^5)<0.244`$ on the second. The [calibrated heat allowance](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md#original-mass-and-sampling) is below $`2^{-13N-217}`$ for $N$ free bundles. Even allowing $1/1000$ for heat, quarter error on the actual pair leaves the sampled XOR on the correct side of $1/2$ by at least $`\gamma=1/200`$. The same holds for an XOR sampler. No orientation bit enters this last comparison.

For $`1/4\lt e<1/2`$, let $`\eta=1/2-e`$. Take the first $h$ with $`2(4/5)^h\le\eta/4`$, and $`L+1=\lceil(4/3)^h\rceil`$. The probability of the wrong bit at the floor on the first side is at most $`(1.065\cdot 3/4)^h`$, on the second at most $`2(4/(3\cdot1.73))^h`$. Each is below $`\eta/4`$. Since $`N\ge h`$ the heat allowance is smaller still. Take $`\gamma=\eta/2`$. Both $L$ and $`1/\gamma`$ are polynomially bounded in $`1/\eta`$.

## Relative counts and the conditional implication

For clarity the reduction starts with a simple six-regular graph on $n$ vertices. Grant [the insertion procedure](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md#count-by-inserting-edges). Start from a cycle factor with known count. Before each of $m=2n$ missing edges $uv$ is added, both endpoints have a spare slot. Let $q,s$ be their individual vacancies. Read the vacancy $t$ of $u$ after attaching one square by a bridge to $v$. The square has seven choices at a vacant $v$ and five otherwise. The joint vacancy and insertion ratio are
```math
 b=((5+2s)t-5q)/2,\qquad
 Z_{\rm after}/Z_{\rm before}=q+s-b .
```
Read just the root component in each test. The formulas hold also when an insertion joins previously disconnected components.

For relative error $`\epsilon`$ and failure probability $`\delta`$ in $(0,1)$ take $`\tau=\epsilon/(200m)`$ and $`J=3m\cdot\mathrm{bitlength}(\lceil1/\tau\rceil)`$. Return one for the empty graph. For each of the three vacancies bisect $`[1/2,1]`$ down to length at most $`\tau`$. At most $J$ thresholds are tested. At each one, take a fresh majority on
```math
 \left\lceil\mathrm{bitlength}(\lceil J/\delta\rceil)/(2\gamma^2)\right\rceil
```
independent samples. A majority of ones selects the lower half. Hoeffding bounds the conditional probability of a wrong separated decision by $`\delta/J`$. On joint success, choices inside the slack band can be arbitrary. The true vacancy stays within $`\tau`$ of each surviving interval and within $`2\tau`$ of its reported midpoint. As in the insertion proof, clip each ratio to $`[1/2,1]`$. The sum of absolute log errors is at most $`36m\tau<\epsilon/2`$. Thus relative error is at most $`\epsilon`$ with success at least $`1-\delta`$. All comparisons and products require polynomial bit lengths.

Use [Sly and Sun, Theorem 1 and Section 4](https://arxiv.org/pdf/1203.2602#page=20) at unit activity, since $`1>5^5/4^6`$. As in [the verified degree-six transfer](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md#original-size-and-complexity-claim), the cubic Max-Cut gap reduction uses fixed simple gadgets and fills the missing degrees once, so our six-regular input suffices. Composing that randomized reduction with the amplified quantum estimates gives $`\mathrm{NP}\subseteq\mathrm{BQP}`$.

Conversely assume this containment. On the recognized labels count the two marker sectors to small relative error with the [affine hashing argument](testing-a-degree-seven-ceiling-on-the-entire-two-route-prism-conflict-graph.md#complexity-consequences-and-converse), applied to labelled selections and their deterministic polynomial-time verifier. Test zero first and amplify all NP calls. The argument works at any fixed accuracy, by increasing the fixed number of concatenations. For example take relative error $e/16$, aggregate failure $e/8$, and round the sector coin to within $e/8$. Normalization costs at most $2(e/16)/(1-e/16)$. For sufficiently large $N$ heat costs at most $e/8$. Enumerate the bounded smaller logical systems, including the positive-gap masses, to sufficient precision. Apply the physical sign and choose the first tap by a fresh fair bit. At any temperature simultaneous complementation preserves the observed comparisons and the logical word, giving uniform orientations conditional on XOR. This proves the converse. At $e=1/2$ two independent fair bits suffice unconditionally.

## Size of the actual query

Write $d$ for amplifier depth including the eighty levels, $a,b$ for order and size of the connected vacancy source, and $c,j$ for vertices and side squares in the comb. There are $K=5^d$ copies of the source plus comb in **one** signal graph and $I=(K-1)/4$ interior parents. Its order is $I+K(a+c)$ and edge count is
```math
 E=I+K-1+K(b+c+j+1).
```
Include every branch anew. The comparison has $T=2+L+h(E+1)$ triangles. Each has three flags, each flag requires two Latin cells in total, each cell has nine labelled triples, and each label contributes nine service variables. Hence $V=486T$. The registered sizes are
```math
 M=6\lceil(3+3V)/6\rceil,\quad N=38M/3,\quad R=2N+31,\quad
 P=(7R+6)N/2.
```
The file has $570P$ or $750P$ clauses, $90N$ frame pins, $30(2+4V)+14$ observed pairs and two unused names. Both counts acquire the common multiplier
```math
 2^V3^{M-3V}\,2^{29(N-2-4V)-14}.
```
The first factor counts logical completions and the second counts compatible named lifts. The default boundary need not have a unique independent set.

The [physical adapter](../experiments/one_open_triangle_at_the_degree_six_prism_marker.py) calls the ordinary printer at full repetition and passes only the four received fields to the proposed sampler. Inversion is handled by the choice of label and program. The adapter reads only the returned XOR. Its running time includes constructing every comparison. The depth is $`O(\log(1/\tau)+1)`$, so all these prices, including physical expansion, are polynomial. They can be impractically large.

## Scope of the checks

Scientific source `d1700427`. Run `check_one_open_triangle_at_the_degree_six_prism_marker.py` and `check_the_two_names_of_a_prism_with_one_open_triangle.py` from `experiments/` with NetworkX and NumPy.

* At five contacts and four free positions the first graph is three triangles sharing a hub, queried at that hub. The second connects a new root to the hubs of two disjoint two-triangle fans. The signed input test through the indexed service occurrences gave $`17{,}210{,}368`$ versus $`71{,}744{,}535`$ on the first, $`194{,}264{,}244{,}901`$ versus $`50{,}000{,}000{,}000`$ on the second. The difference in marker probabilities exceeds $0.60$. Both signs were checked with complete service words. The unbroken receiver rejected the exception. The degree-five backend rejected the first graph. The exact residual backend of the path sampler verified all five suffix weights individually. A separate cut enumeration reproduced the first total at cut size 15. It was stopped during the second large cut. The test uses the independent residual recurrence for both cases.
* A single explicit five-child level above bridged triangles and terminal squares had 36 vertices, with partition $26^5+20^5$. The two-root test expanded both disjoint copies. At threshold $3/4$ and tolerance $1/128$ the full calibrated comparison on a triangle would instead have about $`8.50\cdot10^{154}`$ registered pivots. Its inventory was calculated exactly by integer arithmetic. It was not printed.
* For $`K_7`$, $`K_{6,6}`$ and two disjoint copies of $`K_7`$, the three insertion simulations used 546, 1,008 and 1,176 threshold decisions. The reference counts are 8, 127 and 64. Replaying the input ratios with outward rounding through the full amplifier and choosing either reply inside the transition gave 8.00437, 127.03907 and 64.02605 to within $`10^{-5}`$. The [earlier comparison](../experiments/degree_six_counts_from_prism_flags_four_steps_apart.py) gave 8.00437, 127.01346 and 64.03316 at the same precision with different possible transition replies. At relative tolerance $1/5$ and failure $1/10$ the quarter-error schedule here charges 141,960,000, 282,240,000 and 329,280,000 draws, respectively, a factor of 625 below that earlier sufficient schedule. These are charged oracle calls. The simulation supplied threshold decisions from the true source counts.
* [Measured frames](../experiments/check_the_two_names_of_a_prism_with_one_open_triangle.py) used a decoded carrier with the true heat exponent. One 55,480-bundle test interchanges two terminal targets. Its open-path lengths are 1, 1 and 2, with no closed orbits. It reads the silent mode at a fixed flag, or complements the corresponding singleton. Both signs change the XOR counts from $(1,0)$ to $(1,3)$ on 175,034 observations. A separate check with one root on a three-cycle uses $h=1,L=4$, giving $(4,15)$ on 184,756 bundles and 583,274 observations per sign. All 16 actual lifted exteriors, including six positive-temperature draws, were checked for their measured bits and energy. Both tests start after signed print decoding.
* `lean -t0 -DwarningAsError=true lean/OnePrismTriangle.lean`, Lean 4.19.0. `modes`, `tap` and `robust` use `propext`, `Classical.choice` and `Quot.sound`. The cleared endpoint inequalities `high` and `low` use no axioms. This verifies the suffix calculation, oriented logical test and probability margins. It grants the compiler interpretation, the earlier amplifier theorem and the complexity reductions.
