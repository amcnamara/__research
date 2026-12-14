# A degree-seven ceiling on the entire two-route prism conflict graph

Family 947. Work on the [measured numbered prism](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) at registered strength. Take the [single surviving shore with one private color and two distinct nominations per cell](testing-the-both-absent-marker-on-two-routed-prism-colors.md). Use the original signed triple list, pins, disjoint pairs and two other free names as input. The tap reads the rotation in which neither of its flags is selected, with a recoverable inversion. The conflict graph is on identified flags. Require it to be simple and connected. No two cells have the same unordered pair of flags.

**Decision.** At maximum degree six, a classical polynomial-time rule samples the two-name XOR within total variation $1/4$. At maximum degree seven the existence of a uniform polynomial-time quantum procedure with this guarantee is equivalent to $`\mathrm{NP}\subseteq\mathrm{BQP}`$. In the bipartite subfamily at maximum degree seven, quarter-error XOR sampling and relative approximation of bipartite independent-set counts are equivalent under randomized polynomial oracle reductions. The lower reductions use only flag degrees **two through seven**. Each recovered circuit has between two and seven occurrences even counting the marked cell. The joint two-bit version has the same conclusions.

This gives a conditional target. The degree-seven sampler for all these inputs remains open. Under the external premise $`\mathrm P=\mathrm{BQP}`$, constructing it would prove $`\mathrm P=\mathrm{NP}`$. Nothing here establishes this premise. The measured program lies in the calibrated linear three-cycle compiler. There is no assumption that a particular upstream guarded formula translator generates it.

## What changes at seven

At six use the single-graph part of the [eight-layer enclosure](connected-unit-counts-from-a-prism-edge-with-equal-neighborhoods.md#eight-layers-suffice), `92bd2e2f`. Recover the simple graph and the marked edge by `RotationFactors`. Deleting either endpoint leaves at most five other neighbors at its partner, and any subsequent deletion leaves at most five children. The earlier integer intervals enclose the probability of selecting either endpoint with width at most $5885952/11803207$. The rounded midpoint plus thermal correction stays within a quarter. Complement as needed. This use needs only one graph, with no second shore or rooted isomorphism test. Its constant work per observed neighborhood is large.

At seven the [earlier calibrated banks](reading-one-both-absent-rotation-on-bipartite-untied-prism-cycles.md) can exceed the degree budget away from the marker. The [reciprocal twenty-child comparison](counting-independent-sets-through-one-silent-reciprocal-prism-rotation.md) uses a different color requirement and an internal vertex of degree at least twenty. The [older degree-six vacancy census](one-bounded-vacancy-census-at-the-degree-six-prism-threshold.md) measures a majority of many signed parities. Here exactly two untouched names report the result. We give a new bounded-degree implementation of the root comparison, including a replacement for every leaf that would otherwise need a repeated contact.

Write the occupied-to-vacant count ratio at a root as $x$. Its vacancy probability is $1/(1+x)$. A new parent with six independent copies as children has ratio
```math
 f(x)=(1+x)^{-6}.
```
After joining two independent identical root graphs by their marked edge, the three admissible states have relative masses $1,x,x$. The both-absent probability is $1/(1+2x)$. Complete depth-eight trees with terminal ratios $2/65$ and $32/35$ give a probability difference above $0.5905$. With branching five the corresponding difference is below $0.4947$. The terminals are obtained by rooting the same complete bipartite graph with parts of sizes two and six on opposite sides. This numerical range alone would allow easy instances. The comparison below transmits an unknown count.

## Tuning with four-cycles

Use the [construction at e133cf65](../experiments/unit_degree_seven_at_a_both_absent_prism_rotation.py). The root of a four-cycle has two occupied and five vacant independent sets. A path ending in this rooted cycle, with $j$ new side cycles at each path site, realizes compositions of
```math
 T_j(x)=\frac{(5/7)^j}{1+x},\qquad 0\le j\le5.
```
Every attachment to a cycle uses a single ordinary edge. With a parent attached, each path vertex has degree at most $5+1+1=7$ and at least two. The cycles have only degrees two and three.

Let $`I=[1/9,8/9]`$. The image intervals have ends $9(5/7)^j/17$ and $9(5/7)^j/10$. They overlap consecutively because $`5/7\ge10/17`$. The first reaches above $8/9$ and the last below $1/9$. Given a rational target in $I$, iteratively choose the first $j$ for which its inverse lies in $I$. Each map is Lipschitz with constant at most $81/100$ there. Stop once this constant raised to the number of steps is at most the desired tolerance, and substitute the terminal ratio $2/5$. Both the target inversions and the final forward rational evaluation have polynomial bit cost. Each inverse multiplies the numerator and denominator size by at most a constant factor before reduction. The tree of blocks has logarithmic order in inverse tolerance.

### Leaf substitution and the spare port

Let $H$ be a connected simple component on at least three vertices with maximum degree six. Query vacancy at a vertex $v$ of degree at least two. Such a vertex exists. Fix an error budget $`0\lt w\le1`$ and set $`\eta=w/(128|H|)`$.

Delete the leaves of $H$ **once**, together. A remaining vertex with $`p>0`$ deleted neighbors previously had occupied-to-vacant weight multiplier $`2^{-p}`$. Replace its leaves by $p+1$ attached paths with side cycles, tuned to the following ratios within $`\eta`$:
```math
 \underbrace{4/5,\ldots,4/5}_{p\text{ times}},\qquad (10/9)^p-1.
```
The last ratio is in $I$ even at $p=1$ and $p=6$. The ideal new weight multiplier equals $`(5/9)^p(9/10)^p=2^{-p}`$. These are effective factors after removing constants independent of the core bits. Each ratio perturbation changes the log multiplier by at most $`\eta`$ because $`\log(1+x)`$ is 1-Lipschitz on nonnegative arguments. There are at most $`2|H|`$ paths. Normalization gives a pointwise ratio in $`[e^{-4|H|\eta},e^{4|H|\eta}]`$ between the core laws. Any vacancy probability changes by at most $`8|H|\eta=w/16`$.

The old core stays connected, possibly a single vertex in a star. Every replaced site gains exactly one in degree. Every unreplaced core site retains its original degree. All new vertices satisfy the required bounds. If $v$ is unreplaced, it has room for one more incident edge and we use it directly. If replaced, use as probe $u$ the root of its first path tuned to $4/5$. The first inverse uses $j=0$ and the tolerance requires at least one step. This probe has degree two before the next attachment. Let $r$ be its actual computed path ratio before attaching to $v$. The vacancy $q$ at $u$ **after** attaching the path obeys
```math
 1-q=\Pr(v\text{ vacant})\frac{r}{1+r}.
```
Indeed the edge prevents occupation when $v$ is present, and the path law separates when $v$ is absent. The known conditional factor exceeds $1/3$. Thus errors in $q$ grow by at most three in the decoded probability. These substitutions preserve bipartiteness whenever present.

## Comparing a vacancy at a threshold

Let $`q\in[1/2,1]`$ be the vacancy at the available probe, by erasing that vertex from any occupied independent set. Use rational $`z\in[1/2,1]`$ and tolerance $`0<\tau\le1/8`$. The fixed point $`\xi`$ of $f$ lies between $0.255$ and $0.256$ by substitution and strict decrease. Bisect the polynomial $x(1+x)^6-1$ to interval length $`\tau/64`$ and use the midpoint $`\xi'`$. Tune a path to $`\xi'/z`$ within $`\tau/32`$. Its actual ratio $A$ satisfies $`|A-\xi/z|<\tau/16`$. The target lies in $`[0.255,0.512]`$. The first path choice has $`j\le3`$ since the next image ends below $0.255$.

Add one edge from the root of that path to the probe. The path root now has ratio $Aq$, since the two subgraphs before this edge were independent. It has at most three side cycles, one continuing path edge and the probe edge, with room for the incoming parent. For $`|q-z|\ge\tau`$, the difference $`Aq-\xi`$ has the sign of $q-z$ and magnitude greater than $`\tau/8`$. This follows from $`\xi/z>1/4`$ and the error in $A$.

On $`J=[0.253,0.258]`$, $f$ reverses order and expands differences by at least $6/5$, since $`6/(1.258)^7>6/5`$. It maps either exterior interval to the other. Take the first even $`h\ge0`$ with
```math
 (6/5)^h\tau/8>1/200.
```
By then the iterate has left $J$ because $J$ has width $1/200$. Subsequent reversals preserve the side after an even number of steps. Add **thirty** more levels. The signed interval certificate below gives final ratios at most $1/32$ when $`q\le z-\tau`$ and at least $4/5$ when $`q\ge z+\tau`$.

At each level use a fresh parent and six disjoint copies of the entire previous rooted graph. Finally join two identical independent copies by one marked edge. Internal parents have six children and exactly one incoming edge. Each final root has six children and the marked edge. The graph is connected and simple with all degrees between two and seven. All these joins are bridges between formerly separate components, preserving bipartiteness.

### Counting every copy and restoring the marker

Let $m,n$ be the numbers of edges and vertices in the tuned source **after** joining the probe to the path root. Set $k=h+30$, $L=6^k$ and $U=(L-1)/5$. Including the marked edge the final graph has
```math
 2(Ln+U)\text{ vertices},\qquad c=2(Lm+6U)+1\text{ edges}.
```
Here $`L=O(\tau^{-\log_{6/5}6})`$, with exponent less than ten. This is a polynomial with a very large constant. We count the actual copies even in calculations that evaluate them by symmetry. The base source has order $`O(|H|\log(|H|/w)+\log(1/\tau))`$. No shared copy is used as an independent child twice.

Take exactly one [three-cycle Latin cell](../experiments/unit_independent_sets_with_a_both_absent_prism_marker.py) per edge with the tested edge first. All flag occurrence cycles are legal without padding. They have lengths equal to the graph degrees. Each local $00,10,01$ choice has multiplicity one. Use the empty set for the inverted default, or one marked endpoint alone for the ordinary default. Both are feasible without the unknown source count. The linear compiler uses $9c$ intermediate labels, $V=81c$ service variables and $2+4V$ whole bundle links. It uses $`N=76\lceil(3+3V)/6\rceil`$ free bundles and $30(2+4V)+14$ disjoint pairs. The [numbered decoder](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) identifies the common positive scalar and named lift multiplicity multiplying both counts. The physical XOR, undoing its fixed inversion, agrees on the ground with membership of the unique both-absent rotation. At the registered strength the probability of leaving the ground is at most $`2^N2^{-7(2N+31)}<1/1024`$. The printed size is polynomial even after all repetitions.

For low and high probe vacancy, the marker probabilities at the floor are respectively at least $16/17$ and at most $5/13$. Account for the thermal tail and $1/4$ sampling error. The reported bit mean is at least $2/3+1/48$ in the low case and at most $2/3-1/48$ in the high case. A pair sampler suffices by taking XOR. Conversely the signed XOR and an independent fair first bit give a pair by the symmetry flipping both untouched names.

## Recovering a relative count

Use the [vacancy self-reduction](one-bounded-vacancy-census-at-the-degree-six-prism-threshold.md). For a simple input on $`n>0`$ vertices of maximum degree six and $`0<\epsilon,\rho<1`$, put $`w=\epsilon/(16n)`$ and $`\tau=w/8`$. Repeatedly choose a remaining vertex $v$ of degree at least two and form the comparison only on its connected component. The component probability equals the global marginal because the independent-set law factors across components. The exact vacancy at $v$ is $Z(G-v)/Z(G)$. Accumulate its reciprocal and remove $v$. A remainder consisting of $m$ isolated edges and $s$ isolated sites contributes exactly $3^m2^s$. The empty graph contributes one.

For each chosen component, build the probe above and bisect $`[1/2,1]`$ until the interval has length at most $`\tau`$. For $`D=\mathop{\mathrm{bitlength}}\nolimits(\lceil1/\tau\rceil)`$ there are at most $nD$ threshold tests. At each query draw
```math
 1152\mathop{\mathrm{bitlength}}\nolimits(\lceil nD/\rho\rceil)
```
fresh XORs on that one signed input. After undoing the known inversion, empirical membership of at least $2/3$ moves the upper endpoint down to the threshold. Otherwise move the lower endpoint up. By the one-sided Hoeffding inequality the probability of a wrong answer outside the band is at most $`\rho/(nD)`$, even given the earlier history. With probability at least $`1-\rho`$ all separated decisions are correct. Whatever the other replies, the true $q$ stays between the lower endpoint minus $`\tau`$ and the upper plus $`\tau`$. The final midpoint errs by less than $`2\tau`$. Decode the pre-substitution vacancy and clip to $`[1/2,1]`$. The error is at most $`6\tau+w/16\lt w`$.

The log of the resulting product differs from the correct log by at most $`2nw=\epsilon/8`$. Exponentiating gives relative error at most $`\epsilon`$. The bisections, graph construction and integer decisions all have polynomial bit cost in $`n,1/\epsilon,\log(1/\rho)`$. A single inverse branch of the tuning computation has at most a constant additive effect on numerator and denominator bit lengths. No threshold computation uses the unknown count. The `physical` adapter makes the full registered query and transmits only the public numbered rows, frame pins, measurements and tap.

### Complexity consequences and converse

The unit activity satisfies $`1>5^5/4^6=3125/4096`$. Use the randomized reduction of [Sly and Sun, Theorem 1 and Section 4](https://arxiv.org/pdf/1203.2602#page=20) from the hard approximation gap for cubic Max-Cut to independent-set counting at degree six. Any loops force vacancy and parallel conflicts can be simplified. Our reduction supplies the needed relative count on all degree-at-most-six graphs. Amplifying the bounded-error subroutines and composing with that randomized reduction gives $`\mathrm{NP}\subseteq\mathrm{BQP}`$ from a uniform quantum sampler. This conclusion uses the reduction itself, rather than treating a quantum approximation scheme as a classical randomized one.

In the reverse direction assume $`\mathrm{NP}\subseteq\mathrm{BQP}`$. Recover the graph from the signed input. Estimate its independent-set count and the count after deleting both marked vertices. The ratio is the target ground membership. Here are explicit parameters for the [NP-assisted counting argument](connected-unit-counts-from-a-prism-edge-with-equal-neighborhoods.md). For a graph on $m$ vertices with count $Z$, concatenate 2,048 arbitrary independent sets. For each $`j=0,\ldots,2048m`$ use fresh uniform affine binary maps to $j$ bits. Test by an NP query whether at least one such concatenation maps to zero. The number of hits has mean $`Z^{2048}2^{-j}`$ and variance at most its mean by pairwise independence. Existence has probability at most $1/16$ for mean at most $1/16$, and at least $15/16$ for mean at least 16 by Chebyshev. Amplification and union bounds suffice to answer all separated tests on both graphs with probability at least $99/100$. The last power with majority yes lies within five of $`2048\log_2 Z`$. Integer bisection for the 2,048th root of the corresponding power of two, rounding within $1/1024$, gives relative error below $1/100$. The two estimates change the ratio by at most $2/99$ on success. Clipping to the unit interval, rounding to a grid of mesh $1/1024$, adding possible failures and the thermal tail still costs less than a quarter. This argument does not assume exact quantum counting.

For bipartite graphs, use [Cai et al., Corollary 3](https://arxiv.org/pdf/1311.4451#page=4) at degree six. Every comparison retains bipartiteness. The reverse follows by the [three induced bipartite counts](reading-one-both-absent-rotation-on-bipartite-untied-prism-cycles.md#from-relative-counts-to-the-entire-measured-exterior) with the true positive-gap race. The resulting equivalence is with relative approximation of $`\#\mathrm{BIS}`$. It makes no general NP-hardness claim under that restriction.

## Evidence and limits

[Lean check](../lean/SevenContactRotation.lean) `af7601b0`, after search capture `62be34cc`. The earlier [integer step proof](../lean/SilentPrismRotation.lean) concerns a different recurrence. `SevenContactRotation.expansion` proves the real finite-difference inequality by factoring a sixth-power difference. `brackets` locates the fixed point by endpoint comparisons and verifies the two exterior crossings. `certificate` checks the integer inequalities at all thirty levels on a grid of millionths. `thirty` proves that any pair of nonnegative inputs on opposite exteriors is sent beyond the two stated bounds. `marker` gives the actual margin after heat and observation error. At trust zero the certificate uses only `propext`. Each of the other four uses `propext`, `Classical.choice` and `Quot.sound`. The graph realization, choice of precision, asymptotic complexity, count reductions and published hardness theorems are separate arguments.

    cd /Users/amcnamara/Workspace/math
    ~/.elan/bin/lake env lean --trust=0 -DwarningAsError=true /Users/amcnamara/Workspace/pnp/lean/SevenContactRotation.lean

Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The clean archive of the signed file produced the same declarations and axiom lists.

The [construction checker](../experiments/check_unit_degree_seven_at_a_both_absent_prism_rotation.py) and [measured replay](../experiments/check_the_two_degree_seven_prism_taps_on_measured_bundles.py), `a064354c`, distinguish three scales.

* Exact enumeration inside biconnected blocks independently verifies 101 tuned paths, all leaf counts one through six including the full star, and the probe relation. Empty, singleton and isolated-edge inputs require no query. Explicit construction and blockwise counting for one level of copying used a four-cycle, six-cycle and seven-clique as input. Their graphs have respectively 1,754, 1,778 and 1,790 vertices and 2,101, 2,125 and 2,305 cells. Both recovered polarities retain every distinct edge. The earlier exact pruner agrees on the first and third and refuses the induced six-cycle. The source probabilities in these finite controls are themselves easy to evaluate.
* The comparison search uses 42 actual component probes and 582 outward-rounded recurrence tests on the six-leaf star, six-cycle, seven-clique, complete six-by-six bipartite graph, seven-vertex wheel and a five-site path with three isolates. Exact counts are $65,18,8,127,19,104$. Both directions of maximal synthetic bias give estimates within five percent. At 70 levels one query represents more than $`10^{58}`$ cells. These large comparisons use integer bounds on identical copies. They do not build that many cells or query a physical sampler. At depth 100 the terminal separations for branching five and six are about $0.4817363$ and $0.5906749$.
* For the two physical names use two identical complete bipartite graphs with parts of sizes two and six. Join one chosen root of each by the marked edge. The only change in the second graph is the side on which the two roots are taken. A root in the larger part gives occupied-to-vacant odds $32/35$, one in the smaller part gives $2/65$. With roots in the larger part the degree-six [existing edge interval](../experiments/seven_or_eight_matched_layers_at_a_prism_edge.py) contains the probability of at least one active endpoint in $`[3743/5791,3747/5795]`$. The maximum degree increases to seven when switching sides. Both the previous exact solver and the [range estimator](when-a-two-route-prism-marker-needs-no-completion-count.md) suffice on **both** of these 25-cell controls. Their two different neighborhoods are visible. They test the sign, simple contact counts, common default and two endpoint values, independently of the growing transfer.

Each measured control uses a decoded frame with 76,988 free bundles and 243,074 observations. At each polarity the two sources share the same tap and all target bits. There are 5,340 partner changes at ordinary polarity and 3,120 at inverted polarity.

| Roots | Maximum degree | Counts before common factor | XOR at names 125249, 125250 | Inverted XOR at 123239, 123240 |
|---|---:|---|---:|---:|
| In the larger part | 6 | $(2240,1225)$ | $35/99$ | $64/99$ |
| In the smaller part | 7 | $(260,4225)$ | $65/69$ | $4/69$ |

Both membership choices were lifted and scored for each of the four received comparison lists. All eight exterior assignments passed every signed pair and gave the specified output with zero spin excess. The probabilities in the table use both masses, with a thermal allowance below $`2^{-2000}`$. These tests use identity-numbered decoded bundles. Full microscopic parser controls are recorded [separately](testing-the-both-absent-marker-on-two-routed-prism-colors.md#original-numbered-tests-with-a-common-word). Both Python checks reproduced byte-for-byte in the clean archive.

    python3 -B experiments/check_unit_degree_seven_at_a_both_absent_prism_rotation.py
    python3 -B experiments/check_the_two_degree_seven_prism_taps_on_measured_bundles.py
