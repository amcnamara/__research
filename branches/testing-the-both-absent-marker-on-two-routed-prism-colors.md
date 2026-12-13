# Testing the both-absent marker on two routed prism colors

Family 947. Use [the numbered three-cycle input](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md), including the original thermal strength, one selected old shore, disjoint measured pairs, frame and two unmeasured names. Restrict its recovered endpoint cells to simple $K_{3,3}$, each with one complete private color and two routed colors nominating **different** rotations. Test the local rotation in which neither nomination is selected. All activity weights below are one.

**Decision.** Even when the two marked flags are adjacent and have just four other neighbors each, a uniform polynomial-time quantum procedure sampling this single XOR to total variation $1/4$ on the whole class implies $\mathrm{NP}\subseteq\mathrm{BQP}$. The graph may have high degrees away from those endpoints. With three other neighbors each the known classical procedure suffices. This identifies a restricted acquisition problem. Its general sampler at four neighbors remains open. Under the external premise $\mathrm P=\mathrm{BQP}$ the missing procedure would imply $\mathrm P=\mathrm{NP}$.

The construction uses the calibrated linear three-cycle compiler with ordered triples and its explicit default. It makes its own independent-set encoding of a SAT instance. Membership in a narrower image of any particular upstream guarded-gate translator is not assumed or established.

## One unit interaction per cell

Grant the [two routed colors and their recovered multiplicities](joining-shared-color-parities-at-both-values-of-the-prism-marker.md) and [the earlier two-shore comparison](one-edge-in-both-degree-six-prism-shores.md). The latter allows two surviving old shores each carrying a different calibrated graph. Here a **single graph** must carry the comparison. The observed XOR can also have an inversion known from the numbered input.

[Unit construction](../experiments/unit_independent_sets_with_a_both_absent_prism_marker.py), `2dd393f7`. In a loopless conflict graph make one Latin cell for each edge, repeating edges as necessary until each participating vertex occurs at least twice. Put the distinguished ordered edge $X,Y$ first. The local color at $(a,b)$ is $a+b$ modulo three. The two nominations are $(0,1)$ for the first vertex and $(0,2)$ for the second. For each vertex cycle through **all** its occurrences, without separating left from right. Give a nominated corner the home color of the next nominated corner in its cycle. A shift from position 1 to position 2 is allowed. The receiving rule uses the two remaining locations of each home color to find the missing corner, independently of its ordinal.

Every routed color has two occurrences in one cell and one in a different cell. Each of the three row families is cubic. The two retained edges have distinct ends and the moved edge has two new ends, so no pair repeats. The only local choices compatible with the private color are rotations 0, 1 and 2, corresponding to neither vertex, just the first and just the second. The color equations enforce equality around the vertex cycles. Therefore the labelled solutions are in bijection with independent sets of this graph, with no activity adjustment, even with parallel contacts. The edge $(0,0)$ of the first cell is selected precisely when $X,Y$ are both absent.

Use the empty independent set as the inverted default, selecting rotation 0 in every cell. For ordinary polarity take the singleton $X$ instead. Within every row of each class list the true slot first. Put $(0,0)$ of the first cell in slot 1 (inverted) or 2 (ordinary), numbering slots from 1. Apply the [linear compiler](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md) in class order. At $c$ cells this gives $m=9c$ intermediate rows and $V=9m$ service variables. Every successor cycle advances through the three classes, with distinct rows. Each successor preserves default truth. The expanded service default and its fixed first edge fillings are independent of the graph at fixed size and polarity. With zero bundle offsets, placing the spin on the first physical name of each bundle gives the same compatible exterior, including the internal comparisons at the reserved tap as in the compiler. For the ordinary polarity and our inverted default the output XOR is zero in either case. At fixed size and polarity the same clauses, pins, targets and output names suffice. Only the source partners of the appropriate measurements vary.

## One threshold in one conditioned graph

We use the standard [vertex cloning identity for independent sets](https://arxiv.org/pdf/1007.1146#page=5), giving its elementary calculation here. Let $G$ be a simple graph on $n$ vertices and $1\le k\le n$. Choose an even $s\ge4$. Replace each vertex by $s$ mutually independent copies, and each edge by all cross conflicts between its copy sets. A nonempty support $I$ of occupied original vertices is an independent set. Each occupied vertex has $2^s-1$ choices of nonempty copy subsets. The number of nonempty clone selections and the competing weight are
```math
 Q=\sum_{\varnothing\ne I\text{ independent in }G}(2^s-1)^{|I|},
 \qquad B=2^{s(k-1/2)}.
```
Implement $B$ by $s(k-1/2)$ mutually independent vertices, each adjacent to every clone. If any clone is taken there is one bank configuration. Otherwise there are $B$. To make the file length independent of the graph, a missing original edge contributes $s^2$ repeats of one existing clone-bank conflict. Neither $Q$ nor a witness enters generation.

Start a new edge $X,Y$. In the **direct** version join both of them to every clone. In the **bounded** version add $d\ge1$ mutually independent common neighbors, each also joined to every clone. No other edges touch $X,Y$. This is a connected graph. Every vertex has at least two contacts, including the bank at $k=1$. No tying or isolated padding cell is used. The numbers of cells in the two versions are
```math
 1 + ns\cdot s(k-1/2)+\binom n2s^2+
 \begin{cases}
 2ns & \text{direct},\\
 d(2+ns) & \text{bounded}.
 \end{cases}
```
In the direct version a nonempty clone choice prohibits both marked vertices. Otherwise the three alternatives are equipriced. In the bounded version a nonempty choice prohibits every common neighbor, leaving all three alternatives. With no clone selected and both marked flags absent there are $2^d$ choices of common neighbors, while either marked occupation forbids all of them. Thus in **marker membership** order the two pairs of solution counts are
```math
 (Z_0,Z_1)_{\rm direct}=(2B,B+Q),\qquad
 (Z_0,Z_1)_{\rm bounded}=(2B+2Q,2^dB+Q).
```
These are actual multiplicities. Multiply both by $2^V3^{U+3}2^{29(N-T)-14}$ for named floor counts, with $U$ spare edges, $N$ bundles and $T=2+4V$ whole links. Exchange the two coordinates for inverted polarity. The [restoration bound](joining-shared-color-parities-at-both-values-of-the-prism-marker.md#restoring-the-actual-two-name-law) changes the probability by at most $2^N w^{2N+31}$, with $w<2^{-7}$. This keeps the true temperature. There is no conditioning on a rare measurement outcome during the calculation.

### Error margin and complexity

For precision parameter $a\ge1$ use $s=2(n+d+a+2)$, taking $d=0$ in the direct formula for $s$. The direct marked degrees then grow with $ns$. If $\alpha(G)<k$ we have $Q/B\le2^{n-s/2}$. If $\alpha(G)\ge k$, then $(1-2^{-s})^k\ge1-k2^{-s}\ge1/2$, giving $B/Q\le2^{1-s/2}$. Before normalization the coefficient of $B$ in the total is 3 or $2^d+2$ and that of $Q$ is 1 or 3, respectively. Dividing the smaller phase by the dominant phase bounds its probability by $2^{-a}$ on either promise. Thus the floor probability of membership is within $2^{-a}$ of the following endpoints.

| Model | $\alpha(G)\ge k$ | $\alpha(G)< k$ |
|---|---:|---:|
| Direct | $1$ | $1/3$ |
| $d$ common neighbors | $1/3$ | $2^d/(2^d+2)$ |

For $d=4$ half the separation is $5/18$. Take $a=10$. Even after $1/4$ sampling error, $2^{-10}$ calibration error and the registered thermal tail below $2^{-10}$, the mean lies more than $1/40$ to the correct side of $11/18$, or $7/18$ after inversion. The direct case has still more room at its own midpoint. A majority of the decision statistic is unnecessary. Threshold the empirical mean of 2,048 fresh XORs at the appropriate midpoint. Hoeffding gives one-sided failure at most $\exp(-2\cdot2048/40^2)<1/3$. The same reduction accepts a two-name sampler by applying XOR. Conversely a fair first bit and an independent XOR restore both names by global complement symmetry.

For fixed $d,a$ the construction has $O(n^4)$ cells. The calibrated compiler uses linearly many bundles in this number and at most quadratic size after explicit repetitions. A uniform quantum sampler with the promised error therefore decides the independent-set threshold in BQP. For example, from a 3-CNF, use one vertex per literal occurrence, a clique in each clause and all edges between opposite literals, asking for as many vertices as clauses. Each independent selection at this threshold extends to a satisfying assignment and every satisfying assignment supplies a selection. This proves the stated implication. The known [positive-error converse using amplified NP queries](exact-cover-in-the-measured-ordinary-word-of-a-homogeneous-planar-sat-prism.md) applies to these inputs if $\mathrm{NP}\subseteq\mathrm{BQP}$.

More generally, with any fixed positive TV error strictly below half the tabulated separation, increase $a$ by a constant and use enough independent calls for the remaining gap. The direct comparison thus reaches every fixed error below $1/3$. For three common neighbors the half-separation is $7/30$, below the requested quarter. The [received interval reader](../experiments/two_route_marker_odds_without_counting_prism_completions.py), `77bff7d8`, already suffices at a quarter when each endpoint has at most three other neighbors. In the unit case, conditioned on absence of both endpoints, including either endpoint demands deletion of at most three neighbors, so each of the two occupied-to-absent ratios lies in $[1/8,1]$. This is the [old vacancy bound](one-bounded-vacancy-census-at-the-degree-six-prism-threshold.md). The both-absent probability lies in $[1/3,4/5]$, leaving slack for the temperature and rounding. Only the two marked degrees are bounded in the new lower comparison.
