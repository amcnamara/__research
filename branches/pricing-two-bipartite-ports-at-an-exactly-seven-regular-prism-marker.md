# One silent prism rotation with two opposite bipartite deficits

Family 947. Use the [numbered three-cycle input](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md), the registered positive temperature and one surviving shore. Each Latin cell has a private color and two routed colors nominating distinct rotations. Recover a **simple, connected, bipartite, seven-regular** graph on the flags, with one contact per edge. The pair of untouched names tests the rotation in which both marked flags are absent. Their physical XOR may be complemented. The decoder knows its sign from the measurements.

**Decision.** At total variation $1/4$, sampling this pair or just its XOR is equivalent under randomized polynomial oracle reductions to relative approximation of $`\#\mathrm{BIS}`$. More generally this holds for each fixed positive tolerance below the [seven-contact threshold](locating-the-error-threshold-for-one-unit-rotation-under-seven-contacts.md)

```math
 D_* = 0.295337444863390211\ldots .
```

The earlier classical rule covers equality. The lower reduction includes no prescribed output when the queried vacancy is in a small ambiguity interval. It always asks for **one** two-name law per instance. It gives no NP-hardness conclusion for the bipartite restriction.

## Prior results and the remaining operation

The [maximum-degree construction](testing-a-degree-seven-ceiling-on-the-entire-two-route-prism-conflict-graph.md), `92e1b665`, can leave degree two. The [regular construction](pricing-a-single-silent-rotation-on-exactly-seven-regular-conflicts.md), `8234dbf8`, uses a graph with a single vertex of degree six and every other vertex of degree seven. Bipartiteness forbids that port. The degree sums of the shores would be unequal modulo seven.

Grant [Narang, Appendix B, Lemma B.1](https://arxiv.org/pdf/2610.38164#page=15). The chain of complete bipartite graphs with one edge removed, the reflected copy, exponential convergence to a matrix of rank one, and hardness of the **whole** regular partition function are prior results. Here the two copies also have a distinguished direct edge, and the question is the normalized probability of a specified event at that edge. We give an exact finite bound that remains valid for correlated endpoints. We also need to tune the two equal vacancies, amplify the comparison, and recover the cost of a deletion with the altered weights.

There are two source choices. The first uses [Cai et al., Corollary 3](https://arxiv.org/pdf/1311.4451#page=4) only at **maximum** degree six and activity $`77/100>5^5/4^6`$. It can start at arbitrary degrees up to six, with repeated conflicts collapsed since repetition has no effect on an independent set. The second uses Narang's regular whole-count theorem at degree seven and activity one. It gives much smaller branches, including an explicit finite calibrated path. Both constructions produce the same promised output class.

## Charge the terminals before any normalization

Write a table in row and column order vacant, occupied. A connecting edge and a copy of $`K_{7,7}`$ with one edge removed have respective tables

```math
 B=\begin{pmatrix}1&1\\1&0\end{pmatrix},
 \qquad T=\begin{pmatrix}127&64\\64&1\end{pmatrix}.
```

The second counts by the two exposed endpoints. If both are empty, an independent set of the remaining complete bipartite graph can use either side, with the empty choice counted once. If just one endpoint is occupied the six vertices on that side are free. If both are occupied all twelve others are excluded.

Connect $L$ copies end to end, using an edge also at each external end. The table as a function of the **external** occupancies is

```math
 D_L=B(TB)^L=\begin{pmatrix}a_L&b_L\\b_L&d_L\end{pmatrix},
 \qquad TB=\begin{pmatrix}191&127\\65&64\end{pmatrix}.
```

Reversal gives symmetry. Multiplication gives $`127(a_L-b_L)=65d_L`$ and $`b_{L+1}\ge191b_L`$, starting at $`b_0=1`$. The [finite calculation](../experiments/two_bipartite_ports_at_a_seven_regular_prism_rotation.py), `35b58ba2`, yields

```math
 r=b_L/a_L,\qquad
 \delta_L=\frac{b_L^2-a_Ld_L}{b_L^2}=\frac{3969^L}{b_L^2}\le4^{-L},
 \qquad D_L(i,j)=a_L r^{i+j}(1-\delta_L)^{ij}.
```

Take a connected bipartite half with one distinguished root, reserving its last edge for the marker. Reflect all vertices and edges, with the shores interchanged. Pair each remaining unused incidence to the matching unused incidence in the other half using a **fresh** chain. Distinct incidences at the same vertex get different chains. Close the marker directly between the roots. Every chain connects opposite shores, including when several start at the same vertex. All edges are simple, all final degrees are seven, and the marked edge connects the two halves. The graph is connected. No edge is a bridge, since either component after deleting a bridge would have the impossible single deficit.

Let there be $U$ chains. Temporarily use $`a_L r^{i+j}`$ on each. The two halves now interact only by the direct mark. Their internal distributions can be arbitrary. On a complete assignment of their vertices let $j$ be the number of those chains whose two external vertices are both occupied. Relative to this temporary law the true unnormalized mass is multiplied by $`(1-\delta_L)^j`$, between $`1-U\delta_L`$ and one. This statement includes incompatible assignments of weight zero. Normalization changes any event probability by at most $`U\delta_L`$ if $`U\delta_L<1`$. Indeed its probability after the change is at least $`1-U\delta_L`$ times the old one. Apply the same inequality to the complement.

[OppositeBipartitePrismPorts](../lean/OppositeBipartitePrismPorts.lean), `da2a7a03`, formalizes `determinant`, `terminals`, `loss_bound`, `normalize` and `event`. The last applies to arbitrary nonnegative weights of positive sum, any function into $`[0,1]`$ and any exposure count bounded by $U$. It uses Bernoulli's inequality `one_add_mul_le_pow`. Capture `1e028c34` preceded the search. The earlier `IndependentBlockSum.cold_block_cap` bounds a different quantity, the weight of one ground state. Lean 4.19.0, Mathlib `c44e0c8e`, checked the file at trust zero with warnings as errors, including from the signed archive. All five declarations use only `propext`, `Classical.choice` and `Quot.sound`. The table-to-graph identification and the reductions below are separate mathematical steps.

## One physical decision from two equal vacancies

A chain in the temporary law supplies factor $r$ per occupied external endpoint. Equivalently it supplies child odds $`x_L=r^{-1}-1`$. By multiplying the first row,

```math
 x_0=0,\qquad x_{i+1}=\frac{65+64x_i}{191+127x_i},
 \qquad 0.37265\lt x_L<0.373\quad(L\ge3).
```

The fractional map is increasing. The third iterate gives the lower bound and $0.373$ maps strictly below itself. A full branch with six equal children applies $`F(x)=(1+x)^{-6}`$ to the child odds. A branch of height $h$ above the chain ends provides odds $`F^h(x_L)`$ and requires $6^h$ chain slots and $(6^h-1)/5$ vertices in the half. Height zero is a free slot.

In the temporary half let the connected probe have one open vertex with vacancy $`u\in[1/2,1]`$. To compare $u$ to $`z\in[1/2,1]`$, attach that vertex and five equal side arms to a new vertex. If $y$ is the odds of an arm, the new ratio is $`u(1+y)^{-5}`$. Both constructions achieve

```math
 |(1+y)^{-5}-\xi/z|<\tau/16,
 \qquad \xi=F(\xi),\qquad 0.255<\xi<0.256.
```

Here $`\tau`$ is the allowed vacancy ambiguity. If $`|u-z|\ge\tau`$, the new ratio lies on the correct side of $`\xi`$ by more than $`\tau/8`$. The [six-child expansion](testing-a-degree-seven-ceiling-on-the-entire-two-route-prism-conflict-graph.md#comparing-a-vacancy-at-a-threshold) now uses the least even $k$ with $`(6/5)^k\tau/8>1/200`$ and thirty additional levels. Its trust-zero crossing and iteration checks are in [SevenContactRotation](../lean/SevenContactRotation.lean). When $`u\le z-\tau`$ each final root has odds at most $1/32$, and when $`u\ge z+\tau`$ the odds are at least $4/5$. The final unconstrained halves are equal and independent under the temporary law. Include their direct edge. The allowed root states have masses proportional to $1,x,x$ for their common odds $x$. Hence the silent rotation has probability at least $16/17$ or at most $5/13$ respectively.

Use [one unit cell per contact](testing-the-both-absent-marker-on-two-routed-prism-colors.md), with the direct edge first. Every flag now has a seven-position circuit. The public all-inactive choice works when the tap inverts membership. When the tap reports membership use only one marked endpoint active. The default in each case has physical XOR zero and requires no solution of the source. Correct the known inversion in the samples. Every labelled selection has the same positive lift factor at the floor. The [numbered compiler and receiver](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) give fair first name conditional on the XOR, and thermal error below $`2^{-13N-217}`$ at $N$ bundles. Thus a calibrated comparison needs only the requested two names.

For quarter error take $`\alpha=1/32`$. For other positive tolerances $`e\lt D_*`$ fix a positive rational $`\alpha\le D_*-e`$ and use the [additional even levels](locating-the-error-threshold-for-one-unit-rotation-under-seven-contacts.md#every-smaller-fixed-error-transmits-a-count) from `b6ec6eb2`. They give a separating midpoint with floor half-gap greater than $`D_*-\alpha/4`$. There are at least $`36^{3+\mathop{\mathrm{bitlength}}\nolimits(\lceil128/\alpha\rceil)}`$ cells in this second case, so heat costs less than $`\alpha/16`$.

Let $d$ be the total number of levels above the initial comparison, including all the extra levels. Both constructions choose a bound $M$ on **all** $U$ after copying, independent of $L$. Use any $`L\ge3`$ with $`4096M4^{-L}<\alpha`$. The change in event probability from pairing and any field rounding below is at most $`12U4^{-L}<\alpha/256`$. In the quarter case, paying also $`2^{-10}`$ for heat leaves distance greater than $1/48$ from $2/3$ in the appropriate direction. In the additional-level case the distance is greater than $`\alpha/2`$ from the chosen midpoint.

For a total of at most $`B_0`$ comparisons and failure allowance $`\rho`$, put $`b=\mathop{\mathrm{bitlength}}\nolimits(\lceil B_0/\rho\rceil)`$. The quarter case uses $1152b$ fresh calls per comparison. The other uses $`\lceil2b/\alpha^2\rceil`$. Conditional one-sided Hoeffding and a union bound give simultaneous success on all separated comparisons with probability at least $`1-\rho`$. A bisection of $`[1/2,1]`$ until its length is at most $`\tau`$ requires at most $`\mathop{\mathrm{bitlength}}\nolimits(\lceil1/\tau\rceil)`$ comparisons. On this event each retained interval is within $`\tau`$ of $u$ because a wrong answer can occur only within that distance of its midpoint. The last midpoint errs by less than $`2\tau`$.

## First source, arbitrary bipartite maximum degree six

Start with the hard-core count at activity $`\lambda=77/100`$ on $n$ vertices. For relative error $`0<\epsilon<1`$ take

```math
 \tau=\epsilon/(64n),\qquad \sigma=\tau/(256n),\qquad
 B_0=n\mathop{\mathrm{bitlength}}\nolimits(\lceil1/\tau\rceil).
```

Return one directly if $n=0$. Use the [first implementation](../experiments/measuring_one_silent_contact_in_a_regular_bipartite_prism.py) with the following side branches.

**Rounded reference law.** Set $`h=F^8(x_L)`$ and $`\ell=F^9(x_L)`$. For computations of the path digits, round down after each step on the grid of mesh $`2^{-2L-32}`$. Since $F$ is six-Lipschitz on the nonnegative axis, each final error is at most $`(6^9-1)2^{-2L-32}/5<4^{-L}`$. Directed rational substitution from the interval for $`x_L`$ gives

```math
 0.727<\widehat h<0.731,\qquad 0.037<\widehat\ell<0.038 .
```

In the temporary law, sum out these side branches before using the rounded odds. A branch supplies the reciprocal of one plus its odds when the parent is occupied. Discard its common scalar first. Replacing its odds by the rounded value changes this factor by at most $`4^{-L}`$ in absolute log ratio. There are at most $2U$ such branches since each uses at least one separate slot in its half. The normalized event displacement between the temporary and rounded laws is at most $`\exp(4U4^{-L})-1\le8U4^{-L}`$. With the exact paired-terminal loss already proved this is within the budget $`12U4^{-L}`$. There is no need to assume the different copies are probabilistically independent in the printed instance.

**Constructing an arm.** Use a path with one continuation, $j$ high and $5-j$ low side branches, and one parent at each path vertex. The six possible maps from the continuation odds to the parent-facing odds in the rounded law are

```math
 T_j(y)=\frac{(1+\widehat h)^{-j}(1+\widehat\ell)^{j-5}}{1+y},
 \quad j=0,\dots,5,\qquad I=[11/250,19/25].
```

Their images of $I$ cover $I$. Indeed the ratio of consecutive numerators is at most $`1.731/1.037<1.76/1.044`$ in the larger direction. The extreme image endpoints satisfy $`1.727^{-5}/1.76<0.044`$ and $`1.038^{-5}/1.044>0.76`$. On the entire nonnegative axis their Lipschitz constants are less than $`1.037^{-5}<21/25`$. Given a target $`y_0`$ in $I$, choose a covering image and invert it, then repeat. Stop when $`(21/25)^j\le\sigma/2`$ for the number of inversions $j$, ending the path with a chain slot of odds $`x_L`$. Its error is at most $`\sigma/2`$ after propagation. Since $`(21/25)^4<1/2`$ the number of vertices on the path is at most $`J=4\mathop{\mathrm{bitlength}}\nolimits(\lceil2/\sigma\rceil)`$. Every path requires at most $1+5J6^9$ slots. The rounded gains allow exact rational inversion, adding $O(L)$ bits per step.

For the five arms of the comparison vertex bisect for an odds target $y$ such that $`(1+y)^{-5}`$ equals an approximation to $`\xi`$ divided by $z$. Bisect for $`\xi`$ to width $`\tau/128`$ first. The possible gains cover $`[0.255,0.512]`$. Bisection to width $`\sigma/2`$ in $y$ and the propagated error give total odds error at most $`\sigma`$. Hence the product differs from $`\xi/z`$ by at most $`\tau/64+5\sigma<\tau/16`$.

**Restoring the source.** Delete vertices successively and keep only the component of the current vertex $v$ in each query. An isolated vertex contributes $`1+\lambda`$ exactly. Otherwise at a site of current degree $i$ the number of missing contacts is $k=7-i$ with $`1\le k\le6`$. Use $k$ equal arms whose odds target is $`\lambda^{-1/k}-1`$. All six targets are inside $I$, by the two extreme powers. Bisect for the target as before. The effective activity differs from $`\lambda`$ by at most $`k\sigma`$. The ideal closed activities are above $1/2$, so this changes the log of any positive source weight by at most $`12n\sigma`$. Consequently each vacancy moves by at most $`\exp(24n\sigma)-1\le48n\sigma`$.

At $v$ omit just one arm to make the open probe. If its vacancy is $u$, restoring the omitted factor $b=1/(1+y)$ gives $u/(u+(1-u)b)$. The denominator is at least $1/2$ since $`0\le y\le1`$. This transformation is two-Lipschitz in $u$. As a function of $y$ it is $u(1+y)/(1+uy)$, with derivative at most one. For this last computation `Arm.enclosure` rounds each path step on the previous grid. Its error is at most seven grid units by the contraction. This is below $`\tau/4`$ by the length choice below. Including the $`2\tau`$ bisection error in $u$ gives final vacancy error below $`5\tau`$. Clip to $`[1/2,1]`$, which contains the source vacancy. Its negative log errs by at most $`10\tau`$.

The inverse vacancy is exactly the ratio of the current source count to the count after deleting $v$. Multiply these ratios, using the known isolated factors. The accumulated log error is at most $`10n\tau<\epsilon/2`$, sufficient for relative error $`\epsilon`$. A valid bound on the total number of chains is

```math
 M=6^d(6n+5)(1+5J6^9).
```

In particular $`4^{-L}<\alpha/(4096M)`$ makes seven grid units less than $`\tau/4`$ since $`6^d\ge 6^{30}(6/5)^k>6^{30}/(25\tau)`$ by the expansion schedule. Each arm digit uses at most five fixed trees of height nine. The large hidden constant motivates the next implementation.

## Second source, smaller arms by pricing a removed edge

Use an exactly seven-regular simple bipartite input at unit activity, as in [Narang, Lemma B.1](https://arxiv.org/pdf/2610.38164#page=14). Its whole-count hardness is used only for this alternative. The first reduction already establishes hardness on the claimed output family. Here the source can be disconnected. For $`m>0`$ edges take $`\tau=\epsilon/(1024m)`$ and $`B_0=3m\mathop{\mathrm{bitlength}}\nolimits(\lceil1/\tau\rceil)`$. Return one on the empty regular source. Fix the chain length **once** for all positions. Write

```math
 R=r=\frac{1}{1+x_L},\qquad S=\frac{1}{1+R^6},\qquad t=S/R.
```

An open slot contributes $R$ in the temporary model. Putting one vertex with six open slots there contributes $S$. Here $`0.7283\lt R<0.7286`$, $`0.8699\lt S<0.8702`$ and $`t>1.19`$. Every terminal contribution can be treated exactly as a rational number.

**Path with at most six slots per side branch.** At each path vertex use $j$ direct slots and $5-j$ single vertices supplying $S$. The continuation maps are $`R^j S^{5-j}/(1+y)`$. The [smaller implementation](../experiments/calibrating_a_bipartite_prism_with_only_six_terminal_slots.py), `8af89516`, uses

```math
 I=[573/4000,87/200]=[0.14325,0.435].
```

Let its endpoints be $a,b$. Direct substitution gives $`t<(1+b)/(1+a)`$, $`R^5/(1+b)\lt a`$ and $`S^5/(1+a)>b`$. These prove coverage. Also $`S^5<1/2`$ and $`(1+b)^{-5}<0.255<0.512<(1+a)^{-5}`$. After each inverse round its result down to a multiple of $`2^{-J}`$, clipping back into $I$, where $`J=\mathop{\mathrm{bitlength}}\nolimits(\lceil4096/\tau\rceil)`$. Use $J$ steps and finish at $`x_L`$. Bisection for the initial target $y$ costs at most one mesh unit of error. A terminal error below one contributes at most one more mesh unit after contraction. The rounded inverse errors sum to at most two mesh units. Thus after raising the vacancy to the fifth power the gain error is at most $`\tau/64+20\cdot2^{-J}<\tau/16`$. A path uses at most $1+30J$ chains. No rounding is needed in the event price.

**Interpolation with the opposite tilt.** For a subgraph $J'$ at a deletion position give each occupied site of degree $i$ weight $`R^{7-i}`$. The original and final counts are the desired count and $(1+R^7)^n$. Delete edge $xy$ and, with the old weights, let $A,B,C,D$ be the four masses in order $00,10,01,11$. The post-deletion count is $Q=A+R(B+C)+R^2D$.

Use the [three probes](pricing-a-single-silent-rotation-on-exactly-seven-regular-conflicts.md#deleting-edges-and-retaining-all-four-sectors). Open $x$ leaving $y$ at $R$, interchange the ends, then open $x$ with the new slot at $y$ priced at $S$. In each query drop every component except the one containing the opened end. If the other end disappears, its factor cancels in the vacancy. Restore the open end by $u/(u+(1-u)R)$. The three restored values $p,q,w$ satisfy

```math
 p=\frac{A+RC}Q,\qquad q=\frac{A+RB}Q,\qquad
 w=\frac{A+SC}{A+RB+SC+RSD}.
```

The recovered joint vacancy $j$ and the needed deletion ratio are

```math
 j=\frac{w(t+(1-t)q)-tp}{1-t}=\frac A Q,\qquad
 \frac{A+B+C}Q=\frac{p+q+(R-2)j}{R}.
```

This tilt has $`t>1`$, so the stability calculation changes. A restored vacancy has error below $`3\tau`$ since $`1/R<3/2`$. For errors at most $`\eta`$ in $p,q,w$ in the unit interval, $j$ has error at most $`(3t-1)\eta/(t-1)<14\eta`$. The ratio error is at most $`(2+(2-R)14)\eta/R<28\eta`$. Clip to $`[1/2,7/5]`$, using $`D\le A`$ and $`Q\ge R(A+B+C)`$. Each log ratio errs by at most $`168\tau`$. Multiplication with the edgeless count has accumulated log error below $`\epsilon/2`$ as required.

Each probe uses at most $n+1$ sites before tuning. The chain budget is

```math
 M=6^d\big(7(n+1)+5(1+30J)\big).
```

**Size and converse for both constructions.** If the half before pairing has $v$ vertices, the graph has $2v+14LU$ vertices and $7(v+7LU)$ distinct contacts. The choice $`L=\max(3,1+\lfloor\mathop{\mathrm{bitlength}}\nolimits(\lceil4096M/\alpha\rceil)/2\rfloor)`$ suffices. The number of levels is $`O(\log(1/\tau)+\log(1/\alpha))`$. The powers, rational coefficients, graph and numbered compiler calls all have polynomial cost in the source order, reciprocal precision and reciprocal fixed slack. The fresh-call count also depends logarithmically on $`1/\rho`$. Conversely the [three induced bipartite counts](reading-one-both-absent-rotation-on-bipartite-untied-prism-cycles.md#from-relative-counts-to-the-entire-measured-exterior) on the recovered graph supply the two sector weights with relative precision. Use their signed ratio and the true thermal error allowance, using finite exact evaluation for bounded orders when necessary. An independent fair bit at the first name restores the joint pair. Thus the equivalence concerns the actual positive-temperature task. Approximation of bipartite independent sets is not known here to imply a resolution of the project objective.

## Evidence and limits

**Both external states.** The [boundary checker](../experiments/check_both_boundaries_of_bipartite_prism_chains.py) recovered contacts from both polarities of the one- and two-cell rings. It enumerated one bipartition class on the received graphs and counted all choices opposite it. The two tables refer to different variables.

| Chain length | Exposed ends of the chain | External neighbors of those ends | Relative correction in state 11 |
|---|---|---|---:|
| 1 | 127, 64, 64, 1 | 256, 191, 191, 127 | 0.1087963597 |
| 2 | 32,385, 12,351, 12,351, 4,224 | 61,311, 44,736, 44,736, 32,385 | 0.0078713260 |

The test checks the determinant and odds through 128 cells. Fifteen additional reflected contact graphs through 4,599 contacts have between 6 and 31 simultaneous chains. The paired prices were checked over every pair of allowed half assignments. A one-vertex half has the exact independent answer since the direct mark forbids its only doubly occupied state. With a two-vertex path per half and eleven one-cell chains, the actual and independent silent probabilities are about 0.7149695 and 0.7171770.

**The two source reductions.** The [first checker](../experiments/check_tuning_the_opposite_shores_of_a_regular_bipartite_prism.py), `05add5d2`, verifies 156 arm and gain choices, tests partial trees and both signs of six reflected graphs through 8,533 contacts. These use empty paths to isolate the terminal interaction. In the one-level six-vertex control it gives 0.5676733228 versus 0.5823053377 if the reflected endpoints are decoupled. The six source graphs including isolates, a star, a disconnected union and $`K_{6,6}`$ gave 908 synthetic comparisons in total, with bias in both directions and both quarter error and $1/256$ slack. Each estimate was within five percent of the exact weighted count.

The [smaller checker](../experiments/check_six_slot_calibration_of_a_marked_bipartite_prism.py), `8af89516`, checks 153 gains and recovers actual successor data for each of the six one-position choices through 23,891 contacts. At $L=3$, $z=7/10$, $`\tau=1/8`$ it also builds a complete sixteen-position calibration at the contact level, before amplification. It has 1,886 chains, 79,966 flags and 279,881 contacts. Exact two-ended recurrence gives silent probability 0.6117707500 against 0.6118315750 under the independent factors. The checker built the edge list for this large control and evaluated the fully paired formula from its branch choices. It did not invert a numbered print of this size. At $L=3$ the total worst-case error budget for this many chains is too large for the hardness step.

All 147 exact edge cuts on one and two disjoint complete seven-by-seven sources recovered counts 255 and 65,025. In the one-source test with the prescribed quarter-error budget, 2,793 synthetic comparisons at depth 90 and chain length 132 recovered 255.00334025. Both source tests enclose the scalar recurrence by directed arithmetic and stress the reader with synthetic votes near the allowed error. In particular the short-arm run prices graphs with more than $`10^{77}`$ contacts, without constructing those graphs or assuming an implemented oracle.

**Measured two-name test.** The [numbered checker](../experiments/check_the_terminal_link_of_a_numbered_bipartite_prism_chain.py), `aba78ed4`, starts in the already pinned and decoded identity frame. Close a ring of two cells. Swap two interior endpoints across the cells, preserving all degrees and the direct mark. This changes sixteen successor entries, hence 480 measured pairs. It preserves the public default, observation targets and the two named addresses for each inversion. The reader reconstructs each original program from 952,634 observations on 301,720 bundles. Here are the positive XOR probabilities at the floor.

| Physical names | Ring | Switched | Earlier range coin | Earlier threshold coins |
|---|---:|---:|---:|---:|
| 480089, 480090 | $10795/19029$ | $28479/51199$ | 0.6532422672 | 0.6084258439, 0.6126317653 |
| 478079, 478080 | $8234/19029$ | $22720/51199$ | 0.3467577328 | 0.3915741561, 0.3873682347 |

The true thermal error is below $`2^{-2000}`$. Both the degree-six procedure and the exact pendant and twin procedure decline these inputs. The earlier range coin already passes at quarter error here. Each of the twelve lifted exterior assignments, from three endpoint choices on each of four inputs, passed every measured equation and reported the requested membership with the correct sign at minimum parity energy. The decoder test does not include the separate [microscopic packed parser](../experiments/packed_numbered_prism_three_cycle_inputs.py). These easy finite instances are tests of the boundary conventions and the measured law. Hardness uses the growing comparisons.

The four Python replays with NetworkX and NumPy and the Lean build matched their signed archives. Use the project root for Python, then the pinned Mathlib checkout for the last command.

```sh
python3 -B experiments/check_both_boundaries_of_bipartite_prism_chains.py
python3 -B experiments/check_tuning_the_opposite_shores_of_a_regular_bipartite_prism.py
python3 -B experiments/check_six_slot_calibration_of_a_marked_bipartite_prism.py
python3 -B experiments/check_the_terminal_link_of_a_numbered_bipartite_prism_chain.py
lake env lean --trust=0 -DwarningAsError=true /path/to/pnp/lean/OppositeBipartitePrismPorts.lean
```
