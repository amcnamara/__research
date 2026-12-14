# Separating central weight layers by independent prism attachments

Family 947. The [individual wiring test](pricing-individual-wiring-queries-at-the-seven-layer-prism-marker.md) used a growing cross section to keep a detectable winding effect. Here one input bit changes a fixed number of wires, and the **sum** of the input bits controls the measurement. Even with coherent access, the sharp order at quarter error is linear in the number of observations. This also holds in expectation with an ordinary stopping record.

## Two trees with equal root vacancy

Give both trees vertices 0 through 9, root 7, and the six common edges $06,09,12,14,15,67$. Use the following three remaining edges.

| Bit | Edges | Root vacant | Root occupied |
|---:|---|---:|---:|
| 0 | 01, 32, 78 | 136 | 40 |
| 1 | 08, 31, 72 | 153 | 45 |

Here 32 means the edge from vertex 3 to vertex 2. Both degree vectors in numerical order are $(3,4,2,1,1,1,2,2,1,1)$. To check the counts, root at 7 and take the product of child totals when vacant, the product of child vacant counts when occupied. Both rows have vacancy probability $17/22$. This equality matters because the contact can be blocked by the rest of the graph.

Let $x$ be a word of even length $`m\ge432`$ and weight $w$. Attach one tree per site of an $m$-site path by joining that site to the root. At a vacant and an occupied path site the two multiplicities are $`(8+x_i)(22,17)`$. For **every** fixed path and exterior configuration the dependence on $x$ factors as

```math
L(w)=8^{m-w}9^w.
```

This factors out of each possible marker bin and each exposed endpoint count. For example the two-site counts with the first path state specified are $(858,374)$ times 64, 72, 72 or 81. The [Lean calculation](../lean/PrismTreeWeights.lean) proves the factorization for any list by induction and checks the two local recursions.

## One public calibration for the two layers

Use the [connected seven-layer marker](connected-unit-counts-from-a-prism-edge-with-equal-neighborhoods.md) at 92bd2e2f. Each shore is a unit-activity independent-set graph. Start the front with the height-eight marker and join its designated leaf to the first path site. The path with its trees and the marker has $`m_0=976562+11m`$ vertices. At the last path site append the chain of $`t=12m_0`$ six-site blocks from the [fixed-length comparison](tuning-the-connected-prism-front-at-one-fixed-back-length.md) at 8b369ff4. On the back take the height-seven marker and a path of length **exactly** $`j=n=73m_0`$ sites, where $n$ is the front order. Both graphs are connected and bipartite with maximum degree six. All attachment edges leave the seven observed neighborhood layers unchanged. All blocks apart from bridges are trees or $`K_{3,3}`$, so treewidth at most three also suffices.

For $i=0,1$ let $`V_i,W_i`$ be the height-eight counts with designated leaf unrestricted or forced vacant. Use index 0 for the whole count and index 1 for XOR one. Write $`V'_i,W'_i`$ for height seven. Use the transfer

```math
T_{x,y}(a,b)=(x(a+b),ya).
```

Start at $`(22V_i,17W_i)`$, apply $`T_{22,17}`$ another $m-1$ times, then $`T_{24,2}`$ for $h$ blocks and $`T_{11,4}`$ for $t-h$ blocks. The sum of entries times $L(w)$ is $`D_i(h,w)`$. On the back take $`B_i=F_{n+1}V'_i+F_nW'_i`$ with $`F_0=0,F_1=1`$. These are exact counts including both contacts.

Choose $h$ to be the first index with $`D_0(h,m/2)\ge B_0`$. It is computed publicly by integer bisection, before any bit is read. In detail the all-dense to back ratio is at most $`2^{m_0}(15/17)^t`$, and the back to all-light ratio is at most $`2^{m_0+195312}(21/24)^t`$. Both are below one by the parent's six-step bound. The change of one block multiplies the count by a factor between $26/15$ and $24/11$ by conditioning on its surroundings. Thus

```math
1\le D_0(h,m/2)/B_0\le24/11,\qquad
(9/8)^{108}>2^{18}.
```

Use the two weights $a=m/2-108$ and $b=m/2+108$, with $d=b-a=216$. On each weight the smaller shore has mass fraction below $`2^{-16}`$. On the front the odd probability exceeds .60253 and on the back it is below .10232, for either state of the outside contact by the marker bounds. At the logical ground define

```math
p_w=\frac{D_1(h,w)+B_1}{D_0(h,w)+B_0},\qquad
\gamma=p_b-p_a-\tfrac12-2\tau>.000148.
```

Here $`\tau=2^{-13N-217}`$ bounds the entire thermal correction using $`2^N(524643/134217728)^{2N+31}`$ for $N$ logical sites. Indeed the loss against the two conditional extremes is at most $`2\cdot2^{-16}+2\tau`$. The common scalar, pair lift and $N$ are detailed below. A sampler within total variation $1/4$ on **every** input, even if asked only for XOR, therefore has output-one probabilities separated between the two layers by at least $`\gamma`$. We place no symmetry condition on the hot component or the sampler.

## Physical records

Use [the measured two-layer construction](../experiments/one_edge_in_both_degree_six_prism_shores.py) and the [tree switch](../experiments/identical_root_vacancies_at_the_measured_prism_marker.py). The input-independent data include the entire signed numbered file, retained pins, requested pair, dimensions, measured set of IDs and all target bits. An individual query returns the measurement record at a list position or the partner, list position and target of a given physical ID. Give a reserved reply at unused addresses. A coherent read XORs the answer into a register, retaining the address.

Compile the word of zeros once. In tree $i$, the services 01, 32 and 78 keep their first tokens. At bit one rotate the other three source tokens **with their signs** in the order $`1,2,8\mapsto8,1,2`$. The source chains and all services are fixed. The incidence multiplicities at each vertex are preserved. Each of the three token assignments corresponds to 30 physical pairs. The change thus affects exactly 90 fixed list indices and 180 fixed partner replies, disjoint between switches. Every changed entry distinguishes the bit. This order is the service order. For sorted measurements one can first number all these service bundles before the moving tokens within the free exterior IDs as in the winding test.

One common change of variables makes every target zero. The union of the all-zero and all-one matchings has a six-cycle for each switch and rail and isolated unchanged pairs. The target is an XOR of token and service contributions, including the correction and physical sign offsets at the first rail. Each contribution occurs twice on a cycle. Propagate the complementary bits, and negate **all occurrences** of selected names in the signed clauses. The complements are independent of the secret word, disjoint from pins and requested names. This works simultaneously for the entire family. All alternative replies can be generated from these two templates and the public groups in polynomial time. One classical bit query, or at most two coherent bit queries including uncomputation, suffice for any one read.

For clarity, write $`E_f=n-1+4(t-h)`$ and $`E_b=n+195312-1`$ for the two edge counts. The service and source capacities of the implementation are

```math
\begin{aligned}
T&=\max(E_f,E_b),\\[0pt]
S_f&=n+3\cdot195312+m+2t+h-1+2(T-E_f),\\[0pt]
S_b&=n+195312+3\cdot39062+2(T-E_b),\\[0pt]
S&=\max(S_f,S_b),\quad
M=30(3S-2n-195312+4T)+59.
\end{aligned}
```

Each vertex costs one source plus the positive part of degree minus three. The front has 195312 internal fan vertices of degree six, one extra source per attached tree, and hub excesses 3 or 2 per light or dense block, less one at the tail. The back has 39062 internal fan vertices. Each padded copy of the marked service adds two sources. There are $S$ mirror links, $2S-2n-195312$ chain links and $4T$ service comparisons. Four tapped bundles supply 56 internal and three joining pairs. Their two unmeasured names have one fair free bit at fixed logical word, and their XOR is the marked occupation parity with zero offset on each shore. The common unused-edge factor $`3^{3s-S-T}`$ cancels in the ratio, with ladder side $`s=2\lceil(S+T)/6\rceil`$.

In particular $`M=\Theta(m)`$. Here $N=38s$ and the pivot count at the registered repetition is $P=(7N/2)(2N+31)+3N$. Thus $C=570P$ or $750P$ numbered clauses is of order $m^2$. The lower bound in observation reads is of order $`\sqrt{C}`$, or $`\sqrt{B/\log B}`$ for $B$ bits at the fixed-width numbered encoding. We do not charge a global parity, threshold or scan of the matching as a single read.

## From one sampler to a query lower bound

A constant number of fresh samples suffices to distinguish the layers with error at most one third by taking the empirical mean of the reported XOR. One may threshold halfway between the certified limits $`.60253-(2^{-16}+\tau+1/4)`$ and $`.10232+(2^{-16}+\tau+1/4)`$. The [Nayak–Wu two-weight bound, Corollary 1.2, arXiv:quant-ph/9804066v2](https://arxiv.org/pdf/quant-ph/9804066v2#page=3) (November 1998, STOC 1999) gives $`\Omega(\sqrt{ab}/d)`$ bit queries, also for worst-input expected cost. The simulation above therefore requires $`\Omega(M)`$ reads. The result grants the same partial-function theorem used in [the delayed reader test](how-far-a-delayed-prism-reader-can-go-before-revealing-the-file.md).

### Average charge without first amplifying the sampler

Here is a direct estimate that keeps the small probability advantage linear and pays for early stopping. It uses a forward and a backward state, in the setting of the [quantum adversary and Las Vegas query costs, Belovs and Yolcu, arXiv:2301.02003v1](https://arxiv.org/abs/2301.02003v1) (January 2023). The following argument uses an ordinary immutable stopping record. No general query-complexity characterization is needed.

Give each layer probability one half and use a uniform input within it. Let $X,Y$ denote the lower and upper weight layers, viewed as sets of subsets. For a reported-one mean on $Y$ exceeding the corresponding mean on $X$ by $`\delta`$, the average number of individual reads obeys

```math
\overline Q\ \ge\ \frac{\delta b}{2d}.
```

To prove this, let $`\Gamma_{y,x}`$ be the indicator of $`x\subset y`$ divided by $`r=\binom ba`$. The matrix has all row and column sums one because $m-a=b$. It maps the uniform unit vector of $X$ to that of $Y$, and its transpose transports back. For any bit $i$, restriction to pairs differing at $i$ has maximum row and column sums $d/b$. Indeed a subset of a fixed $y$ omits $`i\in y`$ with probability $d/b$, and a superset of $x$ includes $`i\notin x`$ with that same probability. Weighted Cauchy–Schwarz bounds the operator norm of this restricted matrix by $d/b$.

Run the algorithm coherently with a separate input register, unaltered and initially uniform on the respective layer. Write $`\Gamma`$ also for its tensor product with the identity on the work space. All common steps commute through this map. For the two controlled query operators $`U_Y,U_X`$,

```math
\|U_Y\Gamma-\Gamma U_X\|\le 2d/b .
```

In fact each fixed-address block of the difference is zero or the matrix restricted to one differing bit times a difference of two reply unitaries. On its support the bit changes only from 0 to 1. The direct sum over addresses has the same bound, and the difference vanishes on stopped histories.

First take bounded time. Purify all classical choices, keeping a permanent transcript of halted branches. Group the work by query number, with identity calls after stopping. Let $`F_X,F_Y`$ be the two normalized forward states at the current time. Put a common diagonal observable $S$ at the end, taking value $+1$ on a one and $-1$ otherwise. Let $`K_X,K_Y`$ be obtained by applying $S$ to the corresponding final states and evolving them back to the current time by the remaining inverse operations. Consider

```math
\langle K_Y,\Gamma F_X\rangle-\langle F_Y,\Gamma K_X\rangle .
```

This expression starts at $`2\delta`$ by the uniform transport of the initial states and ends at zero because $S$ commutes through $`\Gamma`$. At call number $j$, let $`p_{A,j}`$ be the probability of reaching that call on layer $A$. The active part of each forward state has norm $`\sqrt{p_{A,j}}`$. The same bound holds for the backward state adjacent to this call. In detail, earlier stop flags have already been written, stay untouched by all subsequent operations and commute with $S$. The sector without any earlier stop thus retains its norm through the final observable and inverse evolution. Projecting further onto actual query addresses can only decrease it.

Subtract the expression just after the call from that just before it. The two terms are pairings of $`U_Y\Gamma-\Gamma U_X`$ between the post-call backward state on one side and pre-call forward state on the other, or vice versa with post-call forward and pre-call backward. Both orientations have the same norm bound. Thus

```math
2\delta\le \frac{4d}{b}\sum_j\sqrt{p_{X,j}p_{Y,j}}
\le \frac{4d}{b}\,\overline Q.
```

For an almost surely terminating procedure, cap total running time, assigning a default bit to unfinished paths. Their probability tends to zero and capped query costs never exceed the original ones. This proves the same assertion in the limit. It covers classical algorithms by purification. No selection on successful paths is allowed. On the physical inputs $`\delta\ge\gamma`$.

### Matching order and the whole-file control

Read one distinguishing record per tree, sum the bits and use the exact public transfers. An independent fair first name and XOR drawn with probability $`p_w`$ incur at most $`\tau`$ total error on the pair. Ordinary dyadic rounding to sufficiently many constant bits also suffices at quarter error. The transfers have linear bit length in $m$ and the whole implementation runs in polynomial time in the numbered input. Outside the two layers this full read still works for every switch setting.

For the two-layer promise alone an early lottery needs only $`(p_b-p_a-1/2+2\tau)m`$ expected reads. Give unconditional probability $`p_a+1/4-\tau`$ to output one without looking, probability $`p_b-p_a-1/2+2\tau`$ to doing the full read and reporting the upper-layer indicator, and the remainder to output zero. Both ground errors are $`1/4-\tau`$. The pair uses a fresh fair first bit. These rational choices have an exact fair-bit implementation by comparison against a uniform binary expansion, with expected polynomial cost. This is the same lottery as in the [winding comparison](pricing-individual-wiring-queries-at-the-seven-layer-prism-marker.md), now applied to weights. Thus even with early stopping the order is linear in $M$. We do not identify the optimal leading constant. The conclusion prices individual wiring queries only. On general degree-six input the fixed-length count equivalence still applies. Neither project objective is resolved.

## Verification

The [integer and enclosure checks](../experiments/check_central_weights_from_a_uniform_prism_contact.py) examine both 1024-mask tables, all 510 nonempty settings through length eight, and 160 signed containment slices. For the full seven-layer schedule they use directed decimal rounding on nonnegative transfer entries, require disjoint intervals at each bisection, and agree at both endpoints on the following ground rates rounded down to twelve places. These are compact evaluations, with no expanded CNFs at these sizes.

| $m$ | $n=j$ | $h$ | $M$ | $`p_a`$ | $`p_b`$ |
|---:|---:|---:|---:|---:|---:|
| 432 | 71635922 | 4695104 | 19229294339 | .102317033752 | .602531119353 |
| 4096 | 74578114 | 4884713 | 20023469939 | .102316970476 | .602531066229 |
| 1048576 | 913295554 | 58935716 | 246415514339 | .102316906073 | .602531007664 |

The [stopping calculation](../experiments/check_stopping_costs_on_two_central_prism_layers.py) uses integer-scaled Walsh transforms, stopping measurements, phase reads at individual distinguishing addresses and unqueried reference addresses. It checks the transport identity on each of 355248 containment pairs across 360 finite circuits, the active norm bound and the total cost. In 345 cases the expected cost depends on the input. A backward calculation confined to the continuing coordinates must project onto the continuing subspace before reintroducing a stopped record. Without that projection its inverse can contain a component on an unused ancilla. The signed f1c3d880 archive passed both Python checks and the six Lean 4.19 lemmas at trust zero. Lean covers local counts, their product rule and numerical margins. The transport proof and physical reduction are checked separately above.

### Reduced numbered control

The [end-to-end replay](../experiments/check_the_two_numbered_tree_switches_at_fixed_length.py) takes two switches and no tuning blocks. It uses a height-two front and a height-one back, with one child per branch. Here $n=j=28$, back order 32, $S=36$, $T=31$, $s=24$, $N=912$, $M=5219$, and the common scalar is 243. Both switched groups have the claimed disjoint 90 record changes and 180 changed ID replies. All target bits are zero after the single public complementation in each layout.

| Layout | Base clauses | Complements | Pair | SHA-256 of signed clauses |
|---|---:|---:|---|---|
| Bare | 3378960 | 77 | 1730744, 1841139 | `1ed6ea79c19ab6a9b868d754885b2e98b0e8c26c2e8416368487ee9ed5becb38` |
| Decorated | 4446000 | 91 | 2410274, 2421354 | `3cee23fd9c1091a70aa6c63211827ca32472beeee6ebbcb30128ad5ea5d5b2c2` |

These counts use each base row once with the multiplicity 1855 charged in the registered weight. From the received signed inputs the ordinary receiver reconstructed both marked graphs, the offset and the lifting freedom of the first requested name. A separate contraction over the recovered logical interiors gave back counts $(654286734,731514807)$ in even, odd order on every file. The front counts below include the same scalar.

| Bits | Even | Odd | Jointly normalized odd rate |
|---|---:|---:|---:|
| 00 | 154991232 | 200838528 | $3836845/7167207$ |
| 01, 10 | 174365136 | 225943344 | $3940157/7350247$ |
| 11 | 196160778 | 254186262 | $4056383/7556167$ |

The old interval reader gives $366921/671840$ throughout and passes on these smaller controls. The gap forcing the query cost requires the growing, calibrated seven-layer construction.
