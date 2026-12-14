# Tuning the connected prism front at one fixed back length

Family 947. Working reduction from [the two attached counts](connected-unit-counts-from-a-prism-edge-with-equal-neighborhoods.md) at 92bd2e2f, with the [pressure comparison](estimating-a-seven-layer-prism-edge-with-an-arbitrary-attachment.md) at 0d6ec869 granted.

## Decision

Restrict the seven-layer comparison to **one prescribed index**. In every file let $n$ be the order of the recovered front graph, including its height-eight marker. On the back take exactly $j=n$ path vertices after the height-seven marker. At quarter error the equivalence to relative approximation of degree-six independent-set counts survives. The same construction preserves the separate bipartite comparison. In fact for fixed input order and tolerance one may fix the whole signed numbered print, pin assignment, requested names, both sector scalars and the number of observations throughout the reduction. Only the list of disjoint signed observations varies.

Consequently, by the [general six-degree counting transfer](one-bounded-vacancy-census-at-the-degree-six-prism-threshold.md) at 15097aa8, a polynomial quantum procedure on all these fixed-index inputs would give $`\mathrm{NP}\subseteq\mathrm{BQP}`$. This uses the same [Sly–Sun gap](https://arxiv.org/pdf/1203.2602#page=2) as the parent. The converse uses the parent's approximate counts. Under the external premise $`\mathrm P=\mathrm{BQP}`$ the general promise has such a procedure exactly if $`\mathrm P=\mathrm{NP}`$. The procedure is unproved. Restricting to bipartite inputs gives the [separate counting equivalence](bipartite-counts-from-two-occupied-shores-of-a-measured-sat-prism.md) at 67159db1 using [Cai et al., Corollary 3](https://arxiv.org/pdf/1311.4451v4#page=4). No transfer of the general counting gap to bipartite graphs is used.

The certificate on more than 95% of calibration lengths applies **per front**. Here the front varies and every query uses its middle length. Below, the old interval actually declines throughout the uncertain region of each constructed sweep. There is no claim against other algorithms.

## A chain with two local weights

Use a six-vertex block with a hub. The hub alone touches the previous and next blocks.

| Block | Hub vacant | Hub occupied | Internal hub degree |
|---|---:|---:|---:|
| Complete bipartite $`K_{3,3}`$ | 11 | 4 | 3 |
| Four leaves at the hub and a pendant at one leaf | 24 | 2 | 4 |

For the first row, deletion leaves $`K_{2,3}`$ and occupation leaves two independent choices of bits. For the second, deletion leaves three isolated vertices and an edge, and occupation frees just the pendant. The two path edges keep the degree at most six. Both blocks are connected and bipartite. At fixed outside configuration the hub is free or blocked. Switching the first type to the second multiplies the count by $26/15$ or $24/11$ respectively, including both situations when just one neighbor is present. The same two numbers enclose the change in total count by summation. This handles conditioning on the previous attachment, without multiplying unconditional block counts.

In a chain of $t$ such blocks use the second type on the first $h$ positions. Compute the detached count $`C_h`$ by starting at $(1,0)$ and updating the last vacant and occupied totals by

```math
(a,b)\longmapsto (x(a+b),ya),\qquad (x,y)=(24,2)\text{ or }(11,4).
```

At the end add the two entries. Attach the first hub by **one bridge** to any available vertex of a graph of count $A$. Its actual new count $`D_h`$ satisfies

```math
\frac34 A C_h\le D_h\le A C_h,\qquad
\frac{26}{15}D_h\le D_{h+1}\le\frac{24}{11}D_h .
```

Indeed before adding the bridge the two endpoints are independently occupied with probabilities at most one half by erasure. The fraction lost is at most one quarter.

## Making every probe the same size

Let $`d\ge1`$ count the vertices of the original graph. The parent splits it into at most $2d$ connected count requests. A component with every degree six is split at a vertex into its vacant and occupied counts, using products over the resulting components. Each nonempty remaining component has a vertex of degree at most five. Use accuracy $`\epsilon/(8d)`$ on each rooted request and failure budget $`\eta/(2d)`$, with $`0<\epsilon,\eta<1`$. As in the parent, products add log errors, sums preserve a common multiplicative range and the empty product is one.

For every rooted request on $`s\le d`$ vertices with root $u$ and count $Z$, set $z=Z(G-u)/Z$. Use

```math
r=6\lceil 16000d/\epsilon\rceil,\qquad
M=976562+r(d+2),\qquad n=73M .
```

Take both tilted probes $k=0,1$ of the parent. The front core joins the height-eight marker's contact to a path of $r$ vertices. At each vertex attach one copy at $u$ and $k$ private leaves. The last path vertex still has space for the bridge to the chain. Before adding that bridge the mass and order are

```math
A_k=(2^k Z)^r\Phi_r(z/2^k),\qquad
m_k=976562+r(s+1+k).
```

Here $`\Phi_r`$ sums the path weights with the free or blocked marker count according as the first path site is vacant or occupied. The added chain length is

```math
t=12M+(d+1-s-k)r/6 .
```

Thus $`m_k+6t=n`$ **even between the two tilts and across different components**. Use the back count $`B_n`$ at exactly $n$ path sites, with no dependence on $h$, $k$, the component, its count or any answers received.

The relation $`B_{i+6}=5B_i+8B_{i+1}`$ and consecutive ratios between $3/2$ and 2 put the six-step ratio in $`[17,21]`$. On the front the all-dense count is at most $`2^{m_k}15^t`$. Taking every new hub vacant on the all-light chain alone yields at least $24^t$ extensions. Therefore

```math
\frac{D_0}{B_n}\le 2^{m_k}(15/17)^t,\qquad
\frac{B_n}{D_t}\le 2^{m_k+195312}(21/24)^t .
```

Both ratios are less than $`2^{-16}`$. Indeed $`m_k\le M`$, $`t\ge12M`$, both sixth powers in parentheses are below one half, and $`M\ge976562`$. No root-vacancy estimate went into either inequality. All contacts are bridges outside the marker, preserving connectedness, the degree cap and the seven common layers.

## Recovering the original count from noisy comparisons

Grant an oracle returning the requested pair to total variation $1/4$ on each promised original file. XOR its outputs. The endpoint argument is identical for direct XOR. With $H=.60253$, $L=.10232$, midpoint $(H+L)/2$ and $a=(H-L)/2-1/4=.000105$, the parent's conditional free and blocked bounds cover every attachment. The actual opposite shore weighs at most $`2^{-16}`$ in either separated direction. Hot mass is at most $`2^N(524643/134217728)^{2N+31}<2^{-16}`$. Both allowances are below $a/4$. Thus the oracle mean is above the midpoint by more than $a/2$ if $`D_h\ge2^{16}B_n`$, and below by more than $a/2$ in the reverse separated case.

Keep index zero as low, $t$ as high, and bisect by empirical means. There are at most $`b=\mathop{\mathrm{bitlength}}\nolimits(t)`$ comparisons per tilt. At rooted failure budget $`\delta`$, take at least $`2\log(2b/\delta)/a^2`$ fresh trials per comparison. The one-sided bounded-mean inequality and a union bound apply conditionally at each visited index. With probability at least $`1-\delta`$ both bisections respect the separated cases. Even a nonmonotone oracle inside the uncertain range leaves adjacent low and high indices $h-1,h$. Hence

```math
2^{-16} B_n < D_h < (24/11)2^{16}B_n,\qquad
2^{-16} B_n/C_h < A_k < 2^{18}B_n/C_h .
```

Take $`\widehat A_k=\lceil B_n/C_h\rceil`$. The ceiling cannot cost more than the resulting upper ratio $`2^{19}`$ since $`A_k\ge1`$. Thus the absolute natural log error is below $`19\log 2<17`$. This is exactly within the earlier inversion budget. For clarity, the logarithmic slope of $`\Phi_r(z)/\Phi_r(z/2)`$ in $z$ is at least $r/150$ on $`[1/2,1]`$ by the parent's path variance bound. Project $`2^r\widehat A_0/\widehat A_1`$ to its range and round the recovered $z$ upward on the grid of spacing $1/(2r)$. Reconstruct $Z$ from the zeroth tilt and round down on the $1/r$ grid as in 92bd2e2f. The log error is at most $5120/r$, enough for the allocated relative tolerance. The two probes compared here have **different** $`C_h`$, divided out separately.

## The actual input interface

The [implementation](../experiments/tuning_the_connected_prism_front_at_one_fixed_back_length.py) uses optional explicit capacities on the [existing two-shore compiler](../experiments/one_edge_in_both_degree_six_prism_shores.py). Defaults retain its old allocation. Put $U=n+195312$ and use $T=3U$ services and $S=7U$ sources. Every graph has at most $U$ vertices and $3U$ edges. Repeat service 01 to reach $T$. The source sizes after repetitions are at most

```math
\sum_v\max(1,d_v-2)\le |V|+2T\le S .
```

Extend the chain at zero to fill the difference. These are **service multiplicities**. The recovered independent-set relation 01 is still a single edge. Repetitions and extensions have one allowed active filling, and inactive contacts have one filling. In the same cubic prism with $`\ell`$ unused old edges the recovered ground counts are $`3^\ell D_h`$ and $`3^\ell B_n`$. The same padding is used on both sides in each call. Source slots 0 and 1 always supply the four tapped bundles. The 56 internal observations and three cross-bundle joins fix their XOR to the two active occupations and leave the first name fair. Together they contribute $`2^{57}`$ fillings at fixed spins. All other contacted pairs use 30 observations each, with a common lift multiplicity. There are exactly

```math
30\bigl(3S-2n-195312+4T\bigr)+59
```

observations. This counts $S$ source links, $2S-2n-195312$ internal chain links and four contacts per service across the two layers. The actual signed print and pin frame can be built once from the fixed cubic prism with the registered repetitions. Its ordered pair of exposed physical names is unchanged. The observations and their signs are generated anew from the two graphs. The oracle receives the clauses, pins, observation list and requested pair. It receives no tile decomposition or graph counts.

The compiler, brackets and bisections, including numbering and all emitted clauses, use polynomial time in input size, inverse error and the confidence bit length. This is a uniform reduction with large constants. The reverse comparison uses the recovered graph counts and the counts with both marked ends deleted, since deletion counts edge XOR zero. Include the actual positive scalars, normalize and use an independent fair first bit for a pair. The same relative errors, failure probability and thermal allowance as in the parent suffice.

## The earlier interval at the crossing

The pressure test can certify many lengths yet necessarily declines at a central switch in this construction. Let $J$ be the entire exterior beyond the height-eight marker, including copies, path and tiles, with $b$ vertices. Define $`s_0=\log(4/3)`$, $`S_0`$ the expected independent-set size in $J$ at activity $3/4$, and $`X=Z_J(3/4)\exp(s_0 S_0)`$. We bound the difference $`\Delta=\log Z_J(1)-\log X`$ on both sides.

* Choose a fixed independent subset of $J$ of size at least $b/7$ greedily. Condition on all sites off this subset at any activity between $3/4$ and 1. Each eligible site contributes conditional variance at least $1/5$. It is eligible with probability at least $`2^{-6}`$ by erasing at most six neighbors. The total variance is at least $b/2240$. Since this is the second derivative of log count in log activity, integration and $`s_0>1/4`$ give $`\Delta\ge b/71680>900`$.
* For the reverse direction, condition only on the exterior of a tile. The expected size inside depends on whether its hub is blocked. The pairs in the table give the two conditional means in free, blocked order.

| Tile | At activity $3/4$ | At activity one |
|---|---|---|
| Dense | $441/311, 609/475$ | $8/5, 16/11$ |
| Light | $3474/1883, 66/35$ | $55/26, 13/6$ |

Subtracting the smallest earlier mean from the largest later one costs less than $1/3$ in either row. There are at most $M$ other sites, each with occupation at most $1/2$. The first derivative is nondecreasing, so $`\Delta\le s_0(t/3+M/2)\lt t/10+3M/20`$. Since $`\log(209/200)>.04`$ and $`b\ge6t`$, this gives $`b\log(209/200)-\Delta>900`$ too.

In [the earlier code](../experiments/calibrated_seven_layer_prism_weights.py), outward rounding only widens the range from $X$ to $X(209/200)^b$. Even before outward rounding, the lower front estimate uses the blocked marker and the upper uses the free marker. The lower is at most $`e^{-900}D_h`$ and the upper at least $`e^{900}D_h`$. Whenever $`2^{-18}\le D_h/B_n\le 2^{18}`$ the certified mixture thus includes points within $`2^{-16}`$ of both marker extremes. Its width exceeds .499 and the earlier coin declines. Such an $h$ exists on **every** sweep by the adjacent ratio bound. This is a limitation of that particular enclosure. In particular it says nothing against contracting the chain first.

## Checks

[Integer and outward-rounded checks](../experiments/check_the_connected_prism_front_at_one_fixed_back_length.py) at fea56691 cover all tile masks, both adjacent contacts, the old default capacities and rejected capacities, and 36 exact bisections with three response rules inside the 16-bit band. For the actual seven-layer counts, nonnegative two-by-two transfers with 72-digit outward rounding give the first $h$ with front above back. Every probability entry below is the normalized **ground** XOR, rounded down to nine places. The first graph is a singleton. The second is $`K_{3,3}`$, using the full copy schedule at $`\epsilon=1/2`$.

| $n=j$ | $r$ | $k$ | Tiles | First $h$ | All dense | At $h-1$ | At $h$ | All light |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 71290340 | 6 | 0 | 11718961 | 4672834 | .102315370 | .295209290 | .369832070 | .602532464 |
| 71290340 | 6 | 1 | 11718960 | 4672833 | .102315370 | .316902238 | .392006500 | .602532467 |
| 744057026 | 1152000 | 0 | 122502744 | 49084441 | .102315370 | .319086078 | .394173673 | .602532463 |
| 744057026 | 1152000 | 1 | 122310744 | 48888327 | .102315370 | .300206318 | .375046691 | .602532465 |

The endpoint gap exceeds .5001 and remains above one half after the registered thermal allowances. The large inputs were counted by their transfer matrices. The printed instances below use reduced markers. [Lean 4.19 at trust zero](../lean/PrismFixedBack.lean) checks the two hub cases, six-step and endpoint arithmetic, common order, bridge, tile means, pressure slack and rounding factors. The graph compiler, counting transfer and calculus arguments remain outside Lean.

## Literal fixed-index control

The [numbered replay](../experiments/check_fixed_size_prism_measurements_on_the_same_signed_input.py) uses one reduced degree-one marker at depth two on the front, one singleton copy, no extra leaf and one six-site tile. The back marker has depth one followed by **14** path vertices. Both front graphs have **14** vertices. Both are bipartite. The capacities are $S=22,T=17$, giving the common scalar 27 in both files. With signed print and pins held fixed per layout, the only varying argument is the list of 3,119 observed pairs. A contraction over the actual logical interior tables gives the following bins, in XOR order 0, 1, before division by 27.

| Tile | Front bins | Back bins | Ground probability of XOR one | Earlier interval midpoint | Earlier pressure draw |
|---|---|---|---|---|---|
| Dense | 9072, 11799 | 86238, 96417 | 2004/3769 | 545895/998716 | 01 |
| Light | 16524, 21384 | 86238, 96417 | 4363/8169 | 27511/50388 | 10 |

Both earlier readers suffice on these small markers. They test fixed input recovery and joint normalization. The large conditional counting guarantee uses the distinct eight- and seven-layer markers.

* Bare pair $(1029198,1088227)$. Base stream SHA-256 `80692210cbdc22f41f10bc37f81603add15342e44252c532da54e4a803e356da` over 1,971,060 clauses. The restored full words at 1,095 repetitions give pairs 10, 00 and costs 5,828,719 and 5,955,739 on 1,163,077,020 clauses.
* Decorated pair $(1322788,1412760)$. Base stream SHA-256 `f746b08b4e0270d8a33b9349ae8e858d11daae5dfa24fa28514ef6c4011c4b17` over 2,593,500 clauses. The restored full words give pairs 11, 10 and costs 5,711,585 and 5,855,030 on 1,530,364,500 clauses.

These are draws by the earlier opposed-shore reader. The checker verifies the pins, observations, ground energy, complete physical clauses with the copied private names and independent price totals. Only the decorated dense draw passes the separate strict word cutoff 5,738,866.875 on 2,040,486 pivots. The sampled-pair promise does not require a passing full word.
