# Paying for internal insertions after the cubic ports are fixed

Use the [44-vertex block and six ports](odd-complement-cycles-on-reduced-coupled-coloring-graphs.md) in each of $m$ positions. Prescribe **any** feasible set of joining edges in an initial perfect matching and fill the interiors independently and uniformly. Give the corrector the entire draw, unlimited computation, and a choice of every possible target color class.

For each row below and each fixed rate strictly below its entry, the probability of reaching *any* color class within that many insertions per block is exponentially small in $m$.

| Budget on the whole graph | Lower rate per block | Rate tested at a fixed rational argument |
|---|---:|---:|
| Internal insertions, arbitrary changes outside | $67/168$ | $39/100$ |
| All insertions, charging joining edges once | $43/84$ | $1/2$ |
| Internal insertions with the original joining edges fixed | $131/154$ | $21/25$ |

For total symmetric difference double the second rate. Each rate is a lower bound from localized tests. The minimizers need not agree at the two ends of a joining edge, and open paths can form further odd cycles after joining.

## Counting independently from the rim

The [replay](../experiments/check_insertions_after_fixing_the_six_cubic_matching_ports.py) uses the port and chord lists of the original test. A restriction consists of a six-bit port mask $p$ and a set of internal matching edges $Z$. A set bit means the vertex is matched outside. Order the bits from least significant by increasing port number.

Choose a subset of the 19 disjoint chords. Treat both ends of each chosen chord and the chosen ports as occupied. Each gap between successive occupied vertices around the rim has a unique domino filling if the difference of the endpoint positions is odd, and no filling otherwise. When there are only occupied ports, start at the least one. When there is no occupied vertex, use both alternating phases. Thus the sweep generates each restriction once. Gray order only speeds up maintenance of the chord endpoints.

Trace unused internal edges from every remaining loose port, deleting each open path, before counting the remaining closed cycles. Among 3,876 restrictions the numbers with zero through three closed odd cycles are 2,747, 996, 127 and 6. The first class includes 1,763 with an odd **open** path. All 32 even masks occur and the 32 fractions with a defect reproduce the [original rows](../experiments/check_trapped_matchings_at_the_coupled_marker.py). Mask 12 has the minimum defect rate $21/104$, with 83 clean, 20 singly defective and one doubly defective. The minimum mean number of closed odd cycles is $11/52$.

## Comparing every target

In a proper edge coloring with three colors the complement of any color class is a union of even cycles. Hence its restriction $(q,H)$ must be among the 2,747 clean cases. For each initial restriction take three separate minima over those cases.

```math
\begin{aligned}
 D &= \min |H\setminus Z|,\\[0pt]
 W &= \min (2|H\mathbin{\triangle}Z|+|q\mathbin{\triangle}p|),\\[0pt]
 F &= \min_{q=p}|H\setminus Z|.
\end{aligned}
```

Every internal odd cycle must receive an edge, since retaining all its edges in the complement leaves its vertices saturated. Different closed cycles are disjoint. For a fixed target the identity $`2|H|+|q|=2|Z|+|p|=44`$ gives

```math
 2|H\mathbin{\triangle} Z|+|q\mathbin{\triangle}p|
 =4|H\setminus Z|+2|q\setminus p|.
```

Thus $`4D\le W\le4F`$. Summing the quantity before minimizing counts each new internal edge four times and each new joining edge twice at each end. The sum of $W/4$ is therefore a lower bound on **all** insertions. Similarly the sums of $D$ and $F$ suffice in the first and third budget models.

The checker takes all three minima for each of the 1,129 defective restrictions. Each clean restriction witnesses its own zero. Comparing the 32 means separately yields the following minimizing rows. Each pair gives the cost and its frequency.

| Variable | Initial mask | Histogram | Mean |
|---|---:|---|---:|
| $D$ | 20 | (0,133) (1,12) (2,15) (3,7) (4,1) | $67/168$ |
| $W$ | 20 | (0,133) (6,12) (10,8) (12,10) (14,4) (16,1) | $43/21$ |
| $F$ | 17 | (0,122) (4,30) (5,1) (6,1) | $131/154$ |

## The distribution of joining edges

For any one of the integer costs $X$, put $`L_p(z)=\mathbb E[z^X\mid p]`$. For $`0\lt z<1`$ and integer costs from independent interiors,

```math
 \Pr\left[\sum_i X_i\le rm\ \middle|\ p_1,\ldots,p_m\right]
 \le \left(\max_p L_p(z)/z^r\right)^m .
```

For $r$ below all 32 means, every ratio equals one at $z=1$ with strictly positive derivative there. Finiteness gives a common $`z<1`$ with all ratios below one. The replay verifies strict inequalities at $255/256$ for the concrete rates in the first table, using $r=2$ in quarter units for $W$.

These estimates survive averaging over any distribution of the original joining edges. In a uniform full matching, the weight of an exterior is proportional to the **product of its interior counts**, since the local lists form a Cartesian product. For the complete host on seven vertices, assign ports in increasing order of the neighboring vertex. Select the 15 edges among vertices zero through five arbitrarily and use the last vertex to restore even incidences. The last parity is automatic. These are exactly the $`2^{15}`$ feasible exteriors. Summing the products for all interiors and for clean interiors gives

```math
 \Pr[\text{no internal defect}]
 =\frac{2617980816707444907}{22630335286458517056}
 \simeq 0.115685 .
```

Uniform exteriors followed by uniform interiors instead give about $0.069481$. Neither computation rules out a crossing defect. In both models the original bound $(83/104)^m$ follows by multiplying the conditional clean fractions. The new insertion bounds also allow polynomially many attempts with adaptive exterior choices, provided each attempt has fresh conditionally independent uniform interiors.

## Scope and replay

This checks the proposed first flow on the recovered graph of the coupled marker. [Acquisition by short cycles](../experiments/acquiring_a_coloring_on_the_uniform_matching_traps.py) already gives a coloring directly on this family. The obstruction applies to the specified initial draw and repair budget only. It gives no hardness of deciding colorability or computing the two-bit law. There is no extra clause or thermal assumption.

```sh
python3 -B experiments/check_insertions_after_fixing_the_six_cubic_matching_ports.py
```

The census and rational comparisons are finite Python checks. The product and charging arguments above are mathematical. The [earlier Lean bound](../lean/OddMatchingRepairs.lean) concerns the count of defective blocks.
