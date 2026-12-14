# Two exceptional units away from the measured prism pair

Family 947. Use the [one-shore three-cycle promise](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) and [two-route conflict graph](when-a-two-route-prism-marker-needs-no-completion-count.md). Remove forced zeros and merge repeated conflicts before taking degrees. The marker records both ends $x,y$ of an edge absent, up to the recovered inversion. Both ends have unit activity. All units have degree at most six except possibly $z,w$, each distinct from the ends and adjacent to neither. Discounts at most $1/2$ can have arbitrary degree.

* A polynomial-time quantum sampler within total variation $1/4$ for the two physical bits on this class exists **if and only if** $`\mathrm{NP}\subseteq\mathrm{BQP}`$. The forward direction already holds for the XOR, two nonadjacent exceptional units of degree **17**, a connected graph, and any prescribed overlap from zero to twelve in the banks below. Neither a quantum sampler nor a separation is established. Under the external premise $`\mathrm{P}=\mathrm{BQP}`$ the sampler would give $`\mathrm{P}=\mathrm{NP}`$.
* If the two exceptional units are adjacent and have identical outside neighborhoods (true twins), there is a polynomial-time **classical** quarter sampler at arbitrary degree. If they have identical neighborhoods and are nonadjacent, the same uniform estimate is inconclusive.

[One remote unit](conditioning-on-a-remote-unit-site-of-unbounded-degree-at-the-prism-pair.md) at arbitrary degree already permits the classical approximation. The [earlier bank comparison](locating-the-last-degree-six-layer-at-one-measured-rotation.md) uses many unbounded unit sites. The new comparison uses only two. It distinguishes sharing all the extra bank neighbors from sharing the two five-site groups as well.

## Four sectors and one shared charge

Give $x$ five private unit neighbors, each also adjacent to $z$. Similarly give $y$ five private neighbors touching $w$. The hubs $z,w$ are nonadjacent. Each contact has its own continuation with contact odds $V$ after deleting the roots and hubs. Give each hub twelve more neighbors of identical odds $O$ from separate subtrees, except that $m$ of these twelve are the very same vertices with the very same descendants in both lists, $`0\le m\le12`$. Set
```math
 d=(1+V)^{-5},\qquad a=(1+O)^{-12},\qquad
 c=(1+O)^{-(24-m)}\in[a^2,a].
```
Divide out the weight on deleting all four distinguished sites. The two columns are one root occupied and both roots vacant. Rows are the hub occupations $00,10,01,11$.
```math
\begin{pmatrix}
 2d&1\\[0pt]
 a(d+d^2)&ad\\[0pt]
 a(d+d^2)&ad\\[0pt]
 2cd^2&cd^2
\end{pmatrix}.
```
For example $z$ occupied requires the left contacts and the first switch bank vacant. Occupying $x$ changes nothing further, while occupying $y$ requires the other five contacts vacant. With both hubs occupied the bank payment is the vacancy of its **union**. At positive overlap multiplying the two individual charges undercounts the last row.

The membership probability is $p=1/(1+2R)$, where
```math
 R=\frac{d(1+a+(a+c)d)}{1+2ad+cd^2}.
```
It is useful that $R$ increases weakly in each argument on the unit cube. For increases in $d,a,c$ separately the respective numerators of the differences after clearing denominators and removing the increment are
```math
\begin{aligned}
 &(1+a)(1-cdD)+(a+c)(D+d+2adD),\\[0pt]
 &d(1-d)(1-cd^2),\\[0pt]
 &d^2(1-d)(1+ad).
\end{aligned}
```
Here $D$ denotes the raised value for the first comparison. [Lean](../lean/TwoRemotePrismSites.lean) checks this monotonicity and the integer separation below.

For an added edge $zw$ drop the last row. For equal outside neighborhoods connect every contact to **both** hubs, keep only three descendants per contact and take $m=12$. Each nonempty allowed hub pattern then contributes $(2ad^2,ad^2)$. The older single-site formula with effective activity two or three applies. A single unit activity would give a wrong price.

## Driving the two hub groups from one vacancy comparison

Grant the [calibrated six-regular insertion test](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md#original-size-and-complexity-claim). On a connected component of minimum degree two, maximum six, and a query vertex of degree at most five, compare its vacancy $q$ to $b$ with indifference band $`\tau`$. Use the square comb approximating $`\xi/b`$ where $`\xi=(1+\xi)^{-5}`$, then the even number of five-copy levels from that test. The attached module has odds $`t\le .065`$ if $`q\le b-\tau`$, and $`t\ge .73`$ if $`q\ge b+\tau`$. The module size is polynomial in the original order and $`1/\tau`$.

Let $`H_j(r)=1/(2(1+r)^j)`$ be a discounted parent of $j$ fresh copies. Use
```math
 O=H_{32}^{\circ 4}(H_{14}(t)),\qquad E=H_{32}(O),\qquad W_0=t.
```
For $`0\le i<8`$ attach three disjoint $`W_i`$ branches and two more discounted branches to a new unit vertex, giving
```math
 W_{i+1}=(1+W_i)^{-3}(1+T_i)^{-2},\quad
 T_i=\begin{cases}E&i\text{ even},\\O&i\text{ odd}.\end{cases}
 \qquad V=(1+W_8)^{-3}(1+E)^{-1}.
```
Every symbol in a child list represents a fresh copy. The only cross-bank identifications are the $m$ specified whole $O$ subtrees. Both $V$ and $O$ decrease in $t$. A small input increases the five-contact blockages while suppressing the nonempty hub rows. A large input reverses both effects.

[The comparison](../experiments/two_remote_switches_at_a_numbered_prism_pair.py) starts at the two exact rational boundaries. At each ordinary or discounted parent round the smaller response up and the larger response down on the grid $`10^{-24}`$. The order reversal at each product preserves these inward bounds. For small $t$, use the two large-response lower bounds and set $c=a$ to obtain a lower bound on $p$. For large $t$, use the two small-response upper bounds and $c=a^2$ to obtain an upper bound. This yields, simultaneously for all thirteen overlaps,
```math
 p_{\rm small}\ \ge .9044133829823,\qquad
 p_{\rm large}\ \le .4042492159362.
```
The half-gap exceeds $`1/4+2^{-20}+1/20000`$. The positive-energy probability is below $`2^{-13N-217}`$ at $N$ physical bundles. Use the midpoint of the exact bounds. After undoing the inversion, a high empirical XOR frequency lowers the upper endpoint of the vacancy interval.

The [insertion algorithm](../experiments/degree_six_counts_from_prism_flags_four_steps_apart.py) starts at a spanning cycle cover of the simple six-regular graph. It inserts the remaining $s=2n$ edges and multiplies the count by the probability that at least one endpoint is vacant before each insertion. With endpoint vacancies $q,r$ and vacancy $f$ at the first endpoint after attaching a square at the second, joint vacancy is $((5+2r)f-5q)/2$. The three probes have spare contacts, including when the endpoints are in different components. At relative tolerance $`\epsilon`$ and failure probability $`\delta`$, set $`\tau=\epsilon/(200s)`$ and $`T=3s\,\mathop{\mathrm{bitlength}}\nolimits(\lceil1/\tau\rceil)`$. As in the [one-site threshold](testing-one-unmarked-unit-exception-behind-the-prism-pair.md), take $`200{,}000{,}000\,\mathop{\mathrm{bitlength}}\nolimits(\lceil T/\delta\rceil)`$ fresh signed samples per threshold. The conditional one-sided Hoeffding error outside the band is at most $`\delta/T`$. On success all vacancy errors are at most $`2\tau`$. Clipping the insertion factors to $`[1/2,1]`$ gives total log error at most $`36s\tau`$.

At zero and full overlap the construction uses respectively 70,064,187,572,446 and 70,064,011,411,678 modules. These constants are large. [Query.size](../experiments/two_remote_switches_at_a_numbered_prism_pair.py) charges every copy. Add four sites and 45 central binary cells to the ten contact subtrees and $24-m$ switch subtrees. Every unit has degree between two and six except the two degree-17 hubs. A shared switch has degree 34 and activity half. The graph is connected even at zero overlap. Each unary cell has two inactive fillings and one active, so the denominator-clearing factor is two per unary. The marker cell is first. Both defaults use an actual allowed placement.

For $B$ cells write $J=81B$, $`M=6\lceil(3+3J)/6\rceil`$ and $N=38M/3$. The [physical adapter](../experiments/unit_degree_seven_at_a_both_absent_prism_rotation.py) expands the numbered file with $90N$ frame pins, $30(2+4J)+14$ measured pairs, and $(7(2N+31)+6)N/2$ pivots of 570 or 750 clauses each. Common factors $`2^J3^{M-3J}`$ and $`2^{29N-29(2+4J)-14}`$ cancel. The sampler receives the printed input and two names, with no graph or threshold advice. Thus [Sly and Sun, Theorem 1 and Section 4](https://arxiv.org/pdf/1203.2602#page=20) at degree six and unit activity, with the [simple-graph check](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md#original-size-and-complexity-claim), give the claimed NP containment by the cubic Max-Cut gap reduction. In the other direction use [affine-hash counting of full accepted choices](testing-a-degree-seven-ceiling-on-the-entire-two-route-prism-conflict-graph.md#complexity-consequences-and-converse) with and without the two roots forbidden. The calibrated coin takes the recovered inversion into account and uses a fair first bit.

## Identical outside neighborhoods

Recover the full signed join with [ReceivedJoin](../experiments/receiving_colored_prism_joins_from_numbered_measurements.py), including the marker and inversion, and the weights and positive adjacencies with [RotationFactors](../experiments/rotations_of_two_routed_colors_at_ranked_prism_joins.py). For the true-twin comparison two high unit degrees identify both sites. If there are fewer, use the single-site algorithm. Test equality of neighborhoods outside the pair directly. The inputs and amplitudes at this step are derived from the numbered rows, pins, measured pairs and two original names. No origin labels, graph or preferred independent set are needed.

In the adjacent case replace the two vertices by one with active multiplicity $b=2$. Every surviving exterior configuration admits the two active alternatives together or neither, so the replacement preserves both marker counts. The nonadjacent variant would give $b=3$. In the merged graph every unit contact has **degree at most five**, as it originally saw both hubs.

Reuse the [ordered contact algorithm](conditioning-on-a-remote-unit-site-of-unbounded-degree-at-the-prism-pair.md#which-neighbors-survive). Visit noncontacts first at the roots. Keep all reserved contacts until their turn. When exposing any contact take the merged site first, so other children see the site deleted. There are now at most three ordinary remaining children at a contact, or two at a reserved contact reached below a nonreserved first child or directly from both roots. The surviving contacts charged at the merged site have at most three other neighbors. Erasing occupied neighbors in the conditional vacancy argument therefore needs at most eight records. The upper odds used for the exceptional child are
```math
 b(8/9)^k
```
for $k$ retained contacts, capped at nine. This use of eight records also follows from the proof of the [weighted erasure inequality](../lean/RemotePrismException.lean) with the finite record type of size eight.

In the [power calculation](../experiments/delaying_shared_neighbors_of_a_remote_prism_exception.py), write $R$ for the ordinary child cap as a function of exponent $t$. Use $R^3(1+b(8/9)^k)^t$ for the direct contact product and $R^2(1+b(8/9)^k)^t$ for the repeated one. The ordinary initial bound $`[1/32,1]`$ stays valid because $`2^3(1+b)\le32`$. The numerical reader at a height-zero unit with the merged site among its children pays one extra factor two in the denominator. Otherwise the products, exponent denominator 28, slope $(224/100)^2$, contact order and intercept comparison are unchanged.

For $b=2$ the largest width bound over all 56 root configurations is $257966473216/518829494391$, attained in the certificate at zero reserved contacts. Counting both searches, allow another $`24(5^{19}-1)/(4\cdot 2^{80})`$ for outward rounding. The sum is below .49721. The [twin receiver](../experiments/quarter_sampling_with_two_twin_prism_exceptions.py) intersects the successive intervals, rounds the midpoint and pays for heat as in the single-site note. The first named bit is fair and the second differs according to that coin with the recovered inversion. Total joint error is below a quarter. Only the original input size, neighborhood checks and scans of the exceptional adjacency grow with the graph size. Search depth 18 and the other branching bounds are fixed.

At $b=3$ the same largest-width calculation gives $`1805765312512/3540130818237>.51008`$. This is a failure of that certificate. A unit bound at the merged site is invalid. For example take seven unit contacts of two nonadjacent twins. Use one as the path to the twins from a marked root. Give each of the other six three private unit children each with a private leaf of activity $1/8$ from three unary cells. After deleting the first contact the merged odds are $`3/(1+(9/17)^3)^6>1`$. A sharper bound would have to account for the global availability of the same contacts on different paths. The two-private-group reduction above does not apply to twins.

## Verification and scope

* Signed `a356437b`. [TwoRemotePrismSites](../lean/TwoRemotePrismSites.lean) checks `odds_mono` with `propext`, `Classical.choice`, `Quot.sound` and `twelve_switches` with `propext` on Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The graph identification, reduction and twin bounds are separate.
* Signed `38baa897`. [Reduced comparisons](../experiments/check_counting_through_two_remote_prism_sites.py) used two switches per side and zero through two shared switches. Direct conditioned articulation counts on 434, 424 and 414 vertices agree with the subtree recurrence. Joint occupancy weight divided by the product prediction is respectively one, $197/148$, and its square. At both signs the receiver recovered the marked roots, degree-seven hubs, all weights and every overlap. The previous marker interval had width above .5987.
* The same checker priced the two terminal boundaries and four other input values at all thirteen full-height overlaps. At eleven switches the boundary gaps in this construction were below .499884 for either zero or full overlap. Adding the hub edge at twelve shared switches gave .486223 or less. Merging all the contacts as well, with their fourth descendant removed, gave less than .475222 for independent twins and .456268 for adjacent twins. These are controls on that particular choice, without a sharpness claim at degree 17. At zero and full overlap the full counting protocol on $`K_7`$ used 2,352 synthetic threshold replies across two signs of adverse probability bias, estimating 8.000699 against eight. The largest cell count had 130 digits. These tests used exact multiplicities and directed bounds. They did not print the largest input or run a hypothetical quantum sampler.
* For the [measured control](../experiments/check_two_remote_unit_sites_on_measured_prism_bundles.py) retain twelve identical extra neighbors on both hubs and give them half activity. Give the ten unit contacts three more common half neighbors. These three sites have eight empty fillings leaving the contacts free, and 19 nonempty fillings forcing them all vacant. Their two contributions give the following count matrix before common factors.
```math
 \begin{pmatrix}
 292292550 & 4363662051\\[0pt]
 1236992 & 1126400\\[0pt]
 1236992 & 1126400\\[0pt]
 221184 & 110592
 \end{pmatrix}.
```
  The received checker recomputes the matrix by fixing the four distinguished occupations and three half sites, then multiplying the remaining independent choices. Both signs on six graph variants agree with this calculation. On the 90-cell input the old midpoint misses by .2837704. The spacing, discount-only, marked, single-exception and exact pruning entries refuse. Starting at the recognized frame of 277,096 bundles, each inversion has 874,874 measured pairs. At names 441209 and 441210 the zero-energy XOR rate is $4366025443/4661013161$, at 439199 and 439200 it is the complement. Sixteen complete named lifts, one per sector and marker value per sign, passed every pair and had zero spin excess.
* Signed `00e7dfe3`. The [twin test](../experiments/quarter_sampling_with_two_twin_prism_exceptions.py) checks the modified integer envelopes and 56 repeated-path examples per multiplicity. On the corresponding 101-cell adjacent-twin and 100-cell independent-twin controls the old midpoint missed by more than .2918. Both signed receivers cleared the cutoff with 66 calls at depth two, with bounds below .215694 and .231923 respectively. The latter is an input-specific success.

Reproduction from the respective signed source archives uses the following commands.
```sh
export PYTHONPATH=experiments OPENBLAS_NUM_THREADS=1
python3 -B experiments/check_counting_through_two_remote_prism_sites.py
python3 -B experiments/check_two_remote_unit_sites_on_measured_prism_bundles.py
python3 -B experiments/check_two_remote_unit_sites_on_measured_prism_bundles.py bundles
python3 -B experiments/quarter_sampling_with_two_twin_prism_exceptions.py
python3 -B experiments/quarter_sampling_with_two_twin_prism_exceptions.py 2
python3 -B experiments/quarter_sampling_with_two_twin_prism_exceptions.py 3
python3 -B experiments/delaying_shared_neighbors_of_a_remote_prism_exception.py
python3 -B experiments/check_measured_unit_pairs_behind_a_remote_prism_exception.py
cd /Users/amcnamara/Workspace/math
PATH="$HOME/.elan/bin:$PATH" lake env lean --trust=0 -DwarningAsError=true /Users/amcnamara/Workspace/pnp/lean/TwoRemotePrismSites.lean
```
