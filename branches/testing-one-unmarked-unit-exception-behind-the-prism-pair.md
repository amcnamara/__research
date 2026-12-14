# One unmarked unit exception behind a prism pair

Family 947. Use the [one-shore numbered join](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) and its [weighted conflict graph](when-a-two-route-prism-marker-needs-no-completion-count.md). The question concerns two unmeasured physical names at one marked cell. Count distinct positive neighbors after forced zeros and repeated conflicts are removed. All sites have unit activity or a discount to at most half. Discounted degrees are arbitrary. All unit sites have degree at most six except possibly **one unmarked unit** $z$. Both marked units, when present, obey the six cap.

For a positive both-absent marker with roots $x,y$, the following cases have classical polynomial-time draws within total variation $1/4$.

* With two unit roots, degree at most eight at $z$ suffices in **every** position.
* With one unit root $x$ and one discounted root $y$, degree seven at $z$ suffices unless $z$ touches $x$ without touching $y$. In particular distance at least two suffices. If both touch $z$, deleting both leaves it at most five children.
* The earlier range coin covers two discounts, forced cases and other markers.

Conversely each of the following uniform polynomial-time quantum quarter samplers would imply $`\mathrm{NP}\subseteq\mathrm{BQP}`$, and this containment suffices for both.

* A unit $x$, discounted $y$, one unmarked seven touching $x$ only among the two roots.
* Two unit roots and one common unmarked nine.

These are full-input conclusions, valid also for the XOR alone. The comparisons use connected graphs, with all discounts exactly half and all discounted degrees at most 33. Thus seven is already consequential if a marked weight may be discounted. For the two-unit promise the change is at nine. This does not decide whether the samplers exist. Under the external premise $`\mathrm{P}=\mathrm{BQP}`$ either would imply $`\mathrm{P}=\mathrm{NP}`$.

## Ordered vacancies and a shared name

The [discount stopping rule](pricing-adjacent-seven-contact-flags-with-one-tied-rotation-each.md) can encounter an unpaid sixth child off the marker. [The single marked seven](one-missing-discount-at-the-marked-prism-edge.md) disappears upon deleting both endpoints. Here the same exception may recur along distinct paths. The [reader](../experiments/one_unmarked_unit_exception_at_the_prism_pair.py) first obtains the active graph, marked pair and inversion via `ReceivedJoin` and `RotationFactors`. It locates the exceptional site by degree. As before, try the signed range coin first. If neither endpoint is occupied with probability $p$, the first bit is fair and the other differs by the membership bit XOR the received inversion. On the ground law the joint error equals the error in $p$.

Let $`R_x`$ be occupied odds at $x$ after deleting $y$, and symmetrically for $`R_y`$. Both use the weight after deleting both roots as denominator. At each unit occurrence delete its vertex and all earlier siblings before computing the odds of each successive child. Conditional vacancies give
```math
 R_v=\prod_j(1+R_j)^{-1},\qquad p=(1+R_x+R_y)^{-1}.
```
Cut a discount at $`[0,1/2]`$ and a unit boundary at $`[2^{-d},1]`$ with $d$ remaining children. The products reverse lower and upper bounds. Visit $z$ first if present as a child. Otherwise give its neighbors priority, with a numeric tie break. This second priority matters at degree eight. When the first neighbor of $z$ has been processed, its deletion decreases the remaining degree of $z$ by one in **every later child**. If $z$ itself was first, it is absent from all later subtrees.

Here is the power calculation using the [signed distance-five tangents](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md#a-rational-width-certificate). For interval $`[l,u]`$ keep caps $`C_i\ge1`$ on $`(1+u)^{i/16}/(1+l)`$. Products of child caps at $j$ bound $`u/l^{j/16}`$ at a unit. Entries in the table stand for caps at the common child height. A missing position costs one. Use the maximum over allowed products before propagating to the next height.

| Type | Residual condition at the occurrence | Child products |
|---|---|---|
| $R$ | Ordinary, no remaining unit exception | $R^5$ |
| $U$ | $z$ itself with at most six children | $R^6$ |
| $V$ | $z$ itself with at most seven children | $R^7$ |
| $C$ | Ordinary, remaining exceptional degree at most seven | $UR^4$ or $C^5$ |
| $A$ | Ordinary adjacent to $z$, remaining degree at most eight | $VR^4$ |
| $B$ | Ordinary away from $z$, remaining degree at most eight | $B^5$ or $AC^4$ |

The residual degree in $C,A,B$ is the degree of $z$ **before** deleting the current vertex. An ordinary occurrence has at most five children. When $z$ is absent one can also use $C$ or $B$. In the last line the second product is used if any child touches $z$. Its first factor also allows a discounted first child. No independence of the subtrees on the graph is assumed.

At each ordinary type include the possibility of stopping on a discount by maximizing the propagated cap with $`(3/2)^{i/16}`$. For $U,V$ the cap at the cut is the larger of one and $`2^{i/16}/(1+2^{-d})`$ at $d=6,7$. For ordinary unit occurrences take $d=5$. With $`S=2^{28}`$ round caps up to multiples of $1/S$ and products up to multiples of $1/S^6$. Use `propagate` from the earlier certificate on every unit row. For each positive $i,j$ with $`j<16`$ it tries a positive tangent point $v$ such that the child product times
```math
\left(\frac{av}{1+(1-a)v}\right)^{j/16}
```
is at most $v$, where $a=ij/256$. The earlier two power tangents give the new cap. The cutoff cap remains valid when no better tangent is found.

At the roots choose a common slope $k^2$ and separate intercepts in $`u\le k^2l+I`$. A discounted mate uses $I=1/2$. The [squared difference bound](../lean/SpacedPrismFlags.lean) gives width at most $`(k-1)^2/(k^2-1-I_x-I_y)`$ with positive denominator. The root products differ from the recursive choices because the opposite endpoint has already been removed. In particular, with only $x$ adjacent to an eight, $y$ first deletes $x$ and is away from the remaining seven. With both adjacent to an eight each sees at most six children at $z$.

| Root placement | Products at the two roots | $k$ | Width before numerical propagation, rounded up |
|---|---|---:|---:|
| Both unit and adjacent to $z$ | $UR^4,UR^4$ | 2.24 | .497293 |
| Both unit, just one adjacent | $VR^4,C^5$ | 2.24 | .499136 |
| Both unit, neither adjacent | $B^5,B^5$ | 2.22 | .495545 |
| Mixed, unit away from seven | $C^5$, discount | 2.13 | .499889 |
| Mixed, common seven | $R^5$, discount | 2.13 | .497958 |

In the last row the active seven has at most five children when reached. The no-exception case fits the ordinary estimates. Intersect at increasing depths, stopping at the first successful coin. At depth 16 the two searches use at most $`2(7^{17}-1)/6`$ visits. Each visit contributes at most fourteen units of $`2^{-80}`$ to width by the product derivative bound, leaving width below .499889. Signed midpoint rounding and calibrated heat together cost at most $`2^{-23}`$. All local costs are polynomial with a large fixed constant.

## What the two adverse placements compute

Keep the [degree-six insertion test](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md#count-by-inserting-edges). It supplies disjoint copies of a terminal graph rooted at a unit with a spare contact. The common response $t$ at these roots, before the new link, satisfies $`t\le .065`$ for a tested vacancy below the ambiguity band and $`t\ge .73`$ above it. All unit degrees remain at most six there. Grant the old comb, the five-child amplifier and the reduction from six-regular counts. The new step [builds one connected graph](../experiments/counting_from_one_exception_beside_a_numbered_prism_pair.py) with a single unmarked exception.

Let $`H_b(t)=1/(2(1+t)^b)`$ use $b$ disjoint copies, with a half-weight parent. Put
```math
 O=H_{32}^4(H_{14}(t)),\qquad E=H_{32}(O),\qquad W_0=t,\qquad
 W_i=\frac{1}{(1+W_{i-1})^3 (1+T_i)^2},
 \qquad T_i=\begin{cases}E&i\text{ odd},\\O&i\text{ even}.\end{cases}
```
Superscripts on functions denote iteration. Write $`W=W_9`$. These odd and even subtree choices keep $E$ increasing and $O,W$ decreasing with the terminal response. Each use of a displayed subtree receives fresh vertices.

Let $X,Y,Z$ be the odds at the three sites after removing their mutual links. In the first case connect just $xy,xz$ and use
```math
 X=(1+W)^{-2}(1+O)^{-2},\qquad Y=E,\qquad Z=(1+E)^{-6}.
```
Thus $x$ has degree six, $y$ is discounted, and $z$ has degree seven. In the second case add $yz$ and use
```math
 X=Y=(1+W)^{-3}(1+O)^{-1},\qquad Z=(1+E)^{-7}.
```
Each measured root now has degree six, and $z$ has degree nine. Let $a=1$ on the path and zero on the triangle. After dividing by the all-vacant contribution the three admissible weights with $z$ vacant sum to $1+X+Y$ (the two roots cannot both be active). With $z$ occupied the sum is $Z(1+aY)$. Exactly the terms $1,Z$ select the marker. Hence
```math
 p=\frac{1+Z}{1+Z+X+Y+aYZ}.
```
Equivalently mix the deleted probability $1/(1+X+Y)$ with $1/(1+aY)$ using these two **sector masses**. In the triangle there is only one occupied contribution. The expression is decreasing in $X,Y$ and increasing in $Z$ since $`X+(1-a)Y\ge0`$. Thus $p$ decreases as $t$ increases.

Inward rounding on the grid $`10^{-24}`$ gives the following bounds, with displayed probabilities rounded outwards. The gaps use the unrounded values.

| Exceptional site | Low at most | High at least | Gap exceeds |
|---|---:|---:|---:|
| One-sided seven | .435887 | .936030 | .500143 |
| Common nine | .397271 | .897915 | .500645 |

At each product round the smaller odds up and the larger odds down. For the upper probability bound insert large-branch lower bounds for $X,Y$ and the small-branch upper bound for $Z$. Reverse for the lower probability bound. [Lean](../lean/OneUnmarkedPrismException.lean) checks both integer inequalities giving half-gap strictly above $`1/4+2^{-20}+1/20000`$. Use the midpoint of the exact bounds and **sixteen** times the old sample count because the comparison margin was divided by four. The same conditional Hoeffding and multiplicative error argument applies. In more detail, for $m=2n$ insertions, $`\tau=\epsilon/(200m)`$ and $`T_0=3m\mathop{\mathrm{bitlength}}\nolimits(\lceil1/\tau\rceil)`$, take $`200{,}000{,}000\mathop{\mathrm{bitlength}}\nolimits(\lceil T_0/\delta\rceil)`$ fresh XORs per threshold. With probability at least $`1-\delta`$ each vacancy estimate is within $`2\tau`$ and the total log error is at most $`36m\tau`$.

## Price and input boundary

The path and triangle constructions use respectively 14,017,024,268,742 and 42,044,437,417,298 disjoint terminal modules. The plan lists subtrees in child-first order. Each row with $r$ children adds one vertex, $r$ binary cells and one unary if discounted to the sums across its listed copies. Add two or three binary cells for the central links. Each terminal module costs a polynomial in the source size and $`1/\tau`$, with the ordinary amplifier charged in full. Every vertex has at least two occurrences. Use the numbered rotation compiler and both defaults as in the [one marked seven](one-missing-discount-at-the-marked-prism-edge.md#materialization-and-scalar-accounting). Each of $u$ unary cells contributes two inactive fillings, one active, giving common factor $2^u$. There is no second copy of $z$.

At total cell count $c$ this takes $V=81c$ service variables, $`M=6\lceil(3+3V)/6\rceil`$ old edges, $N=38M/3$ bundles, $90N$ frame pins, $30(2+4V)+14$ measurements and $(7(2N+31)+6)N/2$ pivots, each with 570 or 750 clauses. The common factors $`2^V3^{M-3V}`$ and $`2^{29N-29(2+4V)-14}`$ cancel. The positive-energy probability is below $`2^{-13N-217}`$. The adapter sends only the expanded numbered clauses, pins, comparisons and tap. Undo inversion before counting XORs. [Sly and Sun, Theorem 1 and Section 4](https://arxiv.org/pdf/1203.2602#page=20) at degree six and unit activity and the [earlier simplicity check](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md#original-size-and-complexity-claim) give the implication to NP in BQP. Conversely [affine-hash estimation](testing-a-degree-seven-ceiling-on-the-entire-two-route-prism-conflict-graph.md#complexity-consequences-and-converse) under the containment counts full local choices with and without the mark requirement, including all unary fillings. The existing signed coin suffices.

## Evidence

* Signed `a3807f25`. The [shared-site test](../experiments/check_the_single_shared_rotation_from_received_prism_pairs.py) includes 144 exact multiple-path controls. Two unit roots have five common neighbors including $z$. Six half-weight sites see $z$ and four additional unit sites. Four half-weight sites among them see all the other common neighbors. The degree of $z$ is eight. The counts by rows absent, present at $z$ and columns absent, present at the marker are
```math
 \begin{pmatrix}3378&18249\\0&16384\end{pmatrix}.
```
  The old midpoint misses by .253284. Spacing, discount stopping, the marked-seven entry and exact pruning refuse. The new certificate costs 70 visits at depth two and gives error below .206597. The received replay begins after numbered frame recognition. At 193,952 bundles and 612,434 measured pairs for each sign, ground XOR rates were $34633/38011$ at 309929 and 309930 and $3378/38011$ at 307919 and 307920. Six full words, one per positive table entry per sign, passed every pair at zero spin excess. The initial test unpacked a received observation as three fields. Correcting it to a name pair and a bit preceded the signed run.
* With four private half children per endpoint and $d-2$ more on the common $z$, attach 19 half leaves per child on just one side. Switch the attachment to the other side. Direct integer counts by fixing or deleting $z$ give differences .473399 at $d=7$ and .500931 at $d=18$. These controls have different sizes. Their differences alone make no complexity claim.
* Signed `e7db18fa`. The [reduced connected comparisons](../experiments/check_connected_probes_through_one_prism_exception.py) have 368 binary and 35 unary cells on the path and 706 binary and 59 unary cells on the triangle. Independent articulation counts match both subtree evaluations. The old widths .328064 and .538462, rounded up, already certify the short path only. Both signed defaults recover all weights. Full-height arithmetic checks used six terminal values and 2,352 synthetic biased threshold replies across both shapes on $`K_7`$, returning 8.000699 against eight. The largest cell counts had 129 and 130 digits. Those tests used repeated subtree multiplicities. They did not expand the largest numbered inputs or assume access to the proposed quantum sampler.
* Signed `722badfa`. `OneUnmarkedPrismException.mixed_seven` and `shared_nine` reported no axioms on Lean 4.19.0 at trust zero. This checks the two inward arithmetic margins. The graph, interval and reduction arguments are separate. All displayed runs passed in signed archives.

```sh
export PYTHONPATH=experiments OPENBLAS_NUM_THREADS=1
python3 -B experiments/one_unmarked_unit_exception_at_the_prism_pair.py
python3 -B experiments/check_the_single_shared_rotation_from_received_prism_pairs.py
python3 -B experiments/check_the_single_shared_rotation_from_received_prism_pairs.py bundles
python3 -B experiments/check_connected_probes_through_one_prism_exception.py
lean --trust=0 -DwarningAsError=true lean/OneUnmarkedPrismException.lean
```
