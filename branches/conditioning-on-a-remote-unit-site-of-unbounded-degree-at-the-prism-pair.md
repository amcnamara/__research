# One unit of arbitrary degree away from the measured prism pair

Family 947. Use the [calibrated one-shore receiver](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) with two unmeasured physical names. On the recovered [two-route graph](when-a-two-route-prism-marker-needs-no-completion-count.md) consider a positive both-absent marker with adjacent unit roots $x,y$. Delete forced zeros and merge repeated conflicts before taking degrees.

**Result.** Suppose all units have degree at most six except possibly one $z$, distinct from the roots and adjacent to neither. Allow arbitrary degree at $z$ and at all sites of activity at most half. A uniform classical polynomial-time reader samples the two original names within total variation $1/4$. The statement permits overlapping paths to $z$, including shared neighbors of $x$ and $y$.

The [previous bound](testing-one-unmarked-unit-exception-behind-the-prism-pair.md) covers $z$ anywhere off the pair at degree eight. A common nine next to both roots gives a six-regular count reduction. Here even a very large degree is affordable behind one intervening site. This extends the sampling class. It leaves the unrestricted sampler and the complexity objectives open.

## One occupancy and its price

In the graph with $x,y,z$ removed let $A,B,C$ denote vacancy of the original external neighborhoods of $x,y,z$. Write $a,b,c$ for their probabilities under the independent-set law with the acquired activities. Let $`d=\Pr(A\cap C)`$ and $`e=\Pr(B\cap C)`$. Reinserting the three unit sites gives
```math
p=\Pr(x=y=0)=\frac{1+c}{1+c+a+b+d+e}.
```
In particular one occupied sector contributes $c+d+e$ to the denominator. On deleting $y$ the odds at $x$ are $(a+d)/(1+c)$. Their two conditional values are $a,d/c$ with mixture weight $`c/(1+c)\le1/2`$ on the latter. For their reciprocal the mixture weight on $c/d$ is $`d/(a+d)\le1/2`$. Consequently the odds are at least the smaller of $a$ and the arithmetic mean of $a,d/c$, and at most the larger of $a$ and the harmonic mean. All these events have positive probability since the empty set is available. This illustrates the common occupancy cost. The algorithm below bounds the original ratios directly.

Use [ordered conditional vacancies](https://www.drorweitz.com/ac/pubs/ind_from_tree.pdf#page=12), with the [weighted endpoint bounds](covering-degree-six-weighted-rotation-odds-at-the-two-name-prism-marker.md). For $`R_x`$ delete $y$, for $`R_y`$ delete $x$. Thus $`p=1/(1+R_x+R_y)`$. At a unit visit $v$ the conditional odds are the product of child vacancies $`1/(1+R_j)`$, where each child call deletes $v$ and the preceding children. This chain rule holds with arbitrary coincidences later in the search.

Consider a call at $z$. In its current graph delete $z$. The odds at $z$ equal the probability all remaining neighbors are vacant. If $k$ distinct remaining unit neighbors each have at most **four** other neighbors, then
```math
 R_z\le(16/17)^k.
```
Indeed on requiring earlier chosen neighbors vacant there are still at most four neighbors of the next one. Map a vacant configuration to the one occupying this unit and erasing its occupied neighbors. Remember their subset with four bits, padding when needed. The map with the record is injective and the weight can only increase since each erased activity is at most one. The weight of vacant configurations is at most sixteen times that of occupied ones. This proves the conditional vacancy bound, which multiplies even if the chosen sites intersect each other's neighborhoods. [Lean](../lean/RemotePrismException.lean) checks the finite weighted injection implication after a common integer scaling and the iteration of this bound.

## Which neighbors survive

Call a **contact** a unit neighbor of $z$. Reserve all contacts adjacent to at least one root. Suppose $i$ are private to $x$, $j$ private to $y$, $`c_0`$ common. Each root has at most five external neighbors. If there is no exception take all counts zero.

1. At a root visit all nonreserved children first. Then visit private contacts and finally common contacts.
2. Below that, at any contact visit $z$ first if it is present. Its other children are subsequently evaluated with $z$ gone.
3. At a nonroot unit away from $z$, process contacts outside the reserve first, then all noncontacts, then reserved contacts. Within a group the received identifiers break ties.
4. Stop immediately with $`[0,1/2]`$ at a discount. Stop at $z$ with the previous bound, retaining at most nine qualifying neighbors. At height zero elsewhere return $`[2^{-d},1]`$ for the residual $`d\le5`$ children.

The reserve stays present along every path through noncontact units below a nonreserved first child. A reserved vertex cannot have been a preceding sibling on such a path. Both marked roots have already been deleted. Thus every reserved contact still present at $z$ qualifies for the factor $16/17$. Other **later** contact siblings of the current contact qualify too because they have lost their parent, as well as $z$. No contact is counted twice.

There is a second benefit. If a reserved contact is entered below a nonreserved first child, it has lost both its current parent and at least one distinct marked root. Hence in addition to $z$ it has at most three other children. The same three-child count applies to a common contact entered directly at a root, since both roots are deleted. A private contact entered at its own root or a contact outside the reserve has up to four other children.

## Checking all 56 possibilities

Use the [power tangent calculation](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md#a-rational-width-certificate) with exponent denominator 28, grid $1/S$ for $`S=2^{28}`$, and common final slope $(224/100)^2$. At each index $`t=0,1/28,\ldots,1`$ store caps at least one on $(1+u)^t/(1+l)$ for the interval $`[l,u]`$. Products below use the caps at the preceding height. Pad missing positions by one.

* $R$ bounds all ordinary children with $z$ deleted. Use product $R^5$.
* $`D_k`$ bounds a unit contact with at most four other children, with $k$ qualifying vertices on the $z$ call. Use $R^4(1+(16/17)^k)^t$.
* $`E_k`$ bounds the corresponding contact with at most three other children. Use $R^3(1+(16/17)^k)^t$.
* $`B_r`$ bounds a noncontact with $r$ reserved vertices retained, where $r$ is capped at five. Use the largest of
```math
 B_r^{5-a-b}
 \prod_{l=0}^{a-1}D_{r+l}
 \prod_{l=0}^{b-1}E_l,
 \qquad 0\le a\le5,\quad 0\le b\le\min(r,5-a).
```
Here $a$ counts nonreserved contact children, $b$ reserved contact children. The first group sees the reserve plus its later siblings in that group. The last group gets at least its own later siblings. Capping $r$ at five never overlooks a possible value of $b$.

For each unit product apply the power tangent to obtain the next cap as in the earlier proof. At every height the crude unit bound is the larger of one and $2^t/(1+1/32)$. Include the discount cap $(3/2)^t$ at $R$ and $`B_r`$, which may stand for a stopped site. The upper bound on the $x$ root product for each index is
```math
 B_r^{5-i-c_0}
 \prod_{l=0}^{i-1}D_{j+c_0+l}
 \prod_{l=0}^{c_0-1}E_l,\qquad r=\min(5,i+j+c_0).
```
Interchange $i,j$ for $y$. A private contact in this count sees the opposite private group, the common group and the later private siblings. This explains the charge even when one root has no private contacts. For the common contacts we can simply use the number of later common siblings. All subscripts are at most nine.

The [integer certificate and reader](../experiments/delaying_shared_neighbors_of_a_remote_prism_exception.py) check every $`0\le j\le i\le 5-c_0`$ at depth 18. Each product bound on $u/l^t$ yields an intercept for the chosen slope. The [two-intercept calculation](../lean/SpacedPrismFlags.lean) has positive denominator throughout. Its worst width, at $`(i,j,c_0)=(1,0,0)`$, is
```math
 902882656256/1807256179431.
```
The numerical reader uses outward rounding on grid $`2^{-80}`$. At most five divisions per endpoint or one upward rounding at $z$ cost at most twelve grid units per visit, since each derivative in a child odds has magnitude at most one. Adding $`12\cdot2^{-80}\cdot2(5^{19}-1)/4`$ gives a bound below .499588. The old signed range coin is tried before this search. Intersect the intervals at increasing depths and stop on certification. The rounding and thermal charge together are at most $`2^{-23}`$ as in the [numbered comparison](one-missing-discount-at-the-marked-prism-edge.md). The first bit is fair and the second differs by the estimated membership XOR the recovered inversion. Hence the joint error is below a quarter.

Recover the signed triples, marked label and inversion from `ReceivedJoin`. Read weights, active adjacency and marked endpoints from `RotationFactors`. The extra site, if needed, is identified by degree among unit vertices. The displayed input pays for every repeated occurrence even if the edge is stored once. A call at $z$ may scan its entire adjacency list for qualifying contacts, each of original degree at most six. The depth and branching of the remaining search are bounded constants independent of this scan. This proves polynomial time with a large worst-case constant. It does not give a constant number of raw probes.

## Recovered examples and obstruction to skipping the charge

The [checker](../experiments/check_measured_unit_pairs_behind_a_remote_prism_exception.py) compares the ordered intervals to full weights of the five events above on all 56 contact patterns with additional paths. Two families use the actual signed programs.

**Shared contacts.** Give $x,y$ five common unit children and join each of them to $z$ and three half sites. Join those four sites to every vertex of an additional unit cycle of length $m$. The extra vertices satisfy the degree-six cap and $z$ has degree $m+5$. The version with independent extra vertices was already handled by exact pruning. The cycle uses the same two-root argument and defeats that reader.

For $s$ independent sets of the cycle the table with rows $z$ absent and present, columns marker absent and present, is
```math
\begin{pmatrix}
16s+38 & 256s+19\\[0pt]
54 & 27
\end{pmatrix}.
```
When all four sites are absent, the external cycle is free, each half site contributes two unary choices, and the central marked cell has 32 completions with both roots vacant against two without. Otherwise the cycle and all five contacts are vacant. The three half sites have 27 choices before restricting to any one state of $z$, eight with all three vacant. Either root alone can still be occupied when $z$ is occupied.

On lengths 5, 15 and 100 the degree-limited, spacing, marked-exception, discount-only and exact pruning readers refuse at both signs. At length five the old midpoint misses by .2614358. A depth-two search takes 66 total visits with error bound below .216043. Starting at the recognized frame with 59 cells and 181,640 bundles, both inversions pass all 573,554 observations for each of four lifts at zero spin excess. The two XOR ground rates are $1431/1565$ at names 290489 and 290490 and $134/1565$ at 288479 and 288480.

**Private contacts.** Give each root five distinct unit children. Each child sees $z$, three common half sites and one private unit neighbor. Each private neighbor sees five further common half sites. These are 119 cells. Conditioning on $z$ and whether each group of half sites is empty leaves ten binary edges. The two half groups have empty and nonempty masses $(8,19)$ and $(32,211)$. Contracting these edges gives
```math
\begin{pmatrix}
5342546&17471657\\[0pt]
1780866&890433
\end{pmatrix}.
```
On both signs replacing every call at $z$ by $`[0,1]`$ leaves width .5054008 even after intersection with the prior interval. Beyond depth three the terms in that calculation have already terminated. The ordered calculation sees five through nine qualifying contacts once per root, giving width .4879412 and a certified draw in 188 visits. This comparison uses the recovered triples. The shared example above additionally checks the named measurement lists and complete physical lifts.

Signed `0cf83792` supplies the tests, receiver and backwards-compatible exponent option. Signed `24504dd8` checks `RemotePrismException.vacancy_step` and `vacancy_product` under Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The declarations use only `propext`, `Classical.choice` and `Quot.sound`. They do not formalize the graph traversal or the integer tangent computation. Reproduce with

```sh
export OPENBLAS_NUM_THREADS=1 PYTHONPATH=experiments
python3 -B experiments/delaying_shared_neighbors_of_a_remote_prism_exception.py
python3 -B experiments/check_measured_unit_pairs_behind_a_remote_prism_exception.py
python3 -B experiments/check_measured_unit_pairs_behind_a_remote_prism_exception.py bundles
cd /Users/amcnamara/Workspace/math
PATH="$HOME/.elan/bin:$PATH" lake env lean --trust=0 -DwarningAsError=true /Users/amcnamara/Workspace/pnp/lean/RemotePrismException.lean
```
