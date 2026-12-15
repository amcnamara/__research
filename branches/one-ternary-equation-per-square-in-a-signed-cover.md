# One ternary equation per square in a signed cover

**A public word from the conservation equations.** Take a connected bipartite cubic correspondence graph in the [compact signed source](finding-one-cover-when-colour-choices-grow-exponentially.md). Suppose its squares with fixed-point-free transport around the cycle are vertex-disjoint, cover the graph and contract to a four-edge-connected graph. Each vertex needs all three colours. Each edge carries a permutation of those colours. The two local readings must correspond under that permutation.

There is a deterministic polynomial-time construction of a word or a certificate of absence. The linear sums of the incident colours modulo three decide existence on this class. The construction also works with one requested rare occurrence if the slopes are balanced, or if the sum equations force a value at the requested edge. Without these pin hypotheses it can decline. A request on 810 clauses shows why a single independent set of equations can lose every desired word. A second, circuit-based construction recovers that request.

[Square reader](../experiments/finding_a_cover_by_one_ternary_equation_per_square.py) · [Ternary sums and circuit choice](../experiments/transporting_ternary_colours_across_a_square_grid.py) · [Local Lean checks](../lean/OneShiftedSquare.lean)

## What the input supplies

Use the faithful signed clause format and [triple recovery](../experiments/rainbow_matchings_in_the_compact_sat_source.py) of the preceding reader. The caller supplies clauses and optionally one signed rare literal. A failure to recognize the source is outside. The caller supplies no locations, colour frame, tiling or cover. Group each of the first two shores by the list of incident third-shore names. Check that each group has three members, that the recovered graph is connected and that each edge name carries a bijection between its endpoint groups. This gives the graph above because two distinct vertices of the same shore have different incident edge names. Keep parallel edges by occurrence. One complete choice of edge colours is exactly a triple cover. Use the original decoder and check every literal request and clause. The result types are a word, `False` for absence, and `None` for outside.

Write the colour field as $`\mathbb F_3`$. Every permutation is $`c\mapsto m_e c+d_e`$, with $`m_e\in\{1,-1\}`$. A permutation of the colours at a vertex has sum zero. Conversely, a zero-sum triple with two equal entries has all three equal. In particular a linear sum alone does not ensure a cover. Use one left reading per edge as a variable, with the corresponding affine right reading. Sum at each vertex. A request fixes the corresponding edge variable.

Subtract the left sums from the right sums with coefficients $`h_v`$ at vertices. To cancel a free edge $`uv`$ we need $`h_v=m_e h_u`$. On each component after removing the requested edge, propagate from one value. Inconsistency around a cycle leaves only the zero multiplier. Otherwise one propagated vector spans the row dependencies there. Testing their constants decides consistency, including isolated vertices. The slopes are **balanced** when the full connected graph allows a nonzero multiplier. In that case adding a common multiple of $`h_v`$ to all readings at vertex $v$ preserves edge agreement and properness and can set any one reading.

The [ordinary planar spin comparison](https://arxiv.org/abs/2411.15992) motivates the ternary field. The external permutations here can have nontrivial products on many disjoint cycles. The [simultaneous nowhere-zero result of Jafari](https://arxiv.org/abs/2608.23647v2) requires extension degree at least $r$ for $`r-1`$ invertible maps. The prime ternary field fails that hypothesis for even one such map. The [signed matching comparison](https://arxiv.org/pdf/1807.11465#page=6) and [bounded transport exceptions](choosing-a-cover-when-two-open-paths-cancel.md) do not supply the choices below. On the signed 585 and 720 clause controls of [the pair tests](a-false-colour-with-signed-and-nonnegative-pair-weights.md), the false first-edge request still has linear dimensions 12 and 15 in both prints. Neither the linear test nor the two earlier matching routes decided those requests.

## The exact local alternative

List the four-cycles by edge occurrence. Retain those whose composite around the cycle fixes no colour. In the present receiver decline on overlap or an uncovered vertex. The following procedure on a given valid partition uses only the connectivity of its contraction. Ambiguous recovery is separate.

Order the left and right vertices of a cell separately. By transporting frames on the three internal edges other than $`00`$, make those three identities. On $`00`$ the remaining map is a three-cycle. Scale the common frame to make it $`a\mapsto a+1`$. In these frames let $`x,y`$ be the two incoming right readings and $`z,t`$ the outgoing left readings, both in vertex order. The exact extendible boundary is
```math
 z+t=x+y+1,\qquad (y=x+1\quad\text{or}\quad z=t+1).
```
There are 15 states, the union of two planes of size nine meeting in three points. Each state has one lift. To see this, write the internal left readings in row order as $`a,b,c,d`$. Subtracting the two pairs of colour sums gives the displayed conservation row. Subtracting the sums of squared colours gives $`z^2+t^2-x^2-y^2=2a+1`$. Thus
```math
 a=2(z^2+t^2-x^2-y^2-1),\qquad
 b=-a-z,\qquad c=-a-1-x,\qquad d=-c-t .
```
For the remaining finite check, range over the 81 boundary tuples. Whenever the displayed alternative holds, the formula gives four proper triples. Conversely range over the 81 internal tuples. The third colour at each vertex is forced by its sum, and all proper cases satisfy the alternative and lift back. These are `sufficient`, `forced` and `necessary` in the Lean file. The independent program table also checks uniqueness in the reverse direction.

## Why independent choices exist

Contract the squares. With $n$ cells the directed graph has two incoming and two outgoing arcs per cell, hence $`2n`$ external variables. A terminal reading is an affine permutation of its arc variable. Let $V$ be the kernel of the homogeneous conservation rows. Propagating row multipliers as before gives
```math
 \dim V=n+\epsilon,\qquad \epsilon=\mathbf{1}\{\text{balanced slopes}\}.
```
The internal gradients in the chosen frames are all one, so the balance test agrees before and after contraction. If the original linear sums have a solution they induce consistent affine conservation rows. Conversely an independent choice below suffices to lift any consistent right hand side for the actual cells.

Each cell offers the two linear parts of its alternatives, restricted to $V$. To select one independent form per cell it suffices that the forms offered by any set $S$ have joint rank at least $`|S|`$. Use the [partial transversal formula and shortest exchanges](when-a-dense-choice-sum-can-change-both-marks.md), here over the ternary field. The implementation eliminates conservation first and keeps coefficients of the chosen rows during elimination. A reached alternative can replace any selected row with nonzero coefficient in its dependence. From a displaced row one can take the other option of its cell. A shortest augmenting path from an unrepresented cell to an independent extension increases the size by one, as in [Schrijver, Theorems 41.2 and 41.3](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/Schrijver-41%3AMatIntersection.pdf#page=7).

For the rank bound, impose **both** homogeneous forms at every cell of $S$. The two incoming increments agree, as do the outgoing increments. Conservation makes all four equal since two is invertible. If $S$ is the full set, the remaining freedom therefore has dimension $`\epsilon`$. The empty case is immediate. Otherwise write $U$ for the complement, $b$ for the number of crossing arcs and $`c(S),c(U)`$ for the component counts on the two induced undirected graphs.

At most $`c(S)`$ parameters specify all variables touching $S$, by propagation. Among the $`2|U|-b/2`$ internal arcs of $U$, the conservation rows have rank at least $`|U|-c(U)`$, by the same row multiplier argument on internal columns. Each component on either side needs at least four boundary arcs. The residual dimension is at most
```math
 c(S)+2|U|-b/2-|U|+c(U)
 \ \le\ |U|.
```
The last arithmetic step is `boundary` in Lean. This proves the required rank in all cases.

Choose the representatives and solve their affine equations together with conservation. Independence on the kernel gives surjectivity to the requested constants. The local lifts give a verified word. The test and construction are polynomial even on a decline, using at most $n$ augmentations. No lower bound on the number of independent selections is needed.

The code can first include a requested external reading in the base rows. Independently of that attempt, a full unpinned choice works for a forced reading or by translation in the balanced case. For unbalanced slopes and an unforced reading, failure of this construction gives no rejection.

## A growing test where every square changes the colour

Use the [east-north grid](finding-one-cover-when-colour-choices-grow-exponentially.md#an-infinite-family-with-large-minors) of width $`w\ge 3`$ on a torus. The east and north arcs respectively use ports zero and one at both ends. At every site use a square in the displayed frame, shifting only edge $`00`$. All external maps are identity except the north arc of site $`(0,0)`$, where the map is negation. The graph contracted along the cells is four-edge-connected. A proper subset cutting both a row and a column has at least two crossings of each kind. One cutting only one kind is a union of whole parallel lines. A second square using external edges would require two arcs joining the same two sites because external edges form a matching. There is no such pair. Each square prevents a transported distinguished colour on its four edges, so the earlier bounded-exception matching methods need at least $`w^2`$ removals even before a request. The graph contains the grid as a minor.

The base cubic graph has only trivial cuts of size at most three. Indeed a small cut splits at most one square. Deleting the corresponding vertex from the contracted graph leaves a connected bridgeless graph, since a split with at most one remaining edge between the parts would give total boundary at most six in the original graph, below eight. Thus all other cells are on the same side and only a singleton fits. For the lifted graph of the first two shores, count chosen copies of each base vertex in a cut. Across each base edge at least the absolute difference of counts crosses. Summing the three level cuts shows the counts are constant or differ by one at a single vertex. A uniform level of one or two copies at an intact cell must incur at least two crossings around that cell, since a three-cycle fixes no nontrivial proper subset and a cycle has even boundary. This rules out either interior level on all but one vertex. The remaining cuts are trivial. The incidence graph subdivides each lifted edge and joins the three corresponding subdivisions to their third-shore centre. If all old vertices agree, two or more displaced subdivision or centre vertices cost at least four. If one old vertex is isolated all three crossings are already needed, so no centre can split from its three subdivisions. Moving any subdivision would move two more on edges away from that vertex. Thus there is no nontrivial three-edge cut here either.

Summing conservation gives $`2c=w^2`$ for the left reading $c$ at the reflected arc. Deleting it leaves connected slope-one transport, so this is the unique forced reading and the construction works at every width. With the reflection replaced by identity a solution exists exactly when three divides $w$. Every width divisible by three in the reflected case already has at least $`2^{w-1}`$ covers. Set $`x=i,z=i+1`$ at horizontal coordinate $i$ and $`y=t`$ constant down each column. The choices there are $i$ and $`i+1`$ independently, fixing zero in the reflected column. All values in this construction are taken in the ternary field.

## Choosing a singular completion

For the secondary rule, prescribe agreement of $t$ and $y$ along the internal edge joining their vertices. Equivalently $`t=y`$ in the displayed frame. Then $`z=x+1`$ and $`y\in\{x,x+1\}`$. The [circuit reader](../experiments/transporting_ternary_colours_across_a_square_grid.py) checks the local table in the actual frames. Each output must be a permutation of the corresponding input. The six remaining states exclude one value on either side for each fixed value of the other. A pin can remove additional states.

Recover the two directions on the grid by pairing successive arcs as straight if they form a unique directed walk of length two with those endpoints. A turn has a second walk by exchanging directions. A straight walk has no such alternative for these widths. Propagate these equalities and inequalities on directions, trying both orders. Compose the permutations along each circuit and retain all fixed initial phases. Fix one phase of each direction, at most nine guesses. Every remaining circuit meets a fixed one and has at most two permitted values. Exclude all remaining forbidden pairs by [binary clauses](../experiments/implication_pair_selection.py) and recover the actual local words. More generally the implementation looks for at most two circuits whose closed neighbourhoods cover the circuits with three options. This is polynomial and a failure only declines.

On the [exhaustive orientation control](../experiments/a_singular_choice_that_no_independent_square_basis_can_see.py) at width three, all 512 choices are consistent. Their nullities zero, one and two occur 270, 222 and 20 times. **All 270 independent choices give the same cover.** The union of all choices has 155 distinct covers. The request at original triple 0 occurs in 31, necessarily from dependent choices. Both signed versions, literals $`-172`$ and 97, yield verified words by the circuit rule. Requiring an independent choice loses every hit here.

The first linear test still leaves dimension 17 at triple 12. The [forced-neighbour check](../experiments/testing_a_forced_neighbour_before_the_square_choice.py) adopts the r1674 observation and independently verifies the rejection on both signed files, literals $`-139`$ and 164. The reflected edge already uses colour zero at their common vertex. Testing the linear system for the two alternatives to each conflicting neighbour rejects exactly the six absent triples 4, 5, 12, 15, 27 and 33. In contrast, the request at triple 1 at width four survives this check and escapes both constructions. In the original cell order choose the output line in cells 13 and 14 and the input line elsewhere. A direct solve with that request verifies all clauses for literals $`-418`$ and 258. This last calculation uses the original drawing only to certify the miss.

## Verification and limits

The [signed replay](../experiments/checking_the_signed_ternary_square_witness.py) tests both signings at widths 3, 4, 5, 6, 8, 9, 13 and 16, from 810 through 23,040 clauses. In both largest runs the greedy choice reaches 255 and a three-step exchange gives all 256 independent rows. At width four the circuit rule alone declines the forced hit. The old matching readers decline on the small controls. Requested words scored zero in the original verifier and one violated clause under either competing print with the same helper values. The two original probes, both shortened 3,144,952 checks, heavy refusal, odd parity and 2,048-site host tests passed. On 336 further circulant cases the algorithm returned 331 words and five linear exclusions. All 270 balanced pins, 28 additional signed cases and 360 small comparisons of maximum independent sizes passed.

The deterministic running time is polynomial in printed length, including unsuccessful trials, on the stated compact format. Success probability is one on covered positive inputs. The later [overlap reader](../experiments/reading_overlapping_squares_of_a_ternary_transport.py) at `67e2308ad` supplies partitions beyond the disjoint-candidate test here. Low cuts, general unbalanced requests and graphs without this structure have no general guarantee from the argument. The Lean file checks only local equivalence, uniqueness and the boundary arithmetic. No complexity class conclusion follows.

```sh
python3 -B experiments/a_singular_choice_that_no_independent_square_basis_can_see.py
python3 -B experiments/checking_the_signed_ternary_square_witness.py
python3 -B experiments/testing_a_forced_neighbour_before_the_square_choice.py
lean --trust=0 -DwarningAsError=true lean/OneShiftedSquare.lean
```
