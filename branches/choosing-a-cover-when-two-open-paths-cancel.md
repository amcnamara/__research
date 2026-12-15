# Choosing a cover when two open paths cancel

Two wrong signs can cancel in the [one-path test](finding-one-cover-when-colour-choices-grow-exponentially.md). There is a deterministic public repair when the exceptional transports can be completed using **a repeated colour**. This works on a family where the first matching genuinely leaves two incompatible paths. Up to three exceptional edges including the request, the remaining operation is equivalent under polynomial-time search reductions to extending three distinct prescribed edge colours on a cubic bipartite multigraph. The operation retains the actual edge occurrences.

[Reader](../experiments/closing_two_paths_by_extending_prescribed_colours.py) · [Counterexample to a linkage test](../experiments/checking_signed_linkages_against_the_whole_factor.py) · [Growing comparison](../experiments/recovering_a_cover_after_two_cancelling_paths.py) · [Reverse reduction](../experiments/prescribing_three_edges_by_crossing_one_signed_request.py) · [Checked colour counts](../lean/CrossedTripleRequest.lean)

## Which alternating paths are supplied

Grant [Behr, Section 3](https://arxiv.org/pdf/1807.11465#page=6) on a signed matching and its balanced complementary components, and the [earlier one-bit step](which-matching-switches-remain-after-pinning-one-crossing.md). The question is whether two prescribed open paths can use the same complement. [Giannopoulou and Wiederrecht, Combinatorica 46, article 19, Theorem 1.2](https://link.springer.com/article/10.1007/s00493-026-00211-4) gives a fifth-power decision algorithm for two disjoint alternating paths with four distinct terminals, each pair across the bipartition, and a selectable perfect matching. See also [preprint Theorem 1.11](https://arxiv.org/pdf/2110.02013#page=6). The internal vertices of the paths are matched along the paths. Here we need a further matching using the edges **off** the paths at those vertices. The distinction persists on a small signed input below.

For the earlier cancellation example with 685, 684 and zero extensions, the two defective edges are links 1 and 8. The false choice on link 1 takes two to two. The forward cycle on 8 must take one to two by counting colour zero on both shores. The remaining swap on link 2 must take two to one by counting colour one. But links 1 and 2 have the same left endpoint. This particular cancellation already fails a local collision after balancing. Both 630-clause trials at seeds 37 and 38 now reject. Here and below the clause counts precede any additional assertion of the requested literal.

## Remove at most three transports, including the request

The input to `read` consists of the [original mixed clauses](../experiments/rainbow_matchings_in_the_compact_sat_source.py) and a signed rare literal. Reconstruct the cubic transport graph as in [the previous reader](finding-one-cover-when-colour-choices-grow-exponentially.md#find-the-transport-from-the-clauses). Edge names identify **occurrences**, so distinct names are allowed on parallel edges. There is no ambiguity between groups on the same shore having the same three names. Each name is incident to just one group on that shore.

Try removing the requested edge and zero, one or two other edges. The ordinary edges left over should all preserve a common numbering of the three colours, which need not agree with any printed order. Assign one vertex a frame mapping its three labels to $`0,1,2`$. On an ordinary edge with bijection $p$ from $u$ to $v$, propagate by

```math
\phi_v=\phi_u\circ p^{-1}.
```

Check consistency on all ordinary edges. A first implementation used the forward map in this pullback. Mixed trials exposed the mistake before the signed checkpoint. Try all relative permutations between components, at most four components here. The common permutation is immaterial. Enumerate endpoint assignments to the removed edges from their original indexed options, keeping the requested one fixed.

Reject an assignment that repeats a colour at any vertex. Also reject if for any colour the two shores have different numbers of fixed ends of that colour. Indeed every vertex sees each colour once and all ordinary edges contribute equally to the two shore counts. Pair the fixed ends of each colour across the shores in **any** bijection. Insert one temporary edge per pair with this colour prescribed. This creates an ordinary cubic bipartite multigraph. It is an exact replacement because it occupies precisely the same colours at the same vertices. Every extension restricts to the needed ordinary edges and can be restored with the actual exceptional choices.

### A repeated prescription

Select the most frequent prescribed colour. Find a perfect matching for it, including every temporary edge of this colour and avoiding all other temporary edges. This is ordinary bipartite matching after those endpoints are removed. The remaining edges are disjoint even circles, including possible pairs of parallel edges. Alternate the other two colours. If there is at most one remaining temporary edge, orient its circle to honour it. This proves sufficiency of the matching test for at most two distinct prescribed colours on at most three edges. It also works with any number of prescriptions of one colour plus at most one other on a supplied graph.

With three distinct prescriptions we try each matching colour first. Nonexistence of even one required class certifies failure. Two remaining prescriptions that conflict on the chosen circle only disqualify that matching. If the direct trials do not decide, the optional callback `rainbow(E,ids)` takes the ordered list of endpoint pairs and three indices in prescribed colour order. It returns a complete colouring by index, `False` on certified absence or `None` if undecided. The bounded callback in the replay stops above ten vertices. The implementation checks each restored colour and each original clause. It accepts a valid word from any trial and certifies absence only after exhausting one full frame with no undecided assignment.

With $q$ edges the reader makes $`O(q^2)`$ removal trials, each with constantly many frames and assignments, polynomial matching work and at most constantly many callback calls. This bounds work on negative inputs and on refusals as well. Without a callback we have a deterministic polynomial solution whenever one recovered frame resolves all remaining trials by the repeated-colour rule. On a positive input it suffices to have one completable trial of that kind.

## Why the distinct case remains intact

The [edge precolouring hardness result of Fiala](https://doi.org/10.1002/jgt.10088) allows a growing set of prescriptions. It gives no such hardness inference for three. Here is a reverse transfer specifically for three. Take a connected cubic bipartite multigraph and distinct edge indices $`h,f,g`$ prescribed colours $`0,1,2`$ respectively.

First suppose their removal disconnects the graph. Every cut between components uses only designated edges. A cubic bipartite graph has an ordinary decomposition into three perfect matchings by successive regular bipartite matching. On any cut the number in each matching has the parity of the shore size of the cut. A one-edge cut is therefore impossible. A two-edge cut requires equal colours, giving rejection. If each component has boundary at least three, counting the six available ends shows there are exactly two components and a three-edge cut. Its edges have pairwise distinct colours under every decomposition, so a global permutation suffices. For disconnected starting graphs, components with at most two prescriptions use the previous matching step.

Now take a connected remainder. Cross the two right endpoints of $f$ and $g$ and give them transports $`(0\,1\,2)`$ and $`(0\,2\,1)`$ respectively. Put $`(1\,2)`$ on $h$, with all other edges ordinary. Request the option on $f$ carrying one to two. Balance forces two to one on $g$ and zero to zero on $h$. [CrossedRequest.distinct](../lean/CrossedTripleRequest.lean) checks the implication after cancelling the common ordinary counts. Thus uncrossing restores exactly the three prescriptions, in both directions. This is a single original literal request. The rare-label projection is connected since the ordinary part connects each sheet and a three-cycle joins all three sheets. Original edge names and trial signs suffice to read off every colour of a returned solution.

The reverse check uses 926 mixed instances, including adjacent prescriptions and 676 instances with parallel occurrences after crossing. With the ten-vertex callback, 726 decoded colourings passed all incidences and 200 negatives matched independent enumeration on the original multigraph.


## A positive linkage on a false choice

Number the left vertices zero to four and the right vertices five to nine. From each $i$ use the three edges

```math
3i+t:\quad i\longrightarrow 5+((i+t)\bmod 5),\qquad t=0,1,2.
```

Prescribe $`(h,f,g)=(0,4,10)`$ and apply the crossing. The signed requests are 34 and minus 66 on the two 225-clause prints. The new endpoints of $f$ are 1 and 8, those of $g$ are 3 and 7. The full chart balances, requiring the distinct-colour operation. Separately choosing a matching containing one designated edge and avoiding the others succeeds in one, two and two ways among 13 matchings. The six unordered decompositions all fail to separate the three edges. This is checked by enumerating matchings, taking every disjoint pair and using the remaining edges for the third. So the request is impossible. The old parity reader declines to certify it, as does the direct routine before invoking the callback.

Consider the candidate pairing across the shores. The original off-zero class of the [one-path calculation](finding-one-cover-when-colour-choices-grow-exponentially.md) must avoid $h$ since it is fixed to zero. Delete $`h,f,g`$, and add one private leaf to each of 1, 7, 3 and 8. This makes the alternating linkage a necessary test for this pairing. Any valid complementary paths of odd length can be matched internally. The remaining circles have alternate matchings and the four leaves cover the terminals. The reduction tests this pairing only. Paths whose ends lie on the same shore are a separate possibility.

On this graph the paths

```math
(1,6,0,7),\qquad (3,5,4,8)
```

are disjoint and internally alternating for the matching consisting of the four leaf edges together with $`(6,0),(5,4),(2,9)`$. The first path can start and end with colour two and the second with colour one, as required. Their terminal signs are correct. But after using these paths and restoring $h$ to the candidate zero class, vertices 1 and 3 have only neighbour 9 available in that class. Thus the linkage does not fit the whole factor. The six decompositions exclude all other choices, including a different pairing. The implementation verifies this positive linkage directly, without running the published linkage algorithm.

## Two cancelling paths with an actual extension

Use one east-north torus of width $`w\ge 3`$ with every site expanded to a square as in the [grid construction](finding-one-cover-when-colour-choices-grow-exponentially.md#an-infinite-family-with-large-minors). Only the three horizontal links from column zero to column one in rows zero, one and two are exceptional. Denote them by $`f,g,h`$ in that order and use transports $`(0\,1),(0\,1\,2),(1\,2)`$. Request two to two on $f$. The colour counts force one to two on $g$ and two to one on $h$ by [CrossedRequest.repeated](../lean/CrossedTripleRequest.lean). The temporary prescriptions are now two, two and one.

For the older calculation distinguish colour zero, leaving the swap on $h$ as an ordinary sign. Within each square use the two off-diagonal edges for zero, leaving the horizontal ports paired and the vertical ports paired. In column one change to the two diagonal edges in rows zero and two. These switches join the open row-zero path to the column-one circle and then to the row-two circle, including its swap. This path has equal prescribed terminal bits and a swap. The other open path along row one has unequal prescribed bits and no swap. Both are odd paths, so both fail independently. Their total passes. This is an explicit wrong matching for every width, without claiming that all orderings choose it.

For the new calculation select colour two. Here is an independent existence check. Use all ordinary horizontal links off row two, and all vertical links outside column zero. In column zero use also the vertical link from row one to row two. Include the prescribed ends of colour two. At each cell there are equally many left and right vertices still needing this colour. Indeed outside column zero only the horizontal pair in row two remains. In column zero, row one has a free left horizontal port and a free right vertical port. Row two has the other diagonal choice. In all remaining rows of that column both vertical ports are free. Match the indicated pairs inside the cells. Alternation on the complement can honour the one remaining prescription. Every cell outside column zero and row two now leaves an entire free square. The $`(w-1)^2`$ independent flips again preclude [whole-layer reduction](finding-one-cover-when-colour-choices-grow-exponentially.md#the-price-of-listing).

There are no nontrivial cuts of size at most three in the base, rare-label or full incidence graph. Before square expansion the three-sheet projection has all vertical links ordinary. A cut of size at most three would be even. If a vertical ring is split, it costs at least two, so no horizontal edge may cross. Along the ordinary horizontal seams every column then has the same split on that sheet, which costs more than two. Otherwise all vertical rings are intact, and any ordinary seam between different sheet selections would cost the whole width. Thus only a separation of entire sheets is possible. Any one colour moves on at least two of the three exceptional links. Separating its sheet costs at least four. This proves the projection bound before expansion. The ordinary torus has the same bound, and the [square and incidence arguments](finding-one-cover-when-colour-choices-grow-exponentially.md#small-cuts-and-width) apply unchanged. Keeping ordinary seams gives unbounded grid minors.

On both signed prints at each of widths three through six, the old calculation tried a conflicting matching and declined. The new one verified the requested word on all eight prints of 810, 1,440, 2,250 and 3,240 clauses. The two explicit wrong paths at width six have lengths 11 and 35, and the valid construction has 25 independent circles. The ordinary probes, the two shortened 3,144,952 evaluations, heavy refusal, odd parity and 2,048-site tests passed. On 648 smaller queries with all choices of three transports on the complete three-by-three graph, the direct code verified 336, excluded 228 and declined 84. Every answer with the bounded callback agreed with enumeration.

This changes the single-witness calculation on the repeated-colour family. The indexed three-distinct case is charged separately. No unrestricted solver or class implication follows.
