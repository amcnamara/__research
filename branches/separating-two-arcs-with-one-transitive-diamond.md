# Separating two arcs with one transitive diamond

**Claim.** Consider a connected simple graph with two incoming and two outgoing arcs per vertex. Assume every cut with at least two vertices on either side has size at least six. Put a ternary value on each arc. At every vertex impose

```math
 x+y=z+t,\qquad x=y\quad\text{or}\quad z=t
```

on incoming $`x,y`$ and outgoing $`z,t`$. Suppose just four vertices induce the five arcs

```math
 01,\quad 02,\quad 12,\quad 13,\quad 23
```

in the directions displayed. We call this oriented graph a transitive diamond. Then **any two distinct arcs can be assigned any two ternary readings**, with the entire assignment constructed in deterministic polynomial time. This includes two of the five arcs. No bound on the size or width of the rest is needed.

[Public reader](../experiments/choosing_a_signed_arc_with_one_condition_on_six_terminals.py) · [Generators](../experiments/separating_two_arcs_by_a_centred_ternary_change.py) · [Rank and witness controls](../experiments/checking_two_distinct_arc_readings_in_a_ternary_diamond.py) · [Signed losses](../experiments/checking_the_two_arc_choices_against_the_printed_loss.py) · [Lean calculations](../lean/TwoArcsAtOneDiamond.lean)

## Why two arcs arise on a single signed request

Start with the same faithful compact source and [recovered square chart](when-two-square-partitions-give-different-ternary-choices.md) as in the [opposite pair test](following-opposite-pairs-to-a-prescribed-ternary-witness.md). The requested signed rare site specifies an occurrence on an external link between squares. There is a simultaneous centre found by imposing both local lines and solving. After subtracting it the cells have the rule above, and each link transports its value with a sign. Multiplying all readings at any one cell by minus one leaves its rule unchanged.

Try deleting each link in turn and propagate vertex signs along the rest. Assume a choice gives exactly one negative link $g$. Summing conservation forces the deviation on $g$ to be zero, since its contribution is twice a signed value and every other link cancels. Its transport may therefore be changed to positive as long as its reading stays zero. The two readings in the claim are zero on $g$ and the required deviation on the requested arc $e$. If $`e=g`$, only the central value is possible. Otherwise a possible distinction between $e$ and $g$ suffices. Translate all values to make the reading on $g$ zero, then scale to the requested difference. Equal requests on the positive chart are always satisfied by a constant.

The code uses indexed occurrences, recovers the signs from the coefficients of the port forms, restores the centre, performs the [local and original lifts](one-ternary-equation-per-square-in-a-signed-cover.md), and checks the literal and every original clause. The guarantee is for a chart recovered as above. Internal arcs of the diamond are still links **between** individual squares. The theorem does not prescribe an edge **inside** an individual square.

The [four-terminal method](one-affine-piece-suffices-for-a-prescribed-ternary-arc.md) relies on a proper four-edge cut that cannot occur here. [Theorem 2 on signed group connectivity](https://arxiv.org/pdf/2306.04151#page=2) assumes two-unbalance and a group of order at least six other than seven. Here deletion of one edge suffices for balance and the field has order three. We also need a local disjunction beyond flow conservation. The [path transition comparison](https://doi.org/10.1016/S0166-218X(02)00251-2) leaves the simultaneous branch choices.

## Two extra units of rank

On the positive graph of order $n$ use the circulation space $V$ over $`\mathbb F_3`$, of dimension $`n+1`$. The two forms offered at a vertex are the differences of its incoming and outgoing pairs, respectively. Consider a set $S$ of $m$ vertices. Write $U$ for its complement. Let $k,l$ count the connected components induced by $S,U$ respectively and $d$ count the cut edges. With both forms zero at each vertex of $S$, all incident readings coincide there by conservation. Thus there is one unknown value per component of $S$. The net signed influx on each component of $U$ must vanish. Let $r$ be the rank of these $l$ equations on the $k$ values.

Any compatible influx can be distributed inside each component by a tree. There are $`2|U|-d/2`$ internal edges on that shore, with $`|U|-l`$ independent equations after balancing its components. Subtracting the remaining dimension from $`n+1`$ gives the rank of all offered forms on $S$,

```math
 m+1+d/2-k-l+r.
```

For $`2\le m\le n-2`$ this is at least $`m+2`$. Summing component boundaries on both sides gives $`2d\ge4(k+l)`$, strictly if any component has at least two vertices. The cut size is even. In the equality case all components are singletons and the influx matrix has a nonzero entry by simplicity. This proves the bound including that case.

At a singleton $i$ the two forms have rank two. To see this and to use the bound below, deleting any one vertex leaves a graph with minimum cut at least three. A singleton in that graph has degree at least three. For two larger sides with internal cut size $c$, adding back the four incident edges gives original cut sizes summing to $`2c+4\ge12`$. In particular all incident readings at $i$ consistent with conservation there extend to a circulation. Also every three-edge cut after deletion isolates a vertex.

## One additional equation on six readings

Call the three entering arcs $`x,y,z`$, with the first two entering vertex zero and the last entering vertex one. Call the three leaving arcs $`w,u,v`$, with $w$ leaving vertex two. Write the same symbols for their readings. Impose the one supplementary equation

```math
 F=x+y+z=0 .
```

Conservation already gives $`w+u+v=x+y+z`$. Assign the five internal readings in the displayed order by

```math
 (z,z,-z-w,w,w).
```

The equal pairs at vertices zero through three are outgoing, incoming, outgoing and incoming, respectively. All four conservation equations hold. The full boundary table has 123 of the 243 conserved tuples, as checked by enumeration. The formula only needs the 81 with vanishing sum.

For any distinct $`e,g`$ outside the five internal arcs, let $D$ be the reading on $e$ minus the reading on $g$. Work first with $`D=1`$. We verify two details about imposing both $F$ and $D$.

1. They are independent on $V$. An edge form vanishing on all circulations is a difference of vertex potentials, by incidence row-space duality. A nonzero such difference with support at most five must be supported on a single vertex star. Indeed if the potential takes three values the boundaries of the three nonempty level sets sum to at least twelve, counting each nonzero edge twice. With two values the cut hypothesis applies. Now $F$ and $D$ have supports three and two. Any nontrivial combination using both is nonzero and supported on at most five edges. If a term of $F$ cancels, at most three edges remain. Otherwise it contains all three entering arcs, which have no common endpoint.
2. On circulations with $`F=D=0`$, the forms at every outside singleton $i$ retain rank at least one. In the graph with $i$ deleted, $F$ still has a nonzero restriction on circulations. At least one entering arc remains. If fewer than three remain, the minimum cut suffices. If all three remain, their support cannot be a three-edge star, and every nonconstant potential with just three nonzero edges would give such a star by the same level-set argument. Extending a witnessing circulation by zeros at $i$ shows $F$ lies outside the span of the two forms at $i$. Their two-dimensional span therefore cannot be contained in the span of $`F,D`$.

For any larger set of outside vertices, the two-extra-units bound survives loss of two dimensions. Rado's independent transversal theorem, as in the [line selection argument](one-ternary-equation-per-square-in-a-signed-cover.md), gives one independent form per outside vertex on this kernel. Linear matroid intersection finds them. On the nonempty affine space with $`F=0,D=1`$, set all selected forms to zero simultaneously by elimination. Translate to set the value on $g$ to zero if desired. All imposed differences are translation invariant and adding three equal values to $F$ changes nothing in the field. This justifies fixing the two readings separately during the computation.

The section formula can now overwrite the five inside values while preserving all outside equations. For a request involving an internal arc, first try the zero-boundary solution

```math
 (1,-1,-1,-1,1)
```

on those five arcs and zero elsewhere. It distinguishes every internal arc from every external arc and distinguishes the two sign classes inside. Within one class, use the preceding construction to separate $z$ from $w$. The three values $`z,-z-w,w`$ are then distinct, and the section gives different values to each pair still tied. Scaling and translation finish the proof.

## Further six-terminal checks

The reader can enumerate a connected set of at most eight vertices with six crossing arcs. For efficiency fix the first crossing value at zero by translation. This leaves 81 conserved boundary assignments to check before imposing any local conditions. Store an actual filling for each attainable tuple. If both named arcs lie outside the interior, try a linear condition on the crossing values invariant under translation. Keep only conditions whose **entire** conserved zero set has lifts. One may eliminate one coefficient by conservation, fix the first by translation invariance and divide by a common nonzero scalar. A full image needs no condition. The reader checks affine consistency and finds an independent choice on the exterior before relying on such a table. This is a sufficient test beyond the theorem. It need not succeed for a given image. Fixed degree and a fixed bound on the size of the set make enumeration polynomial.

If both pieces are this small and both marked arcs cross, the reader can also compare the two tables directly. Intersect their keys with the **same ordered rim and the same origin**. A distinguishing key gives a global lift. Absence of one proves exclusion. The other incomplete searches return `None` at exhaustion. In particular a failed greedy probe does not prove exclusion.

## Signed tests

The arrays in the generator index incoming ports by their source outgoing occurrence. The first incoming port is the only negative one in the centred coordinates. The public reader is given just the original clauses and a signed literal. The enumeration below counts distinct ternary arc assignments, with the centre included, before the free choices in the signed lift.

| Clauses | Request in signs 37 and 38 | Total assignments | Requested | Reason |
| ---: | --- | ---: | ---: | --- |
| 540 | $`108,14`$ | 5 | 0 | 5 common normalized boundary tuples |
| 720 | $`-31,-204`$ | 47 | 0 | 23 common normalized boundary tuples |
| 900 | $`-240,490`$ | 127 | 10 | A hyperplane in an eight-cell image of size 231 |
| 1,080 | $`145,179`$ | 379 | 113 | One transitive diamond |

For 720 each normalized side has 45 tuples. The 23 in common all make the readings equal. In the [successive probe comparison](choosing-ternary-lines-without-listing-the-square-covers.md) by 9a1c the cubic root survives here, with quotient dimensions 37 and 26 through degrees three and two. Either first line is then impossible at degree three. Direct degree four already detects the conflict. On 900 the minimum junction count is seven, and on 1,080 it is four. On both positives the two-junction search, the previous two changes from either uniform line choice, the four-terminal substitution and the tested quadratic greedy order missed in both signs. Greedy cubic found verified words as well. No lower bound against other orders follows.

The 1,080-clause orientation and indexing were selected during the search for a failure of the tested greedy order. Exhausting all pairs also passed on that contraction and on an 18-cell torus modification, 906 pairs in total. For an independent growth control the cyclic lifts of the 900-clause input shifting occurrences 4, 6 and 8 passed the two-change test at 1,800, 2,700 and 3,600 clauses while the two-junction search declined. Repeating the first obstruction alone does not ensure a stronger test.

### A family of growing width

Start with the directed square torus of side $`r\ge4`$, pointing along both increasing coordinates. It has only singleton four-edge cuts. Indeed a nonconstant row or column contributes at least two crossing edges. If no rows or no columns are mixed, a nontrivial cut costs at least $`2r`$. Otherwise a cut of size four has only one mixed row and one mixed column. Outside their intersection the remaining entries must agree. Delete two adjacent vertices and replace them by the four diamond vertices, retaining all three incoming and three outgoing links. The six outside neighbours are distinct. The remainder of the torus contains an ordinary grid of growing order.

A cut of the remaining torus alone has size at least three. A singleton lost at most one edge. If both sides have size at least two, restoring the two deleted vertices to the other side of each cut in turn gives two original boundaries of size at least six, with just six extra incidences in total. Inside the diamond each nontrivial split costs at least two. Splitting both parts therefore cannot give a four-edge cut. Keeping the diamond whole reduces to the old bound, and any set of two, three or four diamond vertices alone has boundary at least six.

Both signs passed at sides 4, 5, 7, 9, 16 and 23, including the forced zero and a different requested arc. At 47,790 clauses the noncentral hits are $`-24549,-3906`$. The two-junction method also handles these torus requests. The result on the whole class follows from the rank argument, independent of the torus check.

### Verification boundary

The program checked small cuts by fundamental cycle signatures. A pair collision gives a cut of size two, and equality of two disjoint pair sums gives one of size four, by binary cycle and cut orthogonality. The test keeps only singleton stars at size four. The signed loss test on the 720, 900, 1,080 and 47,790 files checks zero loss under the returned choice and loss one when its request is changed. At 720 the returned word uses the central neighbour of the excluded request on the same arc. Both 1,080 cases also passed the original probes and both shortened checks at 3,144,952. The heavy refusal, odd and 2,048 host controls were replayed.

Lean 4.19 with trust zero checks the section, the second zero-boundary filling, the three distinct readings, and the arithmetic for rank surplus and vertex deletion. The graph and algorithm proofs are outside Lean. The rule does not supply an arbitrary signed witness in the absence of the structural hypotheses. The two negative controls show that the cut hypothesis by itself cannot imply separation.
