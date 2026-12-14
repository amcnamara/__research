# One hidden parity in the differences between public choices

December 14, 2026. Family 947. [Reduction and executable interfaces](../experiments/recovering_a_hidden_parity_above_graphic_menu_differences.py) at `0c78be62d`.

**Result.** Given finite sets $`M_i`$ of binary vectors and a target $y$, find one entry per set with sum $y$, or decide that none exist. This has a deterministic polynomial algorithm whenever the distinct nonzero differences within the sets represent an even-cycle matroid. Equivalently, after losing at most **one binary direction** the differences can be represented by graph edges, allowing zeros and repetitions. Neither the direction nor the graph is supplied. Recognition of the condition is also polynomial. The result uses two published polynomial algorithms as subroutines. The finite replays below use specified, narrower implementations for both.

This applies after the [public local recovery](choosing-a-witness-by-matching-hidden-odd-demands.md) at `d56cef8de`, before assuming any common origin or bounding the number of crossing equations. In particular, it applies when an arbitrary further binary test of the local choices has been mixed with the syndrome coordinates of a graphic presentation. If the test distinguishes formerly equal entries, keep all the distinct full entries. The [graphic reader](which-graphic-menu-differences-allow-an-actual-choice.md) at `3204d2685` handles the case without the additional test. Neither method assumes a supplied word.

## Recovering a direction by decision queries alone

Let $D$ be the set of distinct nonzero columns $`x+x'`$ for pairs from a common menu. Write $V$ for its span of rank $r$. A signed graph has one binary mark per edge. Its column for edge $uv$ is $`(e_u+e_v,b)`$, with $b$ its mark. Allow a loop and opposite marks on parallel edges. In this section zero columns and duplicates may be discarded. They will still be accounted for when selecting a word.

Even-cycle membership says that such columns represent the same binary matroid. This gives a linear isomorphism on the column spans respecting labels. Indeed, label any isomorphic representation accordingly. For a column basis, every other column is the sum of the basis elements in its fundamental circuit. The same equation holds in the other binary representation. Forgetting the mark is now a map with kernel of dimension at most one. Conversely, given such a projection, put a linear functional nonzero on the kernel alongside the projected incidences. This map is injective on $V$. A zero-dimensional kernel requires no mark.

**Source of the decision subroutine.** [Pivotto, Appendix A](https://central.bac-lac.gc.ca/.item?app=Library&id=TC-OWTU-5956&oclc_number=827757960&op=pdf#page=145) lists representations at exponential rank cost. The later result of Guenin and Heo changes the approach. Grant [their binary matrix decision theorem](https://doi.org/10.1007/s10107-023-01944-6), Mathematical Programming 202 (2023), 515–542, together with [small separations](https://doi.org/10.1007/s10107-023-01950-8) and [internally four-connected pinch-graphic recognition](https://doi.org/10.1007/s10107-023-01951-7), Mathematical Programming 204 (2024), 81–134. The [author overview](https://www.math.uwaterloo.ca/~bguenin/matroid.html) states the matrix input, polynomial decision guarantee and dependencies. The December 14 title and DOI checks turned up no correction. I rely only on that published decision guarantee. I have not checked a full implementation or assumed it returns any signed graph. Frame-matroid recognition would ask a different question.

First test ordinary graphicness by the [labelled forest construction](graphic-row-syndromes-on-the-growing-girth-pivot-source.md). On failure ask the even-cycle question. A no answer means **outside**. On a yes answer perform this completion.

1. For every absent nonzero sum of two current columns, ask if adjoining that column preserves even-cycle membership. Accept the first successful extension and restart. If none succeeds, stop.
2. Project the **original** data along each column of the completed set in turn. Discard projected zeros and repetitions for the graphic call, with a dictionary back to each preimage. Stop with the first verified labelled graphic realization.

The rank never changes. An incidence span of rank at most $r$ has at most $`\binom{r+1}{2}`$ distinct nonzero edge vectors. Indeed components of edge ranks $`r_j`$ contribute at most $`\binom{r_j+1}{2}`$ each, and their ranks sum to at most $r$. Allowing both marks and one odd loop gives at most $`1+r(r+1)`$ distinct nonzero signed columns. Thus even a fresh scan of every pair at every step costs only polynomially many decisions on polynomial-size matrices.

Take **any** signed realization of the terminal set. This argument does not require consistency between the representations at different steps. Two incident signed edges with nonzero sum have that sum present. Its addition would still be represented by the same signed graph with the shortcut edge inserted. If the sum is zero, use the formal zero loop. Every signed walk therefore has its shortcut present unless the shortcut is zero, by induction along the walk. Equal edges cause no difficulty.

The original restriction was nongraphic, hence the terminal set is nongraphic. Projection on incidence must have a kernel. In particular an edge subset has zero boundary and odd total mark. Its Eulerian components split into closed walks, one with odd mark. The shortcut is the **nonzero odd loop**. Its column is present and spans the entire kernel. At least one trial in step 2 therefore succeeds. The labelled graph acquired there can differ from this existential graph. Only a checked linear injection of the quotient matters. This is a decision-to-search reduction even for disconnected inputs.

## One residual bit, including affine squares

Choose a base in every menu, subtract it from every entry and adjust $y$ by their sum. Use the same notation for the translated data. Each menu contains zero. A target outside $V$ proves emptiness. Let $p$ be the recovered direction, $R$ the map to incidence coordinates with kernel $`\langle p\rangle`$ on $V$, and $h$ a coordinate functional with $`h(p)=1`$. For a selection it suffices to check

```math
 \sum_i R(m_i)=R(y),\qquad \sum_i h(m_i)=h(y).
```

Every projected entry is zero or an edge. First try each bucket of two different lifts in turn. Force this menu to take that projected entry and run the previous graphic reader on the projection, preserving all other options. Restricting the menu can only delete differences. If it succeeds, lift all choices arbitrarily and flip the entry of the forced bucket by $p$ if necessary. A success gives a word. If all trials fail, no such bucket occurs in any feasible projected selection. Keep just one lift per bucket, using zero itself at zero. An unsupported subroutine call is never treated as failure of a bucket.

Distinct nonzero edges in one projected menu intersect pairwise since their differences are edges too. Therefore each menu is a star, a single fixed entry, or exactly zero and all three edges of a triangle. The [star or triangle argument](which-graphic-menu-differences-allow-an-actual-choice.md#how-to-orient-any-realization) applies here without eliminating periods. A square in the projection can have a **nonlinear** mark on its four alternatives. Dropping this square as if the mark were affine would lose information.

Construct one edge-coloured matching problem over the binary field.

* For a star choose a shared endpoint $a$, translate all its projected entries by $`e_a`$ to unit offers, and add $`e_a`$ to the incidence target. Keep the mark and original choice of each offer. A star is one vertex requiring an external match.
* A fixed zero entry uses an isolated matched pair of colour zero.
* For a triangle give its three graph labels three private vertices, each offering its corresponding unit to the outside with zero mark. Add a fourth private vertex with no offer. Internally make these four a clique. For each triangle edge $ij$, write $`b_{ij}`$ for the mark of the unique chosen lift of that edge. Give the internal pair $ij$ and the edge from the fourth vertex to the remaining vertex $k$ both colour $`b_{ij}`$.
* After all translations give each required odd label its own token vertex offering that label with zero mark. Add one external edge per common unit offer between distinct vertices, coloured by the sum of the two offer marks. Remember the offers. Parallel edges of different choices are retained.

In the triangle exactly zero or two vertices match externally. With none, both internal edges have the same colour and select zero. With two, say $i,j$, the sole internal edge contributes precisely $`b_{ij}`$. This permits an arbitrary truth table with the anchored zero bit. At every label the external occurrences pair after adding its possible token. Conversely every correct incidence selection can be so paired and the clique interiors completed. There is at most one token per label. A matched pair of external choices inside a single square cannot occur since its ports offer different units. These facts prove exact equivalence and provide the inverse reading of every match.

Use [El Maalouly, Steiner and Wulf, ISAAC 2023, Theorem 19](https://drops.dagstuhl.de/storage/00lipics/lipics-vol283-isaac2023/LIPIcs.ISAAC.2023.28/LIPIcs.ISAAC.2023.28.pdf#page=14) on the general graph, asking for total colour $`h(y)`$. It returns an actual perfect matching or certifies impossibility. As in the [earlier parity application](cographic-parity.md), replace each parallel option by a private length-three path with its bit on one outer edge. In a perfect matching each path uses either its middle edge or both outer edges. This gives the required reduction to the ordinary graph interface.


## A growing test that needs the residual bit

Take independent vectors $`p,a_i,b_i`$ with $`1\le i\le k`$ and $`k\ge3`$. Use two copies per index of

```math
 \{0,a_i,b_i,a_i+b_i+p\}.
```

Project along $p$. Each set becomes a binary square. With target zero or $p$, both projected copies must choose the same entry, hence their full lifts also agree. Thus zero works and $p$ fails. The two projected instances are identical. Keeping just the projected entries without the nonlinear bit would accept both.

The six differences at one index are the nonzero vectors of a three-space other than $p$. They realize the six edges of a complete four-vertex graph. Any two indices together are nongraphic. Indeed each six-edge rank-three set would have to be a complete graph on four vertices by the edge bound. The spans of these two complete graphs meet in dimension one, forcing exactly two shared vertices. But then their common edge would be an actual shared column, impossible here. A successful projection direction must lie in the span of each such nongraphic pair. Otherwise the projection would preserve a nongraphic restriction injectively. Intersecting all these spans gives exactly $`\langle p\rangle`$. Recognition of single graphic blocks would miss this condition.

To print the system use three exclusive bits per menu and the empty state as the entry zero. This is the [public exclusive construction](../experiments/nonrooted_choices_on_faces_and_cubic_graphs.py) with the four entries above. No crossing equation can restrict only one menu because its duplicate has the same columns. The complete syndrome coordinates are independent as slopes since all entries span the displayed space. Changing to any recovered basis therefore preserves the argument. The earlier graphic method declines. Proposing all individual columns and pair sums, sorted by multiplicity, recovers $p$ here. It occurs as an opposite-edge sum three times per index, whereas a within-index nonzero difference other than $p$ occurs as a pair sum twice and once as a column. A mixed-index sum has at most two decompositions.

[Signed comparisons](../experiments/checking_an_unmarked_parity_on_many_hidden_squares.py) at `d918e448d` use only the printed file for acquisition. Both signs and both targets were run at each size. Each line is from the first short trial. The last column takes the good word's primary bits, transports them to the other target and fills the new helper bits. It is a measured clause loss on that one assignment.

| Indices | Primary bits | Clauses per sign and target | Recovered direction as an integer, both signs | Loss on the other target |
|---:|---:|---:|---:|---:|
| 3 | 18 | 6,594 | 32 | 7 |
| 4 | 24 | 14,414 | 192 | 12 |
| 5 | 30 | 25,263 | 320 | 8 |
| 6 | 36 | 46,941 | 128 | 5 |

The eight positives all had loss zero. At six indices the two returned primary words undid to 9,663,825,024 and 10,267,695,369. Only colour one was attained in both matching graphs. Both negative calls asked for zero and certified no match. The two original probes on the 14,414-clause files used 1,953,909,397 labels and field size $`2^{38}`$, with the appended bit prescribed separately. The two complete shortened calls at 3,144,952 rows returned weights 270336 and 306240 or 306242 under 393119. The adverse second call declined after three trials. The overlapping parity control and all 2,048 fixed-host assignments passed.

### Why short sums alone cannot certify completeness

In the three-index comparison take the eighteen distinct columns. Subdivide each column $d$ into a path of length $`L\ge2`$. Form its consecutive differences along the list zero, $L-1$ fresh independent intermediate vectors, then $d$. For every resulting step $x$ add a private direction $u$ and make the menu $`\{0,x,u\}`$, so the three differences are $`x,u,x+u`$. Duplicate each such menu if local-only equations are to be avoided. The comparison here concerns acquisition on the columns. With duplicated triples a word can also be obtained cheaply since two identical triples sum onto their entire affine plane after anchoring.

Projection by $p$ remains graphic. Each original edge, possibly now parallel to another, has its own subdivision in the graph. An intermediate vector can be represented by the incidence between the starting endpoint and a fresh vertex. Each triangular attachment adds one more vertex. These fresh coordinates are independent over the old image. Conversely each pair of index groups is still nongraphic. Delete each private attachment except its step column and contract all but the last step on each path. The first $L-1$ steps span the private intermediate coordinates. The remaining columns reproduce the old nongraphic pair. Graphic representations survive such operations by deleting or identifying endpoints. The groups use disjoint fresh coordinates, so their pair spans still intersect in just the line of $p$.

In any sum for $p$ the two terms with a given private attachment must occur together or both be absent. Replace a pair by the one step column. Each original path then contributes all its steps or none by its private intermediate coordinates. At least two whole paths are necessary and two suffice. The unique usable line therefore needs exactly $2L$ columns.

The [series test](../experiments/when_short_sums_cannot_expose_the_graphic_quotient.py) at `869c2c6ae` also recovers this line without a supplied subdivision. The only triangles are the attachments, since a dependence of original step columns uses whole paths and at least three paths. In each triangle only the step lies in the span of the rest of the data outside that triangle, by privacy and an old three-column dependence through the step. Compute any basis of relations among the identified steps. Equal coordinate rows in that relation basis identify entire paths. Distinct original columns are separated by an old triangle containing one and omitting the other, using the complete graph within one index. Sum each path and test pair sums on the reduced list, verifying the projection on **all** columns. At lengths 2, 3, 5 and 9 the mixed sizes were 108, 162, 270 and 486. The last had rank 313 and required length 18.

## Exact scope of the executable checks

The algorithm with the published subroutines uses polynomial-size matrices throughout. There are polynomially many decision queries and trial projections, at most one graphic call per two-lift bucket after acquisition, and one matching computation on a polynomial-size graph. Restore each local representative, solve for outside affine coordinates and expand and verify on the original file. Both feasible and infeasible inputs have a polynomial clock, including failed recognition. The [two physical verification clocks](verifying-a-public-pair-without-a-supplied-lift.md#clocks-and-the-decision-reduction) apply once a word is found. A verified pair for every satisfiable formula would require much broader coverage. This argument is deterministic and uses no class equality.

The code accepts an `even_cycle` decision procedure and a matching `backend`. Its standalone path tries short directions and checks matching components up to eighteen vertices by exact subset recursion. On exceeding either capability it can return `outside`. It does not implement the full Guenin–Heo and El Maalouly–Steiner–Wulf subroutines. The growing signed systems above use the short list. Fundamental-circuit components are separated before making the ports. Relabelling a vertex separately in each component preserves all column relations since those components have independent spans. Each projected pair of identical squares uses just eight private vertices and at most three demand tokens.

[Independent finite checks](../experiments/testing_every_completion_on_four_binary_coordinates.py) use the following decision substitute only in ambient dimension four. Try the fifteen nonzero kernel directions. A quotient in rank at most three is graphic exactly when there are at most six distinct nonzero columns, by the six-edge realization of the Fano plane minus a point. This also recognizes already graphic inputs by contracting an edge. Apply only the resulting yes or no answer during pair completion.

* All 32,767 nonempty subsets of the fifteen columns were tested. Sixteen failed membership. There were 170 distinct completed sets. Each yielded a verified graphic projection using a present column and the labelled graph routine. In 14,821 trials only newly added columns worked on the **completed** instance.
* All pairs with repetition of the 45 translation orbits of three-bit menus were tested on every target in their difference span after anchoring. For the fixed high bit this gave 7,797 comparisons with direct sums, including 6,372 duplicate repairs. The other cases exercised fixed entries, stars, squares and mixtures.

Use [the preceding CMR setup](which-graphic-menu-differences-allow-an-actual-choice.md#reproduction-and-scope) and run the three tests. Their combined log reproduced exactly in a clean archive.

```sh
python3 -B experiments/testing_every_completion_on_four_binary_coordinates.py
python3 -B experiments/when_short_sums_cannot_expose_the_graphic_quotient.py
python3 -B experiments/checking_an_unmarked_parity_on_many_hidden_squares.py
lean --trust=0 -DwarningAsError=true lean/ForcingAnOddLoopByCompletion.lean
```

[Lean 4.19](../lean/ForcingAnOddLoopByCompletion.lean) at `90dba3565` checked the shortcut induction, odd-loop implication and square colour cancellation without axioms. The recognition theorem, representation argument and full matching reduction remain paper-and-pencil dependencies.

The [independent ladder calculation](../experiments/recovering_an_affine_line_before_decoding_a_switched_ladder.py) at `1daf86eeb` changes the input boundary on the earlier cubic controls. After eliminating every parity it can isolate a public direction and solve the resulting cyclic bags. I accept that alternative there. It avoids an exponential simple-selector list on the compressed presentation. The present result starts from recovered menus and has no general promise of recovering them after such an elimination.
