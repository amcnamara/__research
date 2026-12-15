# One affine piece suffices for a prescribed ternary arc

[Public reader](../experiments/reading_a_prescribed_arc_with_one_affine_four_terminal_piece.py) · [Growing inputs](../experiments/forcing_both_lines_and_branching_on_one_ternary_arc.py) · [Rank and cost tables](../experiments/assessing_every_proper_rank_after_pinning_one_ternary_arc.py) · [Original signs](../experiments/checking_the_four_terminal_bypass_on_the_original_signs.py) · [Lean checks](../lean/OneAffineFourTerminalPiece.lean)

A single prescribed reading can require a linear number of branching cells and a linear number of each of the two local equations in every solution. Even so, one four-terminal piece whose full boundary relation is an affine hyperplane is enough to construct the requested cover in polynomial time on the four-edge-connected class below. The rest of the graph can have arbitrarily large width. This is a tool for a restricted signed witness search.

## Rank after prescribing one arc

Use the [square chart and its two planes](one-ternary-equation-per-square-in-a-signed-cover.md) over $`\mathbb F_3`$. Each vertex of the contracted graph has two input and two output ports. Subtract the local centre $`(0,1,0,2)`$. Its four readings obey

```math
x+y=z+t,\qquad (x=y)\ \text{or}\ (z=t).
```

The connecting maps may be arbitrary affine permutations of the three readings. A junction in a centred solution means that at least three of its four readings differ from the simultaneous centre, when one exists. The two alternatives concern equality in the input or the output pair. When both hold one can choose either. Every local tuple satisfying the equations has a unique lift inside the square.

Let the graph be loopless and four-edge-connected. Allow parallel occurrences. We also allow vertices of degree four which impose only an affine sum with all coefficients nonzero. At each such vertex, local changes of sign on the ports put it in conservation form. The following uses an external arc, with both incident ends retained. Check consistency of all conservation equations and the prescribed reading first.

**Lemma.** On the homogeneous kernel of these linear constraints, the two offered linear forms at the vertices of any nonempty *proper* set $S$ of ordinary squares have joint rank at least $`|S|`$. Proper means that another vertex remains, possibly one with only conservation.

To see this, first omit the pin. Write $n$ for the order, $U$ for the complement of $S$, $b$ for the number of crossing edges, and $s,u$ for the numbers of connected components on the two shores respectively. For homogeneous changes the signs on an edge compare its readings in the two end frames. Balance of a component means consistent transport of a nonzero common reading, equivalently positive sign around every cycle. The signed incidence rank over characteristic different from two is the order minus the number of balanced components, including isolated vertices. See [Zaslavsky, Theorem 3.6](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=12). Indeed the row dependencies propagate exactly one vertex weight along each connected component by those signs, and an inconsistent circuit kills that weight.

Let $`\epsilon`$ be one for a balanced whole graph and zero otherwise. The global conservation kernel has dimension $`n+\epsilon`$. Imposing both homogeneous line forms at every vertex in $S$ makes all four local changes equal there. Each balanced component in $S$ gives at most one free common change. For given values of these changes, the internal edges in $U$ number $`2|U|-b/2`$. Their incidence rank is $`|U|-u_0`$ with $`u_0`$ balanced components. Thus with $`s_0`$ balanced components on the other side the remaining dimension is at most

```math
|U|-b/2+s_0+u_0\ \le\ |U|-b/2+s+u\ \le\ |U|.
```

The last inequality uses $`4s\le b`$ and $`4u\le b`$. A surplus of even one rank over $`|S|`$ pays for the pin.

Suppose instead the unpinned rank is exactly $`|S|`$. Then $`\epsilon=0`$, all components on both sides are balanced, every component has exactly four exterior edges, and **every** common change in the components of $S$ extends. Otherwise one of the dimension bounds would be strict. An arc meeting $S$ can therefore vary with all those line forms zero. For an arc internal to a component of $U$, that component has no bridge. A bridge would leave each part needing at least three of the four exterior edges. Hence the arc lies on a cycle, possibly a parallel pair. Balance gives a signed circulation on that cycle varying the arc and zero elsewhere. In both cases the pin reduces the dimension of the common kernel and the conservation kernel by the same one. This proves the lemma.

## Using one replacement

If even one vertex needs only conservation, all sets of ordinary vertices are proper. By the [independent representatives argument and exchange algorithm](one-ternary-equation-per-square-in-a-signed-cover.md#why-independent-choices-exist) choose one independent form at every ordinary vertex modulo conservation and the pin. Their affine constants are then attainable simultaneously. This also works when the pin was already forced. In particular there is a polynomial decision and word algorithm whenever a connected bounded-size piece has four exterior arcs and its complete boundary relation is one affine equation with four nonzero coefficients. Require the pin to remain on a link after contracting that piece and the remaining graph to have the stated connectivity. Contracting a connected proper set preserves the cut bound. Keep a lift for every permitted boundary tuple.

The reader uses the [existing recognition of overlapping squares](../experiments/reading_overlapping_squares_of_a_ternary_transport.py). It tries all connected sets of two to four squares by default, a linear number of sets at fixed size on a graph of bounded degree. Inside each it aligns using the original link variables, enforces all common readings, and projects the at most $`15^4`$ tuples to the four exterior occurrences. Exactly 27 distinct tuples on one of the tested hyperplanes suffice by cardinality. After the linear solution, insert a stored interior tuple and lift the other cells. The implementation checks the actual exchange rank, so it can succeed beyond the cut hypothesis. An inconsistent necessary affine system certifies failure. Missing acquisition or a short independent collection gives no such certificate.

The four-edge argument adds a pin to the [unpinned and one-ended transfers](choosing-ternary-square-readings-across-two-edge-cuts.md). It leaves a precise issue without the affine vertex. For an unbalanced all-square chart and a nonforced arc the pinned kernel has dimension $`n-1`$. Every proper set passes, yet one cannot use $n$ independent lines. The whole-set issue remains even if no proper set is tight before the pin.

## Forcing all three costs on one pin

A comparison of the [opposite-pair search](following-opposite-pairs-to-a-prescribed-ternary-witness.md) with [changes to uniform line choices](choosing-ternary-square-readings-across-two-edge-cuts.md) leaves two different costs. A compatible path in [Szeider, Theorem 1](https://ac.tuwien.ac.at/files/pub/szeider-path-2003.pdf#page=3) prescribes consecutive edge pairs and cannot select a degree-three support as a path. Meanwhile a uniform line can generate many such triples. Here is one request that requires both kinds of work when measured on the original square chart.

Use four square cells connected as a complete graph. Write each in the order of its two inputs followed by its two outputs. With exterior variables $`x,y,z,t`$ and six internal links the cells are

```math
(x,a,f,d),\quad (b,y,a,c),\quad (c,d,e,t),\quad (e,f,z,b).
```

The four conservation equations sum to $`x+y=z+t`$. The converse for the full cell relations is a finite check. For clarity, write $`D=x-t=z-y`$. The number of internal tuples is

| Condition | Equal $t$ and $y$ | Distinct $t$ and $y$ |
|---|---:|---:|
| $`D=0`$ | 3 | 4 |
| $`D\ne0`$ | 1 | 2 |

One can enumerate $`3^{10}`$ assignments and retain the 63 meeting the four relations. Here is the entire nonzero calculation after subtracting $t$ and dividing by $D$. Set $`s=t/D`$ and $`h=y/D`$. In these normalized coordinates $`x=1,t=0,y=h-s`$. In the last two columns count cells forced to choose the output line and cells forced to choose the input line, respectively.

| $`h-s`$ | Normalized $`(a,b,c,d,e,f)`$ | Output | Input |
|---|---|---:|---:|
| 0 | $`(1,2,1,2,0,0)`$ | 2 | 2 |
| 1 | $`(1,1,1,2,0,0)`$ or $`(2,1,0,0,0,0)`$ | 1 | 2 |
| 2 | $`(1,0,1,1,2,1)`$ or $`(1,0,1,2,0,0)`$ | 2 | 1 |

Branching must be measured **before** subtracting $t$. For each of the five rows of values, add $s$ to all ten normalized entries, then count the cells with exactly three nonzero ports. Multiplication by $D$ does not affect this count. The minimum by row $s$ and column $h$, both in order $`0,1,2`$, is

```math
\begin{pmatrix}2&1&2\\3&4&3\\2&1&2\end{pmatrix},
\qquad
\text{at least } 2+[s=1]-[h=1].
```

Arrange $`k\ge3`$ pieces around a ring. Send $z$ to the next $x$ and the next $t$ back to $y$. Use identity transports in centred coordinates except for negation on the reverse wire of the last joint. Prescribe one on the forward wire of that joint. Conservation propagates $D$ unchanged through every ordinary joint. At the exceptional joint this forces the reverse reading to equal its negative, hence zero. Thus $`D=1`$ throughout. The sequence of $s$ values starts and ends at zero and each step goes from $s$ to $h$.

* Every cover has at least $`2k`$ genuine trivalent cells by telescoping. The constant zero sequence attains that bound even counting cells with four nonzero ports. The centre is unique since common changes would go around a negative circuit.
* Each line type is compulsory at least $k$ times. To attain $k$ for one type all steps must equal the same nonzero increment, possible exactly when $`3\mid k`$. Otherwise one changed step suffices to return to zero. The two separate minima are $`k+[3\nmid k]`$.
* The multiplicity matrix has diagonal one and other entries two. Its eigenvalues over the reals are $`5,-1,-1`$. The number of native covers through the pin is $`(5^k+2(-1)^k)/3`$. This counts square assignments before any multiplicity from lifting to the signed variables.

The graph is simple. A split inside one complete piece costs at least three edges, so no cut of size two splits it. Any nonempty proper union of pieces cuts at least four links. Every cut has even size. In particular, simplification of paired parallel wires or of two-edge cuts has nothing to do. Also the underlying cubic bipartite presentation has no competing square partition. Its external edges form a matching. A four-cycle leaving a square would need two external edges joining the same pair of squares, forbidden by simplicity. Thus reordering, frame changes and even a global interchange of inputs with outputs leave the simultaneous lower bounds intact. Indeed a change of port frames is affine and preserves the two planes up to interchange. A plane contained in their union must equal one of them, since otherwise it would meet each in at most three of its nine points. Hence it preserves simultaneous equality and the nonzero support relative to the unique centre. The two planes are also distinguished by the port pair on which each imposes an equality.

## Adding a grid

Take an oriented square torus of side $`r\ge4`$ with arcs in the two positive directions. Delete a vertex. In the first complete piece remove the two internal wires $e,f$ entering the fourth square. Substitute the torus by joining the two original senders to the two former successors of the deleted vertex, and its two former predecessors to the original receivers. Use identity transports in centred coordinates. The resulting graph is simple and contains a grid of side $`r-1`$. Its order is $`4k+r^2-1`$.

The torus has edge connectivity four. Each partly occupied row or column of a cut costs at least two edges, and a union of full rows or columns costs at least twice the side. If a cut splits the old graph and the remaining torus it pays at least two edges internally in each. For the old graph only two edges were removed. For the torus put back the deleted vertex on the side reducing the crossing count of its four edges to at most two. If only one part is split, the cut dominates an original cut, by restoring the vertex or suppressing the whole torus. Separating the parts completely costs four.

Conservation still propagates the difference through the enlarged piece by summation. The constant zero sequence above has $`e=f=0`$ and extends by zero throughout the grid. Each of the $`k-1`$ untouched pieces still needs both line types. Their contiguous path gives at least $`2(k-1)-1`$ trivalent cells. Taking $`k=r^2`$ keeps all three costs linear. Only **one** intact piece need be recognized to apply the rank lemma. This growth does retain visible cuts of size four, an essential qualification for the examples.

## Actual requests and verification

On the [generator](../experiments/forcing_both_lines_and_branching_on_one_ternary_arc.py) use `ring(k,side)` and the mixed signings at seeds 37 and 38, with zero denoting no grid. The generator orders the reflected joint first. The forward pin is `K[4]`. The reader receives only the printed clauses and that literal. It found the following old words, recording each by its requested literal.

| Pieces | Grid side | Clauses | Literals | Chosen lines |
|---:|---:|---:|---|---:|
| 3 | 0 | 1,080 | $`-497,-363`$ | 8 |
| 4 | 0 | 1,440 | $`-418,258`$ | 12 |
| 6 | 0 | 2,160 | $`1074,477`$ | 20 |
| 4 | 4 | 2,790 | $`-1064,-1190`$ | 27 |
| 7 | 5 | 4,680 | $`2683,1052`$ | 48 |
| 25 | 10 | 17,910 | $`-6671,-8852`$ | 195 |
| 100 | 20 | 71,910 | $`-39934,11007`$ | 795 |

At the largest order the initial greedy ranks 793 and 794 each grew to 795 by exchanges. In the first five rows both signs rejected the false reverse reading `K[13]` and verified the true `K[16]`. On each returned forward word the two reversed competitors and the two other forward competitors each lost one original pin clause. The [two-junction procedure](following-opposite-pairs-to-a-prescribed-ternary-witness.md) declined on each of these ten designated requests and hit `K[76]` on the same files. That is the corresponding forward request one joint farther along. The [cactus procedure](choosing-ternary-square-readings-across-two-edge-cuts.md) showed the same contrast on the six signs without a grid at these sizes. The 1,440 signs here share positions and literal names with an older example on a square lattice. Their incidence is different.

* With the reflection removed, the common nonzero assignment works. All three procedures hit both signs at 2,160 clauses. The [successive probe implementation](../experiments/choosing_a_square_line_by_successive_ternary_probes.py) independently gets the first three reflected sizes by quadratic probes.
* At 810 clauses the [centred reflected circulant](five-actual-terminal-pairs-and-a-transmitted-zero-bit.md) allows a uniform line and the cactus procedure succeeds. At 990 and 3,780 the opposite-pair procedure succeeds instead. None of those six signs yields our four-terminal shortcut. In particular, the [growing three-sheet example](following-opposite-pairs-to-a-prescribed-ternary-witness.md) with only singleton cuts of size four still needs a different argument.
* The [direct rank check](../experiments/assessing_every_proper_rank_after_pinning_one_ternary_arc.py) tried every proper nonempty set and every arc after normalizing one spanning tree on doubled cycles of orders two through six and the orientations with forward steps one and two of orders three through six. The 237,248 pinned tests passed, including 304 tight set and signing occurrences before pinning. Direct minimization also confirmed the cost formulas through 2,026 pieces.
* [Lean](../lean/OneAffineFourTerminalPiece.lean) checked the 27 extensions, both required lines, the local potential inequality at unit difference, telescoping, the tight boundary counts and the numerical bridge contradiction. Lean 4.19 at trust zero reported only standard axioms. The signed incidence, rank selection, graph and complexity arguments are mathematical proofs above. The clean replay also passed the original probes, both shortened 3,144,952 calls, heavy refusal, parity and the 2,048-assignment host.

The bounded replacement test does not solve the general prescribed-colour problem. In particular it does not force acquisition of a nontrivial four-edge piece, and it does not decide an arbitrary request internal to the only available piece.
