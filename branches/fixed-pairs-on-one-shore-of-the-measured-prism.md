# Fixed pairs on one shore of the measured prism

December 13 UTC. Family 947. [Construction and inverse](../experiments/fixed_pairs_and_cycle_routed_singletons_in_the_measured_prism.py) · [Boundary and guard checks](../experiments/check_both_signs_after_contracting_the_fixed_prism_pairs.py) · [Lean](../lean/OneShorePrismCopy.lean)

## Result and input

The three-way copy survives with **two distinct nominations at every left cell and three at every right cell**. The contact graph is simple, connected, cubic and bipartite. Every color participates in a reciprocal exchange. Fix the nominal rotation at each contact and the endpoints of every tied pair at each padded size. The formula is carried by a permutation of the remaining singleton contacts, a product of 3-cycles. Even the auxiliary graph formed by the pairs can be fixed, simple, planar, triangle-free and have components of size at most 18. The planarity assertion concerns that auxiliary graph only.

For any fixed error strictly below $1/2$, a uniform polynomial-time quantum sampler for the two unmeasured physical names on the full promise would imply $`\mathrm{NP}\subseteq\mathrm{BQP}`$. With the external premise $`\mathrm P=\mathrm{BQP}`$ this would give $`\mathrm P=\mathrm{NP}`$. The sampler is missing. This is a reduction on measured service inputs, without an assertion that they are outputs of the unmodified double split of a guarded formula.

Grant the [indexed rotation representation](rotation-covers-for-prism-matchings-with-reciprocal-color-exchanges.md), [mixed copy](a-three-way-copy-without-constant-nominations-in-the-measured-prism.md), [positive linear split](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md) and [signed receiver and lift](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md). The receiver takes the actual signed file, frame, disjoint comparisons with their outcomes and two untouched names. It recovers labelled triples, an edge, an inversion bit and a common lift count. Our `PairedGraph` starts at these triples and the edge, with the projection that exhibits the Latin cells. One may try all six global address permutations. Preserve the original label index and apply the inversion at the end.

## What remains after selecting a matching

This is a weighted matching sum with a vacancy condition at each unmatched vertex. The singleton options play the role of monomers, but availability depends on the chosen dimers. In particular an unweighted matching count on the paired graph loses the routing information.

In a Latin cell a rotation is one of three feasible permutations before prescribing the exchanges. A reflection repeats a home color on three positions, two of which stay put. Each reciprocal exchange equates the active bits on its two contacts. At a right cell $E$ exactly one contact is active. At a left cell $T$ two contacts agree, and their common bit and the remaining singleton bit sum to at most one. Each allowed contact pattern determines exactly one rotation, including the silent one at $T$.

Make a graph $P$ on the right cells. For each left cell $e$, put in one distinguishable edge between its tied neighbors and record its third neighbor $s(e)$. Simplicity of the original graph makes the three neighbors distinct. Several left cells could give parallel edges in $P$. Following the two local rules, the active tied edges form a matching $M$. Write $U$ for vertices missed by $M$. At each missed vertex $v$, choose exactly one incoming singleton whose edge is outside $M$. These choices are independent because a singleton has just one target. The exact number of extensions is
```math
a_v(M)=|\{e\notin M:s(e)=v\}|,\qquad W(M)=\prod_{v\in U}a_v(M).
```
This includes zero weights. At positive weight, the masses for the paired, singleton and silent rotations of $e$ are, respectively, $W$ if $`e\in M`$ and zero otherwise, $`W/a_{s(e)}`$ if $`e\notin M`$ and $`s(e)\in U`$ and zero otherwise, and the remaining mass. A right mark specifies a contact and hence one of the first two events at its neighbor. This gives an exact finite enumeration, with no claim of polynomial cost for the sum over matchings.

## A twelvefold zero and equality

The old nine-cell auxiliary [mixed block](a-three-way-copy-without-constant-nominations-in-the-measured-prism.md#a-unique-zero-on-three-terminals) uses three ties on the right. Making that side wholly distinct gives counts $(3,3,1,1,1,0,1,0)$ in order $`000,001,\ldots,111`$. Putting it into the old equality gives $(10,2,1,1,4,1,3,3)$. All $3^5$ ways of singling out one contact on each left cell of this graph fail to produce either the required zero or equality by that construction.

Here is a replacement. Name the right cells $A,B,C,U,S,D$. Each row is one left cell. Stars are three separate terminals. The two $BC$ rows are distinct.

| Tied pair | Singleton |
|---|---|
| $AU$ | * |
| $U$ and * | $D$ |
| $U$ and * | $D$ |
| $AB$ | $S$ |
| $AC$ | $D$ |
| $BC$ | $S$ |
| $BC$ | $S$ |

There is no incoming singleton at $A,B,C$. Only $AU$ can cover an odd number of them. Thus $AU$ is occupied, forcing all three terminals zero. Choose one of the two $BC$ edges. At $S$ either $AB$ or the unused $BC$ is available, and at $D$ all three singletons are available. This gives $`2\cdot2\cdot3=12`$ extensions. In [Lean](../lean/OneShorePrismCopy.lean), `forcedBridge` proves the local implication. The functions and proofs `fill`, `sound`, `unique` and `complete` give a bijection with `Fin 2 × Fin 2 × Fin 3`. `oddSide` proves the parity step used for larger components below. Lean 4.19 accepted the file at trust zero with at most `propext`, `Classical.choice` and `Quot.sound`.

Make three right cells $`E_i(x_i,p_i,q_i)`$ with $`q_i`$ joined to these zero terminals. Each left cell $`T_i`$ ties $`x_i`$ to an exposed terminal and sends its singleton to $`p_{i+1}`$, subscripts modulo three. Thus $`p_i=1-x_i`$ and $`x_i+p_{i+1}\le1`$. All three bits must coincide. Either constant bit extends, uniquely off the auxiliary. This is the same implication cycle as [`BipartitePrismCopy.copy`](../lean/BipartitePrismCopy.lean) with reversed indexing. Complete enumeration from the right choices alone agrees with independent network backtracking, giving $(12,0,0,0,0,0,0,12)$ on 19 cells.

## Fixed pairs and a permuted singleton map

Start from $r$ positive exact-one rows on $r$ variables with three occurrences apiece, the first linear split of the parent guarded formula. Its satisfying default is specified. Move the default-true occurrence of each row into slot zero and put one occurrence of the marker in slot one of the first row. Write $i=3k+j$ for occurrence $j$ of row $k$, and $`\pi`$ for the permutation cycling the three occurrences of each variable. It preserves default truth.

For each occurrence introduce $`E_i(x_i,p_i,q_i)`$ and $`T_i`$. Its pair joins $`E_i`$ to the right cell of row $k$, at row port $j$. Its singleton goes to port $`p_{\pi(i)}`$. For each **row** take one zero block supplying its three $`q_i`$. This allocation fixes all pairs independently of $`\pi`$. The only formula-dependent contacts are the singletons from the $`T_i`$. The right row cells test the original exact-one conditions. At each occurrence
```math
x_i+p_i=1,\qquad x_i+p_{\pi(i)}\le1,\qquad x_i\le x_{\pi(i)} .
```
Consequently the $`x_i`$ are constant on each variable cycle. Conversely these conditions extend an assignment uniquely outside the independent zero blocks. There are $20r$ cells in total and $12^r$ extensions per solution. Choose the first auxiliary filling everywhere to obtain the default. Rename the default rotation zero, use fixed ordering for the other rotations, and at each contact exchange the unique position of its home color and nominated rotation. All tags and all pairs are fixed at common size. There is no loop or repeated contact since each $`\pi`$-cycle has length three and each occurrence and row cell is separate. Connectivity follows from connectivity of the original row-variable incidence graph, supplied by the [guard and linear split](a-three-way-copy-without-constant-nominations-in-the-measured-prism.md#guard-default-and-separation). This construction makes the contact graph connected even though its paired projection has one eight-vertex component and two isolated vertices per row.

**Rejection cost.** Consider the uniform proposal on matchings of $P$ covering all vertices with zero incoming singletons. Ignore singleton availability until after that draw. In each row it must take $AU$, one of the two $BC$ edges, and one pair at the row cell. These are all requirements. Thus there are $6^r$ candidates. Any valid assignment gives $2^r$ matchings from the $BC$ choices. Each surviving matching has weight $6^r$ by the two sinks and the forced occurrence choices. With $`F_0`$ satisfying assignments the acceptance probability is $`F_0/3^r\le(2/3)^r`$. The final inequality uses only the $r$ Boolean variables. This counts the cost of that independent candidate rule. A procedure using singleton data before it draws may have different cost.

## Removing triangles and parallel pairs

The [second construction](../experiments/triangle_free_pair_components_under_cycle_routed_prism_singletons.py) replaces only the zero block. Choose a cubic bipartite graph $H$ with $d$ vertices on each shore and a designated edge $ab$ from left to right. Take six disjoint copies and subdivide that edge by $z$ in each. Pair off the copies in order, joining their new vertices by three bridges. These are edges of $P$. Make one tied cell per edge of $P$, with the singleton of each bridge exposed. All original and subdivision vertices have three paired incidences and no incoming singleton.

Every subdivided copy has $2d+1$ vertices. Its bridge must be taken by parity. Thus all three exposed bits are zero, and each copy has $h$ choices of a perfect matching in $H-ab$. For each old left vertex, give its three incident edges one common fresh singleton target. Exactly one of those edges is matched, so there are two choices at each such target. The six remaining subdivided edges $zb$ are always unmatched. Assign their singletons, three at a time in order, to two further sinks, each with three choices. These two triples link the copies into a connected block because the middle bridge joins copies three and four. All targets and pairs respect simplicity of the original contact graph. The auxiliary has $36d+17$ cells and
```math
C=h^6 2^{6d}3^2
```
extensions. Indeed there are $6(2d+1)+6d+2$ right vertices and one more tied vertex. With the seven row and occurrence cells this gives $(36d+24)r$ cells. In $P$ each row contributes three components of size $4d+2$, a four-vertex star and $6d+2$ isolated vertices.

| $H$ | $h$ | Largest component of $P$ | Fillings $C$ | Guarded cells at $r=81$ |
|---|---:|---:|---:|---:|
| $`K_{3,3}`$ | 4 | 14 | 9,663,676,416 | 10,692 |
| cube | 6 | 18 | 7,044,820,107,264 | 13,608 |

Both graphs $H$ are triangle-free, and subdivision followed by joining by a bridge keeps that property. The cube also gives planar $P$, since one can expose each subdivision vertex to the outside face. The paired components with a bridge are nonbipartite. Subdivision changes the parity of a cycle through the designated edge. The test enumerates every perfect matching of a joined pair of odd pieces, checks the bridge, and recovers the paired projection from the indexed triples. It checks both extreme filling indices and random indices on every first-split witness of the guards below. Large filling counts use the independent choices above.

## What reaches the two physical names

Let $B$ be the number of cells, $m=9B$ the number of labels and $V=9m$ the number of Boolean variables in the final linear service split. Within the marked occurrence cell put $`p_i,x_i,q_i`$ at rotations zero, one, two for a default-false marker. Select the row-zero position of rotation one as the direct tap, or use the position of rotation zero with inversion. The third rotation is impossible. The two readings therefore agree after applying the sign. In each service row take the default-selected label first. Order the three address classes cyclically, so each label gives a three-cycle preserving default truth. Every row, column and color is used three times, and no address pair is repeated.

Write $C=12$ for the small block or use the table above. Let $U$ now denote spare old prism edges. With $N=38(3+3V+U)/3$, $L=2+4V$ whole-bundle comparisons and $p$ guard padding bits, the raw XOR floor counts are
```math
 C^r\, 2^V 3^{U+3}\, 2^{29(N-L)-14}\,
  \big(1,\;2^p\#\mathrm{SAT}(F)\big).
```
The parent guarded compiler has one default at zero and a unique filling for each satisfying input and padding string at one. The first split is parsimonious. Each assignment has $C^r$ extensions into labelled selections. The final split is again parsimonious. The remaining factors count the logical floor choices and the named exterior lifts respectively. All pairs and the two unmeasured names are on the original source. The simultaneous flip of the two untouched names leaves every spin unchanged, so each name alone is fair.

With $R=2N+31$ the nonfloor fraction is at most $2^N q$, where $`q=(524643/134217728)^R<2^{-7R}`$. For any fixed $`0<\epsilon<1/2`$ take $`2^{-p}`$ and $2^N q$ each below $`\epsilon/4`$. A sampler with total variation error at most $`1/2-\epsilon`$ produces XOR one with probability above $`1/2+\epsilon/2`$ on YES and below $`1/2-\epsilon/2`$ on NO. Independent repetitions decide SAT with bounded error. All size factors are polynomial, including the explicit print of $570P$ or $750P$ clauses with $P=N(7R/2+3)$ pivots. The ordinary frame is specified. Neither an unknown frame preparation nor a native passing threshold is used in this implication.

## Four singleton changes

For a finite programmed control use three positive rows, all $(0,1,2)$ in one case and $(0,1,1),(0,2,2),(0,1,2)$ in the other. Here numerals stand for variable names. The repeated occurrences in this small **source** are intentional. They are in distinct slots and do not produce repeated physical contacts or a repeated pair of addresses. Name 0 alone true is the common default. Test whether the slot-zero occurrence differs from that default, so here use $`x_0,p_0,q_0`$ at rotations zero, one, two.

The true-slot cycle $(0,3,6)$ is unchanged. Change $(1,4,7),(2,5,8)$ into $(1,2,7),(4,5,8)$. This changes four values of $`\pi`$ at indices $1,2,4,8$. Changing a partition into triples by rerouting length-three cycles requires at least four altered images, since at least two old triples break and two retained directed arcs already force a whole old cycle. Reversing a cycle alone preserves the assignment constraint. This minimum concerns the specified occurrence encoding.

Both programs have the same $216$ candidate matchings. There are $24$ versus $8$ with positive weight, each of weight $216$. The two marked counts are $`1728:3456`$ and $`1728:0`$. Each moved singleton changes two reciprocally exchanged label entries. On these four links the singleton and its receiving port are active at the default, so that in each altered color row only its first position changes. The first two address classes do not change. The eight altered entries change eight incoming and eight outgoing successors, hence $480$ out of $583274$ named pair measurements. The tap stays fixed within each sign. The common default also admits one common named lift, by putting each gauge-adjusted spin on the first lane of every linked bundle.

## Direct comparisons and verification boundaries

* [Small and guarded tests](../experiments/check_both_signs_after_contracting_the_fixed_prism_pairs.py) used the original potential readers after scrambling label order and renaming addresses. The uniform paired reader rejects distinct cells. The logarithmic rotation cover rejects the number of exceptions. The mixed matching sum checks both right-cell signs and all three types of left marks on the small inputs. A tautology on one variable and a contradiction, each with one padding bit, give $r=81$ and $1620$ cells. All first-split witnesses and both extreme filling indices give $`1:4`$ and $`1:0`$ after removing the common $`12^{81}`$. Twelve singleton contacts, 24 labels and 48 successors differ between those two inputs.
* [Full three-address comparison](../experiments/check_all_three_addresses_on_the_fixed_pair_prism_guard.py) used the unchanged [integer join and unranking routine](joining-shared-color-parities-at-both-values-of-the-prism-marker.md) at `3d389b5b`. Starting from the shuffled triples alone, group each recovered cell and greedily merge adjacent tables minimizing remaining boundary size, then candidate product. Both signs on both 60-cell inputs took peak boundary at most 16 and largest intercell product 288. On both 1,620-cell inputs the peak was at most 48, largest product 5,006,272 and largest sum of intercell products for one run 13,646,032. An initial cap of 500,000 would have stopped the larger test. The final cap was 12 million. Counts agreed in all eight cases. The first, last and a random index in each live sector returned valid selections that decoded to the marked assignment condition. There is no general small-boundary assertion here.
* [Original signed check](../experiments/check_the_same_pairs_at_both_shores_of_a_numbered_prism.py) uses the [streamed verifier](../experiments/check_named_words_under_one_switch_of_a_bipartite_prism_copy.py). It supplies representative logical choices to the physical lift. It does not parse the whole print anew. There are $N=184756$ sites in the expanded spin system, $16628040$ pinned names and $L=19442$ whole-bundle links. Each labelled selection has $`2^{4860}3^6`$ logical fillings and each such filling has $`2^{4794092}`$ named lifts. Both signs and both wirings use the identical print and pinned word per layout.

| Layout | One-repeat clauses | Direct names | Inverted names |
|---|---:|---|---|
| Bare | 684,520,980 | 22059479, 22777412 | 22708486, 22810927 |
| Decorated | 900,685,500 | 22082693, 22655894 | 21321831, 22488953 |

Seven full Boolean assignments per layout were tested against every one-repeat clause, or 11,096,445,360 evaluations. The order is common default, then for each sign a random named lift of one marked word, an aligned lift of that word, and a random lift of the other marked word. The actual one-repeat losses are

| Layout | Common default | Direct | Inverted |
|---|---:|---|---|
| Bare | 1863516 | 3380795, 1729247, 3381215 | 3382658, 1729251, 3380703 |
| Decorated | 1863723 | 3384200, 1730014, 3383733 | 3382080, 1730015, 3381886 |

The strict limit is $54041130/16$. Only the default and aligned words pass. At registered multiplicity the same three words pass by grouping the repeated factors, with strict limit $10753382567070/16$. For example the bare direct costs are $672378767581$, $62060765017$ and $672533975641$. The registered clauses were priced by repetition, without printing them all. The aligned word is a separate verifier control. It does not have the sampled exterior law.

Run each linked test with Python 3, NumPy and NetworkX. Run the streamed checker once with argument `0` and once with `1`. SHA-256 comparisons cover the raw one-repeat prints and the packed seven-word arrays. Both earlier controls on the 24-cell mixed input also retain their original digests. The independent reads, local equations, Lean checks and finite scores leave general sampling open.
