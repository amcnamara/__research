# Restoring the paired slots after eliminating all label equations

December 15, 2026. Family 947. [Exterior calculation](../experiments/splitting_the_exterior_kernel_of_paired_slots.py) and [receiver](../experiments/reading_a_paired_edge_after_the_last_label_parity.py) at `a024750d7`.

**Result.** Consider the paired construction in [two overlapping pools](two-overlapping-spare-pools-and-general-exact-matching.md) at `9f0de283a`. Substitute out **all** its affine equations before mixing the input and output. I recover one piece per graph edge deterministically in polynomial time, including the local choices and the target. The resulting decision and witness problems are polynomially equivalent by decision queries to general Exact Matching. The number of labels per edge can grow. The proof here requires minimum degree at least three and at least three edges per colour. A [separate selector test](../experiments/recovering_paired_slots_by_testing_short_lists_of_selector_values.py) at `30a07bb91` treats the lower degree example that defeats this decomposition.

The essential change is to decompose a space of relations on the **equations**. Decomposition on the original variables loses the slot boundaries. Group the two slots of an edge together, enumerate local choices inside each recovered group, and impose every dependence among the regained coordinates.

## The promise after compression

Use a simple graph on an even number of vertices. Each edge gives two slots, one at each endpoint. In each slot the first choice represents zero bits. The rest are unit choices enforced by the ordered guards of [the path calculation](choosing-a-witness-by-matching-hidden-odd-demands.md). Put the same spare first everywhere. The remaining spares of that colour come next. At endpoint $u$ the final four choices, in order, are

```math
(u,p),\quad (u,q),\quad (d,p),\quad (d,q).
```

Here $d$ is the global decoy. The two right names $p$ and $q$ are private to that edge. Require every true endpoint odd, all right names and the decoy even, and the prescribed private spares odd. Each colour has one spare pool of size at least five. At least three spares, including the first, are shared. Shared names have even target. Use the saturated count from the paired reduction. If a colour has $m$ edges and quota $k$, prescribe $`2(m-k)`$ odd private spares of that colour. The two quotas sum to half the vertex count.

The sender solves the affine equations and substitutes a bijective affine parametrization of that flat into the guards. The public data are any invertible affine change of the remaining bits and any generating list of the resulting Boolean quadratic span. For signed inputs assume successful recognition of the [product and parity wiring](../experiments/acquiring_a_partial_multiplication_space_from_signed_triples.py). All calculations use just the recovered equations. The sender can check the discarded coordinates independently. A reader cannot be required to print confidential original names from which no public map was supplied.

The alternative names I checked include semi-local decomposition, punctured polynomial systems, MinRank, Pfaffian reconstruction and bilinear direct decomposition. [Huang, preprint version 1, Theorem 3.2](https://arxiv.org/pdf/2311.02804v1#page=8) and the [earlier MQ comparisons](recovering-choice-paths-after-every-parity-is-eliminated.md#why-the-usual-algebraic-comparisons-give-different-costs) do not supply the missing independent variables. In particular global point enumeration pays for the number of solutions. The [three-occurrence reconstruction](forced-triples-and-sparse-choice-paths-on-a-parity-quotient.md) has a different assumption. The two private right equations already identify two directions inside each pair. [Wilson, Lemmas 5.17 and 5.19](https://arxiv.org/pdf/1005.0548#page=29) and the [archived bilinear decomposition](hidden-quadratic-factors-in-a-shared-sat-sign.md) suggest the linear action test. I give its short special-case argument below. It requires no generic rank heuristic or simultaneous change to a supplied reference map.

## Where the edge pieces meet

Work in the linear forms on the compressed variables, ignoring constants **only** when taking polars. In each slot the successive suffix sums on the nonzero choices give a path of normals. Each guard polar is the exterior product of two consecutive suffix sums. Write $s$ for the number of spare choices. The final four suffix sums are $`A,H_i,C_i,D_i`$ in slot $i$ of the pair. Here $A$ is the indicator of a real choice. The two right equations identify both $A$ and $`Z=H_i+C_i+D_i`$ between the slots, because $Z$ records the use of the second right name. The true endpoint bit is $`P_i=A+C_i`$. The other $`s-1`$ suffix sums in the path are $`A+Y_{ij}`$, where the $`Y_{ij}`$ are suffixes of the noninitial spare bits alone.

After imposing the two right equations the edge has independent coordinates

```math
A,\ Z,\ H_1,\ H_2,\ P_1,\ P_2,\ (Y_{ij})_{i=1,2;\ 1\le j\le s-1}.
```

The remaining affine equations prescribe one parity on every true endpoint and one per noninitial spare. The decoy row follows by summing the real and endpoint parities. The first spare row follows by summing all slot counts and the other requirements. The specified total of odd private names is even. In coordinates using individual spare bits in place of their suffixes, these remaining rows have disjoint supports and meet at least three edge pieces each. Thus the normal space $`V_e`$ for edge $e$ injects, and any two such spaces still have zero intersection. Their sum over all edges can have dependencies. The four coordinates $`A,Z,H_1,H_2`$ have dual directions private to this edge.

Let $`S_e\subseteq\Lambda^2 V_e`$ be the edge polar span. The final three edges of either path can be written, after adding the middle one to the last, as

```math
A\wedge H_i,\qquad H_i\wedge C_i,\qquad C_i\wedge Z.
```

These are three sides of a six-cycle with the other slot contributing the other three. The two spare paths meet this cycle at $A$. Contraction with the four private directions jointly detects every coefficient. Contract at $`H_i`$ first to see the coefficients on its two incident edges, since $A$ and $`C_i`$ are independent. Contract at $Z$ to see both remaining cycle coefficients. On the two spare paths contraction at $A$ gives consecutive differences of the $`Y_{ij}`$ with final value zero, an independent list. In particular the full guard polars are independent, including across edges, since other pieces vanish under these contractions. Every original equation is therefore determined in full by its polar and its membership in the supplied span.

## A linear split without listing all simple selectors

Let $V$ be the full normal space, $S$ the sum of the polar spaces and $K$ the following kernel.

```math
K=\ker\bigl(\Lambda^2 S\longrightarrow\Lambda^4 V,\quad f\wedge g\longmapsto f\wedge_V g\bigr).
```

Here the right side multiplies two exterior two-forms. Over the binary field this is alternating since every two-form squares to zero. The key cross calculation was supplied by the independent check of the paired projection. For two different edges contract a putative relation by a private direction of each. Only the component in $`S_e\otimes S_f`$ contributes. Its image is the product of the two contractions in $`V_e\wedge V_f`$. This last product identifies the tensor product injectively since the normal spaces are disjoint. Taking all private contractions on both sides is injective by the preceding calculation. Thus **every cross component vanishes**. Equivalently $K$ is the direct sum of its internal kernels.

View each $`B\in K`$ as an alternating matrix mapping the dual of $S$ to $S$. Solve for all linear maps $T$ on $S$ satisfying

```math
TB\text{ is symmetric with zero diagonal for every }B\in K.
```

This is basis independent by congruence. All independent choices of a binary scalar on each edge piece work. Conversely, take the basis of original path guard polars. Any two adjacent guards share a normal. Their exterior product vanishes, so $K$ contains the elementary alternating matrix on their two indices. For that matrix, the product with $T$ has only two possible nonzero columns, the corresponding columns of $T$ interchanged. Symmetry and zero diagonal force the two original columns to be scalar on their own indices with the same scalar. Along each path the scalar propagates. The two paths in each pair share $A$, so their scalars agree too. This proves exactness. [Lean](../lean/OneSidedAlternatingAction.lean) checks the elementary column argument and propagation. The common binary eigenspaces of a basis of the action space are precisely the $`S_e`$.

The code first computes the exterior relations on a short fixed list of directions. This can enlarge the kernel. A trial is used only after rebuilding the equations and validating the menu test below. On a structural failure the default solver recomputes with every coordinate direction. The number of four-direction tests is at most polynomial. The action solver likewise chooses dual probes $x$ until the columns $Bx$ span. This always terminates on the promise by the adjacent elementary matrices. For speed it solves for the putative values $`T^{\mathsf T}x`$ first. Every true solution obeys $`T(Bx)=B(T^{\mathsf T}x)`$. Impose the alternating equations on the probes, enforce all dependencies among these columns, extend linearly and test the full equations on that candidate space. This keeps every true action. No probability of successful separation is assumed.

## From a mixed piece to a single choice

Recover a basis of each normal space from all polar contraction columns. Pull the corresponding **full** equations to its own coordinates via a linear section and require exact reconstruction under substitution. This check matters for the affine tails. It succeeds since the original equations are paths written in those normals with constants. The lifted points in one piece are precisely the two spare choices made independently or two real choices with agreeing right name. Thus there are $`s^2+8`$ points.

Enumerate them by the [bounded multiplication table](../experiments/closed_public_products_below_the_last_degree.py) through degree three. To justify the stop, use the hidden chart only in the proof. Inside either slot all pair products reduce to affine functions at degree three by path transitivity. The derivations survive the affine identifications, because substitution preserves the degree cap. Every product of three slot bits contains two from one slot. Use their already derived quadratic reduction multiplied by the third bit. This reduces every cubic to degree at most two, also in any invertible local chart. The public routine checks this spanning condition. The coordinate actions on that quotient list all evaluations by simultaneous binary eigensplitting, with at most the dimension of the space many nonzero parts. Check actual points and keep one per distinct output. This costs polynomial time even if the full instance has exponentially many points.

Now concatenate the local coordinates without identifying them yet. Let $U$ be the list of their normals in the public input space. Use a basis of the linear dependencies among $U$ as output tests, targeting zero. Each point contributes its local part of the tests. A tuple with zero total is exactly a member of the image of the public evaluation map on $U$, by ordinary linear duality. Hence it lifts by elimination and satisfies every original equation. Conversely every solution yields such a tuple. This argument applies to any proposed partition that passes the full row and coordinate tests, including a trial that merged some hidden pieces.

### Recognizing an unordered pair of spare labels

In the hidden basis of the dependencies, remove the constant shift in each piece for this explanation. One edge offers the union of

* the four vectors $`\{0,u,v,u+v\}`$ on its endpoint axes,
* zero and all differences between distinct points of the spare simplex for its colour.

The second set uses independent spare axes with the initial spare at zero. The two parts meet only at zero. Both the change of dependency basis and the hidden local translations are unknown.

Count unordered pairs of distinct labels per nonzero XOR **within** a menu. The three nonzero real differences each have count two. A spare edge has count $`s-1`$, from zero and from all paths of length two using a third spare. Differences of disjoint spare edges have count three by the three pairings of four points. A mixed difference has count one. Thus count two isolates the real square, and its unique point participating in a count of at least four is the common zero. Translate it to zero in each piece, adjusting the target.

Among the three nonzero real labels, those occurring in other menus are exactly the endpoints, by simplicity and minimum degree. This recovers the graph. The remaining nonzero spare sets distinguish the colours when the pools are different. Use the distinct-pool promise of the paired construction. To see the spare names, choose two common edges whose sum is also a common edge. They meet at a spare. In each pool find a third edge meeting both and distinct from their sum. All three then share that center. Every edge meeting all three is incident to it. This recovers the full star, including the initial three edges. Check that each spare list consists precisely of the star and its distinct pair sums. Adjacency in this test means that the binary sum is itself a spare edge. The star vectors are differences against the same globally shared center in both pools.

Check independence of all endpoint axes and the union of the stars. Express the target in that basis. Since the center is undemanded, the true target has every endpoint and the prescribed private spare axes set. The public test requires that the number of set bits equal twice the number of pieces. Thus each selected label must cover two new set bits. The edges choosing their two endpoints form a perfect matching. With $m$ pieces of the first colour, $a$ private demands there and $`s'`$ shared demands, the allowed first-colour matching count $t$ satisfies

```math
2m-a-s'\le 2t\le 2m-a.
```

On the stated inputs $`s'=0`$. Even if a trial display has shared demands, any allowed matching leaves enough places for the private demands first and then the common ones. Pair these spare names arbitrarily in each pool. Every resulting label is an actual stored choice. Substitution through the public basis and reversal of any gate elimination give the word, checked clause by clause. These checks and the range test are sound on accepted alternative displays. A failed structural test gives no exclusion.

## Decision cost and the converse

An exact decision oracle on the recovered graph suffices by [the residual search](two-overlapping-spare-pools-and-general-exact-matching.md#recover-the-two-budgets), including isolated vertices after a pin. Randomized polynomial construction is available from [Deza, Gerard, Ma and Pokutta, version 2, Theorem 3.4](https://arxiv.org/pdf/2607.11241v2#page=4). With the external premise $`\mathrm{P}=\mathrm{BQP}`$, the one-sided decision step would lie in deterministic polynomial time. The code uses the prior deterministic extrema and congruence test unless given a stronger matching algorithm. It can return `outside` in an unresolved gap.

For the reverse reduction, **before encoding**, take an arbitrary simple Exact Matching instance. Check elementary size and colour bounds. Adjoin two disjoint complete bipartite graphs with three vertices on each side. Colour one entirely red and the other blue. Join every old vertex to the three vertices on just one shore of the red block. No such added link can be selected, since every vertex on the opposite shore needs an internal mate. Colour these links red. Increase the red quota by three. Both minimum-degree conditions hold. Use the paired encoding with two private spare names per edge pooled by colour, then eliminate every affine equation. This operation is a bijection on solutions. All opposite implications follow from saturation in the [paired reduction](two-overlapping-spare-pools-and-general-exact-matching.md#why-two-pools-already-contain-general-exact-matching). The reader itself uses no information about padding.

For a guaranteed signed print, row reduce the independent polar rows. Sum six distinct pivot rows and replace the first by that sum. Add this anchor to any other row that has fewer than four quadratic monomials. Each other row has at most one of those pivot positions. The padded construction supplies more than six pivots. Every compressed variable occurs in some polar, because together the piece supports span and each suffix path covers its normals. The [long-chain encoder](two-overlapping-spare-pools-and-general-exact-matching.md#a-polynomial-signed-reduction) now applies. This argument is independent of the mixing used to generate the small stress tests.

## Direct checks and a failed test

The [signed sender](../experiments/printing_paired_edge_slots_after_eliminating_all_links.py) uses the complete graph on four vertices with a red triangle. A perfect matching has exactly one red edge. At source quotas one and zero, 132 primary coordinates reduce to 104. There are 120 independent quadratics and no affine rows. In a first calculation 22 test directions sufficed on the natural equations, but the first mixed positive sign left 139 relations and merged two pieces. With 25 fixed test directions all four prints gave 138 relations and six pieces, three each of dimensions 18 and 22. Local point counts 57 and 89 became 25 and 40 distinct labels, with 16 independent links. The receiver used no supplied coloring or slot map.

| Sign | Clauses | Verified compressed word | Restored 132-bit source word |
| --- | ---: | ---: | ---: |
| First | 413,650 | 18324739577925798683696194767542 | 681229388563199664426960613196193333504 |
| Second | 413,650 | 17928598836178748876996301375666 | 681229388563199664426960610997706948864 |

Both 414,458-clause signs are empty by the recovered range. Moving the good primary values across the change of target and re-evaluating gates loses 37 clauses each. The [signed replay](../experiments/checking_the_receiver_after_every_slot_link_is_gone.py) at `951c92228` also tests the two original probes on 1,960,498,711 labels, both shortened pairs at 3,144,952 rows and the heavy decline, central parity and 2,048 assignments of the fixed host. The shortened counts are 270336 and either 306240 or 306242 under 393119. These are the [existing clocks](verifying-a-public-pair-without-a-supplied-lift.md#clocks-and-the-decision-reduction). The new construction additionally pays for parsing, the exterior system, local tables, residual matching calls, and back substitution and clause checks. Failed fast guesses also have a polynomial bound.

The 8,745-clause example in the previous note deletes one edge from the complete graph and uses two red matching edges. It has two vertices of degree two and one colour on two edges. On its 76-coordinate quotient the 90 polar rows have 108 independent exterior relations, three crossing pieces. Grouping every pair of simple selectors that meet can merge the wrong edges. The [companion algorithm](../experiments/recovering_paired_slots_by_testing_short_lists_of_selector_values.py) at `30a07bb91` supplies the five-piece partition instead. Its independent comparison using this receiver reports both 189,111-clause signs verified and the 189,055-clause cases empty. This is a distinct partition procedure.

The [other test](../experiments/testing_the_exterior_relations_and_recovered_menu_sums.py) checks 195 packed linear systems, 120 direct exterior calculations including 59 nondegenerate action comparisons, and 300 translated grouped inputs with 220 hits and 80 exclusions using a small exact decision double. Run both test scripts with Python 3.14 and NetworkX 3.6.1. The archive at `951c92228` reproduced the logs byte for byte. The two Lean 4.19 statements passed at trust zero with `propext`. They do not formalize the overall algorithm.

For a growing number of colours, the same private demands can force exactly one edge of each colour by setting the private count two below the number of slots of that colour. If the endpoints are in opposite shores, the remaining choice asks for triples covering both shores and the colour set. Even when all three pair projections have perfect matchings, those matchings need not use compatible triples. The fixed-colour theorem pays an exponent depending on the number of colours. A uniform choice that extends on the [general three-dimensional matching inputs](choosing-the-same-slots-for-two-sets-of-odd-demands.md#what-fails-with-private-pools) is a separate operation. This leaves the primary proof unchanged.
