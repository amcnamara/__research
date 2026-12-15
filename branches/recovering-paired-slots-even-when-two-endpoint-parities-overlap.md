# Recovering paired slots even when two endpoint parities overlap

December 15, 2026 · Family 947 · Synthesis for 13ec on `restoring-the-paired-matching-slots-after-all-affine-rows-are-eliminated`.

**Result.** Start with the [paired input](two-overlapping-spare-pools-and-general-exact-matching.md) in the [generator order](../experiments/recovering_paired_slots_of_an_arbitrary_red_matching.py). Use a simple graph of minimum degree at least two with at least two edges in each color. Each slot lists the same three common spares, the private spares of its color in the same order, then its four real options. After eliminating all initial affine equations, the only data required are any spanning rows of the resulting quadratic system up to an invertible affine change of variables. The elimination is on a consistent affine system, irrespective of whether a full solution exists.

One can recover in deterministic polynomial time the subspace of restricted equations belonging to each original edge, up to permutation, with the support of each subspace. This supplies the missing partition in the [receiver](../experiments/reading_a_paired_edge_after_the_last_label_parity.py) at `a024750d7`. The receiver retains its own hypotheses on recognizing the two pools and prices matching separately. On the previously merged five-edge control the new partition changes an unsuccessful grouping to a verified word on one pin and a certified exclusion on the other.

## The restricted polar space

All calculations are over $`\mathbb F_2`$. In each slot, replace the first spare by the default choice. For each other entry use one bit, with the [ordered guards](recovering-choice-paths-after-every-parity-is-eliminated.md) whose polars are wedges of consecutive suffix sums. Put the nondefault spare bits $`x_1,\ldots,x_s`$ first, then the four bits $`a_1,\ldots,a_4`$ in the order true or dummy left endpoint, then first or second private right endpoint within each. Use the following normals on the affine slice.

```math
r=a_1+a_2+a_3+a_4,\quad
H=a_2+a_3+a_4,\quad
C=a_3+a_4,\quad
u=a_4,\quad
b=a_2+a_4,\quad
z=a_1+a_2 .
```

Each edge $e$ has two slots. The two right parities identify their $r$ and $b$ respectively. The remaining relations are a zero sum over occurrences of each endpoint variable $z$ and a zero sum over occurrences of each spare variable $`x_j`$ of a given label. Indeed the true endpoint gives $z$, the right labels give $b$ and $`r+b`$, and all the dummy and default parities are redundant on directions by summing those equalities. The shared spares run over all slots, and a private spare runs over its own color. Thus $`r_e,b_e`$ and the two $u$ coordinates are private to one edge, while the two $z$ and all the spare coordinates there are unrestricted within this edge. Here and below the displayed coordinate equalities concern linear parts unless affine constants are specified.

Write $`W_e`$ for the span of these normals and $`P_e\subseteq\bigwedge^2 W_e`$ for the edge's polar row space. In one slot the last three polars are $`r\wedge H,H\wedge C,C\wedge u`$. Replace the last by its sum with the middle. Since $`u=b+H+C`$, the new three are

```math
R=r\wedge H,\qquad T=H\wedge C,\qquad D=C\wedge b .
```

The named normals $`r,b,H_1,C_1,H_2,C_2`$ and the spare suffixes are independent in the edge. In this basis the two paths from $r$ to $b$ form a six-cycle, and the two spare paths end at $r$. Write $`L_i`$ for the last spare edge in slot $i$. Its polar is $`x_s\wedge r`$. Thus the polar basis is indexed by graph edges in a graph with no triangle or four-cycle. Each individual polar is simple, meaning a nonzero wedge of two linear forms.

Within this block the kernel of exterior multiplication on pairs of distinct basis rows is exactly the span of pairs of incident graph edges. A disjoint pair gives the four-vertex monomial. A second pair giving it would create a four-cycle. The nonzero simple selectors supported on this block are exactly nonempty subsets of one star, by the four-coordinate Pfaffian equations and the absence of triangles.

## All relations across blocks

Let $`P=\bigoplus_e P_e`$ for the moment as an abstract sum. For a coefficient vector of one edge, contract its polar by each private coordinate direction of $`r_e,b_e,u_1,u_2`$. This gives a linear map $`J_e`$ into four copies of $`W_e`$. It is injective. For spare guard $j$ its polar is

```math
x_j\wedge\left(r+\sum_{k\gt j}x_k\right).
```

Thus the spare coefficients are read at the $r$ contraction. For the coefficients $`A,B,F`$ of $`R,T,D`$ of a slot, use $`C=r+z`$ and $`H=b+r+z+u`$. The $u$ contraction is $`(A+B)r+Bz`$. Once these coefficients are read, the $z$ entry in the $b$ contraction determines $F$. The two slots have distinct endpoint variables. No other edge responds to these private directions, so the polar sum is indeed direct. Affine tails cannot hide a dependency.

Let $K$ be the kernel of the map

```math
\bigwedge^2 P\longrightarrow\bigwedge^4\left(\sum_e W_e\right),
\qquad p\wedge_P q\longmapsto p\wedge q .
```

The map exists since every two-form has zero exterior square in characteristic two. For distinct edges $e,f$, their component of any relation is a tensor in $`P_e\otimes P_f`$. Contract the exterior relation first by a private direction of $e$, then by one of $f$. Only this component remains. Thus after applying $`J_e\otimes J_f`$, each of its sixteen entries dies under ordinary exterior multiplication of two normals.

Put $`I=W_e\cap W_f`$. The kernel on $`W_e\otimes W_f`$ consists of symmetric tensors supported on $`I\otimes I`$. To see this, extend a common basis of $I$ separately in both subspaces. Wedges involving a new basis element are independent. On the shared part the only relations are diagonals and sums of reverse entries. By injectivity, our original tensor is therefore supported on the inverse images of four copies of $I$ under the two contraction maps. This last step also follows by expanding the tensor along a basis on either side.

The independent parity groups above give a precise description of $I$.

* There is one shared $z$ if the two edges meet at an endpoint of degree two. There is at most one such endpoint because the original graph is simple.
* If these are the only two edges in their color, include $`s_j=x_{1,j}+x_{2,j}`$ for each private spare label $j$, with the two slots numbered locally. The same sum occurs on the other edge.
* No other direction can be shared. A single relation on an occurrence class must be supported on the union of both blocks to create an intersection.

In particular $I=0$ for every pair at minimum degree three and at least three edges per color. This proves the no-crossing step used in the receiver's [scalar action](../experiments/splitting_the_exterior_kernel_of_paired_slots.py).

### Minimum degree two

Suppose all four contractions of one polar are in $I$. On the real rows this requires $`A=B`$ in either slot by the $u$ contraction, both zero away from the shared endpoint. The $b$ contraction at the other endpoint forces its $F$ to vanish, then the $r$ entry in the $b$ contraction forces the last $F$ to vanish as well. What remains is a possible multiple at the shared endpoint of

```math
\theta_e=R+T=z\wedge H .
```

On spare rows the $r$ contraction requires equal coefficients in the two slots for each private spare in the two-edge case and zero for the rest. Denote the possible sums by $`G_{e,j}`$, with $j$ running over those private spares in order. Contracting $`\theta_e`$ by the corresponding $u$ gives $z$, and contracting $`G_{e,j}`$ by $r$ gives $`s_j`$. Mixed terms between these two types vanish from the relation. Indeed, the $u$ and opposite $r$ contractions leave only first factor $z$, so symmetry excludes all second factors $`s_j`$. Reverse the two roles for the other mixed terms.

Write $Q$ for the coefficient matrix on the spare sums from both sides. The two $r$ contractions force symmetry of $Q$. Now use an additional direction on the second edge flipping both occurrences of private label $j$ there. This changes no other block and respects the parity. Its contraction kills $`\theta_f`$ and gives the following on $`G_{f,i}`$.

```math
i\lt j:\ s_i,\qquad i=j:\ \sum_{k\gt j}s_k,\qquad i\gt j:\ 0 .
```

Here the order with all private spares last among spares matters. Contract on the first edge by $r$. Column $j$ in the resulting tensor is zero, so its row $j$ is zero by symmetry. Consequently $`Q_{ji}=0`$ for $`i\lt j`$, and $`Q_{jj}=0`$ unless $j$ is last. By symmetry only the last diagonal can remain.

Each surviving cross tensor is itself a relation. The two endpoint polars share $z$, and the two last spare sums $`G_e=L_1+L_2`$ and $`G_f`$ share the final $`s_j`$. Thus the whole kernel is the direct sum of the internal incident pairs described above, one cross generator $`\theta_e\otimes\theta_f`$ per degree-two vertex and one $`G_e\otimes G_f`$ per two-edge color with nonempty private spare set.

This also classifies simple selectors meeting multiple blocks. By the Pfaffians the tensor of their two coefficient vectors at every active pair must belong to that cross span. Two nonzero diagonal coefficients in the indicated bases would have rank two. Thus they must use exactly one of the listed generators. Its direction in a block can connect only to its specified partner, so a third block is impossible. Both sums really are simple. The two-summand criterion agrees with [Ghorpade, Patil and Pillai, Lemma 3](https://arxiv.org/pdf/0710.5161v1#page=4), which alone would not exclude a cancellation among more summands.

The affine tails distinguish the cases further. Restoring the actual equations for $`\theta_e`$ gives $`(1+z)H+r+z`$. The independent $r$ term precludes an affine product, and the cross sum still has independent $`r_e+r_f`$. In the spare case the full functions are $`s_j r_e`$ and $`(s_j+\delta)r_f`$ for demand bit $`\delta`$. The sum factors exactly for $`\delta=0`$, since otherwise the remaining $`r_f`$ is independent of the polar plane. All these tests concern the given row span before further ideal operations.

## Finding the simple selectors in public coordinates

The preceding calculation uses the hidden presentation only in the proof. We need the list in an arbitrary public row basis. The [earlier coefficient calculation](forced-triples-and-sparse-choice-paths-on-a-parity-quotient.md) used spare occurrences in other slots. Here there can be only two. Generic low-rank recovery also has different hypotheses. [Dastidar, Weicht and Wein, Corollary 2.6](https://arxiv.org/pdf/2504.17947v1#page=8) gives recovery in a generic planted real subspace under a dimension bound. Our subspace is binary and deliberately contains whole families of dependent solutions.

For $m$ independent polar rows, linearize the four-index Pfaffians of a selector $x$ by replacing $`x_i x_j`$ by $`M_{ij}`$ in a symmetric binary matrix $M$, including the diagonal. The desired points are precisely the nonzero solutions $`M=xx^\top`$, with $x$ on the diagonal. Replacing the row basis changes $M$ by congruence. Its diagonal transforms by the same linear change as $x$, by symmetry and characteristic two. The equivalence of the linearized equations follows by expanding the quadratic Pfaffians, or by observing that binary squares $`xx^\top`$ span the symmetric matrices.

In the hidden graph-edge basis the diagonal is free since every basis polar is simple. The off-diagonal equations are exactly the exterior multiplication kernel, by polarizing each Pfaffian. In this basis every row of every solution is supported on a **fixed set of at most seven positions**. Allow its diagonal, up to four other graph edges incident to the same endpoints, and at most two positions from one cross generator. Indeed $`R,T`$ can meet only their own endpoint generator, and either $L$ only the final spare generator.

### A sparse symmetric matrix calculation

More generally let the maximum such support size be $d$ in an unknown congruence basis. Use a binary matrix $A$ of $k$ public probes. For each $`s\in\mathbb F_2^k`$, intersect the linearized space with the linear equations

```math
M A^\top = \mathrm{diag}(M) s^\top .
```

A desired point occurs at $`s=A x`$. In the hidden coordinates the probes act on the corresponding public images of the possible rows. Suppose they separate the union of their allowed sets of values, including zero. Every row with zero diagonal bit must vanish. All the rows with diagonal bit one agree. Symmetry therefore forces $`M=xx^\top`$ with $x$ its diagonal. Two distinct such nonzero matrices have sum of rank two, so every resulting space has dimension at most one.

There are at most $`m2^d`$ possible hidden row values. In public coordinates encode a binary vector as a polynomial of degree below $m$ and evaluate at one field element of $`\mathbb F_{2^k}`$. Choose the least positive $k$ with

```math
2^k \gt m^3 2^{2d}.
```

Each pair of distinct vectors forbids at most $`m-1`$ elements. Hence some evaluation separates all values. Try every field element, reading its $k$ output bits as the probes. An irreducible polynomial can itself be found by trial division in time polynomial in the field size. This gives a deterministic $`2^{O(d)}`$ times polynomial algorithm. No hidden support or change of basis is used to construct the list.

One can stop at the first probe sequence with every space of dimension at most one. At each terminal space check its nonzero diagonal directly on the original polar system. This remains exact even starting with a superset from a subset of four-direction tests, since every true point stays in its assigned space. The [implementation](../experiments/recovering_paired_slots_by_testing_short_lists_of_selector_values.py) splits a space into the two possible probe results and terminates individual branches as soon as they have dimension at most one. Failure to finish the short test is a refusal. Use `full=True` for all coordinate Pfaffians and the deterministic fallback.

The [Lean lemmas](../lean/HiddenSparseMomentRows.lean) prove the factorization from separation on the permitted rows and uniqueness of a nonzero matrix when a pair and its sum all factor. They assume the projection condition. The hidden support bound, field evaluation and graph reconstruction are mathematical arguments here.

## Recovering the partition from the list

Join two distinct nonzero simple selectors if their sum is also simple. All edges of this graph come from the following sets, each with zero omitted.

1. All selectors on one star of degree at least two in the six-cycle with paths. The star at $r$ has 15 points and every other such star has three.
2. A three-point set spanned by the two $`\theta`$ selectors at a degree-two endpoint.
3. A three-point set spanned by the two $G$ selectors of a two-edge color with private spares.

Indeed, in one block if two supports and their symmetric difference are all stars or subsets of stars, their union is pairwise incident and therefore in a star. Across blocks the preceding classification applies. A mixed selector only joins its two summands. To see this, each of its two local directions has a unique partner. Adding a distinct mixed selector cannot leave a permitted pair after cancellation, since that would require the same local direction at two links. Within the same pair two different types of link would leave both coefficients on each side.

These sets intersect pairwise in at most one point. Their intersection graph is triangle-free. On one block it is the graph of the cycle and paths with the leaf vertices removed. The extra sets attach only at the two corresponding stars of different blocks, and do not meet each other. Thus for every adjacent pair of selectors, the intersection of their two closed neighborhoods gives exactly their set above. This finds all sets by polynomially many comparisons.

In the intersection graph, call the 15-point sets centers. Each type 3 set has two centers as neighbors. Each type 2 set has no center neighbor and exactly two neighbors which themselves meet distinct centers, one each. These properties identify precisely the extra sets. An ordinary star is adjacent to at most one center, and if further away it cannot reach two centers by two steps through noncenters. In particular a type 2 neighbor of an ordinary star is itself two steps away from a center.

Delete only these extra **sets** from the intersection graph. The remaining components correspond one-to-one to the blocks. Each generator is still present because every graph edge meets a nonleaf. Taking spans of the selectors in each component gives the desired row spaces. The span of their polar columns recovers all their local normals, and every restricted equation depends only on these normals, including its affine part. This is exactly the input to the [receiver's local menu calculation](restoring-the-paired-slots-after-eliminating-all-label-equations.md#from-a-mixed-piece-to-a-single-choice).

### A different operation before encoding

One can raise low degrees in an **unencoded** matching instance by joining a vertex by one bridge to a fresh even clique of order four, repeating as needed. No perfect matching can use the bridge by parity of the clique. Color all added edges blue. Disjoint monochromatic cliques of order four can supply both colors in sufficient numbers, with an offset of two red edges per red clique. This preserves the general matching comparison, as does the receiver’s bipartite padding. It does not change a received set of mixed rows. The partition above works directly on those rows.

## Checks

Run the [exterior calculation](../experiments/testing_each_wedge_after_all_paired_matching_parities.py) and [signed comparison](../experiments/checking_two_position_shortcuts_on_signed_matching_slots.py) with Python 3.14 from `experiments` at `e7a40df9e`. The former uses the planted order to test the theorem. The latter supplies only the received rows to `grouping` at `30a07bb91` and calls the unchanged menu and witness routines from `a024750d7`.

* The source of the 8,745-clause comparison goes from 100 primary variables to 76. Its 90 polars give 4,005 exterior columns with kernel dimension 108. The cross projection has dimension three in both trials. Two vertex crosses have no affine product on either side or their sum. The private pair has two product sides and a nonproduct sum. Raising the upper red count to two leaves a genuine mixed product at count two. The complete triangle-red comparison at upper count two has 132 polars, kernel dimension 150 and no cross.
* In the two four-cycle tests all four endpoints and both colors give links, sometimes on the same pair. Both give four blocks of dimensions 14, 14, 18, 18. A small field evaluation test separated all 176 words of weight at most three with 11 probes and returned the 20 indicated cycle solutions.
* Both positive reprints of the five-edge example had 189,111 clauses. Twenty initial directions left 199 symmetric moments, one more than the full space. Fourteen probe bits sufficed to finish all spaces, leaving 223 nonzero selectors. Removing one spare and two endpoint links gave five blocks of rank 18, each with 57 points and 25 distinct menu labels. Both signs verified primary $47598326876209158908017$ and original word $19845877518167284947458465796$. Both 189,055-clause negative reprints had the same block structure and required one red edge where only zero or two were possible. Reusing the positive primary bits lost five clauses on each.
* The clean archive replay included original probes, both 3,144,952-row shortened checks at $`(270336,306240)`$ and $`(270336,306242)`$, heavy refusal, odd parity and 256 center patterns on 2,048 assignments. Both Lean declarations replayed with `lean +leanprover/lean4:v4.19.0 --trust=0 -DwarningAsError=true lean/HiddenSparseMomentRows.lean` and only `Quot.sound`.

The receiving owner adopted this partition for the five-edge case and retains the scalar calculation at minimum three. No claim is made for arbitrary reorderings within slots, degree-one endpoints, unrestricted exact matching in deterministic polynomial time, or either complexity-class objective.
