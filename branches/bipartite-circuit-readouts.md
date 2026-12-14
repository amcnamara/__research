# Bipartite source, disjoint cycles and cocycles

**BC-GRAPH.** Let the source alternating matrix be the adjacency matrix of a binary bipartite graph. If the binary matroid represented by its fundamental matrix is graphic or cographic, every fixed number of simultaneous binary linear readouts of an induced-even word can be prescribed deterministically in polynomial time, with a witness. This holds for disconnected graphs, loops and parallel elements of the representing matroid. The graph supporting the linkage is a graphic representation of the matroid, which can differ from the input bipartite graph.

### From an induced-even word to a graph with vertex charges

Write the off-diagonal part of the source as $B$ on $`L\times R`$, and set $`M=[I_L\mid B]`$. The word $x=(a,b)$ gives the cycle $c=(Bb,b)$ and the cocycle $d=(a,B^Ta)$. Their supports are disjoint precisely when each selected coordinate of $x$ has zero corresponding coordinate of $Ax$. These maps are bijections onto the cycle and cocycle spaces respectively. Any $k$-bit readout of $x$ is $`\ell(c)+o(d)`$ for edge labels $`\ell_e,o_e\in\mathbb F_2^k`$, obtained by supporting $`\ell`$ on $R$ and $o$ on $L$. An affine constant is absorbed into the target.

Given a graphic $M$, choose a multigraph $G$ on the same labelled edges whose cycle space equals that of $M$. This representation can be constructed from $B$ by graph realization. The identity elements become tree edges and each other column gives its fundamental tree path, with an empty path giving a loop. For cographic $M$, represent the dual via $`[B^T\mid I_R]`$ and exchange the roles of cycle and cocycle throughout. [Bixby and Wagner, *An Almost Linear-Time Algorithm for Graph Realization*](https://doi.org/10.1287/moor.13.1.99)

In a graphic representation $c$ is an even edge set. A cocycle is the cut of a vertex-spin assignment $`s_v\in\mathbb F_2`$. Disjointness says spins are constant on each connected component of the nonisolated support graph $`G[c]`$. Define the vertex charges $`g_v=\sum_{e\ni v}o_e`$, counting loop ends twice. The requested value is therefore
```math
       \sum_{e\in c}\ell_e+\sum_v s_vg_v.
```

### Bounded witness topology

Fix any feasible witness. Keeping its spins, replace its even edge set by a smallest even subset with the same edge-label sum. On the cycle space of the resulting support the edge-label map is injective, since a nonzero kernel word could be removed. Thus its cycle rank $h$ is at most $k$. If the support is nonempty, let $t$ be its number of nonisolated components. Every degree is positive and even. The number of vertices of degree at least four is at most $h-t$ by summing $`(\deg v-2)/2`$. Mark those vertices, together with one anchor on each component that is a single cycle. Suppressing unmarked degree-two vertices gives a multigraph template with $`a\le h`$ marked vertices and $`q=h+a-t\le 2h`$ strands. Loops and parallel strands are allowed. In particular, each component now contains a marked vertex. Empty support gets the empty template.

Keep the component spins. Among positive-spin vertices outside the support choose a smallest subset with their same total charge. Its charges are independent, so this set of free vertices has size at most $k$. Every remaining off-support spin can be set to zero.

### Realization by a labelled linkage

Enumerate the finite templates, their component spins, the injective images of their marked vertices in $G$, and a set of at most $k$ free original vertices disjoint from these images. Replace each edge of $G$ by a three-edge path with two private new vertices, including a triangle for a loop. Put its edge label on the middle edge and zero on both end edges. Give new vertices zero charge. This produces a simple host. Every even edge set of the new host uses either all or none of a replacement path, and every template above has a realization whose marks are original vertices.

At each incident template halfedge guess one host neighbor of the image of the corresponding mark. Require all $2q$ such ports distinct. The actual strands have distinct ports even when a strand comes from a single loop, by the two private subdivision vertices. Delete the marked and free vertices. A realization of the guessed strands now consists of pairwise vertex-disjoint paths joining the prescribed pairs of ports. Conversely, adding the two guessed end edges to each of these paths gives an even subgraph with exactly the template incidence pattern. Each path is simple. No interior vertex of one strand can serve on another. When $q=0$ evaluate the free charges directly.

To compute the output of a realizing linkage use the edge labels
```math
  uv\longmapsto (\ell_{uv},\widehat g_u+\widehat g_v)
       \quad\text{in } (\mathbb Z/2)^k\times(\mathbb Z/4)^k ,
```
where the hats lift each bit to zero or one separately. Over a residual path from $p$ to $p'$, the second coordinate is
```math
  \widehat g_p+\widehat g_{p'}+
         2\sum_{v\text{ internal}}\widehat g_v\pmod4 .
```
Both port charges are zero. Dividing its even coordinates by two in $`\{0,2\}\to\mathbb F_2`$ gives the parity of all interior charges. The first coordinate is the entire strand's edge sum since its end edges have zero label. Guess an exact pair of group values for each path. Accumulate the first coordinate for every path, the decoded second coordinate for paths on components of spin one, and each free or positive-spin marked vertex's charge once. Retain tuples producing the target. Exact path labels require forbidding at most three elements in each coordinate. Liu and Yoo's Theorem 1.3 finds such a linkage deterministically in $`O(|V|^8+|E|)`$ for fixed numbers of paths, coordinates and forbidden values. The theorem uses unoriented sums, as required by the mod-four calculation. [Liu and Yoo, *Disjoint Paths Problem with Group-Expressable Constraints*, STOC 2025](https://people.tamu.edu/~yyoo/stoc25.pdf)

A successful linkage yields $c$ by projecting its even support, spins by declaring the realized positive components and the free vertices positive, and the original word via $`a=d_L,b=c_R`$ (with roles restored after duality). The normalization proves completeness. There are at most $`2^{O(k^2)}`$ group tuples per template and $`(|V|+|E|)^{O(k)}`$ branch, port and free-vertex guesses. Together these give polynomial time for every fixed $k$. The proof does not assume a rank-width bound. Indeed the bipartite fundamental graph has cut-rank across $X,Y$ equal to
```math
  \mathop{\mathrm{rank}}\nolimits B[X_L,Y_R]+\mathop{\mathrm{rank}}\nolimits B[Y_L,X_R]
       =r_M(X)+r_M(Y)-r_M(E).
```
The equality follows by eliminating the identity columns on each side. Thus the graphic class includes the fundamental graphs of graphic matroids of unbounded branch-width.

### A nonregular extension with bounded exceptional columns

**BC-HYPER.** Suppose a binary column representation is given in vertex-incidence form with all but $j$ elements ordinary graph edges. Each exceptional column is a subset $`D_e`$ of the vertex rows. Suppose $`|D_e|\le b`$. For fixed $k,j,b$, prescribing $k$ binary readouts of disjoint cycles and cocycles has a deterministic polynomial-time witness algorithm. The same is true given such a representation of the dual. This includes a nonregular example already for $j=1,b=4$. The six ordinary edges of $`K_4`$ give all six weight-two words on four vertex rows. Adding the all-four column gives the seven nonzero words of the even-weight space of rank three, hence $`F_7`$. More generally the ordinary graph may contain a large highly connected graph.

Prove the assertion by guessing the subset $J$ of exceptional elements selected in the cycle. The odd-degree vertices of the ordinary edge set must be precisely $`T=\mathop{\triangle}_{e\in J}D_e`$. Its cycle-side output already has the known constant $`\sum_{e\in J}\ell_e`$. The exceptional cocycle bit on $e$ is the spin parity on $`D_e`$, so its contribution to the output is incorporated by adding $`o_e`$ to every vertex charge on $`D_e`$. For each $`e\in J`$ add one further vertex-charge coordinate testing that its spin parity vanishes. Disjointness on ordinary edges still says the spins are constant along every chosen edge. Thus it suffices to handle ordinary edge sets with a prescribed odd-degree set, including the case where some $`D_e`$ have odd size. Infeasibility of a boundary in some graph component is automatically detected and can also be checked first.

At fixed spins take a smallest subset of the ordinary edge support with the prescribed boundary and the same edge readout. Removing a supported even edge set of edge-label zero would preserve every constraint. Its cycle rank therefore satisfies $`h\le k`$. Let $t$ be its number of nonisolated components and $`\lambda`$ its number of leaves. Then $`\lambda\le |T|`$ and
```math
 \sum_{\deg v\ge3}(\deg v-2)=2h-2t+\lambda.
```
Mark every vertex whose positive degree differs from two, and add one mark to each pure cycle component. The number $a$ of marks is at most $`2h+2|T|`$, and the number of strands $h+a-t$ is at most $`3h+2|T|`$. All odd-degree vertices are marked. Extend the earlier template enumeration to these potentially odd templates, mapping their odd-degree vertices bijectively to the specified $T$ and assigning every other mark outside $T$. Normalize the free positive vertices using their augmented charges, leaving at most $k+j$ free vertices. The same three-edge subdivision and labelled linkage now find a witness. Its edge labels require $k$ binary coordinates and its vertex charges at most $k+j$ mod-four coordinates. The enumeration uses $`|T|\le jb`$; for any single guessed $J$ the only support-size parameter needed is $`|\mathop{\triangle}_{e\in J}D_e|`$. This result assumes the indicated representation is supplied.

### Affine graph/cut cosets with localized sign obstructions

**BC-SIGNED.** Suppose the edge vector on the cycle side of a graphic representation ranges over the $T$-joins for a specified vertex set $T$. The other edge vector ranges over $`\sigma+\delta s`$ for an arbitrary supplied sign vector $`\sigma`$. The two supports must be disjoint. Let $`g_v=\sum_{e\ni v}o_e`$ be the resulting vertex readout charges. Suppose a set $Z$ of $f$ vertices has the following property: in each connected component of $G-Z$, either every vertex charge is zero or the sign vector is a cut on that component. For fixed $`k,|T|,f`$ there is a deterministic polynomial-time witness algorithm. Such a $Z$ can itself be found by enumeration and linear equations. This includes a bounded frustration vertex set for $`\sigma`$, as well as a bounded set carrying all nonzero charges for arbitrary $`\sigma`$.

Indeed on each component with charges, switch the spins by a fixed vertex function to make the residual sign zero. Extend that function arbitrarily elsewhere and replace $`\sigma`$ by the switched sign. This is a change of coordinates preserving $`\sigma+\delta s`$. The total cut-side readout is now the constant $`\sum_{e:\sigma_e=1}o_e`$ plus the sum of positive vertex charges. On every selected edge $uv$ the spin relation is $`s_u+s_v=\sigma_{uv}`$. At fixed original spins a smallest edge subset with the right boundary and the same edge output again has cycle rank at most $k$. Its marks and strands obey the bounds of BC-HYPER, increased by at most $f$ each after marking all vertices in $Z$ visited by that support. Off-support positive vertices still have a charge basis of size at most $k$.

Guess marks, their spins, their distinct ports and the free positive vertices. Delete all unused $Z$ vertices as well as the marks and free vertices after choosing ports. In the three-edge subdivision assign each original sign to one end edge if its original edge meets $Z$, choosing an end in $Z$. Assign every other sign to the middle edge. On a strand the two forced end edges now determine the spins required at its two ports. A residual path with ends in a charge-bearing component of $G-Z$ has only zero signs, so require equal port spins and use the mod-four charge sum precisely when this common spin is one. In a component of $G-Z$ with no charges, the entire internal charge contribution vanishes and the sole compatibility test is the sum modulo two of the signs on the path against the difference of its port spins. More formally classify each component of the residual subdivided host by its surviving original vertices. It has no residual sign when such vertices belong to a charge-bearing component, and has no vertex charge when they belong to a charge-free component or when there are no surviving original vertices. This also covers strands adjacent to two vertices of $Z$. The port classes and required endpoint spins are known before calling the linkage theorem. Add one binary edge coordinate for the signs and retain the original edge and mod-four charge coordinates. Their exact prescribed values can all be enumerated. On the resulting paths recover spins by propagation and reconstruct the signed cut.

The simultaneous unrestricted transport rule along a path has an order-sensitive part. Tracking the current spin $s$ and a single accumulated readout bit $z$, crossing a sign gives $T(s,z)=(s+1,z)$ while visiting a charged vertex gives $Q(s,z)=(s,z+s)$. These involutions do not commute and their product has order four. Thus a fixed assignment of abelian increments to the two event types cannot implement transport along arbitrary signed, charged paths. This observation concerns eventwise encodings, and does not exclude different graph algorithms.

A stronger obstruction allows arbitrary graph-specific labels on the individual edges. Concatenate $2m$ binary diamonds, alternating a sign diamond and a charge diamond. In sign diamond $i$ the upper route toggles the spin and the lower does not. In charge diamond $i$ the upper route has a charged internal vertex and the lower does not. All other events are zero. To realize the vertex charges as cut labels, place a compensating charge at an unused pendant vertex when necessary. Every even charge pattern on a connected graph is a binary edge boundary. Starting with spin zero, the route choices $`x_i,y_i`$ give the bit
```math
             z(x,y)=\sum_{j=1}^m y_j\sum_{i\le j}x_i .
```
For arbitrary fixed labels in an abelian group $`\Gamma`$, the label of the entire path separates as $g(x)+h(y)$ because the paths through individual diamonds are chosen independently. For distinct $x$ the profiles $`z(x,\cdot)`$ are distinct by invertibility of the prefix-sum map. Even among the $`2^{m-1}`$ values of $x$ with final spin zero they are all distinct. Therefore any test computing this bit from the sum of edge labels needs $`|\Gamma|\ge2^{m-1}`$, regardless of the predicate on the final sum. This rules out applying a bounded number of fixed finite abelian edge labels directly to general signed and charged paths, including assignments depending on the entire host graph.

### A closure formulation for arbitrary binary matroids

**BC-ROOT.** A useful equivalent query for a general full-row-rank binary $M$ fixes the two outputs separately to $u$ (cycle) and $v$ (cocycle). Enumerating $u+v$ equal to the target costs $2^k$. If either prescribed side is zero, take its word zero and solve the other side by linear algebra. Otherwise change output coordinates on the cocycle side so $`v=e_1`$. With $`m_e`$ the original columns, set
```math
 b_e=(m_e,\ell_e),\quad r_i=\sum_e(o_e)_i m_e,\quad
 p=(0,u),\quad q=(r_1,0),\quad
 W=(0\oplus\mathbb F_2^k)+\langle (r_j,0): j>1\rangle .
```
A solution exists if and only if some subset $X$ of ordinary elements satisfies
```math
       p\in\langle b_e:e\in X\rangle,\qquad
       q\notin W+\langle b_e:e\in X\rangle .
```
For a solution use the cycle support as $X$ and its disjoint cocycle's functional, extended by zero on the bottom coordinates, to separate $q$. Conversely the first containment selects a cycle of label $u$ within $X$. Separation yields a functional annihilating the bottom coordinates and all $`m_e`$ for $`e\in X`$, whose values on the $`r_i`$ give the desired cocycle output. This is a fixed-terminal minor query: contract a basis of the chosen span and delete unused ordinary elements. Then $p$ is a loop and $q$ lies outside the span of the images of the distinguished generators of $W$.

When each side's readout has effective rank one, use one output coordinate on each side so $`W=\langle p\rangle`$. The ordinary columns span their lifted ambient space because the cycle readout is surjective. From a feasible $X$ extend its span to a hyperplane spanned by ordinary columns still omitting $q$, greedily completing a basis modulo $q$. In particular it contains $p$. Conversely such a hyperplane gives a feasible $X$. Write $D$ for an ordinary basis of the hyperplane. Over the binary field the desired conditions are equivalent to both $`[D,q]`$ and $`[D,p+q]`$ being bases: their determinants are equal and nonzero precisely when $`[D,p]`$ has determinant zero and $`[D,q]`$ is nonsingular. Thus one deterministic ordinary matroid-intersection test after contracting $q$ in one representation and $p+q$ in the other decides this special case. If either vector to be contracted vanishes there is no such common basis, and it is rejected directly.

### Finite verification

The deterministic checker compared complete attainable output sets to the bounded-topology model on 459 labelled multigraph/readout instances with one to three bits. It enumerated 18,036 even supports, retained 6,567 within the rank bound, and checked 12,075 subdivided strands including the mod-four charge recovery. It also compared the arbitrary binary rooted-closure condition with direct disjoint cycle/cocycle enumeration on 978 prescribed output pairs. A further 273 hypergraph/readout instances, including the displayed Fano representation, agreed on all attainable outputs. They exercised 1,088 retained ordinary supports with nonzero prescribed boundary. Direct signed-spin search also agreed with the normalized strand calculation on 200 signed graph instances with a separator and prescribed boundary. The finite check uses exhaustive support enumeration and tests the reduction independently of the external linkage implementation. [Checker](../experiments/bipartite_circuit_readouts.py)
