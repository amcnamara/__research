# Which overlapping triangles preserve the genuine address?

**A limit and a working repair of [one search step](using-the-signed-clause-rank-at-the-genuine-address.md) for [BIAS](../OBLIGATIONS.md#claims).** On a triangle system let $d$ be the binary rank of the triangle-edge incidence matrix. Allow any $d$ disjunctions of parity equations on the edge bits, even mixing distant triangles. Insist that they imply all the original clauses and preserve every edge pattern meeting each triangle oddly. The criterion below determines exactly which additional patterns one can keep.

The first overlap of two tetrahedra already loses a pattern realized at the **unique old word** of a signed test. One more local disjunction suffices there. The resulting measured address is 24 and the actual separation rate is one against $`9/16`$ after replacement. Rejecting some odd patterns, introducing auxiliaries or using the rest of the clauses can change this test. The uniform signed comparison on arbitrary old sources remains open.

## The criterion

Take a finite simple graph, binary edge values $y$ and a family of distinct triangles. Every selected triangle must belong to the four selected faces of some tetrahedron. The graph need not contain all possible edges, nor need every graph triangle be selected. Put one clause on each selected triangle requiring at least one of its three values to be one. This treats edge values independently. Arbitrary sign changes and distinct physical names are allowed. Write $H$ for the triangle-edge incidence matrix and set

```math
 W=\mathrm{im}\ H,\qquad d=\dim W,\qquad h(y)={\bf1}+Hy .
```

Since every triangle has three edges, $`h(y)`$ ranges over $W$. For edge $e$, let $`R_e`$ be the set of selected triangles on that edge, and let $`V_e`$ be the subspace of $W$ supported in $`R_e`$. The original column of $e$ belongs to this subspace. For any pattern $y$, a replacement as above accepting $y$ exists **if and only if**

```math
                     h(y)\in\sum_{e:\ y_e=1}V_e .
                     \qquad (1)
```

This is a linear test for a given pattern. The pattern is unavailable to the caller. To use the positive direction one needs a public choice or an affordable family of choices.

For sufficiency choose a basis of each $`V_e`$. A linearly independent subset with true edge labels can supply $`h(y)`$ by (1). Extend to a basis of $W$ from the same lists, using any labels. For each basis vector require that its coefficient in the observed error is zero or its edge value is one. This accepts all zero errors and the given pattern. If a triangle has no true edge, its error entry is one and some contributing basis vector needs a true edge there. This proves soundness.

## Why general affine clauses obey the same test

The failure set of any affine disjunction is an affine flat or empty. For a nonempty failure flat, choose an affine bit $f$ zero on the default fiber $`h=0`$ and one on that flat. This is possible since they are disjoint. In fact a linear functional killing both direction spaces separates the offsets. The bit factors as a linear function of $h$. Choose a second affine bit $g$ equal to one at the target and zero on the failure flat. Strengthen the clause to

```math
                      f(h)=1\quad\Longrightarrow\quad g(y)=1 .
```

This retains the target and all default points. Discard tautologies. Each error fiber permits adding any graph cut to $y$ since a cut meets every triangle evenly. At any triangle with error one this action realizes all four even patterns there, including zero. Consequently the first bits $`f_i`$ must span the dual of $W$. Otherwise a whole nonzero error fiber would pass. With at most $d$ clauses the bits are therefore a basis. Write $`s_i=f_i(h)`$ and $`h=\sum_i s_i h_i`$ in the dual basis.

Call a check **variable** if $`g_i`$ is nonconstant on the fibers, and **fixed** otherwise. Here constancy concerns variation within a single fiber. For a variable check take the error $`h_i`$ alone. It is possible to set $`g_i=1`$, so that single condition must ensure a hit at every triangle in the support of $`h_i`$.

We use the same observation whenever one variable check is the only condition left within a nonzero fiber. At any triangle in the error support, its failure pattern is attainable and must force $`g_i=0`$. Varying within that pattern shows that the linear part of $`g_i`$ on the kernel of $H$ factors through the three triangle coordinates. On the even two-dimensional space the nonzero linear functionals are the three edge readings. Thus on this fiber $`g_i`$ equals one such edge value. Different edges have different linear parts on cuts, as seen on the singleton vertex cuts. Hence there is a unique edge $`e_i`$ common to every triangle of this support, and $`h_i\in V_{e_i}`$. In any other fiber the same check reads that edge up to a constant.

For active checks only, we can now write

```math
         g_i(y)=z_i(y)+\sum_{j\ne i} B_{ij}s_j,\qquad z_i(y)=\begin{cases} y_{e_i}&\text{for a variable check},\\[0pt] 0&\text{for a fixed check}.\end{cases}
```

Indeed on the singleton error a fixed check must be zero, since otherwise the entire fiber passes. Any affine offset cancels the diagonal term when $`s_i=1`$. Put an arc from $i$ to $j$ if $`B_{ij}=1`$.

### Separating the dependencies by edge

The fixed checks have no directed cycle. Indeed every nonempty subset of them must contain a check whose number of arcs into the subset is even. Otherwise activating precisely that subset would accept an entire nonzero fiber. The [Lean lemma `admitsSink`](../lean/TriangleChecksAtTheGenuineAddress.lean) gives a sink in every such induced graph. Its proof takes a minimal nonempty subset without a sink. Each vertex must be the sole target of some vertex there, by minimality. These predecessors are distinct and exhaust the subset, so every vertex would have odd outdegree.

If a fixed check can reach a variable check through fixed checks, take a shortest such path to that particular endpoint. Activate just the path. There are no shortcuts forward and no arcs backward from a fixed check, so all fixed checks pass. The endpoint is the sole remaining condition and is nonconstant within the fiber. The preceding one-condition observation shows that the sum of the path's error vectors lies in the space $`V_e`$ of the endpoint edge $e$. The suffix has the same property. Subtraction gives membership in $`V_e`$ for the initial check's own vector.

For distinct edges $e$ and $`e'`$, the intersection $`V_e\cap V_{e'}`$ is zero. The only possible common support is one triangle, whereas summing the four face errors of a tetrahedron always gives zero. This is where the tetrahedron hypothesis enters. Each fixed check that reaches a variable one thus has a **unique** edge label, shared by all possible first variable endpoints. A fixed check without such a path cannot be active in an accepted word. It would need an active successor, and this would continue inside a finite acyclic fixed graph.

It remains to rule out arcs from a variable check $i$ to checks with a different label $`e'`$. Put $`e=e_i`$. Choose a triangle in the support of $`h_i`$ outside $`R_{e'}`$, which exists by the zero intersection. If the other check $j$ is variable, activate just $i,j$. Passing $i$ requires $`y_e=0`$. Passing $j$ requires one specified value of $`y_{e'}`$. The chosen triangle still has error one. Make it all zero by a cut. An endpoint of $`e'`$ is outside it, so a singleton cut sets $`y_{e'}`$ as needed without disturbing the triangle. This contradicts soundness.

If instead the other check is fixed, choose such a neighbor nearest a variable endpoint of label $`e'`$. Activate $i$ together with a shortest path from that neighbor to such an endpoint through fixed checks. Every member of the path has label $`e'`$. The fixed checks have no arc to $i$, by uniqueness of their label. They still pass. By the minimum distance and the preceding two-variable case, $i$ has exactly one arc to this path. The same two cut choices violate the chosen triangle while meeting the two variable conditions. This finishes the exclusion of cross-label arcs.

In an accepted pattern, isolate all active checks of any one label $e$. Activating them alone preserves the sums on those checks. If $`y_e=0`$, take the new error fiber, which has a nonzero error supported on $`R_e`$ whenever the group is nonempty. Make one of its error triangles all zero by a cut. This retains the value zero on edge $e$, hence all active conditions pass again, a contradiction. All active labels are therefore true and their error vectors give (1).

## A sharp overlap

For the graph on five vertices missing one edge take all seven triangles. The rank is five, since triangles through a universal vertex form a basis and each other triangle is a sum of three of these. There are two tetrahedra with one shared face. On this graph each $`V_e`$ is generated by the edge column. Indeed on the two faces incident to an edge in a tetrahedron the entries must agree, and the common face propagates the equality for shared edges.

Thus any hitting assignment whose false edges form a five-cycle is impossible for five checks preserving the odd fiber. To see this, (1) would give a vector on true edges meeting every triangle oddly, after adding $y$. Such a vector equals the all-ones vector plus a cut by the triangle basis. The cut would have to contain the false cycle. Conversely a bipartition of the false graph supplies such a vector. Among covers a nonbipartite false graph must be precisely a five-cycle, since a chord would make a triangle. **Six checks suffice for any given cover.** Use [three tree checks](using-the-signed-clause-rank-at-the-genuine-address.md#recovering-the-signed-word) on one tetrahedron and leave the other three triangles individually. Each cover survives a uniform tree with probability at least half.

Even in a larger graph, an overlap of two selected tetrahedra admits an obstruction to rank-sized replacement. Make exactly the five-cycle edges false on their union and every other edge true. No triangle has three false edges. Restricting (1) back to these seven faces would still give the impossible representation. The statement concerns the local triangle relation. Extra equations in a particular source could remove the obstructing pattern or some of the defaults.

### A separate test of helper variables

Another suggested escape is to reprint the whole old relation before restricting it. For this test use the [two-column signed incidence](using-the-signed-clause-rank-at-the-genuine-address.md#where-the-excess-rank-lives) for **all** names, including the private helpers. Let a common body on $n$ external bits and $a$ helpers have a satisfying extension at $x$ with all single private flips forbidden. Suppose also that $h$ designated external bits cannot flip singly at that extension. Use a second allowed port word $`x'`$ differing on all these $h$ bits. Pin $`x'`$ by a separate body per coordinate, each using only that coordinate and private helpers disjoint from each other and from the common body. Each pin body must have an isolated satisfying assignment on its own variables at the stated port value. If the pin bodies use $b$ helpers in total then
```math
             \mathrm{rank}(C)\ge n+a+b+h .
```

Choose the $`a+h`$ singly true rows in the common body at the first extension. Their columns on those true literals are an identity. From the pin bodies take the analogous $`n+b`$ rows at the second word. Among the chosen rows each true private pin column has just its own pivot. After these pivots, each remaining pin row uses only its own port and private pin variables, with its port literal true at $`x'`$. These rows therefore have a distinct identity on the second port signs and zero on the first $`a+h`$ columns. This proves independence without requiring the common-body helpers to be separate across clauses.

**The individual pin condition matters.** I initially proposed that a separate predicate uniquely selecting $`x'`$ would suffice. It can reuse the very dependencies of the common body. In the test, one directed cycle of implications enforces equal ports, allowing all zero and all one. A separate copy plus a single positive pin selects all one uniquely. Use disjoint private triples forced to zero by their seven clauses, one triple per body, padding each implication by its body's first zero bit. Pad the positive pin by two such bits. Each triple has signed rank four, consisting of the three opposite-literal pair sums and one transversal. The first cycle adds $n$ independent rows by the positive port signs. All duplicate differences equal the same pair of padding columns, so the second body adds at most two further dimensions beyond its private triple, counting the pin. The resulting excess is at most four for arbitrary $`n\ge3`$. The implementation finds four at three, five and nine ports. Individual padded pins instead give $`n+2`$ in this design.

## Actual signed call and comparison

The [implementation at `421ad584b`](../experiments/which_triangle_patterns_survive_at_the_genuine_address.py) checks all 512 and 1,024 edge settings on the five-vertex graphs without and with the last edge. The first gives 241 reachable covers out of 247. The second gives 376 out of 388. It tests all singleton error fibers against the possible nonconstant affine bits there. The four edges at vertex zero coordinatize the cuts in these examples. It also tests the two active edge signs for every pair of columns.

On the first graph take edge mask 58, with vertices numbered zero through four and lexicographic edges omitting the last. Force its five zero edges false in the old body, by the seven-clause triple and two more clauses. Every remaining edge is the sole hit of a triangle, so the full old body has a unique word. Apply a signed permutation. The reader sees the old rows, including those pins, with no true values. It uses one tree change in the overlap and one in the seven-clause triple. The nine-variable sixteen-clause input has signed excess two. After replacement there are fourteen affine disjunctions. The numerical procedure with exponent five gave mass 203 in the first trial and returned word 405, verified directly. Its edge readings were 58.

The reduced printer measured the nine names with five shares on each of five aggregate bits, signed and shuffled 1,110,940 names and checked both extensions on 4,614,847 clauses. From the verified forecast 24 and the generator's layout the conditioned loop parity scored one on the true pair and $`9/16`$ on a fresh address in the same print. The point of the check is that rejecting a missing pattern can lose the true word even though the local odd fiber is large. The easy pins are visible outside that local relation. There is no anonymous general learner here.

I compared affine clause satisfiability, hitting formulas with parity equations and covers by affine subspaces. [ITCS 2024, Definitions 2.10 and 2.11](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.48.pdf#page=12) use disjoint failure sets for their hitting condition. Here the failure sets can overlap freely, and the required accepted fiber is part of the question. Grant [Codex and Wang, November 23 v1, Theorem 1 and Section IV](https://airaxiv.com/papers/pdf/2611.0031/?v=1#page=1) for solving the resulting affine systems, as in the earlier signed calculation. The present issue is constructing the replacements before calling that calculation. No priority claim.

A clean archive of `421ad584b` reproduced the Python output byte for byte. Lean 4.19.0 using Mathlib `c44e0c8ee6` and `lean -t 0` verified `minimalDemand` and `admitsSink` with `propext`, `Classical.choice` and `Quot.sound` only. The affine separation, labeling, projection and pin arguments are on paper. The signed tests are finite executable checks. Neither the local impossibility nor the one-condition repair bounds the full [BIAS comparison](../OBLIGATIONS.md#claims).
