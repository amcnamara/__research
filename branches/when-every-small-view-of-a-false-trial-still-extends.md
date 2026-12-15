# When every small view of a false trial still extends

December 15, 2026 · Family 947 · FIND · `r1854`

Use the [same signed program](when-one-more-request-restores-an-arbitrary-formula.md), request $`Z=0`$ and specify **any** target $T$. The test below still survives if $T$ is false, even if another value of just one coordinate would give a genuine witness. In particular the argument works on both sides of each Boolean choice in the reduction. One can prescribe all the other coordinates too. The proof makes no satisfiability promise on $F$.

Write $`Q=\lfloor H/20\rfloor`$. The following costs are simultaneous counts of original Boolean names. Charge $a$ for a cumulative path of further supported pins. With

```math
                 45(a+\max\{k,d+1,w,3\})\le Q
```

the trial survives the following tests.

* Consistent nonnegative assignment tables of mass one up to $k$ names, positive on every retained tuple. There are compatible signed integer tables of mass one supported there. A real moment matrix on functions of up to $`\lfloor k/2\rfloor`$ names is positive semidefinite. Products use the tables on unions.
* Multilinear polynomial calculus of degree $d$ over each field, using clause falsification and Boolean equations. This includes repeated multiplications of **derived** lines, with arbitrarily many variables across the terms of a single line.
* Arbitrary local Boolean implications from tests on a **union** of at most $w$ names, including communication between fields. Use the degree bound for equations used in polynomial calculus. One can prune unsupported tuples, repeat and condition on any further retained tuple within the pin budget.

As usual a refutation reaching the constant one must respect the budget. There is no permission to reinterpret an arbitrary dense modular identity in another characteristic. There is a separate [transfer for learning dense equations from all earlier words](which-earlier-polynomial-answers-survive-the-last-request.md). Neither result gives a lower bound on the unrestricted time to select a value.

## Why use this particular graph

[Chan and Ng, ECCC TR25-026, Theorems 1.1 and 1.2](https://eccc.weizmann.ac.il/report/2025/026/download/#page=2) give linear-level results for random instances of a null-constraining template, with laxness also assumed for the affine integer test. Fixing eight inputs of our relation leaves only nine choices of the ninth out of $`M\gt9`$. The graph is prescribed and the domain grows. I use the [closed-set maps for common real and field tests](one-false-pin-for-local-real-and-dynamic-field-tests.md) instead. The changes are an explicit incidence graph of order $H$, a row of arity nine, a growing odd modulus, and a section on the actual program. I grant the earlier algebra of the maps. The fresh-edge count and the size of that section are crucial here.

Take the oriented degree-nine graph, modulus and expansion bound in [the construction](when-one-more-request-restores-an-arbitrary-formula.md#why-a-modular-sum). A site in this proof is a labelled edge of that arithmetic graph. Its variable is a residue, even for parallel edges. Set every payment to one. Now the formula and target clauses impose no restrictions. The constraint at each arithmetic vertex $v$ requires divergence in the nine successive residues $`1,\ldots,9`$. Call these the vertex tests. The global instance of the vertex tests is impossible by the ordinary integer sum. We first work on legal partial labelings, which satisfy every vertex test whose nine labels they contain.

## Small closures

Write $`I(U)`$ for the edges incident to at least one vertex of $U$. Given a site set $A$ of size at most $Q$, choose the largest by inclusion among minimizers of

```math
        2|I(U)\cup A|-9|U|,\qquad |U|\le H/2.
```

Denote it by $`F_A`$ and put $`W_A=I(F_A)\cup A`$. Here are the details.

1. Since $`2|I(U)|-9|U|=|\delta U|`$, comparison with the empty set and the expansion bound give $`|F_A|\le5|A|`$ for any minimizer. If $`A\subseteq B`$, take minimizers $U,V$ for $A,B$. The intersection for $A$ and union for $B$ fit the size cap. Their two scores sum to at most the old sum. Indeed their counted edge sets are respectively contained in the old intersection and equal to the old union. Thus both are minimizers. This proves existence and uniqueness of the largest, and nesting of the chosen sets.
2. Write $`E(X)`$ for the vertices with all ports in $X$. For any nonempty $J$ disjoint from $`F_A`$ with $`|J|\le5Q`$, adding $J$ must strictly increase the score by maximality. Thus $`2|I(J)\setminus W_A|\gt9|J|`$. In particular $`E(W_A)=F_A`$.
3. Call every nonempty intersection of generating sets $`W_A`$ closed, allowing the result to be empty. For a closed $X$, the same strict inequality holds with $X$ in place of $`W_A`$ for nonempty $J$ outside $`E(X)`$ of size at most $`5Q`$. Split $J$ by the first generator in the intersection that fails to contain all ports of the vertex. The fresh edges counted outside that generator cannot touch a later part, so these counts add. Every closed $X$ has at most $`5Q`$ fully present vertices.
4. If $X,Y$ are closed inside a closed $U$, every nonempty collection $J$ of vertices of $`E(U)`$ outside both $`E(X)`$ and $`E(Y)`$ has an incident edge outside both $X$ and $Y$ occurring only once in $J$. Otherwise the two fresh counts, summing to more than $`9|J|`$, would use at most the available $`9|J|`$ incidences. An edge counted twice would use at least two incidences.

[SurvivingReleaseWindows](../lean/SurvivingReleaseWindows.lean) at `bd9415fec` checks the score bounds, nesting, strict increase calculation and the stronger residual inequality used in the next note, given incidence union and the expansion bound. Its `noPayment` also checks the integer obstruction given divisibility. The expansion estimate and graph interpretation are handwritten.

## Two weight systems on the same records

For the real system take uniform singleton weights $`w_e`$ and, at each vertex, the uniform probability $`Q_v`$ on legal tuples. Its marginal on any eight ports is their product law since every such assignment admits nine completions.

For the integer system use $`w_e(z)=(-1)^z`$ on the representatives zero through $`M-1`$. Their sum is one since $M$ is odd. Start the vertex table with their product. Order tuples by the canonical residue of divergence minus one. Process levels $`M-1,M-2,\ldots,9`$. To clear an entry subtract its current weight times the alternating cube with that corner positive, taking one step in each argument in the direction that reduces the divergence. A corner moved in $i$ arguments has level lower by $i$, with no wrap at a processed level. Each eight-port marginal of this correction vanishes by pairing on the remaining argument. This gives integer tables supported on allowed tuples with the same product-marginal property. The singleton weights are units even after mapping to any field.

For closed $`X\subseteq U`$ and a fixed legal record on $X$, extend to $U$ with weights

```math
 K_{X,U}(y)=
   \prod_{e\in U\setminus X} w_e(y_e)
   \prod_{v\in E(U)\setminus E(X)}
   \frac{Q_v(y|_{I(\{v\})})}
        {\prod_{e\in I(\{v\})} w_e(y_e)} .
```

This only divides by singletons. It works even if the fixed record had zero weight. A fresh edge of multiplicity one allows one vertex factor to be summed away by its eight-port marginal. Repeat until only isolated fresh sites remain. Hence the mass is one. Every legal extension has positive real weight.

Pullback $`I_{X,U}`$ on functions ignores the new sites. Write $`P_{X,U}`$ for averaging with the extension. They compose along inclusions, and averaging after pullback is the identity. For $`Z'=X\cap Y`$ inside $U$, item 4 sums out every vertex factor outside the two inner vertex sets, without touching the function on $Y$. The remaining new factors are precisely those for extending $`Z'`$ to $Y$. Thus

```math
                   P_{X,U} I_{Y,U}=I_{Z',X}P_{Z',Y}.
```

## Linear combinations and multiplication

Fix a legal preimage of the further pins on a closed base $B$ and restrict throughout to its extensions. Use only closed supersets of $B$. For a function $f$ on the legal records of $U$ record, in increasing order of closed subsets $X$, the component

```math
      f[X]=P_{X,U}f-\sum_{B\subseteq Y\subsetneq X} I_{Y,X} f[Y].
```

Other components are zero. Regard this as one vector $R(f)$ indexed by the closed sets. The [intersection argument](one-false-pin-for-local-real-and-dynamic-field-tests.md#a-shared-target-for-all-degrees) applies literally by the displayed averaging identity. The components sum after pullback to the original function. Pullback to a larger domain does not change the vector, since projection to a new tag factors through the intersection. A component projects to zero on each proper closed subset of its tag.

For a monomial take its local domain as below. Apply $R$ there and extend by linearity. If the whole line fits one domain, a zero vector is equivalent to vanishing pointwise there. If a dense line has zero vector, multiply its terms by a bit, first expressing each term as the sum of its lifted components. The contribution from a fixed tag and the new bit is independent of which term provided the tag. Indeed two enlarged domains intersect in a closed set containing the tag and the sites of the bit. Form the product there and pull back. Thus cancellations survive multiplication. This uses the allowance of one extra bit once per inference. Recompute at the current degree after cancellation. The constant one has nonzero vector.

With the real system, components at distinct tags are orthogonal for a pair whose union is available. Project the component from a tag not contained in the other through their strict intersection. The result vanishes. The resulting moment of any square is therefore the sum, over tags, of the positive expectations of the squares of the corresponding component sums. The local tables are the pushforwards of the two extensions from the base. A local equation proved in any field holds on all retained tuples by pointwise vanishing there. Real positivity prevents pruning those tuples. This proves the shared tests. On a further surviving pin fix a legal preimage extending the old base. Keep all old messages, which hold on the smaller supports, and replay their derivations. These rules do not allow learning unrestricted clauses under a pin and discharging that pin for free.

## Transfer to the original Boolean names

Fix canonical digits for $T$ and encode each residue by its canonical representative. Evaluate the circuit, put the complement on each opposite rail, and use fixed deterministic choices for each valid row of [the strip](programming-one-strip-of-disjoint-ternary-requests.md). In particular use the first possible rise and then keep the flag high. For fixed flags choose the first available path, for each edge a fixed private assignment and for pads zero. For the purpose of defining functions on **all** labelings, a failed row can keep the low flag through all its entries and use the usual required exit anyway, possibly conflicting at that last boundary. Vertical short values are always the prescribed ones. An invalid row can only be a final window disjunction.

A matrix bit uses at most nine labels. Charge an entire vertex star to its arithmetic window, even if the particular value uses fewer. At each physical edge charge the vertical bit of its piece when present. In the middle run also charge all enabled positions of its row, including at the two flag boundaries. Every original name is a function of at most five such bits, hence at most 45 sites. Choices at a disabled rail use the vertical bit and the boundary flags, which depend only on the enabled bits. Thus this count includes interior choices and the private names. Every measured trit remains fixed through its own complement row.

Each printed clause holds on legal assignments to the closure of its charged sites. For a possibly bad row its final test has the whole corresponding star among its enabled positions' charges. A discrepancy at a flag boundary involves a colour clause at the receiving square, including the internal options charged to that row. Thus a legal labeling prevents that failure. Private clauses hold by construction. Fixed pin groups have the prescribed option, including those for the entire target. Taking closures of the sites of the extra pins and each set of names gives the domains used above. They nest and the displayed allowance pays for every use. In particular the extra pins are different from the initial prescribed trits, which are constants in the construction.

The instance remains easy to read in one respect. Sum the **ordinary integer representatives** of all vertex tests to obtain zero as in [the release calculation](when-one-more-request-restores-an-arbitrary-formula.md#why-a-modular-sum). This forces every payment to vanish and recovers $F$. The payment-one records show exactly why the local tests alone can miss that operation. Solving the resulting unrestricted formula is still required.

## Checks

[The weight replay](../experiments/restoring_earlier_equations_after_a_false_ternary_trial.py) at `3541c5b54` checks six complete smaller tables, a projected degree-nine computation at moduli 31 and 127, and the 155,382 candidate vertex subsets on the small half of the actual 18-vertex graph for 126 successive cut tests. The last tests directly verify nesting and connected remainder on their examples even below the asymptotic size requirement. The separate ring replay in that file concerns the [learning argument](which-earlier-polynomial-answers-survive-the-last-request.md). The Lean checks use 4.19.0 with Mathlib `c44e0c8ee`, trust zero, and report only `propext`, `Classical.choice` and `Quot.sound`. The vector and clause transfer arguments are outside those declarations.
