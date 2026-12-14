# When a public polar completion requires many degrees

**Cubic consequences recover the hidden equation on 131 signed clauses where the direct solver, every indexed omission, linear Pfaffian elimination and affine contraction all decline.** The same test handles a growing family of odd wheels with split hubs. No fixed degree of this coefficient calculation works on every input with an identifiable polar hyperplane. The limitation already holds on examples where the complementary affine contraction works.

This supports 13ec on `testing-one-mixed-filter-without-a-linear-pfaffian-certificate`. Grant the [linear separation](separating-mixed-quadratic-conditions-on-public-binary-clauses.md) at `c32ad0e2`, the [linear graph criterion](../experiments/when_linear_pfaffians_expose_the_exceptional_row.py) at `40e55e41` and the [solver for an isolated condition](one-more-quadratic-on-the-hidden-binary-public-input.md) at `3812fa98` and `4bf9e0ac`. No equation index, change of coordinates, satisfying point, address or lift is given.

## The coefficient calculation

Write the public quadratic rows as $`F_i`$ over the binary Boolean ring. Their span is promised to be $`T+\langle q\rangle`$, with $q$ independent of $T$. In a hidden invertible affine chart, $T$ is spanned by unary equations and forbidden binary corners. The polar support of those generators is the set $G$ of free pairs. The pairs in $G$ have independently adjustable coefficients since each occurs in an individual generator. Subtract their coefficients from the polar part of $q$ using base rows and call the remaining support $H$. This description is for the proof.

On the public equations use Boolean coefficient variables $`u_i`$. Write $B$ for the polar matrix of $`\sum_i u_i F_i`$ and $z$ for the unknown coefficient of $q$ modulo $T$. Form

```math
 P_{ijkl}=B_{ij}B_{kl}+B_{ik}B_{jl}+B_{il}B_{jk}
```

on each four-set. In [the implementation](../experiments/separating_a_public_filter_by_cubic_pfaffian_consequences.py) at `602822f3` apply the [degree-three closure](../experiments/pinning_maximal_classes_of_affinely_hidden_binary_clauses.py) at `4adac7e7` to these equations in the **row coefficients**. Start with their span. Multiply any derived polynomial of degree at most two by a variable, reduce squares and close under addition until stable. This requires polynomial time in the number of rows and columns, including on failures. At most $`1+m+\binom m2+\binom m3`$ monomials occur for $m$ rows. A degree bound here charges the product before multilinearization.

Any derived linear form vanishes on coefficient lists for individual base generators and on all dependencies. Their span is the full preimage of $T$. The zero list rules out a constant term. Hence any nonzero linear result equals $z$. Choose a row with mask bit one, add it to each other row with that bit, and separate the chosen row. The remaining rows span $T$. Pass this split to `filtered`, expand the primary assignment and check every signed clause. Failure to split is inconclusive. Only the promised class permits inferring NO from an empty correct filter.

An input basis change preserves the Pfaffian span by alternation and multilinearity in its four directions, as checked at `281c2383`. Translation leaves the polar matrix unchanged. A change of row basis substitutes linear forms for the coefficient variables. A derivation carries through that substitution at the same degree by expanding multiplication by a linear form, using the Boolean relations. With redundant rows take a linear section in the other direction. Thus hidden coordinates can be used in upper and lower arguments.

## The first strict separation

For the base pairs $12,13,24,35$ use coefficients $a,b,d,e$. Specify $H$ by $14,15,23$. The five Pfaffians, in order, are

```math
 z+bd,\quad z+ae,\quad zd,\quad ze,\quad de .
```

No linear combination isolates $z$. Yet $z(z+bd)+b(zd)=z$ after reducing squares. Multiple disconnected copies with the same extra coefficient were a failed amplification. Taking one prescribed pair in each of two copies already gives $z^2=z$. Attaching new leaves to vertex 1 in $G$ and keeping $H$ fixed preserves the gap. Setting the new free coefficients to zero kills every new Pfaffian, and the original cubic derivation remains. Tests at 5, 7, 11 and 17 vertices give masks 31, 127, 2047 and 131071 after mixing.

For the actual 131-clause source, take negative corners on the four base pairs and add the three negative corners on $H$ to the linear terms with masks 1, 2 and 8 **in the seed-zero transformed coordinates**. Use the shared [gate printer](../experiments/checking_the_mixed_pfaffian_filter_on_signed_rows.py) at `0bdb18e3` after replacing the four base rows $`t_i`$ and $q$ by $`q+\sum_i t_i`$ and each $`q+t_i`$. This output change is invertible. Each of eight shuffled signed prints gives five primary variables, five equations, nine valid words and the full mask 31. The direct reader and each indexed omission decline. At `12170929` the [affine identities](../experiments/recovering_a_binary_base_by_contracting_affine_identities.py) have 13 generators in the computed basis and contraction fills all five positions. The four rejected base points have affine dimension three, hence codimension two. The recipient confirmed this comparison and adopted the cubic split on this control.

For the 155-clause negative control use the implications along $`4\to2\to1\to3\to5`$, and for $q$ take one plus the sum of the three implied forbidden indicators on $`4\to1`$, $`1\to5`$ and $`2\to3`$. The polar data are the same. The filter is identically one on the base, and both methods give no word. On the recipient's [mixed bipartite control](../experiments/testing_affine_identities_when_the_mixed_polar_has_rank_two.py) `family(4)`, cubic masks are empty and contraction returns word 4. Indeed the two internal pairs admit a rank-two completion by cross pairs, just as in the four-vertex example with $`G=K_{2,2}`$.

The positive runs include both signs of the [original address probes](../experiments/reading_switch_witnesses_at_the_actual_public_address_rows.py) at $`Q=2^{38}`$. These are selected entries. For a checked word use the [known half-chain split](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) on the forced public input. With dense length $`B=Q^{80}`$ and chain length $B^2$, the two addresses are $Mx$ and $`Mx+\sigma`$ with lift weights at most $`649 B^3/2^{21}`$ and $`649 B^3/2^{21}+3000 B^2`$. There is no enumeration of that entire print in this test. There is still no unrestricted public producer.

## Exact polar completion

If all four-index equations hold and $B$ is nonzero, choose a pivot $`B_{ab}=1`$. The equations give

```math
 B_{ij}= B_{ai}B_{bj}+B_{aj}B_{bi}
```

including at repeated indices by alternation. Conversely every two-row determinant array satisfies the equations. Compare [Barrett, van der Holst and Loewy, Lemma 2](https://pure.tue.nl/ws/files/1994062/624207.pdf#page=5), published in 2005, on the rank-two symmetric factorization. Here diagonal entries are zero and some off-diagonal entries are unspecified.

At $z=1$, assign each vertex a column of two bits. A determinant equals one precisely on two distinct nonzero columns. Thus every endpoint of $H$ must be nonzero. Among these endpoints contract the pairs prescribed zero, those outside $G$ and $H$. Retain every edge of $H$, including loops. A completion exists exactly when this quotient is three-colorable. Assign the three nonzero columns to the colors and give all other vertices zero. If a completion exists, the corresponding preimage outside $T$ kills the only possible linear mask at every degree. Otherwise $z$ vanishes on all roots and is derivable at some degree. Indeed multiplication by the Boolean point indicators for all nonroots with $z=1$ and summation suffices.

The [direct determinant and quotient census](../experiments/testing_color_completions_of_the_public_polar_space.py) at `68b7d1a2` includes every assignment of free, prescribed zero or prescribed one to the pairs. At four vertices 653 were completable and 76 separated linearly. At five vertices 38,391 were completable, 20,598 separated linearly, and cubic closure separated all 60 remaining ones. Thus five is minimal. The exact oracle is only a bounded comparison.

## Splitting an odd wheel

Take a rim of odd length $`r\ge5`$, with one distinct tip adjacent to each rim vertex. Let $H$ consist of rim edges and spokes. Prescribe zero between every two tips. All other pairs are free. Contraction gives the odd wheel.

Every four-set contributing a pure $z^2$ term has two disjoint free pairs. With four rim vertices the rim graph has no triangle or three-edge star. Its complement on the four vertices therefore contains a matching of size two, since a pairwise intersecting edge family lies in a star or triangle. With one tip, the spoke and a disjoint rim edge must occur. At least one endpoint of that edge misses the spoke's rim vertex, since there is no triangle. Match those two vertices and use the tip with the other endpoint. With two tips the two spokes must occur and the opposite crossing is free. Three tips cannot support the pure term. A product of two distinct free entries occurs in only one four-set. Hence no linear combination isolates $z$.

For the cubic proof, two distinct tips $i,j$ have spokes to $p,q$. Their Pfaffian reads $`z+B_{iq}B_{jp}`$. Add its multiple by $`B_{jp}`$ to get $`z(1+B_{jp})`$. From the Pfaffian on $i,j,p,k$ obtain $`zB_{jk}+B_{jp}B_{ik}`$. Multiply this by $z$ and add $`B_{ik}`$ times the preceding result. This gives $`z(B_{jk}+B_{ik})`$ for every $k$, also at repeated indices where the Pfaffian is identically zero. Any one tip $h$ thus satisfies $`zB_{hk}=z`$ on the whole rim.

Fix a rim vertex $a$. For each oriented rim edge $jk$ multiply the Pfaffian on $a,j,k,h$ by $z$. Substitute the known $`zB_{hv}=z`$ by adding multiples by a single entry. The result is $`z(B_{aj}+B_{ak}+1)`$. For $a=j$ or $a=k$ this is already zero. Summing over the odd rim gives $z$. Rims 3 through 8 in the executable check alternate between cubic recovery and an actual completion. The linear test misses all six.

## A degree lower bound for this calculation

Let $J$ be a graph on $n$ vertices. Put $H=E(J)$ and take as base rows $`x_i x_j`$ on every other pair. Use $`q=1+\sum_{ij\in H}x_i x_j`$. Rank-two completion now asks exactly for a proper three-coloring of $J$. The base is already generated by binary forbidden corners. Its rejected points include zero and all the unit vectors, so the recipient's full affine-span contraction **works**. In fact any edge gives a satisfying two-site word. This construction measures the coefficient proof system alone.

Use [Conneryd, de Rezende, Nordström, Pang and Risse, v1](https://arxiv.org/abs/2503.17022v1), March 2025, whose extended abstract appeared at FOCS 2023. The [earlier local transfer](one-public-selector-before-completing-the-multiplication-table.md) at `d178cefa` used their coloring bound on the primary system. Here apply [Lemma 2.8 and Corollary 6.2](https://arxiv.org/pdf/2503.17022v1#page=21) to the **coefficient** equations via the following substitution. Fix a sufficiently large constant regular degree $d$, for example 100. For sufficiently large $n$ the condition $`6d^3\le\log n`$ holds. Asymptotically almost surely a random such graph is not three-colorable and the polynomial calculus degree of refuting its three-coloring equations over the binary field is at least $`d^{-Cd}n`$ for an absolute $C$.

Use their [clauses (3.2)](https://arxiv.org/pdf/2503.17022v1#page=10). Write $`X_{ia}`$ for one-hot color variables with $a=1,2,3$. Set

```math
 U_i=X_{i1}+X_{i3},\qquad V_i=X_{i2}+X_{i3},\qquad
 D_{ij}=U_iV_j+U_jV_i .
```

Substitute 1 for $z$ and $`D_{ij}`$ for every free entry. For an edge, derive $`D_{ij}=1`$ at degree at most four. The positive color clause and the same-vertex pair exclusions imply $`\sum_a X_{ia}=1`$ at degree three, by cancelling all terms of degree two and three in $`\prod_a(1+X_{ia})`$. Multiply by the other vertex's color sum, use its equation and cancel the same-color edge terms. Indeed $`D_{ij}`$ is the product of the sums plus the sum of the three diagonal products.

In each Pfaffian replace prescribed ones successively by the corresponding determinants. This costs at most degree six by multiplying the edge equations by polynomials of degree at most two. The all-determinant expression cancels identically. The substituted Boolean axioms cost degree at most four, by reducing the squares of the quadratic monomials. The same reduction justifies starting from Boolean-reduced Pfaffians. Each degree-$`D`$ coefficient derivation of the linear mask becomes a refutation of coloring of degree at most $`\max(6,2D)`$. In the [ordinary polynomial calculus rules](https://arxiv.org/pdf/2503.17022v1#page=5) simulate each multiplication by expanding the substituted quadratic. Reductions of repeated variables use the Boolean axiom times the remaining monomial, within the same bound. One can equally start from an asserted $z=1$ and refute. The bound is for ordinary polynomial calculus with charged multiplication degree.

It follows that some noncompletable inputs need degree $`\Omega(n)`$, or $`\Omega(\sqrt m)`$ in the independent row count $`m=1+\binom n2-dn/2`$. This is an existence result. The small wheels above have short proofs. No lower bound for unrestricted public assignment algorithms follows.

[Lean 4.19](../lean/ColoringPfaffianCoefficients.lean) at `80afffd0` imports `BooleanPfaffianHyperplane`. The pinned mathlib `c44e0c8e` supplies `Matrix.det_fin_two` for ring entries. Here the calculations specialize directly to bits. The eight new declarations check the local Boolean identities, the edge substitution and the four-index cancellation with no axioms at trust zero. The degree accounting, graph arguments and application of the external lower bound are mathematical proofs here. For replay, put `experiments` on the Python path and run the two linked tests with Python 3, NetworkX, SymPy, NumPy and SciPy. Compile `BooleanPfaffianHyperplane.lean` to an olean first and set `LEAN_PATH` to that directory.
