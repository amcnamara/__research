# When the quadratic rank step only sees clause edges

December 17, 2026. BIAS, family 947, r1876. Working proof.

The [quadratic projection](when-all-quadratic-consequences-miss-the-wrong-address.md) leaves a specific question. On the genuine printed input, supply additional names for every pair product. This brings the entire ternary formula into quadratic form. Does the [common-image rank test](recovering-a-power-address-from-mixed-quadratic-equations.md#extract-a-common-image) then yield new information about a proposed address at a cost beyond low-degree reasoning?

**There is no such gain when the polar space has a basis given by the edges of a graph in any independent binary coordinates.** For the test as written, the extra deductions follow at degree three from the given equations. For a more flexible version that keeps only selected bilinear tests and certifies their entries separately, degree four suffices on top of the degree already spent. The test can be iterated. This applies to arbitrary graphs, arbitrarily many extra product names, and any invertible disguise of coordinates and column bases. The genuinely mixed matrix products of r1881 can fail the edge hypothesis.

## Exact operation and scope

Use multilinear polynomial calculus over the binary field. Let $Y$ be the current variables, including any names the inference uses. Each column of $J$ is the polar matrix of a selected quadratic applied to the variables plus a common shift. Assume the span of the polar matrices has a basis of the alternating elementary matrices of a simple graph $G$ in some linear coordinates. One may include isolated vertices and complete the coordinates to a basis. Write $u$ for the resulting shifted coordinates. Thus, after invertible changes of column basis and of ambient space, the column of an edge is

```math
                      J_{ij}=u_j e_i+u_i e_j .
```

This is a condition on the **whole selected span**. A list of arbitrary sums of edge polars need not qualify. If the original independent column matrix is replaced by $`A J B`$, then each test transforms by left and right multiplication by $`B^\top,B`$ and a congruence on the middle matrix. Ranks and kernel conclusions transport. Products of affine forms and the associated polynomial derivations preserve their degrees. These are proof transformations and require no algorithm to find the frame.

For a collection of binary matrices $L$ suppose the entries of

```math
                             D_L=J^\top L J
```

are forced constants by available lines through degree $d$. Set $W$ equal to the sum of their column and row spaces, identifying both with subspaces of the edge coordinates. Put $`R=\mathrm{rank}_{\mathbb F_2(Y)}J`$. This is the number of vertices minus the number of components including isolates. Indeed over the rational function field the row scaling by $`u_i`$ and column scaling by $`1/(u_i u_j)`$ give an ordinary incidence matrix, of the stated rank by a spanning forest. Every evaluated matrix has rank at most $R$.

The proposed inference rejects when $`\dim W\gt R`$. At equality it gives $`Jv=0`$ for every $`v\in W^\perp`$. The argument below concerns precisely these two steps, with exact symbolic rank. It does not price a different operation that uses the matrices.


## All compatible matrices and one shift

For the exact [rule at `d942666ed`](recovering-a-power-address-from-mixed-quadratic-equations.md), take **all** matrices $L$ for which each entry of $`J^\top L J`$ has its polar in the selected span. Then require a single shift for which subtracting the corresponding linear combination of the given independent equations leaves a constant in each entry. The test declines if there is no such shift.

Write $`N(i)`$ for the neighbours of vertex $i$. The space of compatible matrices has a basis of matrix units $`E_{ij}`$ with the following property.

```math
         s\in N(i),\quad t\in N(j)
          \quad\Longrightarrow\quad s=t\ \text{or}\ st\in E(G).
```

Indeed for distinct nonadjacent $`s,t`$, look at entry $`(is,jt)`$. The coefficient of $`u_s u_t`$ is $`L_{ij}`$ alone. A reversed contribution would require $`s,t`$ on the same edge. Thus every prohibited entry is zero. Conversely each indicated unit contributes only zero, a Boolean square, or an allowed product to each entry of the test.

If a compatible $`E_{ij}`$ has a common neighbour $s$ of $i$ and $j$, one entry is $`u_s^2=u_s`$. Its polar is zero, so the unique indicated combination of the independent equations is zero. No common shift can make this nonconstant affine form constant. The test must decline. A single **leaf** $i$ already suffices, by taking $`E_{ii}`$.

In all remaining cases the nontrivial entries for each unit assert that

```math
                      u_s u_t=c_{st}
           \qquad(s\in N(i),\ t\in N(j))
```

for explicit constants. These are given linear combinations of the input rows, since the shift test holds on the span. If any constant is one, multiply by each corresponding factor and use Boolean squares to force both factors to one at degree three. The entries containing either of these fixed factors now fix every bit on both neighbour sets at the same cap. Thus the entire rows $`i,j`$ of $J$ are fixed. Their outer product is exactly $`D_{E_{ij}}`$. A zero matrix contributes nothing to $W$.

If the available affine equations conflict we already have a refutation. Otherwise **every Boolean point of their affine solution set** gives a matrix $J$ whose row space contains $W$. Thus no excess is possible. At equality each claimed kernel equation holds on that affine set, so it belongs to the linear span of the available affine equations. This costs at most $`\max(d,3)`$ for input rows available through degree $d$.

### Applying the rule to a literal lift

Consider one fresh bit per ternary, equal to the product of the first two false indicators of the clause. The second equation is that this product bit times the last false indicator vanishes. Keep the independent polar space of these equations before using any affine dependencies to reencode it. In the graph, the product bit is a leaf. The common shift therefore fails, even if every literal is signed differently or the clauses are shuffled. One may instead share product names or select a subset of individual edge equations. The degree bound still applies whenever the edge hypothesis holds. Retaining only certain linear combinations can destroy that hypothesis.


## Selected matrices and arbitrary low-degree proofs of their entries

Concatenate the constant matrices and their transposes horizontally. Denote their edge rows by $`r_{ij}`$. Thus $`\dim W`$ is the rank of these labels. Concatenating the corresponding matrices $`LJ,L^\top J`$ gives affine rows $`b_i`$ and the certified vector equations

```math
                      r_{ij}=u_j b_i+u_i b_j.                     \qquad (1)
```

Work at cap $`\max(d,4)`$. In fact the following argument uses only (1) with affine $`b_i`$ and the sound target involving $J$. Assume this cap has no refutation.

**Independent labels form a forest.** For a nonzero label, choose one nonzero entry and multiply that component of (1) by $`(1+u_i)(1+u_j)`$. The result forces this latter product to zero at degree four. Multiplying (1) by $`1+u_i`$ and using that product times $`b_i`$ gives

```math
                          (1+u_i)(b_i+r_{ij})=0.
```

Hence at a vertex incident to two distinct nonzero labels, $`u_i=1`$ is already derived. If a cycle consisted of independent labels, all its vertices would be forced to one. Summing (1) around it, with the forced values substituted by degree-two multiplications, would give a zero sum of its labels or a constant contradiction. This proves the assertion. In particular $`\dim W\le R`$.

**At equality take a spanning forest with independent labels.** For an extra edge $xy$ take its forest path. Its length is at least two. Every internal vertex is forced one. Denote by $`r_a,r_b`$ the labels at the first and last edges and by $`r_M`$ the sum of all remaining path labels, zero when there are none. Then

```math
             r_{xy}=u_y r_a+u_x r_b+u_xu_y r_M.                   \qquad (2)
```

Indeed, for the internal vertices $p,q$ adjacent to the two ends, (1) gives $`r_a=b_x+u_x b_p`$, $`r_b=u_y b_q+b_y`$ and $`r_M=b_p+b_q`$. Substitution gives (2) using degree at most three after setting the internal values. The case $`p=q`$ works too. A linear functional selecting just the first forest label now gives a constant value for $`u_y`$. Selecting the last gives $`u_x`$. These are actual affine deductions.

At every point satisfying the derived affine equations, the columns of $J$ obey exactly the same path combination with these now fixed coefficients. This follows by taking coordinate vectors in place of the $b$ rows in the telescoping identity. Every dependency of the labels is generated by the extra-edge relations since the forest labels are independent. These dependencies are precisely $`W^\perp`$. Hence each asserted equation $`Jv=0`$ already follows from the derived affine equations, as required.

### Scope on the wrong-address prints

The two proofs permit arbitrary iteration of their respective rank rule within the indicated cap. Any extra affine deductions can be used subsequently without a new charge. For instance, after adding names equal to products of **two original letters**, project the resulting calculation at cap $d$ back by substituting the products. This costs at most $`2d`$ in multilinear polynomial calculus. At a multiplication the parent had degree at most $`d-1`$ and the two factors cost at most two. Renamings and Boolean sign changes cost nothing. The same statement holds for an affine expansion of those products.

Thus this use of pair-product names and rank steps cannot refute the wrong proposals of [the old construction](what-the-old-clauses-still-allow-at-every-measured-address.md) whenever twice the working cap is within that degree lower bound. The same applies to the [quadratic-free controls at growing sizes](when-all-quadratic-consequences-miss-the-wrong-address.md). This concerns extra proof names on a fixed print. A new measurement of their products can have different algebraic consequences. The assertion does not concern arbitrary semantic inferences after adjoining product names, or partial guesses made when the rank is deficient.


## Verification and the first mismatch

[EdgePolarCost.lean](../lean/EdgePolarCost.lean) at `f5be1f0be` verifies the local multiplications `cover`, `incident`, `distinct`, `path` and `telescope`, using signed differences, which are sums in characteristic two. The inputs are a line space closed under multiplication by an affine form when the parent lies in the supplied cubic layer, together with the specified affine and idempotent data. Lean 4.19 at trust level zero with warnings as errors used `propext` and `Quot.sound`. The selection of the forest and the global linear algebra are arguments above.

[The finite check](../experiments/testing_the_polar_rank_deductions_on_clause_edges.py) at `e2a38f744` reuses the [original simultaneous shift implementation](../experiments/pricing_a_genuine_address_by_public_quadratic_derivatives.py) from `3c7985f43` and performs separate binary cubic closure. It compared all 1,094 nonempty labelled graphs on two through five vertices. Every compatible space had precisely the predicted units. Applied to plain edge monomials, 1,024 graphs had the common-neighbour obstruction. For the remaining graphs through four vertices, the check used all 48 right-side choices in total. It found 18 excesses, 27 saturations and three deficiencies. The cubic closure rejected each excess and contained all 72 reported affine rows at equality. For the reduced [old clauses](../experiments/testing_all_quadratic_consequences_at_the_wrong_power_address.py) on both seeds, one fresh product per clause gives 171 leaves among 197 distinct polar edges on 66 original and 171 new bits. The test checked this incidence after renaming. The leaf argument applies to the proper printed ternaries as well without materializing a second print.

For the one-factor transformed products of r1881 the chart is a complete bipartite graph before its invertible disguises. In 54 trials through side five, the same cubic test covered all 30 excesses and all 749 reported rows on the twelve saturations, leaving twelve deficient cases. A separate nine-variable test of just two independent incident rows in (1), with independent auxiliary coordinates, left the centre unforced at degree three and forced it at four. This last check is only for the local lemma. It does not establish sharpness for the complete rank criterion.

With inner dimension $`s\ge2`$ the mixed product family has a different polar space. For a nonzero coefficient matrix $C$, the cross block of its combined polar matrix is, up to ordering, $`C\otimes I_s`$. Thus every nonzero polar has rank at least $`2s`$, whereas an edge has rank two. No binary change of basis or invertible mixing creates the hypothesis here. Those higher inner dimensions remain outside this obstruction. In particular the result preserves the separate [mixed recovery claim](recovering-a-power-address-from-mixed-quadratic-equations.md) at its stated scope. It does not separate complexity classes or determine the best signed gap.
