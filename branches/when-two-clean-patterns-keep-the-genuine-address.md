# When two clean patterns keep the genuine address

**Result on [BIAS](../OBLIGATIONS.md#claims).** The [five-cycle obstruction](which-overlapping-triangles-preserve-the-genuine-address.md) disappears once the outside signed clauses exclude one of three possible local patterns, except at a bounded number of locations. This gives a uniform decoder on a class of uniquely satisfiable proper ternaries with arbitrarily many overlaps. In the other direction, keeping all **three** patterns and one particular five-cycle requires six local checks. This remains true with private auxiliary bits and nonunique extensions at the cost defined below.

The procedure receives the generating side's old formula. After verification it computes the actual measured address. For the restricted class the equality score against $t$ fresh bits has signed gain at least $`(1-2^{-t})/2`$. No planted values enter the procedure. There is no general signed lower bound on all old sources.

## What the exterior clauses supply

Use the [signed incidence test](using-the-signed-clause-rank-at-the-genuine-address.md#where-the-excess-rank-lives) with $n$ names, $m$ clauses, signed rank $`n+k`$ and largest occurrence count $D$. Recall the four-row sets consisting of the stars on the six signed edges of a tetrahedron. They can equally be displayed as its triangular faces by exchanging opposite edges. Link two sets if they share any row. Consider the following observable class.

* Components consist of single sets or pairs. A pair shares exactly one row and has the incidence of all seven triangles on five vertices missing edge $34$. Here $34$ denotes the pair of vertices 3 and 4. Its nine edges carry distinct variable names with fixed signs.
* In each pair, at least one of the nine signed literals occurs again with the **same sign** outside the seven rows.

The numerical search uses $`2^{O(1+kD^2)}\mathrm{poly}(L)`$ bit operations in polynomial space on this class, for old input length $L$. Test the class and the exponent before spending this budget. For a uniform polynomial caller decline above a fixed multiple of $`\log L`$ in the exponent. Decline also if the derived excess or actual cost exponent is negative. Never report a word without checking it against the entire old formula.

Fix the solution only for analysis. Select one singly true row per variable. Put $`B=6kD(1+D)`$. By the [earlier row count](using-the-signed-clause-rank-at-the-genuine-address.md#which-redundant-rows-can-be-recognized) at most $B$ rows have nonzero residual. Call all other rows clean. Every clean row is either selected or all true. Each clean all-true row completes a tetrahedron with the three selected rows for its true literals.

If all seven rows of a pair are clean, the shared face must have just one true edge. Otherwise a nonshared all-true face would need its own tetrahedron's other three faces selected, including the shared one. With no nonshared all-true face, each of the three true edges of the shared face would occur as sole hit in two different selected rows. This is impossible. In each tetrahedron the four rows cannot all be selected since they sum to zero and selected rows are independent. Thus each tetrahedron has one all-true face and three selected faces. Its three edges outside the all-true face must be false.

The vertex of the shared triangle opposite its sole true edge is the **center**. In both tetrahedra the center is the vertex opposite the all-true face. Exactly the four incident edges of this center are false. The three possible masks on edges in lexicographic order starting at the low bit are
```math
                  C_0=496,\qquad C_1=398,\qquad C_2=109 .
```

For each pair choose one exterior occurrence as in the hypothesis. If it and the pair are clean, its literal must be false. Indeed every true edge of the pair already has its selected row there. Another clean occurrence of the same literal would have to be all true, hence create a tetrahedron sharing that selected row. Such an additional set is excluded. Publicly drop any one center at which the chosen literal is true. Every edge is true in at least one of the three patterns. At most $`4B`$ pairs can now lack a justified two-center prediction. Each exceptional row lies inside at most one pair. If chosen as an exterior row it can affect at most three otherwise clean pairs, because a given true literal cannot have selected rows in distinct clean pairs.

## Five tests for two centers

Write $y$ for the nine-bit edge word. Each of the 247 covers of the seven triangles can be accepted along with any two prescribed centers by five affine disjunctions which imply all seven clauses. For 241 covers take a column basis as in the [earlier test](which-overlapping-triangles-preserve-the-genuine-address.md#the-criterion), extending an independent representation by true columns. That construction keeps all three centers. The remaining six covers have false edges forming a five-cycle. Permuting the first three vertices and exchanging 3 and 4 acts transitively on these cycles. Indeed 3 and 4 must be at distance two on the cycle. Thus it suffices to keep mask 58.

The following lists use form $f$ to mean the binary inner product of its bit expansion with $`1+2y`$. Require the first four forms to be one. Require at least one of the final two forms to be one.

| Dropped center | Four equations | Last disjunction |
|---|---|---|
| 0 | 16, 77, 268, 672 | 2, 4 |
| 1 | 64, 177, 268, 528 | 2, 32 |
| 2 | 72, 144, 293, 549 | 4, 32 |

Each list accepts 24 covers, including mask 58 and the required centers, and no invalid setting. This finite assertion can be checked on the 512 possible words per list. The [implementation](../experiments/retaining_two_centres_of_the_measured_clause_overlap.py) checks all three dropped centers with every target and every possible input to each resulting test.

Choose independently for each pair. With probability half draw three bits, reduce modulo six and take that special case. Otherwise draw nine bits, map a noncover to 511 and take the system for the resulting target. Every pair succeeds with probability at least $`2^{-10}`$, and every justified pair succeeds certainly. On a single tetrahedron use the [uniform tree replacement](using-the-signed-clause-rank-at-the-genuine-address.md#recovering-the-signed-word), which succeeds certainly on clean sets and with probability at least half otherwise.

For $p$ pairs and $s$ singles the resulting number of checks is $`q=m-2p-s`$. There are at most $`2p+s`$ clean unselected clauses. Each uses one four-row set whose other members are selected, so distinct ones use distinct sets. Thus $`q-n\le B`$. Every trial implies the original and has either zero or one solution. The numerical [coefficient and marked-coefficient evaluation](using-the-signed-clause-rank-at-the-genuine-address.md#numerical-evaluation-used-by-the-caller) therefore reads the surviving word at cost $`2^{q-n}\mathrm{poly}(L)`$. On the unique promise a trial survives with probability at least $`2^{-41B}`$. A negative exponent $`q-n`$ would preclude any unique survivor, hence cannot occur on this promise. Use $`2^{41B}`$ trials for success probability exceeding half. As before, failure gives score zero on every proposal, and all recovered words are verified before use.

## Three centers require a sixth check

Only the nine independent edge bits and any number of private binary helper bits may enter this local replacement. It must accept the three centers and mask 58 and reject all noncovers after existentially eliminating the helpers. Extensions need not be unique. Define its cost by
```math
            \delta=\max_J \bigl(|J|-\dim U_J\bigr),
```
where $J$ ranges over clause subsets and $`U_J`$ is the span of the **private parts** of all their affine normals. For a direct list of disjunctions without helpers the cost is its length. For auxiliaries this is the local contribution before charging the exterior variable rank, so appending unused or cancellable helpers gives no discount.

Then $`\delta\ge6`$. Six already suffice by the previous one-tetrahedron repair. This strengthens the earlier limitation assuming the whole odd fiber. It also blocks the following larger algebraic proposal with five effective factors. Over any field of characteristic two, take $`a+5`$ affine forms in the nine bits and $a$ helper bits. Take **any multilinear polynomial** in their outputs and sum it over the helpers. The resulting function cannot vanish at every noncover and be nonzero at the four specified words. Such a polynomial permits correlated offsets and omissions in the [square-zero numerator](reading-the-genuine-address-by-cancelling-coupled-choices.md#eliminating-one-variable-per-table). Indeed an arbitrary coefficient polynomial in the square-zero variables multiplies the product of $`1+z_iL_i`$, so the term in all the variables is multiaffine in the given $`L_i`$.

### Passing from disjunctions to this polynomial

Use [Rado's independent transversal theorem, Wilson Theorem 33.1](https://sites.math.rutgers.edu/~zeilberg/akherim/wilsongraph.pdf#page=153). Fix a maximizing $J$. Normals of the remaining clauses projected modulo $`U_J`$ meet Rado's condition, since adding any subset to $J$ increases dimension by at least its size. Thus all those remaining clauses can be satisfied for any external values and prescribed evaluations on $`U_J`$. Choose one independent private pivot per remaining clause and make the corresponding bit one.

Keep just $J$ in $`a=\dim U_J`$ private coordinates. These $`a+\delta`$ clauses have a partial transversal spanning all $a$ private dimensions. To see it add the same $`\delta`$ independent dummy directions to each list, external to the private space. Rado's condition holds by definition of $`\delta`$. Remove the dummy pivots afterward.

Take a generic linear combination of each clause's truth bits and sum their product over the $a$ private bits. It vanishes on rejected external inputs. For any accepted input fix a satisfying extension. Within each clause the combinations true there span all the normals. Indeed add one true bit to any false one and recover the latter from their sum. So the spanning partial transversal can still be taken among true combinations. Complete the remaining clauses by any true combinations. This specialization of the product is one at the chosen extension and zero at all others, since the private equations have full rank. Hence its sum is a nonzero polynomial in the coefficient parameters at the given external input. Pass to the rational function field in those parameters for simultaneous nonvanishing. If $`\delta\le5`$, padding by constants places the result in the proposed larger class.

### The two highest degrees

Write $P$ for the multilinear representative of this summed function on the nine-bit cube. A noncover has only noncovers as subsets, so its coefficient in $P$ is zero by Boolean inversion. The centers are minimal covers of size five and mask 58 is a minimal cover of size four, hence their four coefficients are nonzero.

Put the linear coefficients of the $`a+5`$ forms into a matrix with these forms as rows. Every contributing term before summation must use each private variable at least once. Thus $P$ has degree at most five. Its degree-five coefficients are a fixed scalar times the maximal minors on all private columns and the five specified external columns. Indeed each variable appears once and signs agree in characteristic two. The private columns are independent by nonvanishing. Project the external columns to the five-dimensional quotient by the private columns, obtaining vectors $`m_j`$.

For a four-element index set $S$ the degree-four coefficient has the form
```math
          [y_S]P=A\left(\bigwedge_{j\in S}m_j\right)
                 +\sum_{j\in S} A_j\left(\bigwedge_{i\in S-\{j\}}m_i\right).
          \qquad (1)
```
Here $A$ and the $`A_j`$ are fixed linear functionals on the appropriate exterior powers, with no dependence on $S$.

Indeed a term selecting only $`a+4`$ linear factors gives the first kind of minor, including terms where one factor supplies its constant. With $`a+5`$ linear factors one variable must appear twice. Fix the repeated variable. Choose its two rows, weight by the product of the two entries there and take the minor of the other columns on the remaining rows. Equivalently replace the repeated column by a fixed two-vector with these pairwise products as coordinates. When an external bit repeats, wedging with all the private columns gives the second kind of term in (1). When a private bit repeats, first quotient by **all the other** private columns. This leaves six dimensions including the repeated private direction. Each external column is a fixed lift of $`m_j`$ plus a scalar multiple of this one extra direction. The wedge of the four lifts contributes to $A$. Terms using the extra direction at $j$ contribute to $`A_j`$. Two such extra directions give zero. This accounts for the full formula even with many helpers.

### Four possible matrices

Take a four-row basis of the kernel of the five-row matrix $M$ with columns $`m_j`$. Think of the resulting nine columns as vectors in four dimensions. A size-five basis of $M$ is complementary to a size-four basis here, by invertibility of the kernel projection onto those four places.

Every selected triangle is dependent here. Otherwise extend it to a four-column basis and obtain a degree-five noncover with nonzero coefficient. Write $`b_{ij}`$ for the three shared edge vectors on vertices $`0,1,2`$, and $`u_i,v_i`$ for the spokes to vertices 3 and 4. The center complements are bases, so any two shared vectors at $i$ together with $`u_i,v_i`$ form a basis. Normalize the shared vectors to sum to zero. For each tip, its three spokes coincide projectively modulo the shared plane by triangle dependence. Rescale them to coincide there. Then $`u_i+u_j`$ is a multiple of $`b_{ij}`$, and all three multiples agree since they sum along a triangle. After a common rescaling the multiplier is $`a'\in\{0,1\}`$. The other tip has its own multiplier $`b'\in\{0,1\}`$.

The shared triangle and four spoke relations involving vertex zero are independent. They now give the rows of $M$ up to basis and nonzero individual column scalings. In lexicographic edge order the columns, packed with the first row low, are
```math
       1+2a'+4b',\quad 1+8a'+16b',\quad
       10,\ 20,\ 1,\ 2,\ 4,\ 8,\ 16 .
```
Column scaling does not change the vanishing test. Divide each coefficient by the product of the corresponding scales. The term missing column $j$ in (1) absorbs the reciprocal of its scale into $`A_j`$. A change of basis also just changes the functionals.

### Small certificates

At mask $S$ of weight four concatenate the degree-four wedge in (1) and each of the nine deletion wedges, using zero at unselected positions. The row at mask 58 is the binary sum of the following rows, all indexed by noncovers.

| $`a'`$ | $`b'`$ | Masks |
|---|---|---|
| 0 | 0 | 43, 57 |
| 1 | 0 | 71, 85, 170, 197, 210, 306, 418 |
| 0 | 1 | 71, 85, 210, 306, 312, 325, 464 |
| 1 | 1 | 71, 85, 170, 197, 210, 306, 312, 325, 418, 424, 464 |

Thus the same sum holds for the rescaled coefficients of $P$, forcing zero at mask 58. This proves the obstruction. The [Lean calculation](../lean/SecondCoefficientOfTheTriangleTest.lean) applies each single-row insertion by a shift after masking positions already containing that row. `allCases` verifies these packed equalities, the weights and the noncover checks on the right. An independent Python computation inserts each row by index. On all 126 four-element sets the rank of the concatenated rows is 45 for each matrix. Restricting to noncovers gives 43 in the first case and 44 in the others.

## Check on an actual pair

Start with mask 58 enforced by the [previous old body](which-overlapping-triangles-preserve-the-genuine-address.md#actual-signed-call-and-comparison). One extra exterior row uses two of the pinned zero literals and forces one new name true. Add a layer by taking four previous literals known false as the four edges incident to vertex zero. The five remaining edge bits are new. The five triangles through vertex zero force all five bits true. An exterior row on two old false edges and one new name forces that last name true. Each layer adds eight rows and six names. The five forcing triangles and the exterior row are independent on the six new names. The two remaining rows are sums of the triangles through zero. Thus the excess signed rank stays fixed. Reuse the negatives of four new true edges at the next step, so the occurrence bound stays fixed as well.

After three layers, a signed permutation and a row shuffle, the reader recognized four pairs, one single tetrahedron and nine other rows. The nine-bit patterns in its recovered charts were 109, 496, 58 and 109. The 28-name, 41-row old formula has signed rank 30. The reader used 32 checks, bringing the numerical exponent down from eight to four. The first independent trial gave mass 214 in the field of size 256 and verified old word 74229306. The finite reader limits attempts and discards a deficient initial numerical pivot. The theoretical polynomial-space bound above uses the [regularized calculation](reading-the-genuine-address-by-cancelling-coupled-choices.md#eliminating-one-variable-per-table) for arbitrary pivots.

The forecast was 24. Both genuine endpoints passed all 4,782,732 proper clauses on 1,152,924 signed names. As before, conditioning a uniform loop parity on the forecast gives one against $`9/16`$ on a fresh address in the reduced test. The input to this computation includes the reduction's print map. The old instance itself is easy by direct analysis. The test checks the use of outside signs by the actual decoder, with no supplied solution or center.

I compared independent transversals, affine-clause deficiency and representations by products of linear forms. Grant the coefficient evaluation of [Codex and Wang, November 23 v1, Theorem 1 and Section IV](https://airaxiv.com/papers/pdf/2611.0031/?v=1#page=1) for the resulting systems and the independent transversal result above. The extra question here is the cost and possible support of a replacement when the exterior rank is still uncharged. The preceding triangle argument allowed no private dimensions and retained a larger default set. No priority claim.

A clean archive of `159b73c44` gave identical Python output. Lean 4.19.0 with Mathlib `c44e0c8ee6` and `lean -t 0` verified `SecondCoefficientOfTheTriangleTest.allCases` with `propext` only. The general algebra, projection, occurrence analysis and probability argument remain on paper. Unattached pairs, larger overlap components, other representations and unrestricted inference from the old signs are still available routes around this result.
