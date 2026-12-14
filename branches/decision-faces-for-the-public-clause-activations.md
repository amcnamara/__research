# Decision faces for the public clause activations

Can a single linear feasibility test on the [two fixed matrices](one-uniform-pair-for-all-clause-activations.md) decide all activations, even if we never ask it for an assignment? For one restriction on how the input can enter, this has an exact precision criterion. The matrix in the criterion counts ordinary clause violations. The amount subtracted from every entry matters.

**Precision transfer.** Suppose a positive integer matrix with entries at most $M$ has a real nonnegative factorization of width $r$ after a common shift down by $`0\lt\epsilon\le1`$. After any dyadic shift $`\eta=2^{-b}\le\epsilon/2`$, it has an **exact, strictly positive rational factorization** of width at most $`r+1`$. The number of bits per coefficient is polynomial in $`r,b,\log(2M)`$, independent of both dimensions. The proof handles factors of different ordinary ranks.

On the public input this gives equivalence of polynomial rational descriptions and polynomial real width at some shift at least inverse exponential in a polynomial. A real existence argument by itself supplies neither this shift bound nor a uniform constructor. The unrestricted first choice stays open.

## The input and the real comparison

Fix the size, history, query and trial bit. Allow all masks on the $m$ proper signed ternary clauses. On the actual ordered input [the public offsets](reading-one-forced-bit-through-private-demand-blocks.md) recover exactly this mask. Activating a clause changes a single ternary entry of the right side. The left matrices are unchanged. We study the following additional restriction on a proposed solver.

Use one common polyhedron and designate a zero face for each clause, given by a nonnegative affine slack. Accept a mask exactly when the faces it activates have nonempty intersection. The test receives no assigned sites. Equations are free for the facet count. For polynomial bit cost count the entire description. One can equally allow pins as owners with two unit constraints per variable if correctness is required on that larger lattice. For the ordinary histories it suffices to certify the clause test for each fixed prefix. A single all-mask solver with one extra dummy query can also implement each pin by activating the four clauses enforcing it on any two other names.

Index columns by assignments $x$ extending the public pins. Write $`v(x)\in\{0,1\}^$``$ for their violation vectors, and use as rows every mask $F$ having no extension. Put

```math
 H_{F,x}=\sum_{i\in F}v_i(x),\qquad J_{F,x}=1 .
```

The case of no rejecting row needs no test. All statements about nonnegative rank refer to the indicated coefficient field. Grant [Hrubeš, computational complexity 2020, Section 3.4, Theorem 3.16](https://users.math.cas.cz/~hrubes/PDFs/Epsilon.pdf#page=20) on monotone separation. His accepting inputs are all feasible *permission* vectors, the complements of our masks. In this application we can retain only the columns $`v(x)`$. Indeed these are the minimal permissions for individual assignments. Every accepting input dominates one of them. For the full proper alphabet with at least three names they have equal weight.

Here are the size and precision details for the reduction.

1. From a decision body with $s$ inequalities, take a feasible point for each maximal compatible mask, activating every clause satisfied by $x$. Scale each slack by an upper bound on that finite list, using at least one. For rational data of polynomial bit length one may choose points and bounds of polynomial bit length by basic solutions after splitting free variables. Introduce $`0\le u_i\le1`$ dominating these rescaled slacks. Imposing $`u_i=0`$ still works for every activation, and the normalized body contains a lift of every $`u=v(x)`$. No assignment is supplied to an actual decision call.
2. At each false $F$ the minimum of $`\sum_{i\in F}u_i`$ is positive by linear programming, even for an unbounded original body. Choose a common positive lower bound $\epsilon$ up to one. By the valid inequality form of Farkas's lemma every excess over this bound is a nonnegative combination of slacks plus a nonnegative constant. Evaluate at the chosen lifts. This gives $`H-\epsilon J`$ of nonnegative rank at most $`s+3m+1`$. Rational polynomial descriptions permit a common $`\epsilon\ge 2^{-\mathrm{poly}(n)}`$ by determinants, where $n$ counts public names. A row-specific shift can always be reduced to its minimum by adding one nonnegative factor, the row differences times a row of ones.
3. Conversely let $`H-\epsilon J=UV`$ with width $r$. Use $`0\le u\le1,\ z\ge0`$ and the equations

```math
 \sum_{i\in F} u_i-\epsilon=U_F z .
```

Keep a basis of at most $`m+r+1`$ augmented rows, including the constant column when choosing the basis. Every original equation follows. Take $`(u,z)=(v(x),V_x)`$ on a compatible mask, where $`V_x`$ is a column. A false mask would give a negative left side in its own equation. Only the basis needs to be encoded. Selecting it and its coefficients from the problem size is a separate task.

Thus the size comparison over reals is already explained by monotone separation. The precision transfer below gives the converse for polynomial bit descriptions without assuming rational input factors. This is existence of a small description per size, or per fixed public prefix if one allows that additional dependence. A family indexed by exponentially many histories does not give polynomial advice for all histories together.

In the terminology of [de Oliveira Oliveira and Pudlák, CCC 2017, Definitions 1 and 2](https://d-nb.info/1365715302/34#page=4), minimizing the activated sum on the normalized body is a weak min-left gate for rejection. Conversely an acceptance test $`Az\le a+By`$ with $`B\ge0`$ and permission input $y$ can use an internal permission vector $`0\le u\le1`$, replacing $y$ by $u$ and activating zero faces. This also handles a max-right output threshold with a uniform positive acceptance gap. Without the restriction on signs, affine right sides can directly impose the input bits by equality. Boolean circuit gates have constant-size linear descriptions on fixed Boolean predecessors. Hence arbitrary signed polynomial-bit feasibility descriptions suffice for any polynomial-circuit language, as in [Avis, Bremner, Tiwary and Watanabe, version 5, Theorem 1](https://arxiv.org/pdf/1408.0807v5#page=5) on weak formulations. Conversely rational polynomial-size descriptions are polynomial advice by polynomial-time linear programming. This bypass concerns a different input rule. A lower bound on the [full witness face](walsh-zero-face-lifts.md) also needs a stronger output.

## Exact rational correction

Write $`A=H-\eta J`$, $`p=r+1`$, $`L=M+2`$, $`s=\epsilon-\eta`$. Normalize each nonzero row of the original right factor $V$ to maximum one, scaling the corresponding column of $U$ oppositely. Zero rows permit zero columns. Then $`0\le U\le M,\ 0\le V\le1`$ entrywise. With $`\mathbf 1`$ a column of ones of the needed size, set

```math
\begin{aligned}
 a&=\frac{s}{4pL},\qquad
 w=\frac{\mathbf 1^\top-a\mathbf 1^\top V}{1+r a^2},\\[0pt]
 X&=[\,U+asJ,\ s\mathbf 1-aU\mathbf 1\,],\\[0pt]
 Y&=\begin{bmatrix} V+a\mathbf 1 w \\[0pt] w\end{bmatrix}.
\end{aligned}
```

Here the all-ones matrix also takes its needed shape. Multiplication gives $`XY=A`$. Each entry lies between $`\lambda=\eta^2/(4pL)`$ and $L$, since $`w\ge1/2`$ and $`s\ge\eta`$.

Let $`k=\mathrm{rank}(A)`$. Pick any $k$ independent rows $I$ and then columns $D$ maximizing the absolute determinant on these rows. Write $`B=A_{:,D}=XC`$ with $`C=Y_{:,D}`$. Then $`Q=B_I^{-1}A_{I,:}`$ satisfies $`A=BQ`$ and has entries of magnitude at most one by column replacement. Choose a basis matrix $N$ for $`\ker X`$ normalized on maximum determinant rows, with row selector $S$ giving $`SN=1`$ and the same entry bound. This also covers an empty kernel. Then

```math
 Y=CQ+NE,\qquad E=S(Y-CQ),\qquad |E|_{\max}\le (k+1)L .
```

The identity follows because every residual column is in the kernel. In particular no conditioning bound on a nonzero minor of $X$ or $Y$ has been assumed.

Round $`X,C,N,E`$ down on a dyadic grid of spacing $h$, writing hats. The identity rows of $N$ remain exact. Form

```math
\begin{aligned}
 Z&=\widehat X(1-\widehat N S),\qquad D_0=Z\widehat C,\\[0pt]
 X'&=Z+(B-D_0)(D_0)_{I,:}^{-1}Z_{I,:},\\[0pt]
 Y'&=\widehat C Q+\widehat N\widehat E .
\end{aligned}
```

We have $`Z\widehat N=0`$, so the correction gives both $`X'\widehat N=0`$ and $`X'\widehat C=B`$. Thus $`X'Y'=A`$ **exactly**.

For explicit error control put

```math
 T=k!\,L^k 2^{bk},\qquad
 h\le\frac{\lambda}{200p^4 L^3 T}.
```

Use the coarsest dyadic spacing satisfying this inequality. The determinant of $`B_I`$ has magnitude at least $`2^{-bk}`$, so its inverse has max entry at most $T$. All following norms are maximum absolute entries. Multiplication across $j$ coordinates costs at most $j$ times the product of norms. Using $`XN=0`$ and the selector gives

```math
 \|Z-X\|\le 4pLh,\quad
 \|D_0-B\|\le 5p^2 L^2h=e,\quad
 \|Y'-Y\|\le 4p^2 Lh.
```

For the middle bound use $`\|\widehat C\|\le L`$. Since $`k^2 Te\le1/2`$, the inverse on $I$ exists and has max entry at most $`2T`$ by geometric series in maximum row-sum norm applied to the relative perturbation. Consequently

```math
 \|X'-X\|\le 4pLh+4k^2 TLe\le\lambda/2 .
```

The right factor error is also at most $`\lambda/2`$. With $`t=\log_2(1/h)=O(p(b+\log(pL)))`$, grid products through $`D_0`$ have common denominator dividing $`2^{3t}`$. The two inversions of order $k$ by cofactors on cleared integer matrices give common denominators and entry lengths of $`O(p(t+b+\log(pL)))`$ bits in the outputs. No sum uses a factor depending on the ambient row or column count.

[Rothvoß, Theorem 3 in the arXiv version](https://arxiv.org/pdf/1105.0036#page=6) selects independent constraints by volume and rounds a factor, preserving Boolean membership using a tolerance. Here both a target minor and a kernel basis are controlled, and the row factor is corrected to give exact products with one extra coordinate. This does not rationalize a factorization at the original shift. No priority claim.

## Which gaps transfer

[Chan, Lee, Raghavendra and Steurer](https://arxiv.org/pdf/1309.0563v3) treat approximating CSP objectives. Use the more specific quantitative [Part preprint, version 1, Proposition 4.4 and Theorem 4.6](https://arxiv.org/pdf/2611.01055v1#page=50). Give the first bit a fixed public trial value and plant odd Tseitin on cubic graphs using the other $N$ variables. Each injection of the edge names gives one false mask. Each vertex predicate becomes four proper ternary clauses, exactly one of them lost when it fails. There are no duplicate clauses for a connected loopless cubic graph on more than two vertices, even with parallel edges. Thus for the normalized satisfied fraction $`I_\phi`$ and $l$ vertices,

```math
 H_{\phi,x}-\epsilon=l(1-\epsilon/l-I_\phi(x)).
```

Use the [cubic giant-component and moving-charge proof](consistent-laws-on-three-visible-demand-blocks.md) on an odd demand, without subdividing an edge. A sufficiently small linear number of queried edges leaves a component with more than half the vertices. Put the defect there and use a uniform flow. Moving it along a path in that component leaves the queried values unchanged and proves overlap consistency. This supplies Sherali–Adams value one at degree linear in the edge count $a$. The integral optimum is $`1-1/l`$. For any fixed $`0\lt\gamma\lt1/4`$ take $`N=\lceil2^{Ca}\rceil`$ with $`C\gt4/(1-4\gamma)`$. Part's error scale at this degree is at most $`2^a\mathrm{poly}(a,\log N)N^{-1/4}`$. Thus $`N^{-\gamma}\le\epsilon\lt1`$ gives nonnegative rank $`N^{\Omega(\log N)}`$ already on the planted submatrix. No DNF flattening is needed. The unit endpoint follows by adding a constant factor to reduce the shift.

This excludes polynomial normalized decision bodies guaranteeing this much **total** violation on the planted masks. For instance, integral constraint data with all nonzero basis determinants of magnitude at most $`N^{\gamma}`$ have this property by Cramer's rule, in standard form with the normalized variables and integer objective. A generic polynomial rational description has only an inverse-exponential guarantee. Even an exact test can acquire an arbitrarily small minimum false loss by adjoining one strictly positive vector to the convex hull of the honest violation vectors. No previously empty zero-face intersection is filled. This example concerns the numerical guarantee of a particular test. The best shift at a given width is a separate question.

## Replay and decision

[Python transfer](../experiments/rational_factors_after_a_positive_shift.py) and [public checker](../experiments/check_activation_faces_on_public_matrices.py), signed `2afe1000f`. Use SymPy 1.14.0. Take four names, fix the first to zero, query the second at either value and select the four clauses reducing to the two signs of the last two names. The two pinned literals in each clause are chosen false. All sixteen masks per trial have nine feasible and seven infeasible outcomes by full affine projection. A uniform extra coordinate value $`2^{-90}`$ leaves minimum false sum $`2^{-89}`$. The seven-by-four matrix has nonnegative rank three after subtracting one quarter and four after subtracting one. This is the familiar [nested squares comparison, Gillis, Example 2](https://www.jmlr.org/papers/volume13/gillis12a/gillis12a.pdf#page=18). The checker gives the triangle and four incompatible positive entries directly. At shifts $`2^{-3},2^{-91},2^{-5}`$, three exact corrections took grid exponents 52, 493 and 63, including two irrational splits and one nonempty kernel. Uncorrected rounding missed all three products. The four-vertex parity control checked 46,080 violation counts on 720 injections, 120 distinct masks.

[Lean](../lean/CorrectingAnActivationFactor.lean) at `e0e3822d5` checks both matrix identities under the two stated pivot identities over any ring. The error estimates, existence and cost arguments are mathematical. Clean signed replay with Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` reports only `propext`, `Classical.choice` and `Quot.sound`.

```sh
python3 -B experiments/check_activation_faces_on_public_matrices.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/CorrectingAnActivationFactor.lean)
```

The sparse pilot exercised the outer pair. The proven deterministic block transfer applies to the longer print. A uniform constructor at all sizes would permit computing the first extendible bit and repeating at most twice per name. Charge reading or constructing the matrices, solving the rational systems, and verifying the final assignment. No such constructor follows. The lower bound applies to exact feasibility, including both empty and both feasible trials. It places no demand on a promise algorithm allowed arbitrary answers in those cases.

Searching monotone separation, weak LP gates, CSP approximation and nonnegative rank located Hrubeš's exact real comparison in the first minute of this test. That removed the real characterization as a target. The supervisor selected coefficient precision and soundness instead. About three minutes of literature comparison including the initial search. The tool is an exact precision transfer. The central question still requires an unrestricted witness operation or a lower bound covering it.
