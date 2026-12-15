# Two different projection tests on a moving quantum wire

[Repeated tests on noncentral directions](which-matched-directions-survive-another-quantum-wire-test.md) can remove a surviving oblique idempotent, and settle supports spanned by a product vector and one entangled vector.

Let $`W,Y`$ be the [two placements](one-sided-agreement-tests-for-a-fixed-quantum-wire.md) of an $m$-dimensional register on $n$ independent copies of a fixed finite bipartite state $`\rho`$. The producer changes sides. Allow two different finite shared pure resources independent of the physical input, of arbitrary ranks and spectra. All work is in the common output. On the supports of the physical marginals $`a,b`$ put
```math
 L=(W-Y)^\dagger(W-Y),\qquad
 e^2=\mathrm{Tr}(\rho^{\otimes n}L),\qquad
 d=\mathrm{Tr}((a\otimes b)^{\otimes n}L).
```
Matched pairs satisfy $`(X\otimes I-I\otimes X')\sqrt\rho=0`$. Write $`\mathcal M_A,\mathcal M_B`$ for the two resulting local algebras. They are anti-isomorphic by matching. For either side $s$, define
```math
                \mathcal D_s=\mathcal M_s\cap\mathcal M_s^\dagger.
```
This is the largest adjoint-closed subalgebra.

**Result.** Suppose $`\mathcal D_s`$ lies in the center of $`\mathcal M_s`$ on both sides. If there is no perfectly agreeing nonconstant bit obtainable by local measurements, then
```math
             d\le C_\rho m^{5/8}e^{1/4}\qquad(0\le e\le1).
             \qquad (1)
```
The constant depends only on the physical state. In particular this covers all commutative matched algebras. Noncommuting examples follow below. If the bit exists, coherently writing it at either end already violates continuity with a qubit, as in [the single-copy criterion](when-moving-a-wire-preserves-agreement-on-independent-memories.md).

The [one-sided estimate](one-sided-agreement-tests-for-a-fixed-quantum-wire.md) requires a scalar $`\mathcal D_s`$ somewhere. Here both may contain projections. The crucial distinction is between removing *the same* centered directions twice and removing *different* ones whose complements have trivial intersection.

## Two forms with different kernels

On one side suppress the subscript. The minimal nonzero orthogonal projections of the commutative algebra $`\mathcal D`$ split $`\mathcal M`$ into a direct sum of algebras. This uses centrality. Each summand contains no proper nonzero orthogonal projection, since any such projection extended by zero belongs to $`\mathcal D`$. Apply [the square criterion](one-sided-agreement-tests-for-a-fixed-quantum-wire.md#from-a-projection-test-to-a-positive-form) to each summand, using its normalized marginal compression. That step grants the adjoint row comparison of [Davidson, Kribs and Shpigel, Theorem 5.15](https://arxiv.org/pdf/math/0411521v1#page=24). Adding the resulting diagonal blocks gives a Hermitian matrix $H$ with
```math
 \mathrm{Tr}(HX)=0,\quad
 \mathrm{Tr}(HX^\dagger X)\ge0\quad (X\in\mathcal M),
 \qquad \ker\big[X\mapsto\mathrm{Tr}(HX^\dagger X)\big]=\mathcal D .
 \qquad (2)
```
The local marginal need not be block diagonal.

View the matched pairs as a Hilbert space by their left column inner product $`\mathrm{Tr}(aX^\dagger Y)`$, equal to the corresponding right one. Work on the centered part, orthogonal to identity. Pull back the two subspaces $`\mathcal D_A,\mathcal D_B`$ to this space and let $`P,Q`$ be the respective orthogonal projections onto their complements. Then
```math
                            P+Q\ge g I,\qquad g\gt0.
                            \qquad (3)
```
Indeed a common nonzero centered kernel vector would be a pair of nonscalar normal matrices, since both adjoint-closed algebras are central. They have the same minimal polynomial by matching powers. A polynomial selecting a proper nonempty part of the common spectrum gives a matched pair of nontrivial orthogonal projections, hence a common bit. Finite dimension now gives the gap. Commutation of $`P,Q`$ is unnecessary.

## What the label test can read

Use [the two correlation norms](one-sided-agreement-tests-for-a-fixed-quantum-wire.md#two-correlation-norms) and its notation. Use a separate paired basis for the two calculations. On the side under test take $`X_0=I`$, then complete a column-orthonormal basis of $`\mathcal D`$, then complete one of $`\mathcal M`$. For each basis matrix $`X_i`$ outside $`\mathcal D`$ the functional that reads coordinate $i$ vanishes on $`\mathcal M\cap\mathcal M^\dagger`$. Thus complex trace duality gives $F$ with
```math
          \mathrm{Tr}(X_jF)=\mathbf1_{j=i},\qquad
          \mathrm{Tr}(X_j^\dagger F)=0 .
```
Write $a$ for this side's marginal in this paragraph. In the purification plane spanned by $`\mathrm{vec}(X_j\sqrt a)`$, compression $N$ of the label operator $`(a^{-1/2}Fa^{-1/2})^{\mathsf T}`$ has matrix entries $`\mathrm{Tr}(X_j^\dagger X_k F)`$. **It kills the whole kernel of (2).** For $`X_k\in\mathcal D`$, $`X_k^\dagger X_j\in\mathcal M`$, which proves the assertion. Its vacuum row still reads coordinate $i$. Consequently the compression of the label operator obtained by replacing $F$ by $H$ dominates a positive multiple of $`N^\dagger N`$, including when (2) has several null directions.

This is the exact hypothesis needed for [the extra label output and the singleton test](one-sided-agreement-tests-for-a-fixed-quantum-wire.md#a-norm-test-for-one-matched-direction). The full matched span, including all null directions, stays in the truncated vector. Its degree counts all nonidentity sites. Only the singleton coordinates being tested are restricted. In particular the clipped second moment and the bound for the discarded norm are unchanged. Write $`T,U`$ for the two contractions with open resource indices, and $`G_{J,P}`$ for the singleton sum of that calculation over the $P$ coordinates on live sites $J$. This uses the entire remaining matrix with input weights $`a_{\bar J}\otimes\eta`$ and output weights $`a_{\bar J}\otimes\omega`$ on the left, and the reversed Schmidt probabilities and opposite marginal on the right. The two estimates give
```math
 G_{J,P}(T)\le C_\rho m^{3/4}\sqrt e,\quad
 G_{J,P}(U)\le C_\rho\sqrt m .
```
For $Q$, use the right basis and exchange the two bounds.

## One position and two payments

Choose one position $`j(S)\in S`$ in each nonempty centered support. It must be the same position in both calculations. Let $`v_{P,S}`$ denote the true overlap on $S$ with only the $P$ directions at that position, keeping all centered directions elsewhere. Define $`v_{Q,S}`$ likewise. Use the [designated-site estimate](one-sided-agreement-tests-for-a-fixed-quantum-wire.md#one-designated-site-per-support), separately in the two bases:
```math
       A=\sum_S |v_{P,S}|\le C_\rho m^{5/8} e^{1/4},
       \qquad B=\sum_S |v_{Q,S}|\le C_\rho m^{5/8} e^{1/4}.
```
Indeed for $P$ the sum on $`S\cap J=\{j(S)\}`$, weighted by $`\nu^{1-|S|}`$, is bounded by $`\sqrt{G_{J,P}(T)G_{J,P}(U)}`$. Here $`0\lt\nu\lt1`$ bounds centered geometric correlation by the [endpoint comparison](how-many-independent-copies-change-a-moving-wire.md#where-common-randomness-differs), granted at its stated scope. Keeping each site independently with probability $`1-\nu`$ cancels the weight. The identical calculation applies to $Q$.

Let $`x,y`$ be the two vectors of full matched coefficients off the vacuum, including the square roots of the respective input Schmidt probabilities. Keep their paired coordinates identified. Write $`u=e^2/(1-\lambda)`$, where $`\lambda\lt1`$ bounds the remaining column singular values. The [nonnegative word costs](one-sided-agreement-tests-for-a-fixed-quantum-wire.md#two-correlation-norms) give
```math
 \|x-y\|^2\le e^2,\quad d\le e^2+u+\|x\|^2+\|y\|^2.
```
Extend $`P,Q`$ to these vectors by applying them at the chosen position on each support. This preserves (3). The difference between the marked overlap and its fully matched part costs at most half the joint unmatched mass, hence
```math
 \Re\langle Px,Py\rangle\le A+u/2,\qquad
 \Re\langle Qx,Qy\rangle\le B+u/2.
```
Expand the two squared projected differences. Each is bounded by $`e^2`$. Together with (3) this gives
```math
                 gd\le(g+2)(e^2+u)+2(A+B),
```
proving (1). [Lean checks](../lean/AddingDifferentMarkedDirections.lean) verify this last comparison on the underlying real Hilbert space with the gap and overlap bounds as inputs.

## An entangled support where each separate projection test fails

For a diagonal algebra in a nonorthogonal basis, [Weaver v2, Theorem 4.6](https://arxiv.org/pdf/1902.09989v2#page=14) gives the antisymmetry test by connectivity. Two different bases can have disconnected overlap graphs with connected union. For example use $`(e_0,e_1,e_1+e_2)`$ and $`(e_0,e_0+e_1,e_2)`$. The following repeated-eigenvalue version also tests noncommuting directions. We use directly the regular pencil form in [Chitambar, Miller and Shi v1, Lemma 1](https://arxiv.org/pdf/0911.1803v1#page=5). No entanglement classification under local filters is required.

Work in dimension five on each side with zero-based indices and matrix units $`E_{ij}`$. Put
```math
 A_0=I+E_{31}+E_{32}+E_{42},\qquad B_0=I+E_{30}+E_{32}+E_{42},\qquad
 D_0=\mathrm{diag}(0,1,2,3,3).
```
Use any density with support the two-dimensional space of coefficient matrices
```math
                   A_0(\alpha I+\beta D_0)B_0^{\mathsf T}.
```
The marginals are faithful since the space contains an invertible element. Every nonzero element has rank at least three. Each proper nonzero subspace is an entangled ray with a perfect common bit from a Schmidt decomposition. Thus the support is entangled and **no proper continuous component** starts the [iterated support enlargement](changing-hidden-components-of-a-fixed-quantum-wire.md#replacing-a-hidden-part). A full-support component has the same algebras. The density cannot be obtained as a mixture of previously qualifying smaller components within this support. A nontrivial tensor factorization on both local supports is excluded by their prime dimensions. A factorization splitting the two sites would be a product.

Matching requires $`XP=P(X')^{\mathsf T}`$ on both coefficient matrices $P$. Using the invertible one first shows the pairs are exactly
```math
 X=A_0 T A_0^{-1},\qquad X'=B_0 T^{\mathsf T} B_0^{-1},
 \qquad T=\mathrm{diag}(t_0,t_1,t_2,C)
```
with arbitrary two-by-two $C$. Indeed the second matrix imposes commutation with $`D_0`$. In the left basis, index 0 is isolated, while 1 and 2 overlap. Their couplings to the last block are $`(1,0)`$ and $`(1,1)`$. For a self-adjoint $X$, the first three scalars are real and $C$ Hermitian by the diagonal Gram blocks. The overlap forces $`t_1=t_2`$, and the two independent coupling vectors force $`C=t_2 I`$. On the right interchange 0 and 1. Thus both adjoint-closed parts are two-dimensional and central, and only scalars meet both tests.

The [direct check](../experiments/two_local_squares_on_an_entangled_matrix_pencil.py) uses explicit positive forms. For either basis matrix $V$, let $`G=V^\dagger V`$ and $`H=V J V^\dagger`$. In $J$, negate the off-diagonal blocks of $G$, set each singleton diagonal to $`\sum_{j\ne i}|G_{ij}|^2/G_{ii}`$, and set the last diagonal block to $`\sum_{i=0}^2 v_i v_i^\dagger`$ with $`v_i=G_{\{3,4\},i}`$. Then $`JG`$ has zero diagonal blocks. The left form in (2) is
```math
 |t_1-t_2|^2+\sum_{i=0}^2\|(C-t_i I)v_i\|^2,
```
and the right uses the other basis, $`t_0`$ instead of $`t_1`$ in the first term and $`C^{\mathsf T}`$ in the sum. Their individual ranks are five out of seven. Their sum has rank six.

For the density in the script the projection gap is $`0.96953545`$. On the central ray missed by the first test the other payment is $`0.99907191`$ per unit mass. With two copies and an actual qubit, ranks two and three for the respective Schmidt lists give $`e^2=0.0014039764`$ and $`d=0.0062858082`$ by direct contraction. The two projected masses are $`0.00394461,0.00264413`$, together covering the required fraction of $`0.00508708`$. All live subsets and ten label dilations are tested. The true joint purification has dimension four on its reference. The label tests add no physical resource.

### Opening just one prior index can fail

Even at $`e=0`$ the other input prior need not reproduce a chosen projector. Leave the physical pencil alone. In the first placement output a shared pair of probabilities $`0.7,0.3`$ with the left half as wire and the other half at the right. In the second use trivial prior and let the right prepare both halves. Projecting the first input pair onto its first Schmidt term has squared residual $`0.21`$ from the best scalar multiple of the unmodified pair, the only change available on the other **input prior**. Even moving the plus projection across the first pair alone requires similarity by $`\mathrm{diag}(\sqrt{0.7},\sqrt{0.3})`$ after transposition, giving norm $`1.09108945`$. The proof keeps both weights in their original positions.

The geometric estimate, channel projection theorem and previous label test are granted as linked. The extra ingredient is adding the two different marked overlaps. The argument leaves noncentral adjoint-closed parts open in general and gives no complexity class implication.
