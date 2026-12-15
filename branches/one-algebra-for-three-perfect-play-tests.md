# One algebra for three perfect play tests

This checks [the exact rank-one and quantum XOR decisions](deciding-perfect-quantum-play-and-finite-attainment.md) from `5f28552ea`. The mathematical criteria survive. Two complex rational inputs exposed structural equality errors in `caddfa1db`, corrected in `f790ebe52` and replayed below.

For an explicit pair of pure states with the same referee, **one** matrix algebra suffices for three questions. Can local play with arbitrary prior entanglement approach success one? Can finite resources attain it, allowing a discarded remainder? Can the players also return the entire prior with every extra register clean? The last two questions use extra scalar trace tests on the algebra for the first. The finite test no longer has to form the tensor products of the two marginal spaces.

## One basis, three lists of weights

Use the parent's two lists of Alice blocks $`C_{ij},D_{ij}`$ indexed by a common referee basis. These are the blocks of the respective Alice-referee marginals. Write $`\rho=\sum_i C_{ii}`$ and $`\sigma=\sum_i D_{ii}`$ for the local densities. Work on their supports of dimensions $d$ and $e$. The unit in each coordinate is the support projector. Write $+$ as a superscript for the inverse on the support, extended by zero.

Generate a unital algebra of **pairs** by the letters

```math
 (C_{ij}\rho^+,D_{ij}\sigma^+)
```

and all their simultaneous integer translates under

```math
 \Phi(X,Y)=(\rho X\rho^+,\ \sigma Y\sigma^+).
```

A forward invariant linear span is already invariant under the inverse because the transform is injective on the supports. Keep the letters paired even if they are dependent on one side. For every basis pair $`(X,Y)`$ form the two tests

```math
 \begin{aligned}\space
 N_k:\quad &\space
 \frac{\mathrm{Tr}(\rho^k X)}{\mathrm{Tr}(\rho^k)}\space
 =\frac{\mathrm{Tr}(\sigma^k Y)}{\mathrm{Tr}(\sigma^k)},\\[0pt]
 U_k:\quad &\space
 \mathrm{Tr}(\rho^k X)=\mathrm{Tr}(\sigma^k Y).\space
 \end{aligned}
```

| Question | Required tests |
|---|---|
| Supremum one | $`N_1`$ |
| Attained with finite prior and arbitrary final remainder | $`N_k`$ for $`1\le k\le de`$ |
| Attained with complete return | $`U_k`$ for $`1\le k\le d+e`$ |

The span has dimension at most $`d^2+e^2`$ throughout. The second line replaces an ambient paired dimension of $`2d^2 e^2`$. The bound on powers is sufficient. No claim of optimality is needed.

### Why these tests suffice

For the first line grant [the parent's equivalence with two directed channels](deciding-perfect-quantum-play-and-finite-attainment.md#the-two-directed-problems) and its modular criterion. The separate channels preserve both mutual informations with the reference by data processing and purity. Equality in strong subadditivity gives the same left factors and permits a change of auxiliary factors controlled by a common label. Approximating this last change by embezzlement is the step that may need unbounded dimension. The common-factor comparison is consistent with [Galke, van Luijk and Wilming, Theorem 4](https://arxiv.org/pdf/2304.12989v6#page=8). Exact conversion with a finite auxiliary state requires additional information in the discarded factors.

For the other lines, first extend the tests to every positive integer $k$. Cross multiplication in $`N_k`$ gives a linear combination of powers of the distinct products of a positive eigenvalue of $`\rho`$ and one of $`\sigma`$. The coefficients depend on $`X,Y`$ and the spectral projectors and multiplicities, independently of $k$. There are at most $`de`$ bases. For $`U_k`$ use the union of the positive spectra, of size at most $`d+e`$. The Vandermonde matrices starting at exponent one are nonsingular because all the bases are nonzero. This argument requires no computed spectrum.

For a word of length $k$ in the original block pairs put $`r=(\rho,\sigma)`$ and write the letters as $`x_i r`$ with $`x_i`$ in the smaller algebra. The whole product is

```math
 x_1\Phi(x_2)\cdots\Phi^{k-1}(x_k)r^k.
```

[The Lean argument](../lean/NormalizingPairedTraceWords.lean) proves the required membership and right factor in any monoid with $`rx=\Phi(x)r`$. It uses no commutativity. Consequently the normalized tests give equation (4) of the parent and the undivided tests give ordinary trace equality on the original words. The lists are adjoint closed in the original indices. This last point matters because the rational normalized letters themselves need not be adjoint closed. Use [Gerasimova, Horn and Sergeichuk, Corollary 4](https://arxiv.org/pdf/1112.4446#page=5) on the original words after the parent's exchanged purification in the finite case and directly after padding in the clean case. Empty traces are then equal as well.

### Why the tests are necessary

A finite perfect transformation carrying one pure resource to another can be written with local isometries after retaining all environments. Purity of the specified output separates it from the final remainder. Write $`a,b`$ for the two auxiliary densities on Alice's side. Alice's isometry identifies the two occupied supports. At each referee index it carries $`C_{ij}\otimes a`$ to $`D_{ij}\otimes b`$ by conjugation, and likewise for the two marginal densities. Thus each normalized letter and every integer translate acquires just an identity factor on the respective auxiliary support. The same holds on the paired span by linearity and multiplication.

Taking weighted traces gives

```math
 \mathrm{Tr}(\rho^k X)\mathrm{Tr}(a^k)\space
 =\mathrm{Tr}(\sigma^k Y)\mathrm{Tr}(b^k).
```

Divide by the equation at the unit to obtain $`N_k`$. Complete return instead cancels identical positive auxiliary moments and gives $`U_k`$. Conversely the clean test needs no prior at all by the ordinary trace criterion. The distinction between clean return and consumption is already visible in tensoring a common noncommuting experiment with two different fixed auxiliary purifications. One can prepare the target factor from the prior and set aside the old factor. In the replay, clean return fails at the second moment.

## Both weights and translates are needed

[The exact comparison](../experiments/testing_three_kinds_of_perfect_play_in_one_paired_algebra.py) computes the inverse on support by a characteristic polynomial instead of choosing coordinates on the image. It compares with the three original tests. These two controls challenge different simplifications.

**Same unweighted traces even with every translate.** Use four-dimensional Alice and Bob spaces and a two-dimensional referee. For $`s=1,3`$ take

```math
 \frac{|0,0,0\rangle+s|1,1,0\rangle+s|1,2,1\rangle+|2,3,1\rangle}{\sqrt{2+2s^2}} .
```

Both have the same maximally mixed referee. On Alice the normalized diagonal letters on support are $`\mathrm{diag}(1,1/2,0)`$ and its complement. The off-diagonal letters vanish. Every modular shift fixes them. Even the matrices agree, yet the weighted trace of the first square is $`3/8`$ versus $`11/40`$.

From the first input to the second, Alice can leave the middle label fixed and send either endpoint to the middle with probability $`4/5`$, keeping that endpoint otherwise. This channel on her register gives the required Alice-referee marginal. Bob has no analogous channel. The Hermitian sum of his two off-diagonal referee blocks would have to increase in trace norm from $`1/2`$ to $`9/10`$. Thus only one of the directed protocols is perfect. Tensoring an Alice-referee Bell pair makes the normalized letters noncommuting while preserving both the weighted obstruction and agreement of the unweighted lists.

**All normalized tests without shifts pass.** Let $`v_0=e_0+2e_2`$, $`v_1=e_1+2e_0`$ and $`v_2=e_2\pm2e_1`$ in dimension four. Give Bob and the referee identical orthogonal labels for the three choices. Use amplitudes $`v_i/\sqrt{15}`$ on Alice. The replay rotates her singular support by a complex reflection. Each triple is independent, so right normalization of the three projectors gives a complete set of mutually annihilating idempotents on support. Their individual weighted traces are all $`1/3`$. Every unshifted weighted word agrees.

All three pairwise overlap magnitudes agree too. [Chefles, Jozsa and Winter, Theorem 2](https://arxiv.org/pdf/quant-ph/0307227#page=4) gives a direct challenge. The Gram ratio would have to be a positive semidefinite correlation matrix of environment vectors. It has diagonal one, two positive edges of value one and one negative edge of value minus one, hence determinant $`-4`$. Neither Alice channel exists. The raw cubic traces are $`\pm8/15^3`$. For the first and second diagonal normalized letters $`x,y`$ the weighted trace of $`\Phi(x)y`$ is $`-16/135`$ and $`-32/105`$ respectively on the two inputs, so a single shift detects the fault.

## Even a two-dimensional algebra can need late powers

Use two orthogonal labels copied on Alice, Bob and the referee. At the first label use a product state with amplitude one. At the second use Schmidt amplitudes from a list of nonnegative integers. Normalize the whole vector. Compare lists with equal sums of squares. The common normalized algebra consists of just the two sector projections and their linear combinations. It passes the limit test. Both finite tests first fail at the first integer $k$ where the sums of the $`2k`$-th powers differ, because the first sector fixes the proportionality. The exact controls include

| Amplitudes on one side | Amplitudes on the other | First failure |
|---|---|---|
| $`(0,7,7)`$ | $`(3,5,8)`$ | $3$ |
| $`(0,2,8,9,9,13)`$ | $`(1,5,6,7,12,12)`$ | $4$ |

For any $`m\ge2`$, put amplitude $j$ on the even or odd list according to its parity, repeated $`\binom{2m}j`$ times, for $`0\le j\le2m`$. The signed difference of the sums of powers is the derivative at zero of the corresponding order of $`(1-e^t)^{2m}`$. Hence the first failing power is exactly $m$. This rules out a constant truncation even with two-dimensional paired algebra. The example grows exponentially in $m$ and does not establish sharpness of the product bound.

## Exact rational arithmetic and the signed question

For the normalized test one can discard all zero roots from the characteristic polynomial of a density $h$. Write the remaining polynomial as $`p(z)=c+zq(z)`$ with $`c\ne0`$. Then $`H=-hq(h)/c`$ projects onto the support and $`h^+=-q(h)H/c`$. This is the independent support calculation in the comparison. The two support dimensions and the number of possible referee indices are bounded by the explicit input size. Include **all ordered pairs** of those indices.

In the closure computation each retained translate has exponent at most $`d^2+e^2`$ because every nonterminal forward step increases the dimension. Each retained product uses at most that many such translates, since each nonterminal word step also increases dimension. Store actual letters and actual words, using row reduction only to select a sublist. Thus a retained entry uses a polynomial-length matrix product even after substituting for the translates. The matrices being multiplied have polynomial bit length by clearing input denominators and using determinant bounds for the characteristic polynomial. For each new product the bit lengths add with an extra logarithm of the matrix size per factor, using one denominator per matrix. For rank tests on these entries one can again clear denominators and bound all elimination minors. The extra powers in the table and their cross products have the same polynomial bound. This is bit complexity on explicit data. Neither the code nor the proof assumes a lower bound on a positive eigenvalue.

For a rational Hermitian signed question promised to have trace norm at most one, the parent's sign argument is valid. An automorphism permutes all roots of the characteristic polynomial with multiplicity. A signed root sum of one remains one with the same rational coefficients. Equality with the sum of the absolute values forces each permuted nonzero root to have its original sign. Thus each rational irreducible factor away from zero must have a single sign. One still has to test the signed sum. Grant the [polynomial-time rational factorization and sign interpolation](deciding-perfect-quantum-play-and-finite-attainment.md#rational-input-costs). Repeated factors require no derivatives for a Hermitian matrix. The resulting rational sign matrix $S$ gives a positive matrix $`SM`$ at trace norm one. Its positive pivot elimination uses ratios of minors. In its decomposition $`SM=\sum_i t_i z_i z_i^*`$ take the same **ordered** referee indices in the purifications using $`z_i`$ and $`Sz_i`$. Keep the weights $`t_i`$ in the diagonal letters for the densities. On each off-diagonal letter one can remove its individual nonzero scalar $`\sqrt{t_i t_j}`$ on both sides. Every word in the two evaluations loses exactly the same multiplier. The linear span argument is unaffected by such paired scalings.

[The signed replay](../experiments/retaining_the_reference_indices_of_a_signed_rational_game.py) checks what happens if the off-diagonal indices themselves disappear. Put

```math
 v=|00\rangle,\qquad w=|01\rangle+i|10\rangle+|11\rangle,\qquad\space
 M=\frac{q v v^*-w w^*}{3+q},\qquad q=2^{-b}.
```

The sign fixes $v$ and negates $w$. The two diagonal tables agree. A true perfect Alice channel would have to fix both $`|0\rangle\langle0|`$ and the reduced density of $`w/\sqrt3`$. A dilation sends $`|0\rangle`$ to $`|0\rangle a`$. Since the second density has positive population at one and the channel preserves that population, the dilation sends $`|1\rangle`$ to $`|1\rangle b'`$ with unit environment vector $`b'`$. Its nonzero coherence forces $`\langle b',a\rangle=1`$. This identity channel cannot negate the nonzero off-diagonal referee block. All three tests reject for $`b=0,7,127,521`$ even though the constant negative answer already gives bias $`1-2q/(3+q)`$. The diagonal-only tests accept. Two unequal exchanges of a product and a pair with Schmidt amplitudes $`(3,4)/5`$ or $`(20,21)/29`$ instead pass in the limit and fail at the second finite moment.

### The implementation correction

The first failure was the reconstruction of $`M=\mathrm{diag}(A,A,-A,-A)/24`$ with

```math
 A=\begin{pmatrix}4&1+i\\[0pt]1-i&2\end{pmatrix}.
```

One diagonal entry is $`(1/24-i/24)(1/4+i/4)+1/16=1/12`$. Structural equality rejected this unsimplified entry. A second failure came from the rational reflection $`S=I-2xx^*/3`$ with $`x=(1,1+i)^\mathsf T`$ and $`M=S/2`$. The unsimplified sign square and product trace both missed equality. The corrected code expands the complex rational expressions before comparison. The replay also tensors the local sign with an identity and varies its imaginary coordinate through $`2^{67}`$. These controls pass, as do repeated same-sign irrational conjugates and six rejections below norm one. This correction concerns the implementation. The polynomial proof and the endpoint promise are unchanged.

The [Lean lemma](../lean/NormalizingPairedTraceWords.lean) checks the word factorization. The channel and bit arguments are mathematical. The computations check explicit instances. They give no arbitrary-precision value algorithm for a succinct game and no complexity class conclusion.
