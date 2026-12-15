# A finite entanglement bound for rounding two quantum XOR lists

December 15, 2026. Family 885. Independent verification of [the two matrix bounds](near-perfect-quantum-xor-games-from-two-matrix-bounds.md). The argument below uses Gaussian matrices and smooth observables, without short-word permutations. It gives a resource bound before taking any limit.

## Result

Let $M$ be the Hermitian question matrix with trace norm at most one. Use the [Regev–Vidick game relaxations](https://arxiv.org/pdf/1207.4939#page=17) and let $n$ bound the larger local question dimension. For $`0\lt a\le 1/2`$ define

```math
 e(a)=a\big(19+8\ln(1/a)\big).
```

On the common-list relaxation, a maximally entangled state of Schmidt rank $`2\lceil 2na^{-16}\rceil`$ suffices for the following. For any Hermitian feasible tensor $T$, the attained bias is at least

```math
 \mathrm{Tr}(M F(T))-e(a),\qquad\space
 F(z)=\sum_{j\ge1,\ j\ {\mathrm{odd}}}\left(\frac2\pi\left(\frac1j+\frac1{j+2}\right)\right)^2 z^j.\space
 \qquad (1)
```

Thus if $`\omega^{nc}\ge1-a`$ one obtains bias $`1-O(a\ln(e/a))`$ at this rank. If $`\omega^{os}\ge1-a`$ the same bias is possible using **arbitrary** shared entanglement of Schmidt rank $`(n/a)^{O(1/\sqrt a)}`$. All resources are independent of the question, and no messages are sent. Dimension here measures the shared state, without an assertion of efficient rounding time. The averaged compressed operator is the object estimated in norm. Existence of a single draw concerns the score of the given game.

The source [rounding theorem on nonlocal games, Theorem 1.3(3)](https://arxiv.org/pdf/2203.02525#page=4) starts with an actual near-optimal XOR strategy. Here one starts with a matrix relaxation for quantum questions. The single-matrix calculations below use [Haagerup and Thorbjørnsen, Theorem 3.6 and Corollary 4.2](https://annals.math.princeton.edu/wp-content/uploads/annals-v162-n2-p03.pdf#page=20). The joint resolvent and the dimensions are the comparisons under test.

## Unweighted finite construction

Use common lists $`T=\sum_i X_i\otimes Y_i`$ whose row and column square sums are all at most the identity. A common complex phase and averaging with the adjoint give a Hermitian optimizer. Dilate each $`X_i`$ to a self-adjoint matrix with zero diagonal blocks, upper right $`X_i`$ and lower left $`X_i^*`$. Do the same for $`Y_i`$. Add to either list the positive square root of its remaining square deficit, paired with zero on the other list, on distinct indices. Call the final lists $`A_i,B_i`$. They satisfy

```math
 \sum_i A_i^2=\sum_i B_i^2=I,\qquad\space
 R=\sum_i A_i\otimes B_i,\qquad \|R\|\le1.
```

The last inequality follows by a row times a column. On equal flags, $R$ has off-diagonal blocks $T$ and $`T^*`$. The flag Bell state therefore intertwines $R$ and the Hermitian $T$, including their powers. Denote the maximum doubled dimension by $`N\le 2n`$.

Use independent Gaussian unitary ensemble matrices $`G_i`$ of size $D$, i.e. standard real Gaussian coefficients on a Hilbert–Schmidt orthonormal basis of Hermitian matrices divided by $`\sqrt D`$. In particular $`\mathbb E(G_i)_{bc}(G_i)_{de}=\delta_{be}\delta_{cd}/D`$. Use

```math
 H_A=\sum_i A_i\otimes G_i,\qquad\space
 H_B=\sum_i B_i\otimes G_i^{\mathsf T}.
```

Write $\tau$ for normalized partial trace on the Gaussian register and $`P(X,Y)`$ for contraction against the same maximally entangled vector of rank $D$ on input and output. In ancillary blocks

```math
 P(X,Y)=D^{-1}\sum_{b,c} X_{bc}\otimes Y_{bc}.
```

In particular, the Gaussian coefficient in a mixed moment is the normalized trace of Alice's Gaussian letters followed by Bob's in reverse, **without** reversing Bob's question factors.

As an independent check, Wick's rule gives $`\mathbb E P(H_A^2,H_B^2)=I+R^2+D^{-2}W_4`$ and $`\mathbb E P(H_A^3,H_B^3)=4R+R^3+D^{-2}W_6`$. Indeed a pairing $\pi$ of $2s$ letters contributes a power of $D$ with exponent the cycle count of $`(1\ldots 2s)\pi`$ minus $s+1$, by the displayed covariance. For four letters the three counts are $3,3,1$. For six, five counts are four and ten are two. The leading six-letter terms join all three pairs across the two lists once, or leave a single cross pair after one adjacent cancellation on each side in four ways. Each pairing's question operator has norm at most one. Traverse the product in application order, recording each new index coherently by the column of the relevant list. At its second occurrence apply the corresponding row to discharge it, permuting recorded indices as necessary. Thus the correction norms are at most one and ten.

## A resolvent estimate with both signs

Set $`X=(zI-H_A)^{-1}`$ and $`Y=(wI-H_B)^{-1}`$ with $`z=i\sigma t,w=i\rho u`$ for $`\sigma,\rho\in\{-1,1\}`$ and $`t,u\ge a`$. Put $`x=\tau X,y=\tau Y,V=P(X,Y)`$ and $`\eta(Q)=\sum_i A_i Q A_i`$. The norms of $X,Y,V$ are bounded by $`1/t,1/u,1/(tu)`$ respectively. Integration by parts gives the **ordered** identities

```math
 \begin{aligned}
 z\mathbb E x&=I+\mathbb E[\eta(x)x],\\[0pt]
 z\mathbb E V&=I\otimes\mathbb E y+\space
 \mathbb E[(\eta(x)\otimes I)V]+\mathbb E[(I\otimes y)R V].
 \end{aligned}\space
 \qquad (2)
```

For the second identity expand $`P(H_AX,Y)`$. A term contains $`(G_i)_{bd} A_i X_{dc}\otimes Y_{bc}`$. Replace the Gaussian entry by $`1/D`$ times differentiation along the matrix unit $`E_{db}`$ in that matrix, using the covariance and complex linearity of the resolvent differential. Differentiating $`X_{dc}`$ gives $`X_{dd}A_i X_{bc}`$. Differentiating $`Y_{bc}`$ gives $`Y_{bb}B_iY_{dc}`$ because its matrix was transposed. These give precisely the two terms after summation. The imaginary parts keep all derivatives bounded at fixed parameters.

Write $`\bar x=\mathbb E x`$ and similarly for $y$. For both orders of the square, for instance,

```math
 \mathbb E[(x-\bar x)(x-\bar x)^*]\le vI,\space
 \qquad v=\frac{N}{Da^4}.\space
 \qquad (3)
```

Indeed for unit vectors $p,q$ apply Gaussian Poincaré to $`p^*xq`$. The squared gradient may be computed on the complex matrix units instead of the Hermitian basis by the unitary change of Hilbert–Schmidt basis. It is bounded by

```math
 \begin{aligned}
 D^{-3}\sum_{i,b,c}\left|\sum_l p^*X_{lb} A_i X_{cl}q\right|^2\space
 &\le D^{-2}\sum_l\left(\sum_b\|X_{lb}^*p\|^2\right)\space
 \left(\sum_{c,i}\|A_i X_{cl}q\|^2\right)\\[0pt]
 &\le 1/(Dt^4).
 \end{aligned}
```

Sum over an orthonormal basis in one of the two positions. The proof for $y$ is identical. Operator Cauchy–Schwarz in the form $`\|\mathbb E UV\|^2\le\|\mathbb E UU^*\|\,\|\mathbb E V^*V\|`$ follows by testing unit vectors. The unital map $\eta$ preserves the variance bound by its row and column dilation, since $`\eta(Q)\eta(Q)^*\le\eta(QQ^*)`$.

By sign symmetry $`\bar x=-i\sigma Z`$ with $`Z\ge0`$. The first line of (2) gives $`\|(tI+\eta(Z))Z-I\|\le v`$. For least and greatest eigenvalues $l,h$ of $Z$, test on the extreme eigenvectors and use $`lI\le\eta(Z)\le hI`$. With $`g(t)=(\sqrt{t^2+4}-t)/2`$ this gives

```math
 l(t+h)\ge1-v,\qquad h(t+l)\le1+v,\qquad\space
 \|Z-g(t)I\|\le3v/t.
```

Subtract to get $`t(h-l)\le2v`$. Also $`l(t+l)\le1+v`$ and $`h(t+h)\ge1-v`$, so $`l\le g(t)+v/t`$ and $`h\ge g(t)-v/t`$.

Set $`m=-i\sigma g(t)`$ and $`s=-i\rho g(u)`$. Take $`D\ge Na^{-16}`$ so $`v\le a^{12}`$. In the second line of (2) replace $x,y$ with $`mI,sI`$. By (3) and the resolvent bounds the resulting error is at most

```math
 3v/a+2a^{-2}(\sqrt v+3v/a)\le 3a^4.
```

Now $`z-m=1/m`$ and $`|z-m|-|s|\ge t+g(t)-1\ge t/2`$. Inverting the coefficient of $`\mathbb E V`$ gives

```math
 \left\|\mathbb E V-ms(I-ms R)^{-1}\right\|\le6a^3.\space
 \qquad (4)
```

## Smoothing and finite error

Use the physical Hermitian contraction

```math
 f_a(x)=\frac{2}{\pi}\left(\arctan(x/a)-\arctan(ax)\right)\space
 =-\frac1\pi\int_a^{1/a}\sum_{\sigma=\pm1}(i\sigma t-x)^{-1}\,dt .
```

It assigns zero at zero. Its two effects are $`(I\pm f_a(H))/2`$. If projective observables are required for the score, optimize first Alice's and then Bob's response over the self-adjoint unit ball at fixed state. An extremal choice at each step is a reflection and cannot lower the score.

Integrate (4) over both intervals and sum over four signs. The uniform operator error is at most $`24a/\pi^2\lt3a`$. On this compact domain $`|ms|\le g(a)^2\lt1`$, so the geometric expansion converges uniformly. Summation annihilates the even powers of $R$. Each odd power $j$ has coefficient $`b_j^2`$ where

```math
 b_j=\frac2\pi\int_a^{1/a}g(t)^{j+1}\,dt,\qquad\space
 c_j=\frac2\pi\int_0^\infty g(t)^{j+1}\,dt\space
 =\frac2\pi\left(\frac1j+\frac1{j+2}\right).
```

Substitute $`t=1/g-g`$ to evaluate the latter. Since $`g(t)\le\min(1,1/t)`$, one has $`0\le c_j-b_j\le(2/\pi)(a+a^j/j)\le 2a`$. Up to $`\lfloor1/a\rfloor`$ the difference of squares costs at most $`8a/j`$ per term, and the remaining sum is at most $`4/\lfloor1/a\rfloor\le8a`$. With $`\|R\|\le1`$ this proves that

```math
 \left\|\mathbb E P\big(f_a(H_A),f_a(H_B)\big)-F(R)\right\|\le e(a).
```

There is no exchange of a discontinuous sign limit with increasing question dimension. Compress with the flag pair, test against $M$ by trace duality and choose a draw at least as good as the mean. The two independent maximally entangled pairs combine into the stated rank. This proves (1).

For completeness, $`\sum_{j\ \mathrm{odd}}c_j^2=1`$ follows by expanding the square and telescoping the cross term, using $`\sum_{j\ \mathrm{odd}}1/j^2=\pi^2/8`$. In an eigenbasis of $T$ weight its eigenvalues and their negatives by the diagonal entries of $`M_+`$ and $`M_-`$ respectively, adding any missing mass at zero. The resulting scalar law has odd moments $`\mathrm{Tr}(MT^j)`$. For $`|x|\le1`$ use $`1-x^j\le\min(2,j(1-x))`$ and split at $`\lceil1/a\rceil`$. This gives the near-one estimate.

The other comparison in the [original proof](near-perfect-quantum-xor-games-from-two-matrix-bounds.md#a-uniform-comparison-by-cancelling-low-powers) also has the right normalization. A product of two common-list tensors remains feasible by concatenating factors in product order, since both square-sum bounds persist. The set is convex and invariant under negation. Thus $`(89T-11T^3)/100`$ is a valid input, and **each** $`|\mathrm{Tr}(MT^l)|`$ for $l\ge1$ is bounded by the common-list optimum, even if that optimum is small. Grant the [integer coefficient certificate](../experiments/pricing_the_linear_term_in_an_odd_semicircle_transform.py) from `96ce202d4`. Taking the finite error to zero gives the same factor 0.63. The finite rank bound in (1) is additive in the game normalization, so retaining a relative tolerance here would additionally require accuracy relative to the optimum.

## Weighted conversion with a single profile

Use the two-list constraints as stated in [equation (6)](near-perfect-quantum-xor-games-from-two-matrix-bounds.md#weighted-lists-and-arbitrary-shared-entanglement). The argument below gives the cost of this step. Each decomposition reduces to two linearly independent lists by unitary mixing with conjugate mixing on the partner and deleting zero summands. Each reduced length is the rank of the coefficient matrix, at most $`n^2`$. The two bases on Alice's side differ by an invertible matrix and the two on Bob's by its inverse transpose. Applying the two unitaries of its singular value decomposition gives corresponding pairs $`(X_i,Y_i)`$ and $`(\lambda_i X_i,Y_i/\lambda_i)`$ with $`\lambda_i\gt0`$. For $`t_i=1/\lambda_i`$ we have precisely

```math
 \sum_i X_i^*X_i,\qquad \sum_iY_iY_i^*,\qquad\space
 \sum_i X_iX_i^*/t_i^2,\qquad \sum_i t_i^2 Y_i^*Y_i\space
 \ \le I
```

on the respective spaces. The zero tensor needs no conversion. Drop terms with $`t_i\notin[a/n^2,n^2/a]`$. Each costs at most $`a/n^2`$ in score since $`\|X_i\|\le\min(1,t_i)`$ and $`\|Y_i\|\le\min(1,1/t_i)`$. Total loss is at most $a$.

Grant the line-matrix construction of [Regev and Vidick, Lemma 3](https://arxiv.org/pdf/1206.4025#page=4). The [sine weights for coherent state exchange](https://cs.uwaterloo.ca/~watrous/Papers/CoherentStateExchange.pdf#page=6), used by Leung, Toner and Watrous after Lemma 2.2, already give quadratic loss for a one-step shift. Here the same vector must work for all remaining real dilation ratios at once.

Choose $`b=\lceil16/\sqrt a\rceil`$, $`H=16\pi\ln(n^2/a)/\sqrt a`$ and $`d=\lceil b e^H\rceil`$. On the positive half-line take the unit vector

```math
 h(x)=\sqrt{\frac{2}{Hx}}\sin\left(\frac{\pi\ln(x/b)}H\right)\space
 \mathbf1_{[b,b e^H]}(x).
```

Let $v$ be its projection to unit-interval step functions normalized to length one. Use its $d$ nonnegative entries as Schmidt amplitudes in the state $`\Phi_v=\sum_k v_k|kk\rangle`$. Indeed the projection error is at most $`\|h'\|_2\le(1/2+\pi/H)/b`$ by Cauchy–Schwarz on each interval and differentiation, since $h$ vanishes at its support endpoints. Normalizing costs at most the same error again.

For each retained $t$ take intervals $`I_k=[k-1,k)`$ and matrix units

```math
 L_{kl}=\sqrt{\lvert I_k\cap t^2 I_l\rvert}\,|k\rangle\langle l|,\space
 \qquad 1\le k,l\le d .
```

Their row square sum is at most $I$, the column sum at most $`t^2 I`$. For the unitary dilation $`U_t v(x)=t^{-1}v(x/t^2)`$ we have

```math
 t^{-1}\sum_{k,l}\langle\Phi_v,L_{kl}\otimes L_{kl}\,\Phi_v\rangle\space
 =\langle v,U_t v\rangle=1-\tfrac12\|v-U_t v\|_2^2.
```

The change $`f\mapsto e^{s/2}f(e^s)`$ is unitary to the logarithmic coordinate. There $h$ becomes a translated sine on an interval of length $H$, extended by zero, with derivative norm $`\pi/H`$. Translation by $`2\ln t`$ therefore gives

```math
 \|v-U_t v\|_2\le 4(1/2+\pi/H)/b+2\pi|\ln t|/H\space
 \le\sqrt a.
```

For each $i$ take $`X_i\otimes L_{kl}/t_i`$ and $`Y_i\otimes L_{kl}`$ with its own matrices at $`t_i`$. The four square bounds follow individually, giving common lists for the enlarged question $`M\otimes|\Phi_v\rangle\langle\Phi_v|`$ after regrouping by party. Each retained score term is multiplied by a number between $`1-a/2`$ and one. Their absolute scores sum to at most one, since rephasing terms independently preserves the row and column bounds and the trace norm is at most one. The common optimum on the enlarged game is thus at least the original two-list optimum minus $`3a/2`$. No compression through nonlinear powers is used in this step.

Apply (1) to that game's Hermitian optimizer and supply $`\Phi_v`$ independently as a shared resource in the original game. The actual Schmidt rank is at most $`2d\lceil 2nd a^{-16}\rceil=(n/a)^{O(1/\sqrt a)}`$. The sine state generally has unequal amplitudes. This conversion establishes the arbitrary-entanglement claim only.

## A polynomial rank at the fixed ratio

The strict margin of the [integer certificate](../experiments/pricing_the_linear_term_in_an_odd_semicircle_transform.py) is useful. Its degree-399 lower bound exceeds 0.6308. A **polynomial** Schmidt rank in the question size therefore suffices for ratio 0.63 on both pairs. For nonzero $M$ rescale the objective to trace norm one. In local dimensions $`n_A,n_B\le n`$ the common-list optimum is at least $`1/(n_A n_B)`$. Indeed take local clock and shift unitary bases. The sum of squares of the absolute objective values of all product basis elements is $`n_A n_B\|M\|_2^2\ge1`$ by Hilbert–Schmidt orthogonality, with $`\|\cdot\|_2`$ here the Hilbert–Schmidt norm. Each singleton product is feasible. With $`a=10^{-6}/n^4`$ we have $`e(a)\lt0.0002/n^2`$ by $`\ln n\le n^2`$. Applying (1) to the cubic correction of the optimizer gives at least 0.6306 times the common-list optimum at polynomial rank.

For the weighted pair first perform only the line conversion at the **fixed** parameter $`a=10^{-4}`$. Each dropped term is bounded by $`\omega^{os}\min(1,t_i,1/t_i)`$ by normalizing each factor and using a feasible singleton. Likewise the absolute sum of retained scores is at most $`\omega^{os}`$ by rephasing. Thus the common-list optimum on the enlarged game is at least $`(1-0.00015)\omega^{os}`$. Its local dimensions are polynomial in $n$ since the line parameter is fixed. Use the previous paragraph at those enlarged dimensions. The ratio is at least $`0.6306(1-0.00015)\gt0.63`$, with the additional nonuniform Schmidt profile also of polynomial length. The constants are large. This is an existence statement about entanglement size, with no uniform circuit cost asserted.

## Uniformity for fixed lists and both upper comparisons

For fixed lists the scalar existence step can be strengthened at additional cost. Work after flag compression on the original questions. The average operator lies in the convex hull of a compact set, the compressions of all pairs of local Hermitian contractions at the fixed ranks. The real dimension is at most $`n^4`$. Carathéodory's theorem gives at most $`n^4+1`$ products. Equivalently one can eliminate linear dependencies among the augmented vectors consisting of a matrix and a final one. Approximate the coefficients by multiples of $`1/L`$ with $`L=\lceil(n^4+1)/a\rceil`$, rounding down and then rounding up enough fractional entries to restore mass one. The norm error is at most $a$. One extra maximally entangled pair of rank $L$ controls the same list of local direct sums, so the common strategy approximates $`F(T)`$ in operator norm to $`e(a)+a`$. This is simultaneous over question matrices for the **same** input tensor.

In the weighted setting the line conversion before taking powers also has uniform norm error at most $`3a/2`$, by the same rephasing bound or by directly scaling the factors on one side in the row times column inequality. Take the Hermitian part on the enlarged space. Apply the common construction there, then compress the weights and apply the finite convex-hull argument to the resulting operators on the original questions. This does not claim approximation of $`F(T)`$ after weighting. Instead, any Hermitian test of trace norm at most one scoring at least $`1-a`$ on the same original Hermitian $T$ scores at least $`1-O(a\ln(e/a))`$ on one common compressed strategy, by the odd-moment estimate applied to that test on the enlarged game. The extra rank factor is still $L$. Neither argument makes the measurement selection computationally efficient.

Here is the precise implication for a reference and a **specified** return. Let $`\psi,\phi`$ be unit vectors on the questions and a spectator register $S$. Suppose the same Hermitian feasible $T$ has $`\Re\langle\phi,(T\otimes I_S)\psi\rangle\ge1-a`$ for each pair of interest. Test with the Hermitian part of $`\mathrm{Tr}_S|\psi\rangle\langle\phi|`$, of trace norm at most one by duality. For the resulting common product write $C$ for compression onto all the initial shared resources in their joint pure state $`\Omega`$, including the uniform control label. If the score is at least $`1-\epsilon`$, dilate both local contractions isometrically, keeping the contraction in the zero output of a private flag and its complementary square root in the other output. With the spectator untouched, the full isometry $W$ therefore satisfies

```math
 \|W(\psi\otimes\Omega)-\phi\otimes\Omega\otimes|00\rangle\|^2\space
 =2-2\Re\langle\phi,(C\otimes I_S)\psi\rangle\le2\epsilon .
```

The same isometries serve all the pairs. This uses the large overlap on those inputs, with no conditioning on the flags. A norm approximation to a compression alone gives no return of the ancillary state on inputs with a small target overlap.

The common-list comparison originally reversed an upper bound at `46aa6c944`. I reported it and verified the repair at `4fc467249`. For an entangled pair of equal amplitudes and rank $D$, take the ancillary blocks of each local contraction divided by $`\sqrt D`$. All four bounds follow by normalized partial trace, exactly [Regev and Vidick, Lemma 4.16](https://arxiv.org/pdf/1207.4939#page=21). Thus $`\omega^{me}\le\omega^{nc}`$ always. For commuting correlations the two Gram decompositions in the [parent proof](near-perfect-quantum-xor-games-from-two-matrix-bounds.md#commuting-strategies-at-bias-one) are on the same tensor by commutation, giving $`\omega^*\le\omega^{qc}\le\omega^{os}`$. Together with the finite bounds this verifies equivalence at one within each chain.

[Harris's thesis, Problem 4.2.4](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/184950bc-17b9-48aa-889b-09e4ad692b9d/content#page=120) explicitly reopens the perfect case of the preprint's comparison. The implication from a perfect commuting strategy to a perfect correlation in the finite-dimensional closure follows by compactness after approximation. This checks the use of the question in the corrected proof. It implies neither exact finite attainment nor equality of all game values. I found no further resolution in the targeted quantum XOR and unitary correlation searches. No priority or complexity class conclusion is claimed.

## Reproducible checks

* [GUE directions and endpoints](../experiments/two_correlated_resolvents_on_a_quantum_xor_question.py) uses noncommuting dilated lists on dimensions four and six, with unused padding. The two leading Wick moments agree to within $`10^{-13}`$. Reversing one product gives Frobenius discrepancy 0.09007. Testing every Hermitian derivative direction at all four signs on ranks two, three and five gives error below $`10^{-12}`$ in (2). Reversing the cross term gives discrepancies of 0.07838, 0.02955 and 0.01358. The integrated scalar check includes zero and both endpoints.
* [One common weighted state](../experiments/smoothing_all_the_schmidt_scales_of_a_quantum_xor_question.py) tests both orientations of the Hermitian exchange between $`|00\rangle`$ and $`r^{-1/2}\sum_{i=1}^r|ii\rangle`$ using rank $`2^{18}`$ and lower endpoint 256. At $r=7$ the linear conversion has score 0.70292 against 0.37796 with flat amplitudes. These are scores before the Gaussian step. Three additional rational squared ratios and their inverses pass the same row, column and overlap checks.
* [Lean](../lean/CoupledResolventStability.lean) checks the extremal-eigenvalue step `CoupledResolventStability.interval` and the denominator step `CoupledResolventStability.denominator`. Both use `propext`, `Classical.choice` and `Quot.sound` on Lean 4.19.0 under `lake env lean --trust=0 -DwarningAsError=true`. The matrix and Gaussian arguments above are mathematical proofs, with finite tests in Python and NumPy.
