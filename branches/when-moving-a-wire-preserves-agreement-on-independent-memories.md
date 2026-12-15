# When moving a wire preserves agreement on independent memories

[Independent copies](how-many-independent-copies-change-a-moving-wire.md) admit a bound in terms of the observed count of changed sites. Without a wire-size constraint the constant can grow as the square root of the number of copies.

Two local isometries, with an independent shared pure resource, act on the two halves of a finite density $`\rho`$ on $`D,E`$. In the first description $W$ the output registers are split as $`AZ,B`$. In the second $Y$ the split is $`A,ZB`$. The resource and local isometries can change completely. Compare the full outputs, including the wire $Z$, with the same input purification on both sides of the comparison. Write
```math
 \tau=\rho_D\otimes\rho_E,\qquad
 e=\|W-Y\|_\rho,\qquad d=\|W-Y\|_\tau^2,\qquad
 \|T\|_\gamma^2=\mathrm{Tr}(\gamma T^\dagger T).
```

**Result.** For a fixed $`\rho`$, the following conditions are equivalent.

1. The two sites cannot read a perfectly agreeing nonconstant bit from one copy by local measurements alone.
2. There is a finite $`K_\rho`$ with $`d\le K_\rho e`$ for every such pair of descriptions.
3. Whenever $e$ tends to zero, $d$ does too.

The constant is independent of the dimensions of the resources and outputs. In terms of squared errors the exponent $`1/2`$ is optimal when complex quantum maximal correlation is one and condition 1 holds. This answers a question left by the [sharp linear estimate](the-sharp-cost-of-moving-a-register-between-correlated-memories.md). It is a fixed-state result. Even for qubits there is no common modulus over all densities satisfying condition 1.

## What is matched exactly

Restrict to the supports of both marginals, so both are faithful. Write
```math
 F(P,Q)=P\otimes I-I\otimes Q,\qquad
 \mathcal L=\{(P,Q): F(P,Q)\sqrt\rho=0\}.
```
A nontrivial pair of orthogonal projections in $`\mathcal L`$ gives a common bit. Here each projection is self-adjoint and the two projections act at different sites. Conversely, if effects $`P,Q`$ give the same bit with certainty then
```math
 0=\|F(P,Q)\|_\rho^2+
 \mathrm{Tr}(\rho_D(P-P^2))+\mathrm{Tr}(\rho_E(Q-Q^2)).
```
All terms are nonnegative and faithfulness forces projections. For comparison, [Beigi v5, Theorem 5 and Example 7](https://arxiv.org/pdf/1210.1689v5#page=7) distinguish general matched operators from Hermitian ones. The asymptotic common data question there allows many copies. Here only one physical density is given. The [local measurement boundary](when-two-free-ends-preserve-the-entire-middle-charge.md) addresses exact recovery on a particular graph of rays. Neither comparison by itself bounds coherent vector errors between opposite assignments of a register. I also checked noninteractive state transformation, perfect agreement, common randomness and invariant Kraus subspaces. The faithful-state implication below is the exact match used from those searches. No priority claim is needed.

Use the [common columns of the two contractions](the-sharp-cost-of-moving-a-register-between-correlated-memories.md#different-resources-one-set-of-coefficients). For matrices $`P_i,Q_i`$ they give
```math
 W^\dagger Y=\sum_i P_i^\dagger\otimes Q_i,\qquad
 D_P=I-\sum_iP_i^\dagger P_i\ge0,\qquad
 D_Q=I-\sum_iQ_i^\dagger Q_i\ge0 .
```
With $`b=\mathrm{Tr}(\rho_DD_P)+\mathrm{Tr}(\rho_ED_Q)`$, the exact error identities are
```math
 e^2=b+\sum_i\|F(P_i,Q_i)\|_\rho^2,\qquad
 d=b+\sum_i\|F(P_i,Q_i)\|_\tau^2.
 \qquad (1)
```
Their defect $b$ is the same even when the two resources differ.

## Exact channel pairs

Suppose $`(A_i,B_i)\in\mathcal L`$ with $`\sum A_i^\dagger A_i=\sum B_i^\dagger B_i=I`$. Under condition 1 all these pairs are scalar. Indeed the channel $`\Phi(Z)=\sum_i A_i Z A_i^\dagger`$ fixes $`\rho_D`$. In computing $`\Phi(\rho_D)`$, act before tracing out $E$ and move each $`A_i`$ across to $`B_i`$ using the defining equality on the support. The map on $E$ preserves trace. The other channel fixes $`\rho_E`$ in the same way.

By [Białończyk, Jamiołkowski and Życzkowski v3, Theorem 6](https://arxiv.org/pdf/1711.02354v3#page=8) the generated Kraus algebras are closed under adjoints. We include the argument for this implication. Every invariant space of the $`A_i`$ reduces all of them. In its block decomposition write
```math
 A_i=\begin{pmatrix}L_i&T_i\\[0pt]0&U_i\end{pmatrix}.
```
The bottom diagonal block $`\sigma`$ of the stationary state obeys $`\sigma=\sum_i U_i\sigma U_i^\dagger`$. Taking traces and using trace preservation gives $`\sum_i\mathrm{Tr}(\sigma T_i^\dagger T_i)=0`$, forcing $`T_i=0`$. This also works after tensoring the operators with an identity of size $`\dim D`$. With vectorization by stacking rows, the vectorizations of the generated unital algebra form an invariant subspace under this amplification by left multiplication. Applying the adjoint to the vectorized identity puts each $`A_i^\dagger`$ in that algebra.

Each coordinate determines the other in $`\mathcal L`$, by faithfulness. Moreover
```math
 (A,B),(C,D')\in\mathcal L
 \quad\Longrightarrow\quad (AC,D'B)\in\mathcal L
```
by moving first $C$ and then $A$. The generated unital algebras are therefore anti-isomorphic. This correspondence need not preserve adjoints. It still carries some nontrivial orthogonal projection to an orthogonal projection if the algebras are nonscalar. In the finite-dimensional matrix block decomposition any nontrivial central idempotent suffices if there is more than one block. In one full matrix block the correspondence has the form $`T\mapsto ST^{\mathsf T}S^{-1}`$ for invertible $S$. Indeed after transposition the matrix units map to a system of matrix units, conjugate to the standard one by using the images of the first column on a nonzero vector in the first diagonal range. Take $`T^{\mathsf T}`$ to be a rank-one projection commuting with $`S^\dagger S`$. Its image is self-adjoint. The resulting pair violates condition 1, proving the scalar claim.

## A finite witness for the estimate

Under condition 1 there are Hermitian $`H,J`$ on the two input supports such that for every $`(A,B)\in\mathcal L`$
```math
 \mathrm{Tr}(HA+JB)=0,\qquad
 \mathrm{Tr}(HA^\dagger A+JB^\dagger B)
 \ge\|F(A,B)\|_\tau^2 .
 \qquad (2)
```
Throughout, the trace of a sum on different sites denotes the sum of the two traces. One can instead regard the summands as separate diagonal blocks. This is a finite linear matrix inequality since the second condition compares two quadratic forms on a fixed complex vector space.

To prove this, center each matched pair by subtracting its common marginal mean on both sides. On the centered subspace $`q(A,B)=\|F(A,B)\|_\tau^2`$ is the sum of the two marginal square norms. If this subspace is zero take $`H=J=0`$. Otherwise form the compact convex hull of $`(A^\dagger A,B^\dagger B)`$ over centered matched pairs with $`q=1`$. We claim it is disjoint from the real linear space
```math
 \{(G+G^\dagger,L+L^\dagger):(G,L)\in\mathcal L\}.
```
Orthogonal projection to the complement and strict separation from zero then give (2) on centered pairs. The real annihilator also annihilates imaginary parts by complex linearity of $`\mathcal L`$. The quadratic inequality extends to all matched pairs since the scalar and cross terms vanish under the same functional.

Suppose instead that the hull meets this linear space. Absorb square roots of the convex weights into pairs $`(A_i,B_i)`$, so $`\sum_iq(A_i,B_i)=1`$. With $`(G,L)`$ from that intersection and $`t\gt0`$, use the matched columns
```math
 (I-tG,I-tL),\qquad (\sqrt t\, A_i,\sqrt t\, B_i).
```
Their two sums of squares are $`I+t^2G^\dagger G`$ and $`I+t^2 L^\dagger L`$. One side, say the first, has $`\sum_i\mathrm{Tr}(\rho_D A_i^\dagger A_i)\ge1/2`$. The corresponding completely positive map $`\Phi_t`$ satisfies
```math
 h=\|\Phi_t-\mathrm{id}\|=\Theta(t),
```
in the induced Hilbert–Schmidt norm. The upper bound follows by expansion. For the lower bound apply the difference tensored with an identity to a minimal purification of $`\rho_D`$, and test its trace against the projection orthogonal to that vector. The identity contributes zero. The centered Kraus terms alone contribute at least $`t/2`$, and the remaining term is positive. Tensoring with the identity preserves the induced Hilbert–Schmidt norm, and the testing projection has norm at most $`\dim D`$ in Hilbert–Schmidt norm.

Take $`n=\lceil1/(8h)\rceil`$, so $`1/8\le nh\le1/4`$ for sufficiently small $t$. For any operator $Z$ of norm $h$, the remainder $`(I+Z)^n-I-nZ`$ has norm at most $`(nh)^2`$ if $`nh\le1`$. Indeed at step $j$ the preceding bound also gives $`\|(I+Z)^j-I\|\le2jh`$, and the next remainder adds at most $`2jh^2`$. Consequently
```math
 \|\Phi_t^n-\mathrm{id}\|\ge nh-(nh)^2\ge1/16 .
 \qquad (3)
```
The two assertions are [Lean checked](../lean/PowersOfAPerturbedMemoryChannel.lean) in normed real algebras.

Pair products of the first column with products in **reverse order** on the second. The two lists remain matched and give the two iterated maps. On either side the sum of squares of the new column lies between $I$ and $`(1+C t^2)^n I`$ for fixed $C$, by positivity of the adjoint maps. Both converge to identity as $`t\to0`$.

There is no unbounded dimension in the resulting compactness step. Rotate the common Kraus index by the same unitary on each side to leave at most $`(\dim D)^2+(\dim E)^2`$ nonzero pairs, the dimension of the space of stacked matrices. This preserves matching and each map. The sums of squares bound all entries. Passing to a subsequence gives exactly trace-preserving matched columns, all scalar by the previous section. Their first channel must be identity, contradicting (3). This proves (2).

## From the witness to arbitrary shared resources

Let $`\sigma\gt0`$ be the smallest positive singular value of the linear map
```math
 (P,Q)\longmapsto F(P,Q)\sqrt\rho
```
with Hilbert–Schmidt norms. Let $m$ be the smaller least eigenvalue of the supported marginals, and $`M=\|H\|_1+\|J\|_1`$ for any witness (2). Project the pairs in (1) orthogonally to $`\mathcal L`$, obtaining $`(A_i,B_i)`$. The sum of squared projection errors is at most $`a^2`$ for $`a=e/\sigma`$. Each of the two original columns is contractive and its defect has operator norm at most $`e^2/m`$ by (1). Thus on either projected column the sum of squares differs from identity in operator norm by at most
```math
 f=e^2/m+2a+a^2 .
```
Applying (2) to the projected pairs gives $`\sum_i\|F(A_i,B_i)\|_\tau^2\le M f`$, since the two identity terms cancel. Now use (1) and the triangle inequality on the direct sum of the defect coordinate and the tested operator columns. This yields
```math
 \sqrt d\le\sqrt{M f}+\sqrt{e^2+2a^2}.
 \qquad (4)
```
The factor two comes from squaring a difference of two local errors. Since $`0\le e\le2`$, this proves condition 2. Condition 2 implies condition 3. If a common bit with first-outcome probability $`p\in(0,1)`$ exists, coherently copy the corresponding projection bit from either side. The two descriptions agree on the true law and give $`d=4p(1-p)\gt0`$ on independent inputs. This proves the converse.

When $`\mu=1`$, there is a centered nonzero matched pair by equality in Cauchy on the two optimized columns. The [one-flag construction](the-sharp-cost-of-moving-a-register-between-correlated-memories.md#one-flag-gives-the-exact-coefficient) gives $`d=\Theta(t^2)`$ and $`e=O(t^2)`$. Under condition 1 this precludes any larger exponent on $`e^2`$.

## Controls and limits

Take $`c\gt0`$, $`z=|0\rangle`$ and $`w=(c|0\rangle+|1\rangle)/\sqrt{1+c^2}`$. Use the equal mixture of the products $`z\otimes z`$ and $`w\otimes w`$. No perfect common bit exists because both independent product components must have deterministic measurement results, and their local kets are nonorthogonal. In a matched pair both operators have those kets as eigenvectors with the same respective eigenvalues. Thus the matched space is spanned by the identity pair and $`(P,P)`$, with
```math
 P=\begin{pmatrix}1&-2c\\[0pt]0&-1\end{pmatrix},\qquad
 H=-\frac{X+cZ}{2c(1+c^2)},\qquad J=0,
```
where $`X,Z`$ are Pauli matrices. Indeed $H$ annihilates $`I,P`$ under trace and $`\mathrm{Tr}(HP^\dagger P)=2=q(P,P)`$. This is an explicit certificate (2). For the small flag the ratio $`d/e`$ tends to $`\sqrt2/c`$, by variance $`4c^2`$ of $`P^\dagger P`$ in either ket. At $`c=0.001`$ and flag amplitude $`0.001`$ the ratio was $`1414.21285`$. Copying the computational basis bit instead gives $`e^2=2c^2/(1+c^2)^2`$ and $`d=1-c^4/(1+c^2)^2`$, excluding uniform continuity as $c$ varies.

[Direct tests](../experiments/reversing_the_power_of_two_matched_memory_channels.py) include the whole complex kernel on four mixtures and $`180`$ pairs of different entangled resources of local dimension up to $`31`$. In the pure Bell control, the two Kraus operators $`X/\sqrt2,Z/\sqrt2`$ give squared matching error below $`10^{-30}`$ with reversal and two without. The nonuniform Schmidt control shows why the anti-isomorphism cannot be assumed to preserve adjoints. At power $`214466093`$ a matched perturbation moved by $`0.12501`$, with trace defect $`0.12524`$. The defect persists in that test because its initial size is first order in the channel displacement. The contradiction uses second order.

The repeated-product argument concerns paired maps on a fixed input space. It gives no estimate uniform in the number of independent copies of the density. It imposes no bound on local computing time or protocol implementation.
