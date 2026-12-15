# A fixed quantum wire over many separable memories

[Keeping spectators as open indices](a-qubit-over-many-mixtures-of-vacuum-and-a-bell-pair.md) also gives uniformity on an entangled mixture of vacuum and a single excitation.

Keep the [two placements](how-many-independent-copies-change-a-moving-wire.md) of a register of dimension $m$ on $n$ copies of a fixed finite state $`\rho`$. Let $e$ be their true vector error, $d$ the squared vector error after replacing the two inputs by independent marginals. Different independent pure entangled resources are allowed for the two placements, with no bound on their dimensions. All output registers count in both errors.

**Fixed wire.** Suppose the physical input is separable and has no nonconstant bit readable with certainty and perfect agreement on both sides. For every fixed $m$, uniformly over $n$ and the resources, as $`e\downarrow0`$,
```math
 d=O_{\rho,m}\big(e^{1/4}(1+\log(1/e))^{5/4}\big).
 \qquad (1)
```
On the two nonorthogonal products in [the growing-wire test](how-many-independent-copies-change-a-moving-wire.md#actual-two-product-example) one can use $`O_m(e^{1/2}(1+\log(1/e))^{3/2})`$. Thus a single qubit restores continuity on that input. The growing wire there is essential in the sense that **no bounded dimension suffices** to get constant separation. Optimal rates of growth remain open.

A perfect shared bit already violates continuity at $`m=2`$ by [copying the bit](when-moving-a-wire-preserves-agreement-on-independent-memories.md#from-the-witness-to-arbitrary-shared-resources). At complex maximal correlation below one the [linear estimate on squared errors](the-sharp-cost-of-moving-a-register-between-correlated-memories.md) works at every wire size. For a general, possibly entangled input I show the stronger no-wire result below. The fixed qubit conclusion for entangled inputs at unit complex correlation stays open here.

## Which prior appears in each sum

In the [common contraction](the-sharp-cost-of-moving-a-register-between-correlated-memories.md#different-resources-one-set-of-coefficients), choose Schmidt coordinates with probabilities $`\eta_r,\omega_s`$ for the two resources. Write
```math
 P_{hsr}=\sqrt{\eta_r}\,T_{h,sr},\qquad Q_{hsr}=\sqrt{\omega_s}\,U_{h,rs},\qquad 1\le h\le m .
```
Here $T$ is a contraction from left input with index $r$ to left input with indices $`h,s`$. Similarly $U$ takes right input with $s$ to right input with $`h,r`$. They are obtained by composing the producing isometry with the adjoint of the other placement's fixed local isometry, retaining the resource halves as open indices. We use both their column and row bounds. With $`a,b`$ the two whole input marginals, and $`i=(h,s,r)`$,
```math
 \begin{aligned}
 e^2 &= 2-2\Re\sum_i\mathrm{Tr}\big(\rho^{\otimes n}(P_i^\dagger\otimes Q_i)\big),\\[0pt]
 d &= 2-2\Re\sum_i\overline{\mathrm{Tr}(aP_i)}\,\mathrm{Tr}(bQ_i).
 \end{aligned}
 \qquad (2)
```
Neither expression conditions away failed contractions.

For a local matrix $A$ use its geometric norm $`\|A\|_{g,a}=\|a^{1/4}Aa^{1/4}\|_2`$, with Hilbert–Schmidt norm on the right. Let $`\nu`$ be geometric maximal correlation on one input. We grant [George and Tomamichel v3, Theorem 50 and Lemma 56](https://arxiv.org/pdf/2505.15281v3#page=30) for its Schmidt description and tensorization. The geometric pairing on centered complex operators has this same norm, since it is the complexification of the real pairing on Hermitian matrices with the geometric inner product. Constants are orthogonal to centered matrices. Grant also the [arithmetic and geometric endpoint comparison](how-many-independent-copies-change-a-moving-wire.md#where-common-randomness-differs) for the classical bit conclusion. The separable proof below contains a direct check of $`\nu\lt1`$.

For $`i=(h,s,r)`$ abbreviate the two unweighted blocks by $`T_i=T_{h,sr}`$, $`U_i=U_{h,rs}`$. Let $`t_i=\mathrm{Tr}(aT_i)`$, $`u_i=\mathrm{Tr}(bU_i)`$. For the first stack put $`p=\sum_i\eta_r|t_i|^2,\ p'=\sum_i\omega_s|t_i|^2`$. Define $`q,q'`$ from $`u_i`$, using $`\omega_s,\eta_r`$ respectively. Then
```math
 \sum_i\sqrt{\eta_r\omega_s}\,\|T_i-t_i I\|_{g,a}^2
 \le\sqrt{(1-p)(m-p')}.
 \qquad (3)
```
Indeed the geometric square norm is at most the geometric mean of the two weighted squares $`\mathrm{Tr}(aA^\dagger A)`$ and $`\mathrm{Tr}(aAA^\dagger)`$ by Cauchy in an eigenbasis of $a$. Apply Cauchy again in $i$, using $`T^\dagger T\le I`$ on the first sum and $`TT^\dagger\le I`$ on each of the $m$ output blocks on the second. The other stack gives $`\sqrt{(1-q)(m-q')}`$. Without centering each sum is at most $`\sqrt m`$.

**No wire.** When $`m=1`$, the real overlap $`x=1-d/2`$ is at most both $`\sqrt{pq}`$ and $`\sqrt{p'q'}`$ by Cauchy. Thus each of $`\sqrt{(1-p)(1-q)}`$ and $`\sqrt{(1-p')(1-q')}`$ is at most $`1-x`$. Apply the geometric coefficient to the centered part of (2) and use (3) on both sides. This gives
```math
 (1-\nu)d\le e^2.
```
The proof covers differing Schmidt ranks. At $`m=2`$ the second factor of (3) leaves a gap.

## Separable inputs and their tails

Write one copy as a finite mixture with positive weights $`\pi_l`$ of pure products $`|a_l\rangle|b_l\rangle`$. These labels are only for the proof. Join two distinct labels by an edge when **at least one** pair of same-side kets is nonorthogonal. This graph is connected. A component split would give orthogonal subspaces at both sites and a common bit. Conversely any perfectly agreeing bit must be deterministic on each product, and its value must coincide across every edge.

The left expectation map $`A\mapsto (\langle a_l|A|a_l\rangle)_l`$, with geometric norm at the one-copy marginal $`a_0`$ and weighted label norm, is contractive. Its product with its adjoint on label space is the reversible stochastic matrix
```math
 K_{lj}=\pi_j|\langle a_l|a_0^{-1/2}|a_j\rangle|^2.
```
This follows by inserting the geometric inner product on the support. Its fixed vectors are constant on the ordinary left overlap components. Indeed a cut with no cross terms in $K$ makes $`a_0^{-1/4}|a_l\rangle`$ orthogonal across that cut. Their weighted frame operator is $`a_0^{1/2}`$, so removing the whitening preserves orthogonality of the two spans. The converse follows from block diagonality. The same holds on the right. In particular the product of the two expectation maps, left adjoint times right, has centered norm $`\nu\lt1`$. Equality would require a common nonconstant fixed label vector.

On $n$ copies evaluate $`P_i,Q_i`$ in their respective product kets at the **same** random label word. Call the two vector-valued functions $`f,g`$, and denote expectation by $`\mathbb E`$. They have norm at most one pointwise. Then
```math
 \mathbb E\|f-g\|^2\le e^2,\qquad
 d\le e^2+\mathrm{Var}(f)+\mathrm{Var}(g).
 \qquad (4)
```
Use the orthogonal expansion by sets of nonconstant coordinates in the product label law. On every set of size greater than $k$, the cross pairing of the two expectation maps has norm at most $`\nu^{k+1}`$ by tensor products. Indeed both maps take the identity to the constant and take its orthogonal complement to centered functions. Apply the uncentered column sums after (3), Cauchy and the first part of (4). This gives the uniform tail
```math
 \|f_{\gt k}\|_2^2+\|g_{\gt k}\|_2^2
 \le e^2+2\sqrt m\,\nu^{k+1}.
 \qquad (5)
```
The norms in (5) use the label law. This argument also applies after fixing any other input kets and compressing the contractions on those kets.

## A collective test for one binary edge

First take fair independent choices from just one edge. Suppose the left kets have positive overlap in modulus. After choosing phases and coordinates write them as
```math
 |\psi_\pm\rangle=\sqrt p\,|0\rangle\pm\sqrt q\,|1\rangle,
 \qquad p+q=1,\quad p\gt q .
```
If they coincide, the left function has no nonconstant part and (4) suffices. Assume now $`q\gt0`$. For a coherent extension of the left mixture, pair each ket with its label and apply a Hadamard transform on the label register. This is a norm calculation on the left contraction alone. The extension supplies no extra register to either operation. Its two orthonormal vectors corresponding to constant and sign functions are
```math
 u=\sqrt p\,|00\rangle+\sqrt q\,|11\rangle,\qquad
 v=\sqrt p\,|01\rangle+\sqrt q\,|10\rangle ,
```
with the label second. Initially take the tensor product of $u$'s and a shared state of Schmidt probabilities $`\eta_r`$. Apply $T$ to the physical kets and the first resource half. Denote the resulting subnormalized vector by $`\Xi`$. Its squared norm is at least $`1-e^2`$, since (2) implies that the sum of the column trace defects is at most $`e^2`$.

Replace the physical output ket at each label word by its projection back onto the original product ket for that word. This projection is defined before Fourier transformation. It is used only to compare vectors. The resulting vector has the Walsh expansion
```math
 \Theta=\sum_{S\subseteq[n]} |S\rangle\,\widehat f(S),\qquad
 |S\rangle=\bigotimes_j
 \begin{cases}v&j\in S,\\[0pt]u&j\notin S.\end{cases}
```
The remaining indices are $`h,s,r`$, with $r$ the untouched half of the first resource. Since $`1-\mathbb E\|f\|^2\le e^2`$ by (2), the projection costs at most $e$ in norm. Retain the terms of degree at most $k$, obtaining $`\Theta_k`$ at distance at most
```math
 \delta=e+\sqrt{e^2+2\sqrt m\,\nu^{k+1}}
```
from $`\Xi`$, where $`\nu`$ is for this binary edge. We allow $k$ larger than the number of live sites.

**Lower a sign to a constant.** On the label half only, take the matrix
```math
 L=\frac1{p-q}\begin{pmatrix}0&p\\[0pt]-q&0\end{pmatrix},
 \qquad c=\frac{pq}{(p-q)^2}.
```
On the plane of $`u,v`$ the compression of $L$ is $`|u\rangle\langle v|`$, while the compression of $`L^\dagger L`$ is $`c I+|v\rangle\langle v|`$. Both assertions follow by multiplication. In particular the component of $L$ going outside the plane contributes exactly $`cI`$ in squared norm.

Fix a wire value $h$. Write $`T_h(x)`$ for its matrix of physical ket expectations at word $x$, before multiplying the columns by $`\sqrt{\eta_r}`$. Define
```math
 B_j=\overline{\widehat T_h(\{j\})},\qquad
 Z=\sum_j L^{(j)}\otimes B_j,\qquad K=\sum_j B_j^\dagger B_j.
```
Here the bar is entrywise conjugation. Each $`T_h(x)`$ is a contraction. Parseval on both sides gives $`K\le I`$ and $`\sum_j B_j B_j^\dagger\le I`$. The operator $Z$ acts on the labels and the untouched resource index. All its operators are tests in the comparison, with no need to supply the labels to a protocol.

Let $`b_\eta=\sum_r\eta_r K_{rr}`$. On the initial vector $Z$ has square norm $`c b_\eta`$, since different sites leave orthogonal single-site changes. Its action commutes with $T$ on the other registers. Therefore $`\|Z\Xi\|^2\le c b_\eta`$. On $`\Theta_k`$ we have exactly
```math
 \|Z\Theta_k\|^2=c\langle\Theta_k|K|\Theta_k\rangle+
 \sum_{|S|\lt k}
 \left\|\sum_{j\notin S} B_j\widehat f(S\cup\{j\})\right\|^2 .
 \qquad (6)
```
Indeed the outside-plane components are orthogonal across sites. All within-plane lowerings ending at the same set are summed coherently.

**Control the test before using (6).** Call a site excited when orthogonal to $u$, allowing the whole orthogonal complement. On states with at most $k$ excited sites, both $Z$ and $`Z^\dagger`$ have norm at most $`2\sqrt{k+1}\|L\|`$ and raise the number of excitations by at most one. For terms acting on an already excited site, use the row contraction of the $`B_j`$ and sum the probabilities of excitation over $j$, at most $k$. For terms acting on a site in $u$, the output there is excited. At any fixed output set of excitations there are at most $`k+1`$ possible contributing sites. Cauchy at each output set, followed by the column contraction, bounds the squared norm by $`(k+1)\|L\|^2`$ on unit inputs. The same proof uses the exchanged contractions for the adjoint.

Consequently $`\|Z^\dagger Z\Theta_k\|\le4(k+2)\|L\|^2`$. Expanding $`\|Z\Xi\|^2`$ about $`\Theta_k`$ and dropping a positive square gives an upper bound on $`\|Z\Theta_k\|^2`$ of $`c b_\eta+8(k+2)\|L\|^2\delta`$. This step requires no global bound on $Z$. The missing $K$ expectation between the initial vector and $`\Xi`$ is at most the contraction defect $`e^2`$, since $K$ acts elsewhere. Replacing $`\Xi`$ by $`\Theta_k`$ changes this expectation by at most $`2\delta`$. Hence the nonnegative sum in (6) is at most
```math
 \Delta=8(k+2)\|L\|^2\delta+c(e^2+2\delta).
 \qquad (7)
```

**Pairing the two priors.** In the term $`S=\varnothing`$, test the wire at $h$ and the two remaining indices against the unit vector with coefficients $`\sqrt{\omega_s}`$ on matching indices. Since the $`B_j`$ act on $r$, the amplitude is
```math
 \sum_{j,r,s}\sqrt{\eta_r\omega_s}\,
 |\widehat T_{h,sr}(\{j\})|^2\le\sqrt\Delta .
 \qquad (8)
```
Sum over $h$. On the opposite side the corresponding sum for $U$ is at most $m$, by Parseval and the two row and column bounds with the arithmetic-geometric mean inequality. No ratio between prior weights enters. Thus the absolute cross pairing between the singleton coefficients of $`f,g`$ is at most $`m\Delta^{1/4}`$ by Cauchy. By (4) their combined singleton energy is at most
```math
 e^2+2m\Delta^{1/4}.
 \qquad (9)
```
If the opposite kets also overlap in modulus we can instead run (8) from that side. Use the larger of the two bounds (7), obtaining $`e^2+2m\sqrt\Delta`$. If the opposite kets coincide, its singleton energy vanishes and (4) suffices. [Lean](../lean/TwoPriorsAtOneWire.lean) checks the vacuum subtraction leading to (7) and the scalar combination of the two bounds (8) on real and imaginary parts.

## Recover all low degrees

The one-label case needs no proof by (4). Otherwise choose an integer $`k\ge1`$ making $`2\sqrt m\,\nu^{k+1}\le e^2`$ both in (5) on the full alphabet and on every binary edge, for $`0\lt e\lt1`$. There are finitely many such geometric coefficients, each strictly below one. We can take $`k=O_{\rho,m}(1+\log(1/e))`$ for a fixed decomposition.

Consider one edge $`l,l'`$ of the original graph. On the label space with norm weighted by $`\pi`$, let the positive operator $D$ have quadratic form $`|h(l)-h(l')|^2/4`$ on a scalar function $h$. Choose $`t=\gamma/k`$ with a fixed $`\gamma\gt0`$ small enough for all edges, so $`t\|D\|\le1/(2k)`$ and $`\pi`$ contains $t$ times the fair binary law of this edge.

Independently at each coordinate, leave it as a free uniform binary choice with probability $t$, otherwise fix the label drawn from the normalized residual distribution. This reconstructs the original product law. For each such restriction apply the preceding test on the free sites. The other sites are fixed product kets, so one may compress $`T,U`$ between those input and output kets. They remain contractions and preserve all the restricted functions. The conditional squared error from the right hand side of (2) averages to $`e^2`$. Thus the conditional vector errors average to at most $e$. With the chosen $k$ the mean of (7) is $`O_{\rho,m}(k e)`$. An empty free set contributes zero singleton energy. By concavity, (9) gives mean combined singleton energy $`O_{\rho,m}((k e)^{1/4})`$.

For either function, that mean singleton energy is its quadratic form under
```math
 t\sum_j D^{(j)}\prod_{i\ne j}(I-tD)^{(i)} .
 \qquad (10)
```
On the selected site the square of the binary difference coefficient gives $D$. Every other site is averaged before squaring if free and evaluated at its fixed label otherwise. The resulting quadratic form is the original one-site second moment less $`tD`$. Tensoring gives (10), including for vectors by summing their scalar components.

Each operator in (10) preserves the expansion by sets of nonconstant coordinates. On degrees up to $k$, the product over other sites is at least $`1/2`$ times identity, since $D$ annihilates constants. The sum of the edge operators $D$ has a positive spectral gap off constants by connectedness. Summing (10) over edges therefore bounds the combined energy in degrees $`1`$ through $k$ by $`O_{\rho,m}(k(k e)^{1/4})`$. Equations (4) and (5) prove (1). The case $`e=0`$ follows by running the bounds with an arbitrary positive upper bound on $e$. When both sides of the binary edge have positive overlap, the improved singleton bound instead gives $`O_m(k(k e)^{1/2})`$ on the specified two-product example.

## Numerical checks and the missing case

In [the earlier example](how-many-independent-copies-change-a-moving-wire.md#actual-two-product-example), the nonzero flags have marginal density $`I_n/(8n)`$ on their $n$-dimensional block by centering. Keeping index zero and any one coherent direction there loses probability $`(1-1/n)/8`$. The rejected part counts even when the kept branches agree. In a direct isometric completion of the uniform direction, use the nonzero block $`A=\frac{1}{n\sqrt8}\sum_j P^{(j)}`$, with the original matched $P$, and block zero $`\sqrt{I-A^\dagger A}`$. The two descriptions then have true and independent squared errors $`0.00222853,0.06557128`$ at $`n=4`$ and $`0.00052517,0.03200559`$ at $`n=8`$. Both decrease. More generally the output lies within $`O(n^{-1/2})`$ in norm of the idle map on either input, since the nonzero block has square norm $`1/(8n)`$ and $`(I-\sqrt{I-A^\dagger A})^2\le A^\dagger A`$.

[Direct contractions](../experiments/a_qubit_across_nonorthogonal_product_memories.py) check the lowering identity, keeping all reference and resource indices, as well as random local unitaries without a wire, and perturbed isometries with prior ranks $`2,3`$. Through four copies the test also sums over every set of fixed positions and all their assignments. The two opposite sums in (6) need not agree. For the perturbed case on four sites their observed maxima were $`0.00099528,0.00098725`$. The [weighted edge control](../experiments/conditioning_on_one_overlap_edge_of_two_separable_memories.py) uses four products with probabilities $`(1,2,3,4)/10`$. Each side separately has disconnected overlaps. Together they form a path with alternating sides. The centered geometric norm is approximately $`0.94149`$, and all six degree tests through three sites pass by direct averaging and operator comparison.

Related comparisons include noninteractive simulation, extraction of common randomness and approximation of correlated states. The distinction from [classical common data](how-many-independent-copies-change-a-moving-wire.md#where-common-randomness-differs) is that the output remains coherent and the two priors can differ. No classical bit is required to be extracted. The argument does need a pure product decomposition for (4) and for compression at fixed letters. Granting the no-wire inequality alone on an entangled physical state does not provide either step.
