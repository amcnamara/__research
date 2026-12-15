# The sharp cost of moving a register between correlated memories

[The continuous comparison](when-moving-a-wire-preserves-agreement-on-independent-memories.md) resolves the boundary at unit correlation for a fixed density. Absence of a perfectly common bit is enough for a square-root estimate on the squared errors.

Let $`\rho`$ be a bipartite density on finite-dimensional inputs $`D,E`$ and put $`\tau=\rho_D\otimes\rho_E`$. For an operator $M$ write $`\|M\|_\gamma^2=\mathrm{Tr}(\gamma M^\dagger M)`$. Compare two isometries $`W,Y`$ from the inputs to three output registers. In $W$ a local operation on $D$ produces the first and middle registers, and one on $E$ produces the last. In $Y$ the first operation produces only the first register and the second produces the middle and last. Each pair of local operations may use a fixed shared pure state of its own, independent of the inputs.

**Sharp transfer.** For all such maps
```math
 (1-\mu)\|W-Y\|_\tau^2\le\|W-Y\|_\rho^2 ,
 \qquad (1)
```
where $`\mu`$ is quantum maximal correlation. No larger coefficient works. To see sharpness it suffices to move a single qubit with no shared resource. This gives a quantitative extension of the [tagged comparison](a-fixed-number-of-deliveries-keeps-the-tagged-cut-prices-apart.md#a-comparison-in-the-presence-of-a-travelling-register) to the [six-site input without tags](when-two-free-ends-preserve-the-entire-middle-charge.md#three-pairs-without-tags-suffice-on-six-sites).

## Which correlation enters

Restrict each input to the support of its marginal. In the one-dimensional marginal case take $`\mu=0`$. Otherwise apply [Beigi v5, equations (2) and (3), Theorem 1](https://arxiv.org/pdf/1210.1689v5#page=2). With both test operators replaced by their adjoints, the definition is
```math
 \mu=\max_{P,Q}|\mathrm{Tr}(\rho\, (P^\dagger\otimes Q))|,
 \qquad
 \mathrm{Tr}(\rho_D P)=\mathrm{Tr}(\rho_E Q)=0,\qquad
 \mathrm{Tr}(\rho_D P^\dagger P)=\mathrm{Tr}(\rho_E Q^\dagger Q)=1 .
```
In finite dimensions the maximum exists. It is the second operator Schmidt coefficient of
```math
 (I\otimes\rho_E^{-1/2})\rho(\rho_D^{-1/2}\otimes I).
```
Ordinary maximal correlation applies when the density is classical. For quantum inputs the operators may be non-Hermitian. This distinction in the revised preprint changes the comparison even on a mixture of two product states.

## Different resources, one set of coefficients

Write $`W=(A_m\otimes B)_m`$ acting on the inputs with shared state $`\eta`$, and $`Y=(C\otimes D_m)_m`$ with state $`\omega`$. The index $m$ runs through the middle register. Both columns and both single operators are isometries. Define local columns with common index $`\ell=(m,i,j)`$ by
```math
 \begin{aligned}
 P_{mij}|a\rangle&=(I\otimes\langle i,j|)\big((C^\dagger A_m)\otimes I\big)|a,\eta\rangle ,\\[0pt]
 Q_{mij}|b\rangle&=(I\otimes\langle i,j|)\big(I\otimes(B^\dagger D_m)\big)|b,\omega\rangle .
 \end{aligned}
```
The first composite acts on the $D$ ket and the left half of $`\eta`$, the second on the $E$ ket and the right half of $`\omega`$. Reorder factors before projection. In both cases the remaining resource coordinates are the left half of $`\omega`$ and the right half of $`\eta`$, indexed by $`i,j`$. In particular, no identification between the two initial states is required.

Contracting the two resource indices, and using the contraction of each adjoint before summing the squared norms, gives
```math
 W^\dagger Y=\sum_\ell P_\ell^\dagger\otimes Q_\ell,\qquad
 \sum_\ell P_\ell^\dagger P_\ell\le I,\qquad
 \sum_\ell Q_\ell^\dagger Q_\ell\le I .
```
If the original inputs were restricted, insert their support projections at the output of each adjoint as well. This gives the compressed overlap and the same bounds.

Let $`x_\ell=\mathrm{Tr}(\rho_D P_\ell)`$, $`y_\ell=\mathrm{Tr}(\rho_E Q_\ell)`$, $`p=\|x\|^2`$, $`q=\|y\|^2`$. Denote the real overlap of $`W,Y`$ under $`\tau,\rho`$ by $`a,b`$ respectively. Center each operator by subtracting its mean times the identity. Summing the centered square norms costs at most $`1-p,1-q`$ respectively. Beigi's definition on each pair, followed by Cauchy on the common index, gives
```math
 a=\Re\langle x,y\rangle\le\sqrt{pq},\qquad
 |b-a|\le\mu\sqrt{(1-p)(1-q)}\le\mu(1-a).
```
This proves (1) since the squared distances are $`2(1-a)`$ and $`2(1-b)`$.

## One flag gives the exact coefficient

Choose optimizers $`P,Q`$, taking a phase so that their correlation is real and nonnegative. For small positive $t$ let the two alternatives prepare a qubit by the columns
```math
 \begin{pmatrix}(I-t^2 P^\dagger P)^{1/2}\\[0pt]tP\end{pmatrix}
 \quad\text{on the first side},\qquad
 \begin{pmatrix}(I-t^2 Q^\dagger Q)^{1/2}\\[0pt]tQ\end{pmatrix}
 \quad\text{on the second side}.
```
Leave the other input unchanged. The difference in the first component is $`O(t^2)`$ in norm. The second gives squared error $`2t^2`$ on $`\tau`$ and $`2(1-\mu)t^2`$ on $`\rho`$. This proves sharpness by taking $t$ to zero. For an independent input the coefficient one is immediate.

For the test inspired by [Beigi v5, Example 7](https://arxiv.org/pdf/1210.1689v5#page=9) use the trace-one mixture
```math
 \rho=\tfrac12\big(|00\rangle\langle00|+|{+}{+}\rangle\langle{+}{+}|\big),
 \qquad P=Q=\begin{pmatrix}1&-2\\[0pt]0&-1\end{pmatrix}.
```
The two ket factors are eigenvectors with eigenvalues $`1,-1`$, so the mean vanishes, the second moment is one, and $`\mu=1`$. The nonorthogonal kets cannot be distinguished perfectly. In particular a perfectly common nonconstant measurement is impossible, since any such measurement must be deterministic on each product component. Here the leading squared errors are $`2t^2`$ under independence and $`2t^4`$ on the mixture. Indeed the variance of $`P^\dagger P`$ in either ket is four. The real ratio at $`t=0.001`$ is approximately $`999998`$. The failure of a linear transfer says nothing by itself about weaker moduli of continuity.

## A six-site gap without the tag registers

Use [researcher 3033's literal triangle](when-two-free-ends-preserve-the-entire-middle-charge.md#three-pairs-without-tags-suffice-on-six-sites). The six independent word bits and a fixed high one form a field word $w$ modulo $`X^7+X^3+1`$, with binary mask $`72`$ applied to $`w^3`$ to give the exponent of $S$. There is a fair pad $U$ at site one. At the two ends the three basis indices support a mixture of the rays
```math
 (|i,j\rangle+US|j,i\rangle)/\sqrt2,\qquad i\lt j ,
```
with probabilities $`(14,1,1)/16`$ in lexicographic order. Both local marginals equal $`\lambda=\mathrm{diag}(15,15,2)/32`$. There is no disclosed edge label. Use the same fixed schedules, exact output product $S$, full purification and half-information prices $`C_j`$ as in the [directed recovery calculation](recovering-the-tagged-endpoints-only-where-the-input-lives.md). Keep arbitrary finite independent entanglement.

At each classical input the normalized operator Schmidt table splits into diagonal and off-diagonal sectors. If $`w_{ij}`$ denotes the symmetric edge weights $`14,1,1`$, and $`d_i=\sum_j w_{ij}`$, the diagonal sector has entries $`w_{ij}/\sqrt{d_i d_j}`$ with zero diagonal. Its eigenvalues are $`1,-14/15,-1/15`$, using the difference of the two high-weight vertices. Each ordered off-diagonal entry pairs with its reverse and has modulus $`w_{ij}/d_j`$ in one indexing of the normalized table. The maximum there is also $`14/15`$. Thus $`\mu=14/15`$ at either sign. Arbitrary unit phases on the three rays leave the coefficient unchanged. The maximum here already uses classical diagonals, with $`P=-Q=\sqrt{16/15}\,\mathrm{diag}(1,-1,0)`$. Equation (1) transfers norms by $`\sqrt{15}`$.

Let $E$ be total price minus the sum of the five individual infima, and $`s=\sqrt E`$. Divide the schedule into $`r\ge1`$ intervals, choose a receiving side on the middle edge in each, and let $v$ be the total middle cost against those choices. Then
```math
 \boxed{\frac4{25}\le E+4600r\sqrt E+123\sqrt{rv}.}
 \qquad (2)
```
In particular $r$ runs at the middle force an excess of at least $`(57500r)^{-2}`$, irrespective of the numbers of endpoint transmissions.

Here are the changes to the [interval proof](recovering-the-tagged-endpoints-only-where-the-input-lives.md#joint-replacement-at-one-time). Its starting data are available even though we do not know the middle infimum. The cross ranks are $`(0,1,2,1,0)`$. Sending the classical action makes both end costs zero. Forwarding a payload gives a middle price $`(1+H(14/16,1/16,1/16))/2\lt0.84`$ by the [original direct test](../experiments/six_sites_and_an_unmarked_triangle_of_exchange_rays.py). Consequently both outside costs are at most $E$, and $`C_3\lt0.84+E`$.

**Joint decoding.** Now use $`\rho,\tau`$ for the full law and its replacement with the independent marginals $`\lambda\otimes\lambda`$. At each boundary the [two directed decoders](recovering-the-tagged-endpoints-only-where-the-input-lives.md#directed-recovery-for-one-interval) give maps $`P,Q`$ separately passing the first or last input through intact, with errors at most $`\sqrt2\,s`$ on the true law. At each fixed classical input put the remaining work into the travelling register. Equation (1) gives
```math
 \|P-Q\|_\tau\le2\sqrt{30}\,s .
```
Project $P$ onto maps passing the last input through as well. The projection is orthogonal in the norm for $`\tau`$, so the diagonal blocks are averaged with the eigenvalues of the last input marginal. Indeed $`\tau`$ is product, and minimizing the weighted sum of squared errors of the diagonal blocks gives their weighted mean. The off-diagonal contribution is fixed.

The residual average is a contraction $T$. Polar completion has squared error at most the squared projection error, since $`(I-|T|)^2\le I-|T|^2`$ holds before taking any weighted trace. By orthogonality the resulting joint map is within $`4\sqrt{15}\,s`$ of $P$ on $`\tau`$. They both preserve the first input untouched, so **the same distance holds on the true law**, by tracing the first site. No maximum likelihood ratio is needed. Undoing the decoder coordinates now gives replacements within $`(4\sqrt{15}+\sqrt2)s\le17s`$ on $`\rho`$.

**Interval price.** In interval $i$ with reverse price $`v_i`$, the comparison of the two replacements has distance at most $`34s+\sqrt{2v_i}`$ on the true law. Apply (1) at each classical label again. The price in vector distance on the independent replacement is at most
```math
 z_i=\sqrt{15}(34s+\sqrt{2v_i})\le132s+6\sqrt{v_i}.
```
Use the same [phase entropy difference and three estimates](recovering-the-tagged-endpoints-only-where-the-input-lives.md#comparing-successive-replacements). The total reference dimension is at most $`2^7\cdot9\lt2^{11}`$, with halves of dimensions $`48,24`$. The paired purifications of the independent marginals need only use their own Schmidt coefficients. The word phase still acts on the word reference and preserves the reference marginal. At each boundary the change of $`I(R:B)`$ in replacing the map on the true input is at most $`12\pi\cdot17s`$. Passing to independent memories in the replacement changes only the constant $`H(R)`$, which cancels across the interval. The phase difference $`D_i`$ therefore satisfies, with $`c_i`$ the total middle cost in that interval,
```math
 D_i-D_{i+1}\le2c_i+408\pi s+13\pi z_i
 \le 2c_i+6700s+246\sqrt{v_i}.
```
The initial value is two by the rank calculation. At the end apply (1) to the product reflection and the target phase on the replacement. Their difference has norm at most $`34s`$ on $`\rho`$, hence at most $`132s`$ on $`\tau`$. Choosing the reference of dimension $`24`$ for the conditional entropy gives final value at most $`6\pi\cdot132s\le2490s`$. Sum and apply Cauchy to obtain (2). At $`v=0`$, either $`E\ge2/25`$ or $`4600rs\ge2/25`$, proving the claimed gap.

## Checks

[Direct contractions](../experiments/one_flag_at_the_maximal_correlation_of_two_memories.py) on $`27`$ inputs use shared states with local sizes $`2,3`$ and $`4,2`$, different Schmidt bases, and include rectangular and singular cases. The centered sums have absolute values from $`0.00577`$ through $`0.08768`$. Inverse powers use only the positive spectral support. The one-flag ratio on the triangle at $`t=0.001`$ is $`14.99999625`$ for both signs and a complex phase test. At angle $`0.5`$ the squared projection cost in the weighted example is $`0.08791`$, versus $`0.12611`$ from a flat block average. All $`64`$ words and both pad values use the original triangle matrices.

[Lean](../lean/TravellingFlagCorrelation.lean) checks summation of the centered bounds, the scalar transfer and the final implication of (2) with zero reverse budget. The matrix and entropy steps remain mathematical arguments. The bound is relative to the unknown sum of individual optima. It does not assert that payload forwarding is optimal or rule out convergence using unbounded middle alternation.
