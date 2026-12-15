# One erasure flag from all the cubic parities

[Pricing the external helper](the-price-of-reading-an-external-cubic-reference.md) separates one-way and interactive reference access on the physical exchange. The opposite side's word reference stays outside the line.

Use the [middle prefix at mask 641](copying-the-omitted-parity-at-every-middle-prefix.md). At either orientation the system $Q$ here is the opposite side of the **decoded independent state, including its word reference**. If $E$ is the excess of the whole line price over $`12`$ and $q$ the current cumulative middle half-information, there is a single measurement on $Q$ with $`32`$ labelled answers and a recognizable erasure outcome. As $`E\downarrow0`$, uniformly in work dimension and prefix,
```math
 \Pr[\mathrm{correct}]=q/4+o(1),\qquad
 \Pr[\mathrm{wrong}]=O(E^{1/4}).
 \qquad (1)
```
The probability of a wrong answer is unconditional. A conditional guarantee follows when $q$ stays bounded below. Conversely, transmitting the whole label with a known success flag at rate $`q/4+o(1)`$ and otherwise transmitting just an erasure permits preparation of every conditional density on $Q$ to vanishing trace error. The measurement and the preparation can depend on the ensemble. No computational efficiency or method for acquiring the reference is given.

In particular, the latent information at an almost minimal final boundary must look operationally like a half erasure. On the **physical** side alone the [previous parity test](copying-the-omitted-parity-at-every-middle-prefix.md#one-additional-reference-bit) bounds the information by $`124E`$ bits. A measurement with vanishing error and constant probability of returning the correct action would contradict that bound. The line infimum is still open.

## The premise on the actual priced prefix

Let $X$ be the five-bit uniform action on the left. Set $`x=I(X:Q)`$, with $`Q=\mathcal B`$ in the previous calculation, and use $y$ for the other direction. Put $`s=200\pi\sqrt E+2E`$. For the cumulative half charges $`u,v`$ toward the right and left, respectively, $`q=u+v`$. Grant the earlier estimates
```math
 |x-5q/4|\le18s,\qquad
 2q\le 4(x+y)/5+4s,\qquad
 2v\ge 4y/5-s.
```
For **each** nonzero form $a$, the [copied reference comparison before averaging](copying-the-omitted-parity-at-every-middle-prefix.md#two-directional-readings-of-the-same-price) gives $`I(a^\top X:Q)\ge x-2u-s`$. Indeed choose any $b$ with $`a^\top b=1`$ and retain that one split. Consequently each such term is at least $`x/5-6s`$.

Write $`X_b=(-1)^{b^\top X}`$. For any distinct nonzero $`b,c`$, extend them to a basis. The sum of the five conditional entropies minus the joint conditional entropy is $x$ minus the sum of the five individual information terms. By the chain rule and strong subadditivity this dominates $`I(X_b:X_c\mid Q)`$. We have proved
```math
 \delta:=\max_{b\ne c,\ b,c\ne0} I(X_b:X_c\mid Q)\le30s .
 \qquad (2)
```
The same applies with the sides reversed. In particular, equality of the single-bit informations alone would miss a necessary condition.

## An ensemble admitting one measurement

We now use only a uniform classical $X$ with $`32`$ values and any family of finite-dimensional states $`\rho_i`$ on $Q$. Define
```math
 e=4(\delta\ln2)^{1/4},\qquad g=9e,\qquad
 \sigma=\mathbb E_i\,\rho_i,\qquad D_b=\mathbb E_i\,(-1)^{b^\top i}\rho_i.
```
Restrict to the support of $`\sigma`$. For $`b\ne0`$ choose the Hermitian solution of
```math
 \sigma T_b+T_b\sigma=2D_b .
 \qquad (3)
```
These are the quadratic-loss estimators of [Personick, 1971](https://doi.org/10.1109/TIT.1971.1054643). For completeness, the solution is obtained by dividing the entries of $`2D_b`$ by the sums of the corresponding eigenvalues of $`\sigma`$. It is a contraction since $`-\sigma\le D_b\le\sigma`$ and the inverse of the left-hand map is the positive map integrating $`Z\mapsto\exp(-t\sigma) Z\exp(-t\sigma)`$ over positive $t$. For a Hermitian estimate $H$, measured in its spectral resolution, the mean squared loss for $`X_b`$ is
```math
 1-2\,\mathrm{Tr}(H D_b)+\mathrm{Tr}(\sigma H^2)
  = 1-r_b+\|H-T_b\|_\sigma^2,\qquad
 \|A\|_\sigma^2=\mathrm{Tr}(\sigma A^\dagger A),\qquad r_b=\|T_b\|_\sigma^2 .
```
Other measurements cannot reduce the minimum. Their second moment operator dominates the square of their first moment by dilation. Values may be clipped to $`[-1,1]`$.

### Supplying a true parity

For distinct nonzero $`b,c`$ let $`a=b+c`$. Suppose the bit $`X_a`$ is also supplied. For estimating $`X_b`$, grant [Fawzi and Renner v3, Theorem 5.1 (102)](https://arxiv.org/pdf/1410.0664v3#page=15) with recovered register $`X_a`$, conditioning register $Q$, and spectator $`X_b`$. The fidelity lower bound is $`2^{-\delta/2}`$, giving trace distance at most $`\sqrt{\delta\ln2}`$. Thus the optimal squared loss with the bit can improve by at most $`4\sqrt{\delta\ln2}`$. Any better rule could be applied after the recovery channel on $Q$, and its loss lies in $`[0,4]`$. Use a separate channel if needed for $`X_c`$. This step neither measures $Q$ twice nor supplies a simultaneous recovery.

With $`X_a`$ present, the two optimal losses coincide by changing the sign of the estimate by $`X_a`$. The two estimates $`T_b`$ and $`X_a T_c`$ of $`X_b`$ therefore each have excess loss at most $`4\sqrt{\delta\ln2}`$. Their arithmetic mean is an allowed **single** Hermitian estimate at either supplied bit. Its quadratic loss is the mean loss minus a quarter of
```math
 k_{bc}=\mathbb E_i\|(s_b(i) T_b-s_c(i) T_c)\sqrt{\rho_i}\|_2^2,\qquad
 s_b(i)=(-1)^{b^\top i}.
```
Here $`\|\cdot\|_2`$ is the Hilbert–Schmidt norm. Hence $`k_{bc}\le e^2`$. No commutation assumption enters.

### Closing a triangle

Put $`z_{abc}=\mathrm{Re}\,\mathrm{Tr}(\sigma T_a T_b T_c)`$. From (3) and cyclicity,
```math
 k_{bc}=r_b+r_c-2\,\mathrm{Re}\,\mathrm{Tr}(D_a T_b T_c)
       =r_b+r_c-z_{abc}-z_{bca}.
```
On the other hand $`\|T_b T_c-T_a\|_\sigma^2\le r_c+r_a-2z_{abc}`$ by contractivity. Sum the three cyclic orders. Each real trace appears twice and the sums of the radii agree. Thus
```math
 \sum_{\mathrm{cyclic}}\|T_b T_c-T_a\|_\sigma^2
 \le k_{bc}+k_{ca}+k_{ab}\le3e^2 .
 \qquad (4)
```
This is the step that connects distinct estimates into one observable family. [Lean](../lean/ParityEstimatorProducts.lean) checks the ordered complex trace identity in `ParityEstimatorProducts.triple`, the sum under the contraction hypotheses in `ordered`, and the scalar part of (2) in `supplied`. Use Lean 4.19 with the project mathlib path and `lean --trust=0 -DwarningAsError=true lean/ParityEstimatorProducts.lean`. All three report only the standard axioms. The information bounds are separate.

### The success subspace

Interpret an estimate $`A_i`$ as the vector with components $`A_i\sqrt{\rho_i}/\sqrt{32}`$, with its direct-sum Hilbert–Schmidt norm. Write $`U_b(i)=s_b(i)T_b`$ in this notation. Any two such vectors differ by at most $e$. By (4) $`U_b U_c`$ differs from $`U_{b+c}`$ by at most $`\sqrt3 e`$ for distinct nonzero forms.

Fix any nonzero $`b_0`$, and write $`H=T_{b_0}`$. Replace one factor of $`U_{b_0}^2`$ on the **right** by any other $`U_c`$, use (4), then return from $`U_{b_0+c}`$ to $`U_{b_0}`$. The left factor is contractive, so the vector distance from $`H^2`$ to $`U_{b_0}`$ is at most $`(2+\sqrt3)e`$. Take $P$ to be the spectral projection of $`|H|`$ on $`[1/2,1]`$. For either sign $`s'`$ and $`|t|\le1`$,
```math
 |s't-\mathbf1_{\{|t|\ge1/2\}}|\le2|t^2-s't| .
```
Apply this pointwise by functional calculus and compare to every $`U_b`$. We obtain
```math
 \mathbb E_i\|(s_b(i)T_b-P)\sqrt{\rho_i}\|_2^2\le g^2,\qquad b\ne0 .
 \qquad (5)
```
In particular this projection works with arbitrarily small nonzero eigenvalues of the average state. No lower spectral bound appears.

### The decoder

Set $`T_0=P`$, and form the operators
```math
 L_j=\frac1{32}\sum_b s_b(j)T_b,\qquad
 \sum_j L_j^\dagger L_j=\frac1{32}\sum_b T_b^2\le I.
```
Use the effects $`L_j^\dagger L_j`$ and the complementary erasure effect. Parseval and (5) yield
```math
 \mathbb E_i\sum_j\|(L_j-\mathbf1_{\{i=j\}}P)\sqrt{\rho_i}\|_2^2\le g^2.
 \qquad (6)
```
Write $`p=\mathrm{Tr}(\sigma P)`$. The total wrong probability is at most $`g^2`$. The correct probability differs from $p$ by at most $`2g`$, by comparing the two direct-sum norms in the correct slot. In (6) the ideal success probabilities $`p_i=\mathrm{Tr}(\rho_iP)`$ could still depend on the label. We next control them and identify $p$.

## Returning from an erasure channel

Let $`J=I-P`$. We show that even coherences between the success and erasure sectors cannot hide additional information at small slack. In this section all norms with subscript $`1`$ are trace norms.

Average (5) after multiplication on the right by $`\sqrt{\rho_i}`$ and the sign. Cauchy–Schwarz gives $`\|T_b\sigma-PD_b\|_1\le g`$. Use also the adjoint and (3) to deduce
```math
 \|2D_b-PD_b-D_bP\|_1\le2g,\qquad
 \|J D_b\|_1\le2g .
```
For the last assertion multiply on the left by $J$ and on the right by $`(2I-P)^{-1}`$, a contraction.

We need the same off-diagonal control for $`\sigma`$. In (3) for the selected $H$, we have $`\|JH\sigma\|_1\le g`$ and therefore $`\|J\sigma H\|_1\le5g`$. On $P$ the inverse of $H$ has norm at most two. It follows that $`\|J\sigma P\|_1\le10g`$. Put $`\tau=J\sigma J`$. Fourier inversion using the $`31`$ nonzero forms gives, for every label,
```math
 \|J\rho_i J-\tau\|_1\le62g,\qquad
 |p_i-p|\le62g,\qquad
 \|J\rho_iP\|_1\le72g.
```
Hence $`\|\rho_i-P\rho_iP-\tau\|_1\le206g`$. Starting with the ideal classical channel of success probability $p$, prepare $`P\rho_iP/p_i`$ when given $i$, and $`\tau/(1-p)`$ at erasure. At zero denominators choose any fixed density. The trace distance to the desired conditional state is at most $`134g`$, including the correction of the success weight. This preparation is for a classical input label and need not preserve a coherent superposition.

Conversely, (6) gives total variation at most $`2g`$ from erasure with probabilities $`p_i`$, averaged over inputs. Indeed sum absolute differences of squared accepted amplitudes by Cauchy–Schwarz, and bound the discrepancy in the failure slot by the same sum. Thus the single decoder is within $`64g`$ of the uniform erasure channel in joint input-output total variation.

Set $`t=\min(1,134g)`$. By data processing in both directions and [Winter v6, Lemma 2](https://arxiv.org/pdf/1507.07775v6#page=2) applied to the conditional entropy of the **five-bit input**, we get
```math
 |I(X:Q)-5p|\le 10t+(1+t)H_2(t/(1+t)).
```
Here $`H_2`$ denotes binary entropy. Combining with (2) and the prefix estimate proves (1). For example $`p=q/4+O(E^{1/8}(1+\log(1/E)))`$ as $`E\downarrow0`$. The constants are conservative. At zero pairwise conditional informations the two simulations are exact, including zero wrong answers. For small positive slack a nonzero wrong probability may be unavoidable.

## Checks of the hypotheses

[The executable test](../experiments/decoding_five_actions_with_a_single_quantum_flag.py) uses all $`930`$ ordered pairs of distinct nonzero forms in each example, including both orders of every matrix product. It reconstructs the five action coordinates from the $`4096`$ words at the earlier mask. In the [controlled exchange](copying-the-omitted-parity-at-every-middle-prefix.md#symmetrization-reversal-and-a-bypass), once the payloads return, each side has a copy of the activation flag. After tracing the opposite side and conditioning on its action, the active character on the receiver's word and its purification gives $`32`$ orthogonal states. The idle state is independent of the action. Omitting fixed factors and working in this character basis gives exactly the erasure example tested at $`p=1/8,1/2`$. The first example can be embedded in an exact schedule by a shared copied choice of when the conditional exchange runs. Run the half-erasure exchange now with probability $`1/4`$, otherwise later. The extra choice label is independent of the action given the erasure record. At $`p=1/2`$ the exact answer is available. The endpoint charges of this bypass remain in force. The example realizes the ensemble and its mass, without claiming small total excess.

The following controls distinguish the assumptions.

* Take pure states $`\sqrt{1-r}|i\rangle+\sqrt r|\bot\rangle`$. Denote by $`f_n`$ the entropy of one weight $`r+(1-r)/n`$ and $`n-1`$ weights $`(1-r)/n`$. Diagonalizing the Gram matrix gives full information $`f_{32}`$ and every parity information $`f_{32}-f_{16}`$. At $`r\approx0.566130579223`$ every parity gives half a bit, just as for the half-erasure ensemble. But the total is $`3.0639016429`$, and the largest pairwise conditional information is $`0.040345018`$. Even optimal unambiguous success is only $`1-r`$. Indeed the input Gram matrix minus the diagonal of the individual success probabilities must be positive semidefinite by retaining the failure amplitudes. Testing on pair differences and averaging gives the bound, attained in the displayed basis.
* Start with equal diagonal weights on $`i,\bot`$, put coherence $`a/2`$ between them, then mix in the maximally mixed state with probability $`a^2`$. Every $`0\lt a\lt1`$ gives full rank, so **exactly** unambiguous success must vanish. At $`a=10^{-4}`$ the numerical test gave $`0.4999999765`$ correct, about $`9.5\cdot10^{-9}`$ wrong, and maximum reverse trace distance $`0.000050707`$. The pairwise conditional informations tend to zero by continuity.
* A complex seven-dimensional ensemble gave maximum squared commutator norm $`0.01902071`$ under the mean density. Appending a pure blank and changing to a thirteen-dimensional support representation reproduced the same readout and reverse error.

The prior comparisons included quantum polarization, parity-oblivious random access, recovery of approximate Markov states, state simulation and Bayesian estimation. Single-parity recovery supplies the risk comparison only. The product identity and the two explicit channels are what turn the near equalities into a statement about one flagged readout. A physical method for making the opposite word reference available is still missing. This gives no complexity class implication.
