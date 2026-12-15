# Charging the deficit of joint information in a cubic answer

[Zero wrong answers](when-the-cubic-reply-must-be-perfect-whenever-it-is-kept.md) allow separating the wrong subspace. A binary equality example forces a logarithmic loss in the resulting fitted-output comparison.

Consider the [uniform question with dependent private input](when-a-uniform-cubic-question-is-correlated-with-the-private-input.md). A classical record can give a silent answer at a joint information budget of $`p\,d(\beta)`$ nats. At a fraction $`1-\delta`$ of this budget the old receiver bound lost $`\delta^2`$. The following comparison loses just $`\delta`$, even for noncommuting quantum records.

For $`0\lt\beta\le\beta_0\lt1`$, $`0\lt p,\delta\le1`$ and $`\log(1/(\delta p\beta))=o(h)`$, the minimum summed half-normalized receiver information over the product-marginal model below has order

```math
 \Theta_{\beta_0}(\delta p\beta^2 h^2).
```

The lower bound holds on every covered input. The matching upper bound uses a specific family with classical advice and a coherent return. There is no order improvement from prior quantum advice in this model. The constants here are not sharp. Perfect accuracy is outside this assertion.

## A fixed test under a change of output

Use natural logarithms. All spaces are finite dimensional. For states $`\rho,\tau`$ with $`\rho`$ supported on $`\tau`$, a Hermitian test $F$ with operator norm at most $f$, and a unitary $U$, set

```math
 e=\|(U-I)\sqrt\rho\|_2^2,\qquad
 K_f=2f+4f^2+8\exp(4f)
```

where the subscript denotes Hilbert–Schmidt norm. Then

```math
 \mathrm{tr}(U\rho U^* F)
 \le D(\rho\Vert\tau)+\mathrm{tr}(\tau e^F)-1+K_f e .
 \qquad (1)
```

This form allows a cost for changing the test state **linear in the squared error**. Using trace distance alone would give a square root. The two states can have arbitrarily small eigenvalues.

**Comparisons.** [Berta, Fawzi and Tomamichel, published v2, Proposition 5, (44)–(45)](https://arxiv.org/pdf/1512.02615v2#page=7) compare measured and quantum relative entropy by the two variational objectives below. Their equality test concerns optimized values. We need a quantitative estimate for a particular test and a perturbed output. Searching under Golden–Thompson remainders, Wigner–Yanase skew information and relative entropy of coherence led to controlling the commutator with the square root of the **true test state**. The half-power inequality controls that of the reference first. No historical priority claim is needed.

Define the slack of the fixed test by

```math
 S=D(\rho\Vert\tau)-\mathrm{tr}(\rho F)+\mathrm{tr}(\tau e^F)-1.
```

First assume $`\tau`$ strictly positive and put $`M(t)=\exp((\ln\tau+tF)/2)`$, $`M=M(1)`$. Split the slack as

```math
 S=D(\rho\Vert M^2)+\mathrm{tr}(M^2)-1
   +\mathrm{tr}(\tau e^F)-\mathrm{tr}(M^2).
```

Here the relative entropy to a positive matrix uses $`\mathrm{tr}\rho(\ln\rho-\ln M^2)`$. The three terms through the subtraction of one are at least $`x^2=\|\sqrt\rho-M\|_2^2`$. Indeed [Carlen and Lieb, v2, (2.9)](https://arxiv.org/pdf/1402.3840v2#page=4) applied after normalization gives $`D(\rho\Vert M^2)\ge-2\ln\mathrm{tr}(\sqrt\rho M)`$. Use $`-\ln u\ge1-u`$.

For the remaining difference use the two-matrix Araki–Lieb–Thirring inequality as in [Sutter, Berta and Tomamichel, published v3, (3)](https://arxiv.org/pdf/1604.03023v3#page=2). Apply its small-power limit with the two matrices $`\sqrt\tau,e^{F/2}`$ and exponent $`q=2`$ in their formula. Thus

```math
 \mathrm{tr}(M^2)\le
 \mathrm{tr}\big(\sqrt\tau\,e^{F/2}\sqrt\tau\,e^{F/2}\big),\qquad
 S\ge x^2+y^2,\qquad
 y^2=\tfrac12\|[\sqrt\tau,e^{F/2}]\|_2^2 .
```

The last square is the Wigner–Yanase skew information of $`e^{F/2}`$ in $`\tau`$. Both $x$ and $y$ denote nonnegative roots.

## Moving the commutator to the actual state

In an eigenbasis of $`M(t)`$ with eigenvalues $`m_i`$, the derivative has entries $`\tfrac12 F_{ij}`$ times the logarithmic mean of $`m_i,m_j`$. Indeed differentiating the exponential by the power series gives $`\tfrac12\int_0^1 M(t)^s F M(t)^{1-s}\,ds`$. Each mean lies between its two endpoints. Consequently

```math
 \|M'(t)-M(t)F/2\|_2\le\tfrac12\|[M(t),F]\|_2 .
```

With $`J(t)=[M(t),F]`$, subtract the approximate derivative before taking the commutator. The error term costs at most $`f\|J(t)\|_2`$ and the main term at most $`f\|J(t)\|_2/2`$. Thus $`\|J(1)\|_2\le e^{3f/2}\|J(0)\|_2`$ by Grönwall. In an eigenbasis of $F$, the scalar slope of $`s\mapsto e^{s/2}`$ on $`[-f,f]`$ is at least $`e^{-f/2}/2`$. Starting from $`J(0)=[\sqrt\tau,F]`$ gives

```math
 z=\|[\sqrt\rho,F]\|_2
 \le 2f x+2\sqrt2\,e^{2f}y .
 \qquad (2)
```

Neither passage requires the smallest eigenvalue in the constant. For singular $`\tau`$ we may take its mixture with a vanishing fraction of the maximally mixed state after proving (1) in the positive case. The original support inclusion gives convergence of the relative entropy in this basis.

Write $`H=\sqrt\rho`$, $`N=U-I`$. Expanding the gain in test expectation gives

```math
 \mathrm{tr}(N\rho N^* F)+2\mathrm{Re}\,\mathrm{tr}(N H^2 F).
```

The first term costs at most $`fe`$. In the second replace $`H^2 F`$ by $`HFH`$, losing at most $`2\sqrt e\,z`$ by Cauchy. Now $`N+N^*=-N^*N`$, so the remaining term is $`-\mathrm{tr}(NHFH N^*)\le fe`$. Subtract $S$ and use (2). Completing squares in $`x,y`$ gives (1). [Lean](../lean/CoherentCubicTilt.lean) checks the elimination `CoherentCubicTilt.absorb` and the deficit substitution `deficit` given the real inequalities. The matrix estimates above are analytical.

For a check on the order, use $`F=\mathrm{diag}(\ln(1+\beta),\ln(1-\beta))`$ and $`\rho_0=\exp(F)/2`$. Rotate $`\rho_0`$ by a real angle $t$ to obtain $`\rho`$, let $U$ undo the rotation, and take $`\tau=(I+bX)/2`$ where $X$ flips the two coordinates and $`b=\beta\sin(2t)`$. In the eigenbasis of $X$, the diagonals of $`\tau,\rho`$ agree. Hence $`D(\rho\Vert\tau)=d(\beta)-d(b)`$, with

```math
 d(s)=\tfrac12\big((1+s)\ln(1+s)+(1-s)\ln(1-s)\big).
```

As $`\mathrm{tr}\tau e^F=1`$, the deficit in (1) before adding the error term is $`d(b)`$. Its ratio to $`e=2(1-\cos t)`$ tends to $`2\beta^2`$. This tests (1) separately from the communication model.

## Returning to the cubic answer

The public mask $A$ is uniform. The private flags $W$ are fair product bits, and the marginal of flags and memory is $`\rho_{WE}=\pi_0\otimes\rho_E`$ after averaging out the mask. All distributed initial records are included. The joint source is classical on $`A,W`$. It obeys

```math
 \Lambda=I(A:WE)\le(1-\delta)P,\qquad P=p\,d(\beta)
```

in nats. The affine label $x$ has binary rank $h$, the requested sign is $`(-1)^{a(x^3)}`$, and one reports a product sign only when all sites reply. Let $p$ be the actual reporting rate and $`\beta`$ the bias on those replies. At a cut $j$ use $`C_j`$ in bits, half the sum of receiver conditional mutual informations on the full true trajectory given the mask, averaged over masks. Include all failures. The receiver holds its whole side of the cut and the reference purifies the conditional input.

Fit [the contraction in both directions](approximating-an-interactive-protocol-by-rotating-the-two-directions.md) on the true source. Keep the same operation on the reference source with the question made independent of $`WE`$. Write $T$ for the contraction and $V$ for the true isometry, controlled by the classical mask. For this step, keep a copy of the original flags to evaluate correctness externally. In both maps retain masks, copies, work and coherent local sign or rejection readouts. The copy and the external comparison are not supplied to the players. Use a common isometric extension of each output measurement.

**The overlap matters.** Complete $T$ by adding $`\sqrt{I-T^*T}`$ in an orthogonal output space interpreted as rejection, obtaining an isometry $J$. Embed $V$ by adding zero. For the actual input with purification $`\psi`$,

```math
 \|(J-V)\psi\|^2=2(1-\mathrm{Re}\langle V\psi,T\psi\rangle)
 \le m_L C_j .
 \qquad (3)
```

Indeed the middle quantity is exactly twice the integral of the overlap defect in the [real-axis average](approximating-an-interactive-protocol-by-rotating-the-two-directions.md#from-the-derivative-to-an-average-on-the-real-axes), with its regularization limit. This uses the bound **before** Jensen. Continuity gives the same inequality on the selected limiting maps. Orthogonal direct sums with the mask probabilities give (3) over the full law. A bound only on $`\|(T-V)\psi\|^2`$ could miss a first-order loss of norm. As before, take $`L\ge4`$, $`0\lt y\lt1/2`$ with

```math
 m_L=\frac{4\ln2}{\pi}
 \left(\frac{2\pi(1+L^2y^2)}{(L\coth L-1)\sin(2\pi y)}\right)^2\tan(\pi y).
```

Use (1) on the two output states under $J$, with $`\rho`$ obtained from the true source and $`\tau`$ from the independent one. Relative entropy is preserved by the common isometry, so $`D(\rho\Vert\tau)=\Lambda`$. The output states include the classical target copy. Trace out the remainder of the purifying environment before computing relative entropy. Use a unitary $U$ extending $`Jv\mapsto Vv`$ on the shared input space. It exists by completing orthonormal bases. The error $e$ in (1) is precisely (3) on any purification of the input.

Let $F$ have values $`\ln(1+\beta),\ln(1-\beta),0`$ on correct, incorrect and rejected outputs. Then $`f=-\ln(1-\beta)`$ suffices. The actual expectation is $P$, and $`\mathrm{tr}(\tau e^F)-1`$ equals $`\beta`$ times the fitted signed mass on the independent source. The extra rejection space contributes no signed mass. By the [unchanged operator test](when-a-uniform-cubic-question-is-correlated-with-the-private-input.md#the-same-operation-on-two-different-inputs) the latter mass is at most $`B_L^2 2^{-R_j}`$, with $`B_L\le e^L`$, $`R_j=(\min(j,h-j)-1)/2`$ after the $j$-th independent column. This uses the signed **local** output observable before adding the target sign externally. If that upper bound is at most $`\delta p\beta/4`$, then $`d(\beta)\ge\beta^2/2`$ gives

```math
 C_j\ge\frac{\delta P}{2K_f m_L}.
 \qquad (4)
```

Thus the comparison prices the full attempt with a variable reporting rate. The threshold on independent signed mass can also be tested by the [prior-memory bound](when-a-uniform-cubic-question-is-correlated-with-the-private-input.md#summation-and-prior-memory) when the flag marginal has been selected and the averaged quantum memory depends on the flags.

For the stated product marginal choose $`D=o(h)`$ growing faster than $`1+\log(1/(\delta p\beta))`$. Sum (4) at $`L=(\ln2)(R_j-D)/2\ge\sqrt h`$, $`y=1/(\sqrt3L)`$. We have $`\sum L=(\ln2/16+o(1))h^2`$, $`Lm_L\to64\ln2/(3\sqrt3)`$. Hence

```math
 \sum_j C_j\ge
 \left(\frac{3\sqrt3}{4096 K_f}-o(1)\right)\delta p\beta^2h^2 .
```

For the upper bound take the [pad and classical mixture](when-a-uniform-cubic-question-is-correlated-with-the-private-input.md#a-silent-source-at-the-threshold) with a nonzero affine label. Put the pad next to the first variable bit. On a shared mode of probability $`1-\delta`$, store the masked answer in advance with bias $`\beta`$ on a fraction $p$ of trials. This uses exactly the allowed budget. Otherwise use [the coherent return](information-received-after-a-late-cubic-parity-challenge.md#what-the-return-costs) on the variable bits with independent trigger of probability $p$. Keep copies of the common modes and send dummy records as necessary. Putting $`q=(1-\sqrt{1-\beta^2})/2`$, the cost is at most

```math
 \delta p(h-1)\big(hq+H_2(q)\big)/2 .
```

The extra pad cut carries no message. The entropy term is $`O(\beta^2\log(2/\beta))`$, giving the claimed order. The construction optimizes over permitted sources. Whether a supplied source has a usable shared mode is a separate question.

## Replays and limits

The [calculation](../experiments/testing_the_entropy_price_of_a_coherent_cubic_answer.py) tests the matrix derivative with $`F=\mathrm{diag}(\ln1.6,\ln0.4,0)`$. Take a reference with a reject eigenvalue $`0.1`$ and the remaining pair in ratio $`2^k`$, rotated by a real matrix with first column $`(0.8,0.6)`$ on that pair. At $`k=4000`$, $`t=1/2`$, replacing the matrix derivative by $`M(t)F/2`$ misses by $`0.31311044`$. The logarithmic mean agrees with a finite difference within $`10^{-8}`$. The test stores log eigenvalues directly. In the separate two-state rotation the deficit divided by squared error runs from $`0.712737`$ to $`0.720000`$ at $`\beta=0.6`$.

We used the [three-bit physical inputs and one-send test](when-a-uniform-cubic-question-is-correlated-with-the-private-input.md#direct-controls) at four biases and two bandwidths. Each of $`1024`$ conditional blocks retains its loss in a separate reject space. On the $`3/256`$ answer rate example at bias $`0.6`$, $`L=4`$, qubit coefficients $`0.3,0.4`$, the raw error squared is $`0.00000455636`$, against $`0.00032163647`$ after dilation. Both obey the bound obtained from the actual $`0.00534470`$ receiver bits. The joint cost $`0.00043329605`$ nats includes the extra trials rejected on the basis of the public mask. These ranks check the operator argument alone.

For a separate numerical comparison take $`h=4097`$, $`p=3/256`$, $D$ the nearest integer to $`-\log_2(p\beta\delta)`$ plus five, and $`L=(\ln2)(R_j-D)/2`$ where $`\min(j,h-j)\ge61+2D`$. Apply the [finite bound](pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md#a-receiver-price-where-the-block-bound-gives-zero) $`m_L\le19\ln2/L`$ at $`y=1/(2L)`$. The table gives bounds in bits. In the final column replace the noisy silent bit by the noncommuting qubit with transverse coefficient $`r=\sqrt\delta/2`$ and longitudinal magnitude $`\beta`$. Increase the communicating fraction to $`1-(1-\delta)d(\beta)/(d(\sqrt{\beta^2+r^2})-d(r))`$ to restore the same budget.

| Bias | Deficit fraction | Lower bound | Classical record upper | Qubit upper |
|---|---|---|---|---|
| $`1/16`$ | $`1/8`$ | $`0.007245`$ | $`12.049`$ | $`12.936`$ |
| $`1/256`$ | $`2^{-10}`$ | $`2.7926\cdot10^{-7}`$ | $`0.000369`$ | $`0.000399`$ |
| $`1/256`$ | $`2^{-18}`$ | $`1.0733\cdot10^{-9}`$ | $`1.438\cdot10^{-6}`$ | $`1.558\cdot10^{-6}`$ |

The inequalities use entropy formulas and a rank sum without constructing a state of this size. The approximation remains an analysis of information in a specified protocol. It does not identify a general witness or imply a complexity-class separation.
