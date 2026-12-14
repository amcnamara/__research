# One address phase on a public witness register

[Two phases around a Walsh transform](the-two-phase-walsh-return-on-a-public-sat-word.md) give a Forrelation amplitude. Affine restrictions bound the Fourier norm of the last sign alone. The public failed-clause version misses the return threshold on every sufficiently long input. A new public circuit would need to change the preparation or the measured effect.

**A successful score can be evidence that the preparation already finds witnesses.** For the padded chain of [a7af9324](reading-a-public-pair-from-an-unanchored-active-chain.md), we can test this implication even if the preparation is entangled, the candidate distribution is unknown, and the final measurement mixes candidates coherently. The charge is the number of candidates that can couple to any one candidate in the measurement, or a bound on an absolute sum below. One local readout after a long computation can have a large charge.

This is a working argument for the quantum assignment. It uses the binary support padding in the earlier note and the distinction between a common detector and separately optimized measurements in the [physical archive](https://github.com/amcnamara/__research/blob/6c3ed0f04041872febae2b20dc2c00b5c89150d9/research/quantum-cut-readout.md). The [one-query polynomial method](https://arxiv.org/pdf/quant-ph/9802049#page=4) gives quadratic dependence on the queried signs. The step to scrutinize here is the conditional correlation of those signs under a *single shared address*.

## The score and the model

The formula is public. Use normalized candidate vectors $x=(1,w)$ of length $L$ over the binary field. A satisfying word gives a genuine target $v$ in this format. A returned word must be checked on the formula. An algorithm need never be told $v$.

Use exactly the [auxiliary address distribution](reading-a-public-pair-from-an-unanchored-active-chain.md#which-active-law). There are $d=20$ independent rows, $m=649$ distinct slot parameters $c_s$, $M=1024$, $K=ML$ and $e_j=M(j+1)-1$. On a uniform address $a$ over a field of order $q$ as specified there, write $C_x$ for the XOR of the $m$ column products of the row bits. Use $`\chi_x=(-1)^{C_x}`$ and $`\omega=\Pr(C_v=1)\ge\omega_0>0.000444`$. Conditioning on $C_v=1$ defines the test distribution. The algorithm gets no samples from it.

Prepare any state independent of the address. Purify it and write it as $`\sum_x \sqrt{p_x}|u_x\rangle`$ where the unit vectors have distinct computational candidate labels and may include separate garbage. Ignore zero weights. Apply the diagonal phase $`|u_x\rangle\mapsto\chi_x(a)|u_x\rangle`$ once. Use a fixed two-outcome measurement with accepting effect $E$, absorbing any later address-independent processing. Both the preparation and $E$ may depend on the public formula. No conditioning on successful initialization is free.

Let $s(a)$ be the acceptance probability, $`g=|\mathbb E[s\mid C_v=1]-\mathbb E s|`$, $`E_{xy}=\langle u_x|E|u_y\rangle`$, and

```math
 D=\frac{d(K-1)+m-1}{q},\qquad
 W=\sum_{x\ne y}\sqrt{p_xp_y}\,|E_{xy}|.
```

Then

```math
 g \ \le\ 2\sqrt{p_v(1-p_v)}+W D/\omega .
```

If $`W D/\omega_0\le g/2`$, measuring the candidate **before** the phase produces $v$ with probability at least $g^2/16$. With an inverse-polynomial lower bound and efficient uniform preparation this is already enough for verified search. The conclusion concerns each input and target meeting the gap. A lower bound on an average over formulas would give a different guarantee.

## Replacing only the target row

For $x,y$ different from $v$, put $`f=\chi_x\chi_y`$. Allow $x=y$, giving $f=1$. The leading bit implies $v$ is outside the binary span of $x,y$. We claim

```math
 |\mathbb E[\chi_v f]-(1-2^{1-d})^m\mathbb E f|\le D .
```

Replace only the target's row bits by fresh independent fair bits, one row at a time. Always keep the actual address for $x,y$. Freeze the other rows and earlier fresh bits. For each of $v,x,y$, let its slot set contain exactly the slots where all its other rows are one. These sets are independent of the current address row. If the target set is empty, replacement changes nothing. Otherwise the replacement has zero signed expectation.

Before replacement the exponent of the product sign is a binary linear function of the uniform form origin in the current row, plus a term independent of that origin. Its coefficient in field coordinates is

```math
 \sum_{j\lt L}\sum_{s\lt m} t_{sj}\,w_s\,(a_0+c_s b)^{e_j},
 \qquad
 t_s={\bf1}_{s\in T_v}v+{\bf1}_{s\in T_x}x+{\bf1}_{s\in T_y}y .
```

Here $a_0,b$ are the independent point origin and slope. The weight is one in a front row and $`w_s=\xi^s`$ in the final row with independent uniform $`\xi`$. The form slope in a front row affects only the additive term. At a target slot $t_s$ cannot vanish by the span condition.

Choose $j$ with a nonzero column of $t$. Terms at other indices have distinct total degrees in $a_0,b$. Specialize $`\xi=1`$ when needed. In degree $e_j$, the coefficients of $`a_0^{e_j-i} b^i`$ for $`0\le i\lt m`$ are $`\sum_s t_{sj}c_s^i`$ because the low ten exponent bits are ones. At least one coefficient is nonzero by the Vandermonde determinant. Thus the field polynomial before specialization is nonzero. Uniform root counting bounds its chance of vanishing by $(K-1)/q$ in a front row and $(K-1+m-1)/q$ in the last row. Off that event the average over the form origin is zero. Summing the costs proves the claim since the final fair target has independent column products with mean $2^{-d}$.

Apply the claim also with $f=1$. The identity $`{\bf1}_{C_v=1}=(1-\chi_v)/2`$ now gives

```math
 |\mathbb E[f\mid C_v=1]-\mathbb E f|
 =\frac{|(\mathbb E\chi_v)(\mathbb E f)-\mathbb E[\chi_v f]|}{2\omega}
 \le D/\omega .
```

This argument also works for a product of more signs whenever $v$ lies outside the span of their labels. A proposed two-phase extension has to account for labels whose sum **is** the target and the total weight of the interfering paths.

## Charging the detector

Expand $s$ in the candidate basis. The diagonal is constant. Off-diagonal terms away from $v$ cost at most $`WD/\omega`$ by the preceding calculation. Each sign product containing $v$ can change in mean by at most two. Its two orientations together cost at most

```math
 4\sqrt{p_v}\sum_{x\ne v}\sqrt{p_x}|E_{vx}|
 \le 4\sqrt{p_v(1-p_v)}\sqrt{E_{vv}-E_{vv}^2}
 \le 2\sqrt{p_v(1-p_v)} .
```

The first inequality uses $`0\le E^2\le E`$ and orthonormality. This proves the bound. If the target has zero weight the corresponding terms are absent.

* A projection back onto the prepared state has $`W=1-\sum p_x^2\le1`$. Any rank-one effect also has $`W\le1`$ by Cauchy–Schwarz.
* If each row has at most $B$ off-diagonal entries then $`W\le\sqrt B`$. Use $`2\sqrt{p_xp_y}\le p_x+p_y`$ and the row Euclidean norm bound of one. A detector whose backward causal cone touches at most $k$ candidate bits has $`B\le2^k`$ when its operator is identity outside that cone. This remains true with arbitrary ancillary entanglement. Charge routing, preprocessing that changes the candidate basis and every operation after the phase when identifying this cone.
* A dense effect can have large $W$. An address-dependent preparation, a second phase, or retained address data controlling the detector also changes the hypotheses. A controlled bypass with a reference arm is not automatically a normalized candidate. These are tests for the next investigation. Escaping a hypothesis alone gives no algorithm.

## Which paths a second phase needs

The same replacement gives a further test without a cone assumption. Expand the *probability* of one reported outcome in signs of this address. Suppose it is a constant plus a sum of products of at most $t$ normalized candidate signs with address-independent complex coefficients. Drop constant terms. Let $A$ be the sum of the absolute coefficients, with repeated paths allowed. Each product whose labels do not span $v$ costs at most $`D/\omega`$ in the gap. Every other product costs at most two. Thus if $`AD/\omega_0\le g/2`$, paths with $v$ in the span carry absolute mass at least $g/4$.

For fixed $t$, if a classical algorithm can draw a term with probability proportional to its absolute coefficient from the formula, check all $2^t$ sums of its labels against the original formula. The success probability is at least $g/(4A)$ per draw. This is useful when the draw is efficient, $A$ is polynomially bounded and $g$ is inverse polynomial. An upper bound on $A$ alone does not give the draw. There is no need to compute $v$ to choose a path. If $A=0$ the gap is zero.

For example, expand a fixed two-phase unitary in the candidate projectors on each side of the measurement. The four labels can span $v$ only through a singleton or a triple, since the leading bit is one. Compare a proposed signal to validating these short XORs. A triple in the span need not cause a signal. The charge is for both interfering paths together. Efficient simulation of a single forward path would not justify sampling their joint absolute weights. This is a sufficient comparison only and gives no lower bound against unrestricted quantum circuits.

## Using measured scores without enumerating addresses

A separate observation applies to **any** efficient repeatable one-bit scoring circuit at a specified address, including one outside the preceding model. Suppose the mean gap is at least a known inverse-polynomial $g$ on some genuine target on every satisfiable input. Use a polynomial-sized field at which that guarantee actually holds. Define

```math
 \rho=2\omega_0 g/d-(2+\sum_j e_j)/q>0,\qquad q\rho^2\ge64K.
```

The factor 64 leaves room to decode at $`\rho/2`$ in the earlier [scalar interpolation test](reading-a-public-pair-from-an-unanchored-active-chain.md#scalar-decoding-and-the-clock). Increasing the field requires checking the gap again.

Choose a row uniformly, freeze every other address coordinate uniformly outside that row and choose the ratio $`\alpha`$ and the auxiliary value uniformly, as in [the matrix loop](../experiments/recovering_nonzero_coefficients_from_unanchored_binary_scores.py). In a front row the auxiliary value is the form slope, in the last row it is the hash argument. Vary $b,h$ over the field, using point origin $`\alpha b`$ and form origin $h$. Each of the $q^2$ entries is one fresh output bit on this address minus a fresh bit at an independent uniform full address. The entries lie in $[-1,1]$ and their means are the centered scores.

Why is a random matrix enough? In the [row replacement argument](reading-a-public-pair-from-an-unanchored-active-chain.md#a-quantitative-transfer-for-a-genuine-solution), average over the row instead of maximizing. The telescoping sum has absolute value at least $`2\omega_0 g`$, so the mean absolute row contribution is at least $`2\omega_0 g/d`$. The contribution of slope zero, zero last hash and bad ratios is at most $`(2+\sum e_j)/q`$ by the same proof. For a good fixing the row contribution in absolute value is bounded above by the average absolute Walsh coefficient along its polynomial $G$. Assign value zero to bad fixings, including an empty slot set. The expectation of this statistic over matrix choices and the unobserved replacement bits is at least $`\rho`$. For each good fixing the decoded coefficient support of $G$ is the target. The extra replacement bits only witness which $G$ qualifies and never enter the matrix.

Taking absolute values after noisy Walsh measurements can only increase this statistic in expectation by convexity. It stays in $[0,1]$. Hence with probability at least $`\rho/(2-\rho)`$ the sampled matrix has list score at least $`\rho/2`$ for a qualifying polynomial. Feed the matrix directly to `supports` and check all returned words. The randomized choice of row can use a uniform five-bit draw and treat unused codes as a failed trial, paying a factor $20/32$. The field has binary order, so its draws are exact. The trial uses $2q^2$ one-bit circuit executions plus polynomial classical work. A fixed polynomial repetition cap suffices on both answers. No verified word exists on a negative input. The full pair follows by the [known-word split](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) with the separately prescribed extra bit.

This is a reduction to finding the score. It requires fresh calls on chosen addresses, including any state preparation. It does not infer a pointwise probability estimator from a decision-class equality. A uniform efficient quantum implementation with the stated all-YES guarantee would put SAT in BQP. Only then does the external premise P = BQP give P = NP. Both questions are open.

## Checks and limits

The [exact check](../experiments/check_single_phase_chain_readout.py) uses two slots 0,1 and two modes, with padded exponents 1,3,5. For each subset of the four normalized labels, let $r(S)$ be the fraction of roots of the XOR polynomial for each subset $S$ of those labels. This is the Walsh transform of the distribution of the subset's bits from a uniform point and form. Invert to get probabilities $p$. The two front slots are independent. Given a nonzero final form, scaling it by the random hash makes the second final form independently uniform. Writing $`b=\sum_S p(S)r(S)`$, the exact product mean is $1/q+(b-1/q)b$, including the zero final form. All 16 moments also agree with direct enumeration of the 65,536 addresses at field size four.

At size 1,024 and target label 3, returning to a uniform superposition over the other three labels changed the mean by less than $1/1024$. On the uniform four-label state the two individual X measurements changed it by different amounts, each within $1/512$ of $-5/64$. The target already has preparation probability $1/4$. No quantum hardware or full-size sampler was used.

For the original $d,m$, take $L=1024$, $g=1/16$ and $q=2^{64}$. The [Lean 4.19 check](../lean/PublicChainConeBudget.lean) certifies the active floor, interpolation slack and cone error below $1/32$ for 20 candidate bits. Such a score would require preparation probability at least $1/4096$. The first three numerical declarations have no axioms, the amplitude implication uses `propext` and `Quot.sound`. The root counting, quantum argument and randomized decoder guarantee are on paper. The large field is an arithmetic test, far beyond the size of the executed experiments.
