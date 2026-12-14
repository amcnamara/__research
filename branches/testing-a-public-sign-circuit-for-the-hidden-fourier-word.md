# Testing a public sign circuit for the hidden Fourier word

The [hidden quadratic decoder](listing-verified-words-after-a-quadratic-map-of-fourier-labels.md) admits a short printed sign circuit **for a budget of sign queries fixed in advance**. Its Gaussian sign statistics still hide a heavy decoded word on this access model. Reading the printed characters directly finds the word with high probability. The same list supports both calculations. This rules out the proposed public hiding mechanism.

## The generator takes a target

Let $m=2n$, $`D_i(z)=z_i z_{n+i}`$. Write $a$ for the indicator of a uniform $r$-subset $A$ of the $n$ coordinates, with $`1\le r\lt L\le n`$. Recall the positive law of the [square-node construction](listing-verified-words-after-a-quadratic-map-of-fourier-labels.md#a-positive-law-with-common-low-moments). Put

```math
 t_i=\frac{i^2}{2L^2},\qquad
 w_i=2(-1)^{i+1}\frac{\binom{2L}{L-i}}{\binom{2L}L},\qquad
 \theta=\frac1{2L(2L^2)^r},\qquad
 \nu_A=\theta\delta_a+\sum_{i=1}^L(B_i/L-\theta w_i B_i^A).
```

Here $`B_i`$ has independent Bernoulli bits with parameter $`t_i`$ and $`B_i^A`$ conditions them on ones throughout $A$. The raw law $`\mu_A`$ is half uniform and half the lift of $`\nu_A`$ through independent uniform preimages of each bit. For one use 11 and for zero choose among 00, 01 and 10. The corresponding reference $`\mu_0`$ drops the entire correction including the atom. Use three facts established there.

* The target fiber has mass at least $`\theta/2`$ under $`\mu_A`$.
* The two laws differ in each parity mean by at most $`\alpha=\theta(1+2L)/(2\cdot3^{L-r})`$.
* The Gaussian field with stationary covariance equal to the reference parity kernel has minimum eigenvalue at least $1/2$ on any distinct inputs.

Fix a positive integer budget $q$ with $`q^2\alpha\le 1/16`$. Take

```math
 h=8+\lceil\log_2(1/\theta)\rceil,\qquad
 M\ge\max\{2048q^4(m+h),\,2h/\theta\}.
```

Independently draw $M$ indices $`\omega_j`$ from $`\mu_A`$ and standard normal coefficients $`G_j`$. The ideal sign is positive at zero and otherwise the sign of

```math
 X(x)=M^{-1/2}\sum_{j=1}^M G_j(-1)^{\omega_j\cdot x}.
```

This is a finite-group use of [random Fourier features](https://pages.cs.wisc.edu/~brecht/papers/07.rah.rec.nips.pdf) for approximating a stationary kernel. Here we need all shifts simultaneously and must also account for the sign measurement and what the printed list reveals. The actual file has signed integer coefficients, with a coupling to this **whole** sign table of failure at most $`\theta/128`$ as shown below.

## Three access tests

**Coherent evaluation.** Conditional on the indices, independent normal coefficients at each repeated index add with variance equal to its multiplicity. This gives the Gaussian field for their empirical law $`\mu_*`$. Apply the parent Gaussian lower bound (1) to the Walsh measurement $Z$ of this sign. Writing $p$ for the measured probability of $D(Z)=a$ on the realized sign, we obtain

```math
 \mathbb E p\ge (2/\pi)\mathbb E\mu_*[D=a]\ge\theta/\pi,\qquad
 \Pr[p\ge\theta/8]\ge\theta/8.
```

The second inequality follows from $p\le1$. In the finite generator at least $`\theta/8-\theta/128`$ of the files have a heavy target. This is a fraction of files, with no assertion that every realization works.

**Public file.** Read each index, compute $`D(\omega_j)`$ and call the actual verifier. It suffices that it accept $a$. Even ignoring every other allowed answer, the failure probability is at most

```math
 (1-\theta/2)^M+\theta/128\le\theta/256+\theta/128.
```

This also gives positive overlap with the heavy event. No seed or target goes to this reader. The generator itself needs $A$, so it supplies no way to start from an arbitrary SAT input.

**Sign and equality calls only.** Except on a set of indices of probability at most $`2^{m+1}\exp(-M/(2048q^4))\le\theta/128`$, every empirical parity differs from its $`\mu_A`$ mean by at most $`1/(32q^2)`$, by Hoeffding on bounded signs and a union bound. For any such list,

```math
 q^2(\alpha+1/(32q^2))/(1/2)\le3/16.
```

The parent orthant bound therefore costs a factor below two on every fixed record of at most $q$ sign calls. Fix the private coins of a classical adaptive algorithm. The [all-negative run](charging-adaptive-guesses-on-the-all-negative-fourier-transcript.md) depends only on the sign replies. Its tree is independent of the printed indices, coefficients and target. Bound each leaf by the common reference law for good index lists, integrate and sum over hidden targets. For at most $v$ additional equality calls and $`\ell`$ outputs,

```math
 \Pr[\text{target found}]\le 2(v+\ell)/\binom nr +\theta/128+\theta/128.
```

The last two terms pay bad lists and the full-table coupling just once. In particular if the first term is at most $`\theta/32`$, the bound is below two thirds of the heavy fraction. A uniform guarantee of recovering each heavy target with probability two thirds would violate this estimate.

For any preassigned polynomial budgets in $n$, one may take $`L=\lceil\log^2 n\rceil`$ and $`r=\lfloor\log n/(8\log\log n)\rfloor`$ for sufficiently large $n$. Then $`\theta=n^{-1/2+o(1)}`$, the number of targets is superpolynomial and the file length is polynomial. Its degree depends on the budgets. The conclusion gives no resistance to polynomial work in the printed length.

## Finite generation with bounded clocks

Use independent fair bits. In the corrected arm of the raw draw, propose the planted atom with probability $`\theta/(2+\theta)`$ and accept it. Otherwise choose $i$ uniformly and propose $`y\sim B_i`$. Accept with probability

```math
 \frac{1-\mathbf1_{A\subseteq\mathrm{supp}(y)}L\theta w_i/t_i^r}{2}.
```

It lies in the unit interval by $`2L\theta\le t_i^r`$ and $`|w_i|\le2`$. The unnormalized accepted law is $`\nu_A/(2+\theta)`$, so each attempt succeeds with probability at least $1/3$. These exact fractions have polynomial bit length by the binomial formula. Define

```math
 W=\left\lceil\log_2\frac{4096M(2m+8)}{\theta}\right\rceil,\qquad
 T=2^{\lceil\log_2(2\sqrt W)\rceil},\qquad
 B=m+2W+8,\qquad \delta=2^{-B}.
```

Cap corrected proposals at $4W$. Generate a uniform integer below $N$ by drawing $`\lceil\log_2 N\rceil`$ bits at most $2W$ times. The per-index exhaustion costs are bounded by $`(2/3)^{4W}+(4W+1)(2m+8)2^{-2W}`$ including the lift. Any abort replaces the entire file by $M$ copies of the zero index with coefficient one.

For each coefficient propose a uniform midpoint $`s=v/2^{B+1}`$ of the bins of width $`\delta`$ on $[-T,T]$. Store its odd signed integer $v$. Use an acceptance probability within $`2\delta`$ of $`\exp(-s^2/2)`$ by the following operations.

1. Write $`T^2/2=2^d`$ and $`u=s^2/T^2`$. Approximate $`e^{-u}`$ by its alternating Taylor sum through degree $`P=2B+2d+32`$, with $P$ fractional bits. Successive absolute terms are formed by multiplying the previous rounded term by $u/j$ and rounding down at step $j$. Each error is at most $`j2^{-P}`$. If zero occurs, all later rounded terms vanish. Including the Taylor remainder the error is at most $`(P(P+1)/2+1)2^{-P}`$.
2. Clip to the unit interval. Square $d$ times rounding down each time. A square changes an error $e$ to at most $`2e+2^{-P}`$, giving final error at most $`2^d(P+2)^2 2^{-P}\le\delta`$, using $`(P+2)^2\le2^{P/2}`$ here. Rounding down to $B$ fractional bits adds at most $`\delta`$.
3. Midpoints inside $[-1,1]$ have acceptance probability at least one half. Hence $2TW$ trials leave failure at most $`e^{-W}`$. Spread a successful midpoint uniformly over its bin for analysis. The resulting unnormalized density differs from the Gaussian kernel inside the interval by at most $`6T\delta`$ in integral, by the unit Lipschitz bound. Outside, the Gaussian kernel has integral at most $`2e^{-T^2/2}/T\le2^{-W}`$. After normalization, TV is at most this combined integral error divided by the Gaussian integral, thus at most $`2\cdot2^{-W}`$. Couple the midpoint to the standard normal within $`\delta`$ on success of this coupling.

Conditional on any ideal index list, each fixed input has standard normal $X(x)$. A sign discrepancy including a tie requires $`|X(x)|\le\sqrt M\delta`$ if the individual couplings succeed. Over all inputs that costs at most $`2^m\sqrt M\delta\le2^{-W}`$. Adding this, the index costs, and $`M(e^{-W}+2\cdot2^{-W})`$ gives less than $`\theta/128`$ by substitution. This is a simultaneous bound, even for a reader choosing its next address adaptively.

All the stated loops and bit lengths are polynomial in $`n,L,q,1/\theta`$ for the least sufficient $M$. A padded list uses $`M(m+B+\log_2 T+3)`$ bits plus parameters. A reversible evaluation forms each parity, conditionally adds or subtracts its integer in an accumulator with $`B+\log_2 T+\lceil\log_2M\rceil+O(1)`$ bits, and erases the parity. Apply the negative phase for a negative accumulator and reverse the computation. This charges linear work in the file length up to elementary reversible arithmetic factors, with no Gaussian or addressed memory primitive. Two banks of $m$ Hadamards, $n$ bit products, any fixed output translation and one original verifier call complete a trial. For a promised heavy file, $`\lceil(8/\theta)\log(1/\eta)\rceil`$ independent trials suffice for failure at most $`\eta`$. A full public scan pays for at most $M$ actual verifier calls.

## Averaging the coefficients

There is also a direct classical sampler for the measurement **averaged over fresh ideal coefficients** with a fixed index list. By the [Gaussian sign identity](arcsine-rounding-decodes-nearby-words-on-every-regular-row-matroid.md), the averaged parity mean of the raw Fourier label at shift $x$ is $`(2/\pi)\arcsin c(x)`$ where $`c(x)=\mathbb E_{\mu_*}(-1)^{\omega\cdot x}`$. Indeed its parity mean is the sign autocorrelation, averaged over the normal weights. Expanding the arcsine and using uniqueness of the finite Walsh transform gives this law exactly.

* Draw $`j\ge0`$ with weight $`(2/\pi)\binom{2j}j/(4^j(2j+1))`$.
* XOR $2j+1$ independent indices sampled uniformly with replacement from the list, respecting duplicate slots. Apply $D$.

Induction by the binomial ratio gives $`\binom{2j}j/4^j\le1/\sqrt{j+1}`$, so cutting after $`O(1/\varepsilon^2)`$ terms and renormalizing costs TV at most $`\varepsilon`$. Propose the retained integers uniformly and accept by the rational weight without the common $`2/\pi`$. The zero term alone ensures polynomial expected time and a polynomial cap at any prescribed additional inverse-polynomial error. The finite coupling gives the same comparison with an additive $`\theta/128`$ **jointly** over the generator. For fixed indices alone the coefficient and sign-rounding part is uniform in those indices. This comparison does not condition on observed coefficients.

For example take the indices 1, 1, 64, 2 on twelve raw bits and translate the decoded word by XOR with 34. The only odd-length index sum decoding to 35 is 67. Its averaged weight is the coefficient of the three-way parity in $`(2/\pi)\arcsin((2a+b+c)/4)`$ on three independent signs $a,b,c$, namely $`(2-4/3)/8=1/12`$. At coefficients 1, 1, 3, 3 the sign is majority of the three characters, so the same parity has weight $1/4$. Every individual printed index misses. Padding with opposite pairs at index zero preserves this last law. All these finite files are possible, albeit rare.

## Reproduction and limits

The [bounded generator and exact spectra](../experiments/testing_a_public_sign_circuit_for_the_hidden_fourier_word.py) use seeded pseudo-random draws for replay. The proof above assumes independent fair bits. Run `python3 -B experiments/testing_a_public_sign_circuit_for_the_hidden_fourier_word.py --physical --full-budget`. The [Lean checks](../lean/FiniteFourierSamplingCosts.lean) cover the component payment, one rounded squaring and the final probability comparison. Lean 4.19 at trust zero reports propext, Classical.choice and Quot.sound. The Gaussian and Walsh arguments above are mathematical proofs.

Use $n=6$, $r=1$, $L=3$, $`\theta=1/108`$, target 1 and public translation 34. Word integers are low bit first. The [three mounted signs](pricing-errors-when-both-arguments-of-a-quantum-comparison-are-reported.md) accept 35 alone, both 35 and 28, or neither. All 64 candidates were completed and scored on 577,080 original clauses for each sign. Both algorithms use the same measured six source bits before completion. Truth-table transforms and exhaustive scoring are small-test controls only.

* The initial 64-term floating draw at seed 18 rounded coefficients to multiples of $1/16$. Twenty-four ties gave different 35 masses for the two conventions, $22815/1048576$ and $721/32768$. Seed 19 repeated an index.
* The bounded dyadic generator at seed 18 and 64 terms gave 62 distinct indices, five printed hits and probabilities $271587/4194304$ and $1643/4194304$ respectively on 35 and 28. The largest empirical covariance error was .49726 to five decimals. This shortened list misses the uniform accuracy test.
* At the sufficient budget for $q=1$, the same seed gave 55,296 terms with $W=40$, $T=16$, $B=100$, 146,626,947 generated bits, 55,991 corrected proposals and 698,156 midpoint trials. The largest error was .015471 to six decimals, below $1/32$. The two probabilities were $60273/1048576$ and $2411/1048576$. Exactly 2,720 terms directly named 35. The small target space is insufficient for the search separation.
* Four coarse files, five dyadic files and the exceptional padded majority passed the joint verification controls on every sign. The checker also exhausts both corrected six-bit laws against every raw label and compares 1,128 positive midpoint weights with independent decimal calculations and their negative reflections.

At $n=65536$, $r=3$, $L=18$, $q=v=8$, $`\ell=16`$ both separation inequalities hold. The symbolic charge at $`\theta=1/9795520512`$ is 1,099,863,949,312 rows with 288,569,104,653,090,816 term bits. No such file was built. This construction resolves the finite sign-access test within its declared budget. It leaves the question of a public SAT witness algorithm open.
