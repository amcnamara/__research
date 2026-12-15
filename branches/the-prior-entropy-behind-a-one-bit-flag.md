# The prior entropy behind a one-bit flag

With one classical bit sent over prior entanglement, the [rank threshold](the-prior-rank-for-one-classical-flag.md) for full-order gain over a free measurement is the square root of the number of possible words. High rank alone says little about entropy. Here the improving operation also requires a positive amount of the prior probability to lie beyond a growing number of directions. It needs entanglement entropy linear in the length of the hidden word.

## Experiment and bound

Use exactly [the one-bit model](the-prior-rank-for-one-classical-flag.md#price-at-every-rank). An initially shared pure state has receiver marginal $\tau$. Its Schmidt rank may be arbitrarily large and finite. Let $x$ be a uniform $k$-bit word with $`s=2^k`$, $`r=s-1`$. The sender sees all signed public payloads of its nonzero parities. Send one classical bit, allowing randomized quantum operations at the sender. Give both decoders the entire receiving system including the actual failed flag block. Only then reveal the uniform nonzero mask $j$. Extra queries have arbitrary finite length but zero conditional mean sum of squared active amplitudes on one sign. Call the nonnegative improvement in correlation over the optimal free measurement of that same memory $G$, using zero for any shortfall.

Let $\varepsilon$ be the mass of the eigenvalues of $\tau$ after its largest $R$ eigenvalues, and put $`d=4kR`$. For every $`0\lt\delta\le1`$,

```math
\frac{\sqrt r}{4}G
\le \sqrt\delta+
\left(\frac{2d^2}{\delta r}\right)^{1/4}
+\left(252\varepsilon+144R/s\right)^{1/8}.
\qquad (1)
```

In particular choose $`R=\lfloor \sqrt s/k^2\rfloor`$ at large $k$ and $`\delta=(d^2/r)^{1/3}`$. The first two terms tend to zero. If $`\liminf\sqrt r G\ge c\gt0`$, we have

```math
\liminf\varepsilon\ge\frac{(c/4)^8}{252},
\qquad
\liminf\frac{S(\tau)}{k}\ge\frac{(c/4)^8}{504}.
\qquad (2)
```

Indeed every remaining eigenvalue is at most $`1/R`$ and the entropy is in bits. [Steering two half labels](the-prior-rank-for-one-classical-flag.md#steering-the-two-halves) attains this order of gain with entropy $`k/4+O(1)`$. This gives the order in word length. The eighth power in (2) is not asserted sharp.

### Comparison and the tail problem

[Kundu and Lalonde, version two, Theorem 1.1](https://arxiv.org/pdf/2602.09428v2#page=3) obtain a smooth min-entropy lower bound for remote preparation of normalized projectors with relaxed average error. Here the receiver has no prescribed target state or projector ensemble. The test is the change in a weak output correlation after giving the reader access to the input. The choice of encoding is free, and all comparisons are against a decoder of that same encoding. We use the [initial collision estimate](the-dimension-of-a-late-parity-memory.md#from-a-parity-to-a-full-word-measurement), which alone gives the full scale even at one bit. The new estimate concerns the part available for later activation.

Discarding prior mass $\varepsilon$ can change a pure state in trace distance by $`\sqrt\varepsilon`$, already larger than the signal of order $`1/\sqrt{s}`$. It can also destroy an exact zero in a query amplitude. We leave the physical state and its zero constraints in place. Projections below are applied to a matrix accounting for collision energy. A rare set of words is omitted only in one Fourier estimate.

## The initial memory and possible calls

Condition on $x$, averaging all payload randomness and steering outcomes. Write $`\rho_x`$ for the full receiving state, block diagonal in the flag. The two blocks sum to $\tau$ by no signalling. Define

```math
\sigma=I_2\otimes\tau,\qquad
\omega=\mathbb E_x\rho_x,\qquad M=\omega^{1/2},\qquad
B_x=M^{-1/2}\rho_x M^{-1/2}.
```

Work on the support of $\omega$, compressing $\sigma$ there whenever used. The prior need not commute with this compression or the mean. We have

```math
\mathbb E_x B_x=M,\qquad
0\preceq B_x\preceq T=M^{-1/2}\sigma M^{-1/2},
\qquad B_x\preceq sM.
\qquad (3)
```

These follow from $`\rho_x\preceq\sigma`$ and $`\rho_x\preceq s\omega`$. Thus $`\mathbb E\|B_x\|_F^2\le\mathrm{Tr}(TM)\le2`$. The Frobenius norm of $M$ is one.

Choose signs $`y_j(x)=\pm(-1)^{j\cdot x}`$ making the cheap sign negative. The expectation against this character is denoted by a hat and index $j$, with the constant included separately in Parseval. Let $`D_j`$ project off the span of all cheap initial supports. The [possible-call argument](which-parity-questions-can-start-a-call.md#from-possible-calls-to-added-correlation) gives

```math
Z_j=M^{1/2}D_j M^{1/2},\qquad
w_{xj}=\mathrm{Tr}(\rho_x D_j)=\mathrm{Tr}(B_x Z_j),\qquad
G\le4\mathbb E_{x,j}\sqrt{w_{xj}}.
```

This bounds even an arbitrary sequence of calls, because all files act as the no-call isometry on the span of the cheap supports. By construction $`w_{xj}=0`$ on the cheap half. With $`p_j=\mathbb E_x w_{xj}`$,

```math
\|Z_j\|_F^2\le\mathrm{Tr}(MZ_j)=p_j
=\mathrm{Tr}(\widehat B_j Z_j).
```

The inequality uses $`Z_j\preceq M`$. Cauchy gives $`p_j\le\|\widehat B_j\|_F^2`$. The mean consumes one unit of collision energy in Parseval, so

```math
\sum_{j\ne0}p_j\le1.
\qquad (4)
```

## Resolve the mean into spectral bands

Split $`\sigma=\sigma_1+\sigma_0`$ according to the top $R$ prior eigenvectors and the remaining prior eigenvectors, before compression. Thus $`\mathrm{rank}(\sigma_1)\le2R`$ and $`\mathrm{Tr}(\sigma_0)\le2\varepsilon`$. Write $`T_i=M^{-1/2}\sigma_i M^{-1/2}`$.

For each $`b=0,\ldots,2k-1`$, use the spectral projection $`E_b`$ of $\omega$ on $`(2^{-b-1},2^{-b}]`$. Inside its range keep the span of $`E_b`$ applied to the image of $`T_1`$. Let $P$ be the projection onto the sum of the kept spaces, of rank at most $d$. Write $F$ for the unused part of these bands, $L$ for the spectral projection on $`\omega\le s^{-2}`$, and $`Q=F+L=I-P`$. Neither $P$ nor $F$ has to commute with $\omega$. For $`U=P,F`$ the within-band eigenvalue ratios give

```math
UMU\preceq\sqrt2 M .
\qquad (5)
```

In fact the eigenvalues of $M$ in each band differ by at most the factor $`\sqrt2`$. Since $`FT_1=0`$, we obtain

```math
\mathbb E\|FB_xF\|_F^2
\le\mathrm{Tr}(T_0 FMF)
\le 2\sqrt2\varepsilon .
\qquad (6)
```

### Very small eigenvalues

A separate argument avoids a bound on the number of occupied bands. Work on $L$ and abbreviate $`U=sLML`$, $`A=LTL`$, $`A_0=LT_0L`$. The zero-dimensional case costs zero. Otherwise $U$ is invertible on this space. Use the parallel sum

```math
J(A)=U-U(U+A)^{-1}U.
```

Grant the [variational formula in Tarcsay, version one, Theorem 2.1](https://arxiv.org/pdf/1501.01922v1#page=3). The quadratic form on $z$ is the minimum of $`\langle v,Uv\rangle+\langle w,Aw\rangle`$ over $`v+w=z`$, also obtained directly by completing the square. Thus $`J(A)\preceq U,A`$. From (3), $`LB_xL`$ is dominated by each of these two arguments. Applying the squared triangle inequality to a split of $z$ gives $`LB_xL\preceq2J(A)`$.

The positive difference $`J(A)-J(A_0)`$ has rank at most $`2R`$ by the difference of inverses identity and is at most $U$. Since $`\|LML\|\le1/s`$, conjugating this difference by $`(LML)^{1/2}`$ gives norm at most $`1/s`$. As $`J(A_0)\preceq A_0`$ and $L$ commutes with $M$,

```math
\mathbb E\|LB_xL\|_F^2
\le 2\,\mathrm{Tr}(J(A)LML)
\le4\varepsilon+4R/s.
\qquad (7)
```

### Mixed blocks

For a positive $B$ and orthogonal projections $U,V$, use

```math
\|UBV\|_F^2
=\mathrm{Tr}\big((B^{1/2}UB^{1/2})(B^{1/2}VB^{1/2})\big)
\le\|UBU\|_F\|VBV\|_F.
```

Applying this to $F,L$ bounds the energy of the combined block by twice the sum of (6) and (7). Write

```math
q=\mathbb E\|QB_xQ\|_F^2\le\min(2,14\varepsilon+8R/s).
```

Applying the same inequality to $P,Q$ and using Cauchy over words yields

```math
\mathbb E\|B_x-PB_xP\|_F^2\le q+2\sqrt{2q}.
\qquad (8)
```

This step retains the off-diagonal coherence as an explicit error.

## Remove rare words only inside the signed average

On the kept space put $`V=PMP`$ and $`A_x=V^{-1/2}PB_xPV^{-1/2}`$. Use zero matrices if this space is empty. Since $`\mathbb E A_x=P`$, the event $`\mathrm{Tr}(A_x)\gt d/\delta`$ has probability at most $\delta$. It contributes at most $`\sqrt{\delta/r}`$ to $`\mathbb E_{x,j}\sqrt{w_{xj}}`$ by (4). Let $f$ indicate all remaining words. Then

```math
\mathbb E\|f(x)A_x\|_F^2\le d^2/\delta .
```

For each nonzero request write $`H_j=\widehat{(fA)}_j`$ and $`K_j=\widehat{(f(B-PBP))}_j`$. As the cheap side contributes zero even after restricting words,

```math
\begin{aligned}
\mathbb E_x f(x)w_{xj}
&=\mathrm{Tr}(V^{1/2}H_j V^{1/2} Z_j)
   +\mathrm{Tr}(K_j Z_j)\\[0pt]
&\le\sqrt2\,p_j\|H_j\|_F+|\mathrm{Tr}(K_j Z_j)|.
\end{aligned}
```

The inequality uses (5) and $`Z_j\succeq0`$. Parseval gives $`\sum_j\|H_j\|_F^2\le d^2/\delta`$. Hence, by Cauchy and (4),

```math
\frac1{\sqrt r}\sum_{j\ne0}\sqrt{\sqrt2\,p_j\|H_j\|_F}
\le\left(\frac{2d^2}{\delta r}\right)^{1/4}.
```

For the other term use Cauchy, (4), Parseval and (8) to obtain

```math
\begin{aligned}
\frac1{\sqrt r}\sum_{j\ne0}\sqrt{|\mathrm{Tr}(K_jZ_j)|}
&\le\left(\sum_{j\ne0}|\mathrm{Tr}(K_jZ_j)|\right)^{1/2}\\[0pt]
&\le\left(q+2\sqrt{2q}\right)^{1/4}\le(18q)^{1/8}.
\end{aligned}
```

The last estimate uses $`q\le2`$. Taking square roots before averaging over requests, and adding the contribution of the rare words, proves (1). No truncated state has been given to either reader.

## Stress cases

**Projecting all scales at once.** In one outcome take a constant subnormalized state $`\omega_1=\mathrm{diag}(1/2,1/(2s^2))`$. Use prior eigenvalues $`1-2/s,2/s`$ with leading unit vector $`a=(\sqrt s,1)/\sqrt{s+1}`$. For $`s\ge16`$, $`\omega_1\preceq\tau`$, for example by checking $`\mathrm{Tr}(\tau^{-1}\omega_1)\lt1`$. Thus the other block can be $`\tau-\omega_1`$. The projection off $`\omega_1^{-1/4}a`$ is the projection $J$ off the constant direction. For the other unit axis $`b=(-1,\sqrt s)/\sqrt{s+1}`$, the inflation of its contribution in the attempted version of (6) is

```math
\|\omega_1^{1/4}J\omega_1^{-1/4}b\|^2
=\frac{(s+1)^2}{4s}.
```

At $24$ hidden bits this exceeds four million. This is a failure of the single-projection estimate, with no late correlation claimed for the constant example.

**One atypical label.** For a maximally mixed two-dimensional prior make the first successful direction have mass one half at the all-zero word and give it zero mass elsewhere. Assign the complement to failure. That direction can activate on every mask when plus pays. Its normalized root contribution $`\sqrt r\,\mathbb E\sqrt{w_{xj}}`$ is only $`\sqrt{(s-1)/2}/s`$. At $64$ words the test removed exactly this one word inside the Fourier estimate with $`\delta=1/4`$.

**Steering a variable tail.** In the [two-label encoding](the-prior-rank-for-one-classical-flag.md#steering-the-two-halves) change the total prior mass off the blank to $`0\lt e\le1/2`$, uniform over the $2N$ labels. Keep the sender's test unchanged. The successful blank coefficient becomes $`\sqrt{(1-e)/2}`$ and the two label coefficients become $`\sqrt{e/(8N)}`$. The same receiver improves by

```math
\frac{\sqrt{2e(1-e)}}{4N}-\frac{e}{4N^2}
```

on each request using both subvectors and no ignored bits. Keep the optimal free measurement otherwise, including on the actual failure block. Taking $N$ of order $`\sqrt s`$ gives normalized gain of order $`\sqrt e`$. The prior entropy is $`h_2(e)+e\log_2(2N)`$ with binary entropy $`h_2`$. This leaves a quantitative gap with the eighth power in (2).

The [matrix audit](../experiments/charging_a_small_prior_spectrum_in_one_flag.py) and [controls](../experiments/check_the_prior_tail_of_two_outcomes.py) include complex effects on a six-dimensional prior, both flag outcomes, a direct sum of the tilted and working examples, and both paying orientations. The signed runs at three to five bits replayed $2576$ logical lifts. With five bits and $`N=4`$, the per-request improvements at $`e=0.5,0.04,0.0004`$ were approximately $0.036382$, $0.016696$ and $0.001761$. The finite numerical checks concern the inequalities and the physical accesses. The entropy conclusion is asymptotic.

[Lean 4.19](../lean/OneFlagEntropy.lean) checks the scalar eighth-power conversion, energy combination and tilted ratio identity with trust zero and `propext`, `Classical.choice` and `Quot.sound`. The operator and Fourier arguments are mathematical. The bound requires exact zero weight on one sign. It does not settle the general complexity question.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_the_prior_tail_of_two_outcomes.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/OneFlagEntropy.lean
```
