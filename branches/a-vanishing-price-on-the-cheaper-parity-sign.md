# How little can the cheaper parity sign pay?

For four coherent calls, an activity of order $`1/s`$ on one sign can already replace all prior entanglement in attaining a gain of order $`1/\sqrt{s}`$. At any smaller asymptotic order the [linear entropy requirement](the-prior-entropy-behind-a-one-bit-flag.md) persists. Here $s$ counts the possible hidden words. More generally, with a growing cap $T$ on the number of calls, the threshold for that sign alone is of order $`1/(Ts)`$.

## Same receiving state in the two experiments

Use the [one-bit experiment](the-prior-rank-for-one-classical-flag.md#price-at-every-rank). Start with a pure shared state with finite receiver marginal $\tau$. Give the sender the entire signed public file built from a uniform $k$-bit word $x$, with $`s=2^k`$ and $`r=s-1`$. After receiving one classical bit, including either outcome of a flag, the decoder gets a uniform nonzero mask $j$. Score by mean correlation with $`(-1)^{j\cdot x}`$. Orient the cheaper half as negative, writing $`y_j(x)=\pm(-1)^{j\cdot x}`$ and flipping the reported sign accordingly. This convention may depend on $j$.

Give the reader $T$ slots, each with one possible call to a bit at any address of the file. The active and bypass components can interfere subsequently. Count the sum of squared norms on the enabled subspaces immediately before the calls, and write $`L_-`$ for its conditional mean on the negative sign. Write $G$ for the nonnegative part of the improvement over the optimal measurement on the identical initial memory without any calls. The free decoder receives the same mask, both flag blocks with their actual probabilities, and the whole receiving system. Computation between calls is unrestricted.

Let $\varepsilon$ be the mass past the first $R$ eigenvalues of $\tau$ in decreasing order. Set $`d=4kR`$. For $`0\lt\delta\le1`$, define

```math
F=\sqrt\delta+\left(\frac{2d^2}{\delta r}\right)^{1/4}
     +\left(252\varepsilon+144R/s\right)^{1/8},
\qquad \gamma=rT L_- .
```

Then

```math
\frac{\sqrt r\,G}{4\sqrt2}
\le (1+\sqrt\gamma)F+\sqrt\gamma .
\qquad (1)
```

For prior entropy $`S(\tau)=o(k)`$ choose $`R=\lfloor\sqrt s/k^2\rfloor`$ at large $k$ and $`\delta=(d^2/r)^{1/3}`$. The entropy gives $`\varepsilon\le S(\tau)/\log_2 R=o(1)`$. Thus $`F=o(1)`$, and a gain with $`\liminf\sqrt r\,G\ge c\gt0`$ implies

```math
\liminf rT L_-\ge c^2/32 .
```

In particular, for such a gain, if $`rT L_-\to0`$ then $`S(\tau)=\Omega(k)`$, by ruling out any subsequence of sublinear entropy. The statement allows one transmitted classical bit. It leaves the other conditional weight unrestricted.

## Absorb an enabled amplitude before it can interfere

Fix the request. Purify the computation, with answer observable $Z$ of norm at most one. All initialized registers are included by a fixed isometry. Write $U$ for the full reader on one file. For a file-independent contraction $K$ replace each query slot by projection onto its bypass subspace, dropping all active amplitudes. Define the effect

```math
P=I-K^\dagger K.
```

For an initial unit vector $\psi$ let $p$ be its expectation of $P$. The squared norms of the amplitudes removed at successive slots of the absorbing computation are $`p_t`$ with sum $p$. The actual active squared norms $`q_t`$ have sum $L$.

[Bennett, Bernstein, Brassard and Vazirani, Theorem 3.3](https://arxiv.org/pdf/quant-ph/9701001#page=7) compare two oracle evolutions by query magnitude on a fixed trajectory. Substitution of identities preserves coherence and can give very large subsequent activity. The absorption probability instead satisfies

```math
p\le 4L,\qquad
\|(U-K)\psi\|^2\le T p .
\qquad (2)
```

The first inequality is [Gao's sequential projection bound](https://arxiv.org/pdf/1410.5688#page=3), in the [failure versus loss formulation, Theorem 1.1](https://arxiv.org/pdf/2103.07827#page=1). Pull the projections back through the actual unitary prefixes. Equivalently, at each step the overlap between the actual and absorbing vectors changes by at most $`\sqrt{p_t q_t}`$, since the call is the identity on the bypass subspace. Consequently

```math
p/2\le1-\sqrt{1-p}\le
1-\Re\langle U\psi,K\psi\rangle\le\sqrt{p L}.
```

For the second inequality telescope using absorbing prefixes and actual suffixes. The norm of each error is at most $`\sqrt{p_t}`$. Cauchy's inequality gives (2).

Set $`D=(U-K)^\dagger(U-K)`$. Then $`D\preceq TP`$ and $`D\preceq4I`$. We need a single bounded effect, common to every file,

```math
W=TP(4I+TP)^{-1},\qquad D\preceq8W .
\qquad (3)
```

Indeed split the input into two vectors. Apply the first bound to one vector and the second to the other. The squared triangle inequality costs a factor of two. The minimum sum of the two quadratic forms is the quadratic form of $`4W`$, by completing the square in an eigenbasis of $P$. This is the [parallel sum calculation](the-prior-entropy-behind-a-one-bit-flag.md#very-small-eigenvalues).

For the free measurement use $`K^\dagger ZK`$, which gives a fair answer on lost mass. Its response differs from the actual one by at most $`2\|(U-K)\psi\|`$. Write $`\rho_x`$ for the initial receiving state averaged over payloads conditional on $x$, and $`W_j`$ for the common effect at request $j$. Averaging, using concavity and $`W_j\preceq TP/4`$, gives

```math
\begin{aligned}
w_{xj}&=\mathrm{Tr}(\rho_x W_j),&
G&\le4\sqrt2\,\mathbb E_{x,j}\sqrt{w_{xj}},\\[0pt]
u_j&=2\,\mathbb E_x[1_{y_j(x)=-1}w_{xj}],&
\sum_j u_j&\le\gamma .
\end{aligned}
```

The bound on the cheap half uses its own actual trajectory on each pure component. The free observable and $W_j$ depend only on the request and the fixed circuit. In particular they require no averaging of an input-dependent unitary against an independent receiving state.

## Passing a positive error through the signed average

The following part applies to **any** request effects between zero and the identity whose cheap means sum to at most $\gamma$. Write $`a^2=\sum_j p_j`$, where $`p_j=\mathbb E_x w_{xj}`$ and $`a\ge0`$. We claim

```math
a\le1+\sqrt\gamma,\qquad
\sqrt r\,\mathbb E_{x,j}\sqrt{w_{xj}}\le(1+\sqrt\gamma)F+\sqrt\gamma.
\qquad (4)
```

Use [the one-bit collision and spectral band estimates, equations (3) through (8)](the-prior-entropy-behind-a-one-bit-flag.md#the-initial-memory-and-possible-calls) on the complete receiving states. In that notation

```math
M=(\mathbb E_x\rho_x)^{1/2},\qquad
B_x=M^{-1/2}\rho_x M^{-1/2},\qquad
Z_j=M^{1/2}W_j M^{1/2}.
```

Use the support of $M$. The nonconstant signed coefficients $`\widehat B_j=\mathbb E_x y_j(x) B_x`$ have total squared Frobenius norm at most one. Indeed $`\rho_x\preceq I_2\otimes\tau`$ by the two flag blocks summing to $\tau$. Hence $`\mathbb E_x\|B_x\|_F^2\le2`$ and the constant term uses one unit. We have

```math
\|Z_j\|_F^2\le p_j=\mathrm{Tr}(\widehat B_j Z_j)+u_j .
```

Consequently $`a^2\le a+\gamma`$ by Cauchy, giving the first claim of (4). This replaces equation (4) of the earlier argument, which used exact zeros.

For clarity, denote the earlier kept-space projection by $J$, so $`V=JMJ`$, $`JMJ\preceq\sqrt2 M`$. The construction uses the leading $R$ prior directions on both flags inside each of $2k$ bands of the mean state. Its rank is at most $d$. Let $`A_x=V^{-1/2}JB_xJV^{-1/2}`$ on that space, and let $f$ indicate the words with $`\mathrm{Tr}(A_x)\le d/\delta`$. The discarded fraction is at most $\delta$. Its contribution to the left side of the second inequality of (4) is at most $`a\sqrt\delta`$. On the rest let

```math
H_j=\widehat{(fA)}_j,\qquad C_j=\widehat{(f(B-JBJ))}_j .
```

The band bounds use only the initial states. They yield

```math
\sum_j\|H_j\|_F^2\le d^2/\delta,\qquad
\sum_j\|C_j\|_F^2\le\sqrt{252\varepsilon+144R/s}.
```

The difference between the unsigned and signed averages of $`f w`$ is between zero and $`u_j`$. Therefore

```math
\begin{aligned}
\mathbb E_x f(x) w_{xj}
&\le \mathrm{Tr}(V^{1/2}H_j V^{1/2} Z_j)
    +\mathrm{Tr}(C_j Z_j)+u_j\\[0pt]
&\le\sqrt2\,p_j\|H_j\|_F+|\mathrm{Tr}(C_j Z_j)|+u_j .
\end{aligned}
```

Take square roots, sum over $j$ and divide by $`\sqrt r`$. This bounds the remaining contribution by concavity. By Cauchy the first term costs at most $`a(2d^2/(\delta r))^{1/4}`$. For the second, the sum of absolute traces is at most $`a(252\varepsilon+144R/s)^{1/4}`$, so it costs at most the square root of this expression. The third costs $`\sqrt\gamma`$. Both $a$ and $`\sqrt a`$ are at most $`1+\sqrt\gamma`$. This proves (4), and (3) then gives (1).

## Signed addresses and the two controls

Use the [signed two-entry histories](a-late-parity-of-one-hidden-activation-word.md#physical-entry-and-checks) with the two-slot collision lists. At a nonzero mask $j$, take the four bank tuples $`(j,0,p,0,d,0)`$ with $`p=0,1`$ and $`d=4,5`$. These refer to arm zero, the first two parts and entry zero. Their absolute positions are the fixed number of names plus the lexicographic clause slots. In the pilot the first entries in those two parts are $`16u`$ and $`48-16v`$. Thus the product of the four signed phases is positive for $`v=u`$, negative when exactly one of their two low index bits is changed. The other arm uses the opposite choice. The receiver can apply the resulting phase on an enabled axis by four slots with phase kickback, applying known corrections locally. Write $h$ for the original target sign that pays more, with either orientation allowed.

### Both outcomes kept, with a small rotation

Use the [two half labels](the-prior-rank-for-one-classical-flag.md#steering-the-two-halves) of alphabet size $N$, for $`N^2\le s`$. Denote the labels by $a,b$. On success the subnormalized vector is

```math
v=\tfrac12|\bot\rangle+\frac{|A,a\rangle+|B,b\rangle}{4\sqrt N}.
```

On failure retain $`\tau-vv^\dagger`$. Keep the optimal free read on failure and for any request other than a pair of nonzero submasks $c,d$ with no outside bits. Thus only the success block on $`(N-1)^2`$ masks changes. The exact full free score is

```math
\frac2r\big(2(N-1)d_1+(N-1)^2 d_2\big),\qquad
d_1=\frac{2\sqrt{4N^2+2}+N-2}{16N^2},\qquad d_2=\frac1{8N^2}.
```

With normalized character axes write $`q_h=(|\widehat c\rangle+h|\widehat d\rangle)/\sqrt2`$. Enable the four calls on $`q=\cos\alpha\,q_h+\sin\alpha\,q_{-h}`$, for $`0\lt\alpha\lt\pi/4`$. Read the sibling mask on the first label alone, whose sign $`(-1)^{c\cdot a}`$ removes the phase of this component. It leaves amplitude $`\cos\alpha/(2\sqrt2 N)`$ on the paying sign and $`\sin\alpha/(2\sqrt2 N)`$ on the other. Measure $h$ times the exchange between $q$ and the blank, with a fair answer off these axes. The conditional weights and change in correlation **per altered request**, including the flag probability, are

```math
L_{-,j}=\frac{\sin^2\alpha}{2N^2},\qquad
L_{+,j}=\frac{\cos^2\alpha}{2N^2},\qquad
\Delta_j=(\cos\alpha-\sin\alpha)\frac{\sqrt2}{8N}-d_2 .
```

Multiply all three by $`(N-1)^2/r`$ for their full means. Taking $`N=2^{\lfloor k/2\rfloor}`$ and $`\alpha=1/\sqrt N`$ gives positive activity of order $`s^{-3/2}`$ on the cheap sign and gain of order $`s^{-1/2}`$ for large $k$. The prior entropy is $`1+\tfrac12\log_2(2N)`$ bits.

### No prior and a constant flag

Use [cancelling and accumulating rotations](a-weak-late-answer-after-skipped-queries-recombine.md), here on the requested mask itself. With $`T\ge4`$ put $`m=\lfloor T/4\rfloor`$ and $`\theta=1/(m\sqrt s)`$. Starting on the bypass axis, repeat $m$ times a rotation by $\theta$ followed by the four calls for the target phase times $h$ on the second axis. The paying sign finishes at angle $`m\theta`$, the other at zero or $`-\theta`$ according to even or odd $m$. Measure $h$ times the exchange of the axes. The free score of this constant encoding is zero. Thus

```math
\begin{aligned}
G&=\tfrac12\left(\sin(2m\theta)+1_{m\ {\rm odd}}\sin(2\theta)\right),\\[0pt]
L_-&=4\lceil m/2\rceil\sin^2\theta,\qquad
L_+=4\sum_{i=1}^m\sin^2(i\theta).
\end{aligned}
```

Consequently $`G=\Theta(1/\sqrt s)`$, $`L_-=\Theta(1/(sT))`$ and $`L_+=\Theta(T/s)`$. With exactly four slots both weights have the same value. The larger slot count reduces the price on one sign by raising the price on the other.

## Verification and scope

The [operator test](../experiments/a_robust_effect_for_cheaper_parity_calls.py) and [signed checks](../experiments/check_positive_weight_on_actual_parity_reads.py) passed $512$ complex circuit cases and $2576$ logical lifts at three through five bits with both orientations. The extra six-bit comparison used ideal phases. At sixteen words the rotation changed the free correlation of about $0.06640024$ by $0.00587023$ and cost $0.00430967$ on the cheaper sign. At eight words the same angle rule **lost** $0.00306765$. The no-message scores at sixteen words, scaled by $`\sqrt s`$, were approximately $1.918$ at four slots and $0.959$ at eight hundred. In a separate two-axis control with $200$ cancelling reflections the identity-substituted trajectory incurred over $26531$ times the actual activity.

[Lean 4.19](../lean/AbsorbingParityCalls.lean) checks the scalar loss, split and collision inequalities at trust zero using `propext`, `Classical.choice` and `Quot.sound`. The operator and spectral arguments remain mathematical. This comparison concerns a reader of the one-bit encoding on correlated signed histories. It leaves unrestricted public access and complexity class separation open.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_positive_weight_on_actual_parity_reads.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/AbsorbingParityCalls.lean
```
