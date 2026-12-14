# How many inputs survive a noisy cube test on independent biased bits?

Take polynomially many independent, arbitrarily biased bits. Read two binary affine outputs $X,Z$ of length $b$. Keep any positive fraction $p$ of attempts, including any hidden tests in that fraction. Suppose the retained mean Hamming distance from $Z$ to $`X^3`$ in the specified binary field basis is at most $`(1/2-\varepsilon)b`$ for fixed $`\varepsilon\gt0`$. With $`p\ge1/\mathrm{poly}(b)`$ the retained input entropy satisfies

```math
 H(X\mid\mathrm{keep})\le b/2+O_\varepsilon(\sqrt b\,\log^2 b).
```

Here and below asymptotic constants can depend on the fixed polynomial bounds. A subfield attains the leading half at radius one quarter. For every fixed $`\eta\gt0`$, a rate above $`1/2+\eta`$ requires

```math
 p\le 2^{-\Omega_{\eta,\varepsilon}(b/(\log^2 b\log\log b))}.
```

The older [independent flag estimate](testing-hamming-errors-in-the-second-cubic-coordinate-on-a-tree.md#independent-biased-flags) assumed a small maximum atom **before** retention. A countercontrol below has nearly full Shannon entropy and vanishing min-entropy rate. We avoid the maximum-atom premise by using the product structure twice.

## A version for an arbitrary retained law

Fix a binary field $`F=\mathbb F_{2^b}`$. Take $`m\ge1`$ flags $`D_1,\ldots,D_m`$ with

```math
 X=c+\sum_i D_i a_i,\qquad Z=d+\sum_i D_i z_i,\qquad E=Z+X^3.
```

Write $P$ for any law on the flags and $Q$ for any product of Bernoulli laws. Put $`H=H_P(X)`$, $`K=D_{\rm KL}(P\Vert Q)`$ in bits and $`\ell=\lceil\log_2(m+1)\rceil`$. If $K$ is infinite, any required lower bound on it is immediate. Otherwise, when $`\mathbb E_P\mathrm{wt}(E)\le(1/2-\varepsilon)b`$ we will prove, for $`K+1\le c_\varepsilon b`$ with a small positive constant,

```math
 2H\le b+2+O_\varepsilon\!\left(
 \ell\sqrt{b(K+1)\log_2\frac{2b}{K+1}}\right). \qquad (1)
```

In the opening example $Q$ is the attempt and $P$ its retained law. Then $`P(u)\le Q(u)/p`$ on every flag vector and $`K\le\log_2(1/p)`$. Alternatively the product minimizing $K$ is the product of the marginals of $P$. Its charge is the total correlation $`\sum_i H_P(D_i)-H_P(D_1,\ldots,D_m)`$, by expansion of the logarithm.

For polynomial $m$ and $`H\ge(1/2+\eta)b`$, (1) forces $`K=\Omega_{\eta,\varepsilon}(b/(\log^2 b\log\log b))`$. Indeed $`x\log_2(2/x)`$ is increasing near zero. Substitute $`x=(K+1)/b`$ equal to a sufficiently small constant divided by $`\log^2 b\log\log b`$ to contradict the gap. This proves both opening estimates. For reference the same argument uses $`\ell^2\log_2(2\ell)`$ instead of $`\log^2 b\log\log b`$ when $`\ell^2\log(2\ell)=o(b)`$.

[The earlier dependence theorem](paying-only-for-dependence-on-enabled-guard-decisions.md) gives a different bound on an exact graph and can fit the biases only on histories where each position is enabled. Here the lower bound concerns the entire joint law against independent flags. The two charges coincide when every flag is enabled. In that case the present bound handles a fixed mean error fraction and retains a near-linear charge even at large polynomial length. It does not justify replacing conditional flag generation with independent switches when later flags determine permissions.

## A large atom in a linear projection

We use [Impagliazzo, Moore and Russell, Lemma 2](https://arxiv.org/pdf/1205.0263#page=2) ([published version](https://doi.org/10.1137/120877982)) on the dimension of a large Fourier spectrum. The needed special case is also proved below. The related [quadratic extractor preprint](https://arxiv.org/abs/2611.07266) begins with quadratics of uniform hidden bits and designs a subsequent extractor. We are testing a prescribed field character of an affine image of biased flags. The estimates are about its distribution, without supplying any extractor or assuming access to inverse samples.

Complement individual flags to make their probabilities $`p_i=Q(D_i=1)\le1/2`$, incorporating the complements into both offsets. These changes preserve $K$. For any set of positions $J$ with $`\sum_{i\in J} p_i\le v`$, the expected number $N$ of ones there under $P$ obeys

```math
 \mathbb E_P N\le K+\log_2\mathbb E_Q 2^N
 \le K+v\log_2\mathrm e\le K+2v. \qquad (2)
```

The first inequality follows by nonnegativity of divergence against $Q$ reweighted proportionally to $`2^N`$. The second uses the product $`\prod_{i\in J}(1+p_i)`$. We can encode these positions by the count followed by their sorted indices in $`\ell(1+N)`$ bits.

Consider any binary affine output $U$ of dimension $n$ with columns $`v_i`$. If some value has $Q$-probability at least $`2^{-t}`$, then

```math
 H_P(U)\le\ell(1+K+12(t+1)). \qquad (3)
```

For a dual vector $w$ put $`D(w)=\sum_{i:w\cdot v_i=1}p_i`$. The absolute Fourier bias at $w$ is at most $`\exp(-2D(w))`$. For $`a=t+1`$, Fourier inversion shows that the set $`A=\{w:D(w)\le a\}`$ has density at least $`2^{-a}`$. All other frequencies together contribute at most $`2^{-a}`$ to a point probability.

Keep those positions with $`\Pr_{w\in A}(w\cdot v_i=1)\le1/4`$ under the uniform law on $A$. Their columns have rank at most $`6a`$. Indeed a basis of $r$ such columns gives $r$ dual coordinates each of entropy at most $`h_2(1/4)`$. Complete to a basis. Then $`n-a\le\log_2|A|\le n-r+r h_2(1/4)`$ and $`1/(1-h_2(1/4))\lt6`$. On omitted positions the probabilities $`p_i`$ sum to at most $`4a`$, by averaging $`D(w)`$ on $A$. Encode the retained span in at most $`6a`$ bits. For the omissions use (2) with its middle constant, giving at most $`\ell(1+K+6a)`$ bits in expectation. This proves (3), including when some flags are deterministic.

## A product character from mean agreement

Take $`0\lt\varepsilon\lt1/2`$. Put $`\rho=\varepsilon`$ and let $G$ be the event $`\mathrm{wt}(E)\le(1-\rho)b/2`$. By Markov, $`P(G)\ge\varepsilon/(1-\varepsilon)`$. Binary divergence gives

```math
 u=\log_2(1/Q(G))\le (K+1)/P(G).
```

If a hard radius at this threshold is already known on $P$, use $`u\le K`$ instead.

Let $`j=\lceil u\rceil+1`$. Whenever $`j\le\rho^2 b/8`$ there is a nonzero field frequency $`\gamma`$ for which

```math
 \beta=\left|\mathbb E_Q(-1)^{\mathrm{Tr}(\gamma E)}\right|
 \ge 2^{-u-1}\rho^{2j},
 \qquad s=\log_2(2/\beta^2)\le3+2u+4j\log_2(1/\rho). \qquad (4)
```

Indeed sample $`2j`$ independent uniform coordinate positions with replacement and take their parity. For fixed $E$ the expected sign is $`(1-2\,\mathrm{wt}(E)/b)^{2j}`$, nonnegative everywhere and at least $`\rho^{2j}`$ on $G$. The parity is identically zero only when the positions pair off. Each pairing has probability $`b^{-j}`$, and there are at most $`(2j)^j`$ pairings. Thus the trivial frequency contributes at most $`(2j/b)^j\le\rho^{2j}4^{-j}\le2^{-u-1}\rho^{2j}`$. The other frequencies have the asserted maximum by averaging. Every binary character has a trace representation by nondegeneracy. For (1) the constraint on $j$ holds by the choice of $`c_\varepsilon`$.

## Decoupling without discarding the input entropy

For the frequency in (4), consider the binary alternating form

```math
 B(x,y)=\mathrm{Tr}\big(\gamma(x^2y+xy^2)\big).
```

Its radical has dimension at most two. As in the [Gold calculation](testing-hamming-errors-in-the-second-cubic-coordinate-on-a-tree.md#the-discrepancy-estimate), a radical vector $x$ is either zero or satisfies $`\gamma x^3=1`$.

Take a new product flag law whose $i$-th bias is $`\sqrt{1-2p_i}`$. The bitwise XOR of two independent draws has precisely law $Q$. Let $`A=(A_x,A_z)`$ and $`A'`$ denote independent **linear** images of that new law without the offsets, and let $`J`$ be one more independent copy. Write

```math
 f(A,J)=(-1)^{\mathrm{Tr}(\gamma(d+A_z+J_z+(c+A_x+J_x)^3))}.
```

Then $`|\mathbb E f(A,J)|=\beta`$. Square the mean, apply Cauchy–Schwarz in $J$ and expand the other square. This yields

```math
 \begin{aligned}
 \beta^2&\le \mathbb E_{A,A'}\mathbb E_J[f(A,J)f(A',J)]\\[0pt]
 &\le \mathbb E_{A,A'}\prod_{i:B(A_x+A'_x,a_i)=1}\sqrt{1-2p_i}\\[0pt]
 &\le \mathbb E_Q\exp(-W(X-c)),\qquad
 W(y)=\sum_{i:B(y,a_i)=1}p_i .
 \end{aligned}
```

The second-coordinate terms in $J$ cancel. The remaining dependence on $J$ is the character $`(-1)^{B(A_x+A'_x,J_x)}`$, up to an overall sign. The essential point is that $`A_x+A'_x`$ has the **original** distribution of $`X-c`$ under $Q$. An arbitrary partition of the flags would not give this identity. [BiasedCubicCopies.decouple](../lean/BiasedCubicCopies.lean) checks the weighted two-copy inequality, including the comparison to an event plus an additive remainder.

For $`D_0=\{W(X-c)\le s\}`$ we obtain $`Q(D_0)\ge\beta^2-2^{-s}=2^{-s}`$. Choose any $`0<\tau\le1/2`$. Let $I$ consist of the indices satisfying

```math
 \Pr_Q\big(B(X-c,a_i)=1\mid D_0\big)\le\tau .
```

The omitted indices have total probability weight at most $`s/\tau`$. If the columns $`a_i`$ on $I$ span $r$ dimensions, coding those dimensions and the omitted active positions as in (2) gives

```math
 H\le r+\ell(1+K+2s/\tau).
```

Choose a basis $`v_1,\ldots,v_r`$ of this span among the selected columns. Read the $r$-bit linear projection

```math
 U=\big(B(X-c,v_i)\big)_{i=1}^r .
```

Under $`Q\mid D_0`$ it has entropy at most $`r h_2(\tau)`$. Thus one value has unconditional $Q$-mass at least $`2^{-s-r h_2(\tau)}`$. Apply (3) to this particular projection. Its rank is at least $`r-2`$ because the radical loses at most two dimensions, so specifying $X$ after $U$ takes at most $`b-r+2`$ further bits. Adding to the preceding bound gives

```math
 2H\le b+2+\ell\big(14+2K+12s+2s/\tau+12b h_2(\tau)\big). \qquad (5)
```

This is the finite test. It concerns any product reference and the **same** potentially highly dependent law $P$ throughout. It never asserts that the projection stays concentrated after retention.

For (1), set $`v=(K+1)/b`$. By (4), $`s=O_\varepsilon(K+1)`$. Take $`\tau=\sqrt{v/\log_2(2/v)}`$ for small enough $v$ and use $`h_2(\tau)\le\tau\log_2(\mathrm e/\tau)`$ in (5). This gives the claimed error term.

## Controls and scope

**Half the entropy.** Let $`b=2t`$ for odd $t$. Choose the first $t$ basis directions to span the subfield $`\mathbb F_{2^t}`$. Put independent fair flags there, take their sum as $X$ and set $Z=0$. The cube permutes the subfield. A radius of $`\lfloor b/4\rfloor`$ keeps half the draws and exactly $`t-1`$ bits of entropy. A mean radius of $`b/4`$ permits every draw and exactly $t$ bits. Thus the leading half cannot be improved in general. This uses the [subfield idea](what-a-cubic-verifier-can-still-charge-after-erasure.md) with the actual Hamming balls still visible.

**High input entropy with a large atom.** Set $`q=2^t`$, $`b=tq`$. Use $q$ independent blocks of $t$ input bits. Within each block use one independent flag per nonzero binary direction with probability $`\ln(t)/q`$. The block sum has law equal to uniform with weight $`1-c`$ and zero with weight $c$, where $`c=(1-2\ln(t)/q)^{q/2}\sim1/t`$. This follows from the common nonzero character mean. The input entropy rate is at least $`1-c`$ and the min-entropy rate is at most $`-\log_2(c)/t`$. Thus polynomial length and high Shannon entropy leave the original largest-atom requirement open. This is an input control, with no success promise.

**Number of flags.** One independent flag per field element, each of probability $`2^{-b}`$, can carry column $`(x,x^3)`$. Keep exactly one active flag. This has probability tending to $`1/\mathrm e`$, uniform $X$ on retention and no errors. It uses exponential length.

**Dependence.** With odd $b$ take the dependent flag vector consisting of a uniform $X$ followed by $`X^3`$. Every nonconstant binary parity has absolute bias at most $`2^{(1-b)/2}`$, by the odd-dimensional Gold estimate or ordinary orthogonality. The test succeeds always. Small character biases do not justify the product step.

## Reproduction

Run `python3 -B experiments/testing_high_retained_input_entropy_on_biased_cubic_flags.py`. The [checker](../experiments/testing_high_retained_input_entropy_on_biased_cubic_flags.py) applies the actual affine columns and offsets in both copies. It checks character cancellations and their domination by the weighted derivative with integer convolution counts. It also complements a subset of biased flags and adjusts the offset. Entropy and divergence diagnostics use floating point.

* Across twelve laws in field dimensions two through seven, all 492 nonzero characters satisfy the copy test. For the 432 with nonzero mean the checker constructs both projected tests at two thresholds. It verifies both the atom bound and the rank after applying the alternating form. The retention rule includes a further randomized rejection on one input bit. The two seven-bit cases have probabilities 0.157325 and 0.168388 to six decimals. Their retained entropies exceed six bits. The asymptotic theorem gives no contrary small-size bound.
* The six-bit subfield uses basis 1, 14, 22, 2, 4, 32 in the archived polynomial coordinates. The three-bit input yields errors 0, 1, 3, 5, 7, 4, 2, 6 in the subfield-first basis. Four survive a single error. Small-bias dependent controls pass through seven bits. A separate exact-graph and uniform mixture in equal parts at seven bits has mean error 1.75, fitted product divergence 2.533001234 and probability 0.61328125 of at most two errors, versus 0.2265625 under the fitted product.
* At block size 20 the Shannon and min-entropy rates are approximately 0.9643194 and 0.2160957. The 256-flag single-active control retains 0.3685996. Large block sizes here use the displayed formulas.
* With $`m=b^2`$, $`p\ge1/b`$ and hard radius $`3b/8`$, use $`\rho=1/4`$ and upper bounds $`u,K\le\log_2 b`$. The parity argument works with $`j=\log_2 b+1`$ at the tested powers of two. Evaluate (5) with $`h_2(2^{-k})\le(k+2)2^{-k}`$ in rational arithmetic. At $`b=2^{32}`$ the computed rate cap is still above 0.866. At $`b=2^{40}`$ it is below 0.536 and at $`b=2^{64}`$ below 0.500022. These are arithmetic substitutions, without a field simulation at that size.

The signed archive `be07aef03` passed the replay and `cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/BiasedCubicCopies.lean` with Lean 4.19. The weighted lemma uses `propext`, `Classical.choice` and `Quot.sound`. The field, entropy and asymptotic arguments are written proofs. This is a restriction on measured independent attempts or on their total dependence cost. It supplies no general SAT decision or complexity class separation.
