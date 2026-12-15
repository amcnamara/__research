# When the erased activation sector has vanishing weight

In the [late parity problem](a-late-parity-of-one-hidden-activation-word.md#input-and-statements), let $x$ be the uniform $k$-bit word, $`s=2^k`$, $`r=s-1`$, and $`\ell=\log_2(1/\beta)`$. Every nonconstant parity has one independently sampled signed payload conditional on $x$. The entire file $X$ is available before retaining state $M$. The question $j$ is a fresh uniform nonzero linear form. The positive gap $`\beta`$ is the mean signed correlation of its answer. Measure information $`I=I(X:M)`$ in bits including accessible setup records, with a single consumption of this state. Permit any finite number of coherent queries anywhere in the file, but require zero mean total active weight on one sign. Either sign can be chosen. Keep rank unrestricted.

**Result.** The infimum information needed is

```math
\Theta\left(\beta^2\min\{s,k+\ell\}\right).
\qquad (1)
```

There are also sharp leading terms as $`\beta\to0`$.

| Regime | Minimum to leading order | Achieving operation |
|---|---|---|
| $`\ell=o(k)`$ | $`\beta^2 k`$ | [Earlier word erasure](a-late-parity-of-one-hidden-activation-word.md#erasing-the-word-on-just-one-branch) |
| $`k=o(\ell)`$ and $`\ell=o(s)`$ | $`2\beta^2\ell`$ | The same erasure |
| $`s=o(\ell)`$ | $`(s-1)\beta^2/(2\ln2)`$ | [The free noisy word](a-late-parity-of-one-hidden-activation-word.md#convert-moments-to-bits) |

Thus the cost of the rare amplitude matters even when much larger than the price of its word label. Eventually the free encoder wins. The transition windows with comparable parameters retain the order (1). No exact optimizer throughout those windows is asserted.

## Common leakage for two states

[Nasreddine, version three, Theorem IV.8](https://arxiv.org/pdf/2605.11024v3#page=16) solves a pinching problem at specified mass, a floor on one sector and a Hilbert–Schmidt coherence. [Corollary III.6](https://arxiv.org/pdf/2605.11024v3#page=9) gives the logarithmic loss at the boundary under a uniform floor. We grant that analysis. Here we need mutual information against a product state that can have its **own coherence**. No dimension-independent positive eigenvalue floor is given. [The fixed-test comparison](charging-the-deficit-of-joint-information-in-a-cubic-answer.md) controls a specific von Neumann entropy deficit. In our application the operator depends on the actual file.

Suppose a classical index $z$ selects a projection $R$, its complement $S$, and a contraction $`C=SCR`$. Given $z$, two experiments have states $`\rho_z,\sigma_z`$ with the same law for $z$. Assume only equality of the **average** leakages

```math
q=\mathbb E_z\mathrm{Tr}(\rho_z R)=\mathbb E_z\mathrm{Tr}(\sigma_z R).
```

For $`0\lt q\lt1`$ we have

```math
\mathbb E_z D_2(\rho_z\|\sigma_z)\ge
L(q)\left|\mathbb E_z\mathrm{Tr}\big((\rho_z-\sigma_z)C\big)\right|^2,
\qquad
L(q)=\frac{\log_2((1-q)/q)}{1-2q}.
\qquad (2)
```

Here $`D_2`$ is quantum relative entropy in bits, and $`L(1/2)=2/\ln2`$. At the endpoints the coherence vanishes. To prove (2), for each $z$ send $`v\in S`$ to $`|0\rangle\otimes(v,0)`$, and $`w\in R`$ to $`|1\rangle\otimes(Cw,\sqrt{I-C^*C}\,w)`$, identifying projections with their ranges. Trace out the second factor and forget $z$. The two resulting qubits have the same diagonal $`(1-q,q)`$. Their lower-left entries are the respective means of the tested linear functional. The same channel acts in both experiments. Data processing reduces the claim to this pair of qubits.

Write $`u,v`$ for the two off-diagonal entries. Negative entropy in bits at fixed diagonal is $`f(|u|^2)`$, where

```math
f(t)=-H_2((1-a)/2),\qquad
a=\sqrt{(1-2q)^2+4t}.
```

Its derivative is $`\log_2((1+a)/(1-a))/a`$, increasing by the power series for the inverse hyperbolic tangent, with value $`L(q)`$ at zero. For an invertible reference, the relative entropy is the tangent remainder

```math
f(|u|^2)-f(|v|^2)-2f'(|v|^2)\mathrm{Re}(\bar v(u-v))
\ge f'(|v|^2)|u-v|^2 .
```

This identity follows by differentiating $`\mathrm{Tr}(\rho\log_2\rho)`$ in a traceless direction. A pure reference gives infinity or equality of states. The constant in (2) is sharp by taking $`v=0`$ and $`u\to0`$. Replacing the reference coherence by zero on arbitrary pairs fails even when the actual and reference qubits coincide.

## Simulate the positive files

Name the sign allowed to spend positive. For each $j$ take $`S_j`$ to contain the initial supports of all negative files for that question, so that on this space the reader evolves exactly as with every call omitted. [The zero-weight proof](a-late-parity-of-one-hidden-activation-word.md#zero-weight-on-one-sign) shows that their span works. Any larger subspace with this evolution also works. Set $`R_j=I-S_j`$. Denote the memory on file $X$ by $`\rho_X`$ and put

```math
p=\mathbb E_{j,X\mid +}\mathrm{Tr}(\rho_X R_j).
```

Let $b$ be the best gap available from the same memory without fresh queries. Measuring $`R_j`$ and announcing plus on that outcome gives $`p\le b`$. We also have $`p\le2I`$. Indeed the event $`R_j`$ determines the answer with certainty and occurs with probability $`p/2`$ averaged over the requests. The sign is initially fair at each request. By the information bound for a measurement this event alone charges at least $`p/2`$ bits.

Given the file and question, pull back the signed output observable to the memory as a Hermitian contraction $`Z_{Xj}`$. Its restriction between two vectors of $`S_j`$ is file independent. Put $`T_{Xj}=S_jZ_{Xj}R_j`$. A free reader can simulate the whole circuit using an independent positive file for this question. The negative answer probabilities agree exactly, as do the contributions from the $`S_j,S_j`$ block on the positive files. The $`R_j,R_j`$ block can raise the actual correlation by at most $p$, since the positive sign has probability one half. The remaining difference between actual and simulated correlations is the real part of

```math
c=\mathbb E_{j,X\mid+}\mathrm{Tr}\big((\rho_X-\bar\rho_{+,j})T_{Xj}\big),
\qquad
\bar\rho_{+,j}=\mathbb E_{X\mid+,j}\rho_X .
```

The conditional mean is essential. The label $j$ is still uniform under conditioning. The average divergence of the positive states to their corresponding means is at most $`2I`$, by the chain rule splitting off the sign at each fixed $j$. Both average leakages are exactly $p$. Thus (2) gives

```math
\beta\le b+p+|c|,\qquad
L(p)|c|^2\le2I.
\qquad (3)
```

Use zero for $c$ at zero leakage. The simulation uses additional computation and the prescribed distribution as a fixed measurement, allowed by the information comparison. It gives no uniform efficient way to sample the positive files.

## The complete order and the smallest biases

By [the free price](a-late-parity-of-one-hidden-activation-word.md#input-and-statements),

```math
I\ge J_k(b),\qquad
J_k(z)=d\big(z+(1-z)/s\,\|\,1/s\big)
```

with binary relative entropy in bits. The earlier bound (2) there at zero geometric weight gives $`I=\Omega(k\beta^2)`$ for all $k$, since $`J_k(7/8)=\Omega(k)`$. It remains to charge $`\beta^2\min(s,\ell)`$ for $`\beta\le1/4`$.

* If $`p\ge\beta/4`$ then $`I\ge\beta/8`$ suffices.
* If $`b\ge\beta/4`$, then $`J_k(\beta/4)=\Omega(\beta^2\min(s,1/\beta))`$. Indeed the second derivative of binary divergence in its first probability $a$ is $`1/(a(1-a)\ln 2)`$. Integrate twice from $`1/s`$, using $`a\le 1/s+\beta/4`$.
* Otherwise (3) has $`|c|\ge\beta/2`$ and $`L(p)\ge\ell`$.

These imply the lower half of (1). The free encoder costs at most $`(s-1)\beta^2/\ln2`$, by the elementary chi-square bound. The erasure encoder uses probability $a$ with $`\beta=\sqrt{a(1-a)}+a/2`$ and information

```math
H_2(a(1-1/s))+a(1-1/s)\log_2(s-1).
```

For small gaps choose $`a=(1+o(1))\beta^2`$. For gaps bounded away from zero one may always send the whole word. This proves the upper half.

If $`s=o(\ell)`$, the free comparison has

```math
J_k(\beta)\sim(s-1)\beta^2/(2\ln 2).
```

The Taylor estimate is uniform since $`s\beta=o(1)`$. To prove a matching lower bound consider only readers with information at most this free cost. Then $`p=O(s\beta^2)=o(\beta)`$ and when positive its logarithmic coefficient $`L(p)`$ is at least $`(2-o(1))\ell`$. Thus $`|c|=o(\beta)`$ by (3). Consequently $`b\ge(1-o(1))\beta`$ and $`I\ge(1-o(1))J_k(\beta)`$. This argument includes fixed $k$.

## Average the query subspaces before compressing

Now suppose $`k=o(\ell)`$ and $`\ell=o(s)`$. In particular $`k\to\infty`$. The erasure cost is $`(2+o(1))\beta^2\ell`$. To match it suppose $`I=O(\beta^2\ell)`$. Then $`b=o(\beta)`$, since for each fixed $`d\gt0`$, $`J_k(d\beta)\sim(s-1)d^2\beta^2/(2\ln2)`$. In particular $`p=o(\beta)`$. Conditioning only on positive files in (3) could lose a constant. We will instead use a single compression on all files.

Write $`\omega=\mathbb E_X\rho_X`$ and $`\Delta_X=\rho_X-\omega`$. Form

```math
Q=\frac1r\sum_j R_j,\qquad
W_X=\frac1r\sum_{j:\,\text{positive on }X}T_{Xj}.
```

For the actual state, a free reader that first measures the sector, reports plus on $`R_j`$ and uses the file-independent evolution on $`S_j`$ can lose only the positive contribution from interference. Therefore

```math
\beta\le b+2\,\mathrm{Re}\,\mathbb E_X\mathrm{Tr}(\rho_X W_X).
```

The reference term has $`2|\mathbb E_X\mathrm{Tr}(\omega W_X)|\le b`$. Indeed at each question only the positive mean contributes to the off-diagonal of $`\omega`$. For any off-diagonal contraction from $`R_j`$ to $`S_j`$, its sum with its adjoint after a phase adjustment is a free signed observable. Its signed correlation can attain the modulus of its trace against $`\bar\rho_{+,j}`$ because the negative contribution vanishes. Apply this to the conditional average of $`T_{Xj}`$ for each question. This gives

```math
2\,\mathrm{Re}\,\mathbb E_X\mathrm{Tr}(\Delta_X W_X)
\ge \beta-2b.
\qquad (4)
```

Use $`\tau=\ell^{-3}`$. Let $R$ project onto the spectral values of $Q$ at least $`\tau`$, and $`S=I-R`$. With $`q=\mathrm{Tr}(\omega R)`$,

```math
q\le\frac{\mathrm{Tr}(\omega Q)}{\tau}
=\frac{p}{2\tau}\le\frac I\tau
=O(\beta^2\ell^4).
```

For each file, $`W_X^*W_X\preceq Q`$ by convexity of squared norm, including zero contributions for negative questions. Hence $`\|W_X S\|\le\sqrt\tau`$. Also $`\mathbb E_X\|\Delta_X\|_1^2\le2(\ln2)I`$ by Pinsker's inequality. Thus in the mean trace of (4) we may discard the following contributions at total cost $`o(\beta)`$.

* The term $`W_X S`$ costs at most $`\sqrt{2\tau(\ln2)I}`$.
* The term $`R W_X R`$ costs at most $`2q`$ by bounding separately the two positive states on $R$.
* The remaining term on the exceptional word $`x=0`$ costs at most $`\sqrt{2(\ln2)I/s}`$ by Cauchy–Schwarz. This is where $`\ell=o(s)`$ matters.

For any other word the number of eligible questions is $`s/2-1`$ or $`s/2`$, according to which sign may spend. Therefore

```math
C_X=\mathbf 1_{x\ne0}\,\frac{2r}{s}S W_X R
```

is a contraction. Equation (4) now gives $`\mathrm{Re}\,\mathbb E_X\mathrm{Tr}(\Delta_X C_X)\ge(1-o(1))\beta`$. Apply (2) once to all files and the product reference. Both leakages are $q$ since $R$ is common. This yields

```math
I\ge L(q)(1-o(1))\beta^2
\ge(2-o(1))\ell\beta^2.
```

The file-dependent contractions certify a relative entropy lower bound. They require no implementability by the original reader.

## Received signs and numerical controls

[The check](../experiments/check_erasing_one_sign_at_vanishing_parity_bias.py) uses [the equal-diagonal calculation](../experiments/compressing_two_rare_activation_sectors.py) and the same $442$-name printer as the [earlier erasure](a-late-parity-of-one-hidden-activation-word.md#physical-entry-and-checks). It changes the nuisance choices and uses the complementary physical arm. For each coordinate it reads four absolute ternary positions and accounts for the complement with one fixed XOR. The full reader has $20$ invocation slots for five coordinates, conditional weights $0$ and $`20a`$ and the same gap in either orientation. It checks $1984$ logical lifts over the $32$ words and $31$ parity requests. The signed calculation is for those received examples. The general upper bound may instead use a reversible scan of all five coordinate payloads, or all $k$ for larger files.

On the conditional positive comparison, the reference word agrees with the file with probability $`1/16`$. Its own off-diagonal after the controlled erasure is $`\sqrt{a(1-a)}/16`$. The true one is $`\sqrt{a(1-a)}`$. On a single hidden bit the two are identical and their divergence is zero. Replacing the reference by its pinching would already give a false positive in that control.

| Enabled mass | Gap | Free bits | Erasure bits | Compressed positive divergence in bits |
|---|---|---|---|---|
| $`2^{-15}`$ | 0.00553945 | 0.000651136 | 0.000633929 | 0.000446336 |
| $`2^{-16}`$ | 0.00391385 | 0.000329895 | 0.000331747 | 0.000236580 |
| $`2^{-24}`$ | 0.00024417 | 0.000001330 | 0.000001758 | 0.000001343 |

The rates of these two encoders cross numerically near $`a=2^{-15.831397}`$ and $`\beta=0.0041498454`$. The last column enters (3) with a factor one half. A separate test of $256$ complex qubit pairs checked (2) down to leakage $`2^{-24}`$.

[Lean 4.19](../lean/RareActivationSector.lean) checks the radial remainder, covariance price and rescaling arithmetic at trust zero using `propext`, `Classical.choice` and `Quot.sound`. The operator and asymptotic arguments above are mathematical. The cost concerns retained mutual information, with no hard storage or invocation cap. No conclusion for arbitrary SAT algorithms follows.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_erasing_one_sign_at_vanishing_parity_bias.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/RareActivationSector.lean
```
