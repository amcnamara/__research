# When both signs pay for coherent parity calls

With one transmitted classical bit, a reader with sublinear prior entanglement entropy needs geometric mean activity of order at least $`1/s`$ to improve its free correlation by order $`1/\sqrt s`$. This holds without an upper bound on the number of calls. Here $s$ is the number of possible hidden words. On the signed two-entry histories a reader with a constant flag and no prior entanglement attains those orders.

## The two costs

Keep the full [positive weight experiment](a-vanishing-price-on-the-cheaper-parity-sign.md#same-receiving-state-in-the-two-experiments), with $`s=2^k`$ and $`r=s-1`$. A sender sees the entire signed file and sends one classical bit using a shared pure state with receiver marginal $\tau$. Compare the late correlation on a uniform nonzero mask of a uniform word against the best free measurement of the same receiving system, including the actual flag outcomes. Let $G$ be the positive part of the improvement. Permit any finite sequence of coherent bit queries anywhere in the file. Components may recombine after a query. Use the conditional means $`L_-\le L_+`$ of total squared active amplitudes on the actual two signs, orienting the answer as needed. Define

```math
C=\sqrt{L_- L_+},\qquad A=(L_-+L_+)/2.
```

For any $`0\lt\delta\le1`$ and positive integer $R$, let $\varepsilon$ be the mass past the first $R$ prior eigenvalues in decreasing order, and set

```math
F=\sqrt\delta+\left(\frac{2(4kR)^2}{\delta r}\right)^{1/4}
  +\left(252\varepsilon+144R/s\right)^{1/8}.
```

Then

```math
\sqrt r\,G\le 2(1+\sqrt{2rC})F + 4\sqrt{2rC}.
\qquad (1)
```

In particular if $`S(\tau)=o(k)`$, choose $`R=\lfloor\sqrt s/k^2\rfloor`$ and $`\delta=((4kR)^2/r)^{1/3}`$ for large $k$. Then $`F=o(1)`$ by $`\varepsilon\log_2 R\le S(\tau)`$. If $`\liminf\sqrt r\,G\ge c\gt0`$, it follows that $`\liminf r C\ge c^2/32`$. Conversely the same gain at $`rC\to0`$ forces $`S(\tau)=\Omega(k)`$, by the subsequence criterion. This use of the earlier tail estimate makes no claim of an optimal power of $c$ in the entropy bound.

### Comparisons

[Belovs and Yolcu, version one, Claim 7.12 and equation (7.13)](https://arxiv.org/pdf/2301.02003v1#page=31) obtain a hyperbola for the two costs of changing a specified inner product on two labels. Here each of the signs can have many labels and the output states are unspecified. The [independent-instance proof](the-geometric-mean-of-two-late-query-weights-with-advice.md) compares correlation with information on an independent file, using many fresh lines of data. The signs here are the nonconstant characters of one word. Even the optimal free correlation is allowed to vary with the full encoding. The [earlier bound for all parities](a-late-parity-of-one-hidden-activation-word.md) concerns absolute correlation and retained information. The new comparison makes one measurement on exactly the record available to the free decoder.

## A common free measurement

Fix the mask. Let $U$ be the actual isometry on one file, and $K$ the contraction from the same circuit with all enabled amplitudes dropped at each query. As in the [absorbing comparison](a-vanishing-price-on-the-cheaper-parity-sign.md#absorb-an-enabled-amplitude-before-it-can-interfere), define $`P=I-K^\dagger K`$. For each unit input $\psi$, let $`L(\psi)`$ denote its actual total activity. The earlier projection bound gives

```math
\langle\psi,P\psi\rangle\le4L(\psi).
```

Use a second initial vector $\phi$, possibly of smaller norm, in the absorbing run. The overlap between the two evolving vectors changes only at a call, by the inner product of the two enabled components just before that call. Summing these inner products and applying Cauchy gives

```math
\left|\langle U\psi,K\phi\rangle-\langle\psi,\phi\rangle\right|
\le\sqrt{L(\psi)\langle\phi,P\phi\rangle}.
\qquad (2)
```

The first entry uses actual activity. The second factor under the root sums the squared norms removed by the absorber.

Choose a common $`a\ge0`$, and set $`H=(I+aP)^{-1}`$, $`W=I-H`$, $`\phi=H\psi`$. The squared difference is bounded as follows, with $`p=\langle\phi,P\phi\rangle`$.

```math
\begin{aligned}
\|U\psi-KH\psi\|^2
 &\le\|\psi-\phi\|^2-p+2\sqrt{L(\psi)p}\\[0pt]
 &\le\|\psi-\phi\|^2+ap+L(\psi)/(1+a)\\[0pt]
 &=\langle\psi,W\psi\rangle+L(\psi)/(1+a).
\end{aligned}
\qquad (3)
```

The last identity follows by minimizing $`\|\psi-\phi\|^2+a\langle\phi,P\phi\rangle`$. In particular $H$ is chosen before seeing the file. If $Z$ is the final signed measurement, the free decoder uses $`(KH)^\dagger Z(KH)`$. This is an admissible observable since the norm of $KH$ is at most one. No efficient synthesis is assumed. The difference in response is at most twice the distance in (3).

For mask $j$ write the effect as $`W_j`$. For word $x$ let $`\rho_x`$ be the conditional mean initial state and $`w_{xj}=\mathrm{Tr}(\rho_x W_j)`$. Average (3) over the pure components, payloads and masks. Using concavity of the square root separately on the two terms gives

```math
G\le 2\mathbb E_{x,j}\sqrt{w_{xj}}+2\sqrt{A/(1+a)}.
\qquad (4)
```

Since $`W_j\preceq aP`$, the sum over masks of the conditional cheap means of $`w_{xj}`$ is at most $`\gamma=4arL_-`$. Apply [the signed average estimate (4)](a-vanishing-price-on-the-cheaper-parity-sign.md#passing-a-positive-error-through-the-signed-average),

```math
\sqrt r\,\mathbb E_{x,j}\sqrt{w_{xj}}\le(1+\sqrt\gamma)F+\sqrt\gamma .
```

When $`L_-\gt0`$, use $`a=\sqrt{A/(4L_-)}`$ on **all** masks, measurement outcomes and input vectors. We have

```math
\frac{A}{1+a}\le4aL_-=2\sqrt{A L_-}\le2C.
```

This proves (1). For $`L_-=0`$ take $`a\to\infty`$ for the given finite circuit. The second term in (4) tends to zero, while $\gamma$ stays zero. Equation (1) also passes to limits of performances by continuity at fixed prior, word length and finite limiting geometric mean. The cost being controlled is the product of the two means before taking a limit.

## Direct changes of clock at a prescribed product

Use [the four signed positions for a requested mask](a-vanishing-price-on-the-cheaper-parity-sign.md#signed-addresses-and-the-two-controls). Each of $m$ rounds rotates a two-axis vector by $\theta$ and puts the four phases on its second component, with a fixed correction so that reflections occur on the cheaper sign. The initial vector is on the first axis. Put

```math
l=4\lceil m/2\rceil\sin^2\theta,\qquad
u=4\sum_{i=1}^m\sin^2(i\theta),\qquad
g=\tfrac12\left(\sin(2m\theta)+1_{m\ {\rm odd}}\sin(2\theta)\right).
```

With a constant message, the triple of actual costs and gain is $`(l,u,g)`$. Taking $`\theta=1/(m\sqrt s)`$ gives $`C=\Theta(1/s)`$ and $`G=\Theta(1/\sqrt s)`$ for every $m$, by the elementary sine bounds on this interval. The geometric threshold can therefore be met by a reader with no prior state. The simulations also adjusted $\theta$ to match a prescribed positive product, with $m$ varying.

To test a signal already present on the receiver, use [two half labels](the-prior-rank-for-one-classical-flag.md#steering-the-two-halves) of size $`N=2^{\lfloor k/2\rfloor}`$. Only requests on these labels with both restrictions nonzero change their free response. Their fraction is $`b=(N-1)^2/r`$.

* On success use the original zero-cost character direction on the cheap sign. Four calls at the first label alone give correlation $`\sqrt2/(8N)`$ and cost $`1/(2N^2)`$ on the other sign, including the probability of success.
* On failure the state is the actual residual after taking out the successful vector from $\tau$. Use a fresh rotation register independent of that state, on this branch of probability $`3/4-1/(8N)`$. This time the calls are to the entire requested mask.

Both branches can use the same $4m$ slots, choosing addresses by the flag. The best free measurement on an affected request receives $`1/(8N^2)`$ correlation from **each** of the outcomes. Thus with $`f=b(3/4-1/(8N))`$ the actual means and improvement are

```math
L_-=f l,\quad L_+=f u+\frac{b}{2N^2},\quad
G=f g+b\left(\frac{\sqrt2}{8N}-\frac1{4N^2}\right).
```

For comparison at a fixed geometric price, both weights are increasing on $`0\le\theta\le\pi/(2m)`$. The code checks the target lies in range, then bisects there. At $16$ words it obtained the following values in both orientations. The first two columns specify the experiment. The fifth column is the conditional mean on the accumulating sign.

| Flag | $`C`$ | Slots | $`L_-`$ | $`L_+`$ | $`\sqrt s\,G`$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Constant | $`1/16`$ | $4$ | $0.0625$ | $0.0625$ | $0.99216$ |
| Constant | $`1/16`$ | $8000$ | $0.00003841$ | $101.709$ | $0.76398$ |
| Constant | $`1/256`$ | $4$ | $0.00390625$ | $0.00390625$ | $0.24988$ |
| Constant | $`1/256`$ | $8000$ | $0.000002392$ | $6.380$ | $0.19531$ |
| Two labels | $`1/16`$ | $4$ | $0.053824$ | $0.072574$ | $0.66840$ |
| Two labels | $`1/16`$ | $8000$ | $0.00003860$ | $101.199$ | $0.55440$ |
| Two labels | $`1/256`$ | $4$ | $0.00078125$ | $0.01953125$ | $0.14197$ |
| Two labels | $`1/256`$ | $8000$ | $0.000002389$ | $6.387$ | $0.19648$ |

## Zero activity with recombination

Return to the optimal free read on failure. In the successful character direction the cheap sign has exactly zero amplitude, and the other has amplitude of magnitude $`1/(2\sqrt2 N)`$. Make this direction the first axis of a fresh two-axis plane with empty second axis. Rotate the plane by $`\theta=\pi/(3m)`$ before each target phase, with the same orientation as above. The second axis carries the enabled component. Finally apply the four sibling calls to this axis and use its signed exchange with the original blank as the measurement. The blank amplitude on success is $`1/2`$ and is untouched. With $`4(m+1)`$ slots the cheap cost is exactly zero and

```math
G=b\left(\frac{\sqrt{3/2}}{8N}-\frac1{8N^2}\right),\qquad
L_+=\frac b{2N^2}\left(\frac34+\sum_{i=1}^m\sin^2(i\theta)\right).
```

The absorbing walk leaves amplitude multiplier $`\cos^m\theta`$ on the initial character axis, so its loss eigenvalue there is $`1-\cos^{2m}\theta`$. This tends to zero even though the gain is fixed and positive. Thus taking the filter parameter to infinity for a given walk matters. A fixed positive spectral cutoff could lose the only improving direction.

At $16$ words, for $`m=1,16,2000`$, the gain stayed at $0.01827647$. The paying weight rose from $0.028125$ to $11.0180$, while the eigenvalue fell from $0.75$ to $0.00054816$.

## Checks

The [filter](../experiments/filtering_a_coherent_bypass_walk.py) and [replay](../experiments/check_equal_product_on_signed_parity_trajectories.py) checked (3) as an operator inequality in $1600$ complex cases. At three through five bits the reader used the signed public histories, testing $2576$ logical lifts, all nonzero requests, both paying orientations and both costs. These finite controls check the chosen files. The proof of (1) allows arbitrary payloads on the prescribed signs.

[Lean 4.19](../lean/FilteredParityTrajectory.lean) checks the scalar implication from the squared overlap bound and the sign-cost balancing identity with trust zero and `propext`, `Classical.choice` and `Quot.sound`. The operator argument and physical layouts remain mathematical and computational checks. The result concerns a prescribed single classical transmission and later bit queries. The general complexity question is open.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_equal_product_on_signed_parity_trajectories.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/FilteredParityTrajectory.lean
```
