# Independent small blocks against a noisy cubic output

One prescribed parity of the error can vanish on every draw at input entropy above three quarters of the field width. The **whole error word** still limits the retained input entropy. Two conditional redraws give an explicit loss at every fixed mean error rate below half. At zero error a repeated redraw gives a logarithmic bound at constant retention.

Take $`m\ge1`$ independent blocks $`D_i`$ under a law $Q$, each with at most $d$ possible values. Their internal distributions are arbitrary. Read two elements of $`F=\mathbb F_{2^b}`$ in a fixed binary basis, with $`b\ge2`$.

```math
 X=c+\sum_i a_i(D_i),\qquad Z=c'+\sum_i z_i(D_i),\qquad E=Z+X^3.
```

Local maps can even be arbitrary lookups. This includes affine binary readouts on short, internally dependent packets. Allow any further selection with probability $`p\gt0`$, including hidden coins. The retained law $P$ on block choices satisfies $`pP\le Q`$ pointwise. Conversely this domination suffices by rejection. Put

```math
 u=\log_2(1/p),\qquad \ell=\lceil\log_2(1+md)\rceil,\qquad
 \delta=\mathbb E_P\mathrm{wt}(E)/b\le1/2.
```

With binary entropy $`h_2`$, the bounds in bits are

```math
\begin{aligned}
 H_P(X)&\le b\,h_2(2\delta(1-\delta))+3+2u+\ell(2+u+14(1+u+\log_2 b)),\\[0pt]
 \delta=0 \quad &\Longrightarrow\quad H_P(X)\le\ell(110+34u).
\end{aligned}
```

For polynomial $m,d$ a fixed positive rate excess above the first coefficient requires $`p\le2^{-\Omega(b/\ell)}`$, since the additive terms independent of $u$ are at most logarithmic squared. At inverse polynomial retention and mean error at most five percent the coefficient is below $0.453$. At larger errors where this coefficient exceeds half, the half-rate question for blocks remains open here. For [individual biased bits](testing-high-retained-input-entropy-on-biased-cubic-flags.md) the earlier half-rate result works throughout the fixed sub-half regime.

These are restrictions on an attempted distribution. There is no assumption that redraws from the law after selection are available to a generator. Cross-block feedback in the attempted law is outside the hypothesis.

## A single error character can be constant

The [quadratic extractor preprint, Theorem 1.3](https://arxiv.org/pdf/2611.07266#page=3) designs a function applied to quadratic images of uniform bits. Our function is prescribed. Even a uniform choice on three corners of a square defeats the convolution square root used for individual bits. For the set $`\{00,01,10\}`$ the three nontrivial character means, multiplied by three, are $`(1,1,-1)`$. Under translation their product stays negative, whereas a convolution square has nonnegative spectrum. Sampling two independent candidates and conditioning on both before flipping a fair bit between them leaves only $`2/3`$ of a bit of conditional entropy, down from $`\log_2 3`$.

Fix any nonzero binary linear functional $L$ of the error. The polar form for $`L(x^3)`$ is alternating.

```math
 B(x,y)=L(x^2 y+xy^2).
```

Split off planes with paired basis vectors $v,w$ with $`B(v,w)=1`$, passing to the orthogonal complement each time, until only the radical remains. Independently choose one of $`0,v,w`$ uniformly in each plane and a fair bit on each radical basis vector. Read the selected vectors into $X$ and their separate cubes into $Z$, with zero constants. These are linear maps of the indicator bits because at most one vector per plane is chosen. Cross terms vanish under $L$. Thus $`L(E)=0`$ always, while the basis recovers every choice from $X$ and the entropy is at least $`b(\log_2 3)/2`$. This tests exactly one character. The other coordinates can have substantial errors.

## A large atom bounds the cost of a prefix

Let $U$ sum the first outputs on any subset of blocks. If an atom under $Q$ has mass at least $`2^{-t}`$ then

```math
 H_P(U)\le\ell(1+u+14(t+1)).
```

To see this, put $`a=t+1`$. Write $`Y_i=a_i(D_i)`$ for the blocks of the subset and let $`Y'_i`$ be independent copies under $Q$. At a binary frequency $w$, put $`p_i(w)=\Pr_Q[w\cdot(Y_i+Y'_i)=1]`$. The absolute character mean of $`Y_i`$ is $`\sqrt{1-2p_i(w)}\le\exp(-p_i(w))`$. By independence and Fourier inversion the set

```math
 A=\{w:\sum_i p_i(w)\le a\}
```

has density at least $`2^{-a}`$. Indeed the complement contributes at most $`e^{-a}\le2^{-a}`$ in absolute value to the atom.

Call a difference $h$ good if $`\Pr_{w\sim A}[w\cdot h=1]\le1/4`$ under the uniform law on $A$. Their span has dimension $`r\le6a`$ by [Impagliazzo, Moore and Russell, Lemma 2](https://arxiv.org/pdf/1205.0263#page=2). Directly, extend a basis of good differences to a full basis and read all its parities on $w$. Subadditivity gives $`b-a\le b-r+r h_2(1/4)`$.

Averaging over $A$ shows that the expected number of bad differences $`Y_i+Y'_i`$ is at most $`4a`$. Fix the second copies as references by averaging. The count $N$ of bad blocks against those references is a sum of independent indicators under $Q$. Therefore

```math
 \mathbb E_P N\le\log_2\mathbb E_P 2^N
 \le u+\log_2\mathbb E_Q 2^N
 \le u+4a\log_2 e\le u+8a.
```

Encode the sum by the good differences' subtotal in $r$ bits, the number of exceptions and then their sorted block indices paired with their chosen symbols. The count and each index-symbol pair use $`\ell`$ bits each. The known references reconstruct the rest. This prefix code costs at most $`6a+\ell(1+u+8a)`$ bits in expectation, proving the claim.

## Two prefixes with one suffix

Fix an order and a threshold $`0\lt\tau\lt1`$. Use the shortest prefix whose first-output sum $U$ has largest atom $`\mu\le\tau`$ under $Q$. If there is no such prefix, the preceding bound on the entire sum suffices with $`t=\log_2(1/\tau)`$. Otherwise apply it to the preceding prefix, whose largest atom exceeds the threshold. Adding the last block costs at most $`\log_2 d`$ bits. Hence

```math
 H_P(U)\le\ell(2+u+14(1+t)).
```

Write $A,B$ now for the full prefix and suffix choices, and $V$ for the suffix first-output sum. Thus $`X=c+U+V`$. Draw $B$ from its retained marginal, then draw $`A,A'`$ independently given $B$ from the retained conditional. Both completed words have law $P$. The older [retained tape sweep](resampling-only-successful-tapes-on-the-cubic-graph.md#a-sweep-with-the-right-marginals) uses a sequence of conditional draws with changing guards. Here the cut is chosen by unfiltered concentration. Conditional independence and product structure before selection give

```math
 I(B;A,A')=2I_P(B;A)-I(A;A')\le2D_{\mathrm{KL}}(P\Vert Q)\le2u.
```

The first inequality uses the decomposition of divergence to a product into mutual information plus the two marginal divergences.

Let $C$ indicate $`U=U'`$, with probability $`\beta`$. This compares **projected sums**, even if different prefix choices produce them. For each suffix $y$ of positive attempt mass set $`a_{yi}=\Pr_Q[U=i,\mathrm{keep}\mid B=y]`$ and $`z_y=\sum_i a_{yi}`$. Each entry is at most $`\mu`$ by independence before selection. The retained suffix mass is $`Q(B=y)z_y/p`$. With zero contributions at vanishing denominators,

```math
 p\beta=\sum_y Q(B=y)\frac{\sum_i a_{yi}^2}{z_y}\le\mu.
```

Let $`\Delta=E+E'`$ be the error difference, and let $R$ be the second-coordinate prefix sum. The second-coordinate suffix cancels.

```math
 \Delta=R+R'+(c+V+U)^3+(c+V+U')^3.
```

Given the two prefixes with $`U\ne U'`$, this is a degree-two equation for $V$ with leading coefficient $`U+U'`$. At most two suffix sums give the same difference. On collision use the trivial $b$ bits instead. Therefore

```math
 H_P(V)\le I(B;A,A')+H(\Delta)+1+b\beta.
```

For a suffix and a coordinate, let $s$ be the conditional probability of an error bit. The conditional mismatch probability is $`2s(1-s)`$. Average over the suffix and a uniform coordinate. Concavity gives $`\mathbb E\mathrm{wt}(\Delta)/b\le2\delta(1-\delta)`$. Subadditivity and concavity of binary entropy give $`H(\Delta)\le b\,h_2(2\delta(1-\delta))`$. Setting $`\tau=p/b`$ makes $`b\beta\le1`$. Adding the prefix cost proves the noisy bound.

## Repeating only on collisions at zero error

When $`E=0`$ almost surely, choose $`\tau=p/2`$, so $`\beta\le1/2`$. In the redraw law let $`P'`$ be the distribution of the first completed word conditional on collision, omitting the term if there are none. Then $`p\beta P'\le pP\le Q`$. This new distribution can be more concentrated, and the next cut must use the smaller retained mass.

Splitting the entropy of $X$ by $C$ costs at most a bit. For the part with $`C=0`$ the weighted conditional prefix entropy is at most $`H_P(U)`$. Also, because $C$ is determined by the two prefixes,

```math
 (1-\beta) I(V;A,A'\mid C=0)\le I(V;A,A')\le2u.
```

Once those prefixes are known, $V$ costs at most one further bit on this part, by the degree-two equation with zero difference. With $`t=u+1`$ the resulting recursion is

```math
 H_P(X)\le \ell(32+17u)+\beta H_{P'}(X).
```

If there is no qualifying prefix the first term suffices. Iterate at the new retained law. The accumulated multiplier $`\lambda_j`$ of the term at depth $j$ is at most $`2^{-j}`$, starting with one. Its log cost is $`u+\log_2(1/\lambda_j)`$. The remaining entropy term is at most $`b\,2^{-j}`$. We have $`\sum_j\lambda_j\le2`$ and

```math
 \sum_j\lambda_j\log_2(1/\lambda_j)
 \le 1+\sum_{j\ge2}j2^{-j}=5/2,
```

using monotonicity up to $`1/4`$ for the tail. This proves the stated exact bound.

At constant retention the logarithmic order can be necessary. For $`2\le m\le2^b`$ choose distinct columns $`(x_i,x_i^3)`$, switch each on independently with probability $`1/m`$, and retain exactly one switch. This has probability at least $`1/e`$ and entropy $`\log_2 m`$. One block uniform on $`d\le2^b`$ distinct graph points similarly retains $`\log_2 d`$ bits without selection.

## Checks

The [finite checker](../experiments/testing_independent_small_blocks_against_a_noisy_cubic_output.py) enumerates 19 splits and 28,417 weighted double draws. It checks the atom estimate, collision and mismatch bounds, the two-root cap and the entropy charges. Probabilities and image tests are rational, entropy comparisons numerical.

* At widths 4, 6 and 8 the three-corner construction has 9, 27 and 108 different inputs. All have correct lowest bit. Requiring at most $`\lfloor b/3\rfloor`$ errors retains 7, 20 and 30. At width eight the automatic noisy cut takes four blocks and collides with probability $`1/15`$. At two blocks the collision probability is $`11/30`$, error rate $`19/120`$ and mismatch rate $`113/720`$.
* A five-block test has biased alternatives with identical input but different second coordinates, and a further randomized filter. Two blocks give collision probability about $0.3221$ and mutual information between suffix and prefix pair about $0.8713$ bits.
* Eight fair flags retain zero and the eight singleton words exactly. Retained mass $`9/256`$ leads to cut six and collision probability $`1/3`$. At mass $`3/256`$ the next cut is eight with collision probability $`5/21`$, then no cut qualifies.

[Lean](../lean/CubicBlockCollision.lean) checks the common-suffix inequality including zero denominators and the averaged mismatch inequality. The Fourier, coding and information arguments above remain written proofs. The result restricts these sources only and gives no general complexity-class implication.

```sh
python3 -B experiments/testing_independent_small_blocks_against_a_noisy_cubic_output.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/CubicBlockCollision.lean
```
