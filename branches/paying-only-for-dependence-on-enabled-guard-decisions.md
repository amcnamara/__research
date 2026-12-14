# Paying only for dependence on enabled guard decisions

Let $X$ have **any law on legal physical words** of $m$ ordered binary flags. A flag $`X_i`$ can be zero or its affine permission $`g_i(X_{\gt i})`$. Generation proceeds in reverse order. The decoder is affine. Its label $Y$ always belongs to the graph $`S_b=\{(u,u^3):u\in\mathbb F_{2^b}\}`$. This may already be a conditional law after acceptance. All logs are binary.

Write $`e_i=\Pr[g_i=1]`$ and $`r_i=\Pr[X_i=1\mid g_i=1]`$. Take $`r_i=0`$ when never enabled. Charge only

```math
 K=\sum_i e_i I(X_i;X_{\gt i}\mid g_i=1)
  =\sum_i e_i h_2(r_i)-H(X), \qquad (1)
```

where $`h_2`$ denotes binary entropy. The equality is the chain rule, since a disabled flag has no residual uncertainty. A fixed individual bias, even a deterministic choice, is free.

For polynomially bounded $m$ and $`\liminf H(Y)/b\ge\alpha\gt0`$ one has

```math
 \liminf\frac{mK}{b^2\max\{2,\ \log(b/(1+K))/\log\log b\}}\ \ge\ \frac{\alpha^2}{8}. \qquad (2)
```

In particular a subpolynomial charge retains the coefficient in the [fair success bound](resampling-only-successful-tapes-on-the-cubic-graph.md). At the other extreme a linear charge permits a linear size. For odd $b$ take $`2b`$ free flags, draw $u$ uniformly, and deterministically return $`u^3`$ on the remaining flags. Cubing permutes the field since three is coprime to $`2^b-1`$. Each output coordinate is fair and $`K=b`$. This is an output distribution problem. Finding one witness remains trivial.

## Why the cost is physical

For any product of independent Bernoulli controls, the probability of a legal word is the product of the indicated bit probabilities **only at enabled positions**. Hence (1) is also the least relative entropy from the physical law to an independently driven law. The excess at other proposed biases $`s_i`$ is exactly $`\sum_i e_i\,\mathrm{KL}(\mathrm{Bern}(r_i)\Vert\mathrm{Bern}(s_i))`$ by expansion. Infinite costs on incompatible supports are allowed.

Fill each disabled position independently at the fitted rate $`r_i`$ to obtain a control law $Q$. Its individual control probabilities are precisely $`r_i`$. Relative to their product $P$, the tape likelihood ratio is constant on the lifts of each word, because the two conditional fillings agree. Thus $`\mathrm{KL}(Q\Vert P)=K`$. This is [total correlation in the usual convention, Austin, equation 26](https://arxiv.org/pdf/1809.10272). A fixed disabled fill can count dependence that never affected a decision.

For a physical source before filtering with dependence $`K_0`$ and an acceptance event of probability $`p\gt0`$, the resulting $K$ satisfies

```math
 pK\le K_0+h_2(p). \qquad (3)
```

Use the pre-filter fitted law as reference for both conditional laws. The weighted average of their relative entropies is $`K_0+I(X;\text{acceptance})`$ by the chain rule. Keep the accepting term and refit. For **independent** controls the sharper $`K\le\log(1/p)`$ follows pointwise since conditioning raises any word's probability by at most a factor $`1/p`$. Thus (2) applies with arbitrary individual biases at the same postselection prices as for fair controls. For example inverse-polynomial acceptance still needs $`\Omega(b^2/\log\log b)`$ flags. In using that implication, the numerator decreases and the denominator increases when replacing a cost bound by a smaller actual cost.

## Three parts of the transfer

**The sweep.** For any tape law $R$ carried on successful words, the [conditional redraw](resampling-only-successful-tapes-on-the-cubic-graph.md#a-sweep-with-the-right-marginals) on $q$ consecutive blocks again preserves the law. It is a proof coupling. Its endpoint mutual information is the dual total correlation of the blocks and satisfies

```math
 I(A;B)=H(R)-\sum_i H_R(Z_i\mid Z_{-i})
     \le(q-1)\mathrm{KL}(R\Vert P). \qquad (4)
```

Here $`Z_i`$ denotes the **block** of controls. Write the cross entropy against the product $P$ as a sum of block cross entropies. The entropy of all other blocks is bounded by their cross entropy. Substitute those bounds into $`H_R(Z_i\mid Z_{-i})=H(R)-H_R(Z_{-i})`$ to get (4). No uniformity assumption is needed.

For $`R=Q`$ and block length at most $L$, counting every nonzero block difference as in the earlier sweep gives

```math
 H(Y)\le(q-1)K+\log(1+q(2^L-1)).
```

Take $`L=\lfloor\alpha b/2\rfloor`$ and $`q=\lceil m/L\rceil`$. Since $m$ is polynomial, this proves $`\liminf mK/b^2\ge\alpha^2/4`$.

**The product cut.** To gain the logarithmic factor, first reorient the fitted product by complementing every control of probability above one half. At these positions replace the physical bit by $`X_i+g_i`$. This is an invertible triangular affine substitution. Express each original guard and the decoder in the new flags. The new flags still have the same ordered form and the new product probabilities of one are at most one half. Apply the same relabeling to $Q$, preserving its likelihood ratios.

The [greedy setting argument](how-many-ordered-flags-can-spread-mass-over-the-cubic-graph.md#what-to-freeze-and-when-to-stop) now works under $P$ with just one change. On an injective slice of rank $r$ cut the prefix at its first $j$ physical ones, counting from the beginning of the written order. **Enabled positions alone do not suffice.** Fix a cut and the suffix. Each prescribed prefix with $j$ ones costs at most $`2^{-j}`$ because those enabled controls must all be one. For successes outside the [old small list](fair-control-mass-on-a-cubic-ordered-image.md#a-list-outside-a-small-loss), there is at most one such prefix. Distinct outputs at that cut differ by at most $`2j`$ columns and would both be listed, while equal outputs force identical flags by injectivity. Fewer than $j$ ones in the whole word also ensures listing. This proves the old loss $`r2^{-j}`$ outside the list. A listed label attained at weight at least $t$ costs at most $`2^{-t}`$ by the same reasoning. All frozen-control restrictions and residual-tape cylinders have the original product weights on remaining controls. Thus we may use the earlier sparse physical settings count with these thresholds, even for biases approaching zero.

**Truncating the actual law.** Put $`T=\log(b/(1+K))`$. It suffices to handle subsequences with $`T\gt2\log\log b`$ since the raw bound covers the other cases. Fix $`0\lt\eta\lt1`$ and set $`s=(1+K)2^{\eta T}`$. Remove the tapes where $`Q/P\gt2^s`$. Write $u$ for the retained mass and $R$ for the normalized remaining law. For large $b$, $`s\ge b^\eta`$ and $`s\gt K`$, so $`u\gt0`$. Directly expanding the retained divergence gives

```math
 u\,\mathrm{KL}(R\Vert P)\le K-(1-u)s-u\log u
   \le K-(1-u)(s-\log e), \qquad (5)
```

where $e$ is the base of natural logarithms. In particular $`u=1-o(1)`$ and the weighted divergence is at most $K$. This handles an average information budget without assuming a worst-case likelihood promise.

## The varying block threshold

Choose $`0\lt\theta\lt\alpha/2`$ and $`0\lt\lambda\lt(1-\eta)\theta`$. Use consecutive blocks of length

```math
 L=\left\lfloor\lambda bT/\log\log b\right\rfloor
```

and a possibly shorter last block. In the [setting budget](how-many-ordered-flags-can-spread-mass-over-the-cubic-graph.md#cost-of-all-earlier-settings) use initial threshold $`J=\lceil 2s\rceil`$ and stop at residual rank below $`2\theta b`$. Each of at most $`L/(2\theta b)`$ passes multiplies the threshold by $`1+4U^2`$ with $`U=1+\lceil\log(2b+1)\rceil`$. The log of the final threshold is at most

```math
 \log b-\left(1-\eta-\lambda/\theta-o(1)\right)T+O(1).
```

Consequently the number of setting bits is $`o(b)`$ even when $T$ grows much more slowly than $`\log b`$. The exceptional graph-hit probability per block under $P$ is at most $`2m\,2^{-J}`$. The same set of sparse contributions and a common residual span work for all suffix constants at a fixed frozen prefix, exactly as in the [block-difference proof](resampling-only-successful-tapes-on-the-cubic-graph.md#paying-less-than-a-full-block).

Sweep the **trimmed** tape law $R$. Each of the two endpoints at each block has this marginal and its density relative to $P$ is bounded by $`2^s/u`$. The probability of any exceptional endpoint is therefore at most $`4qm\,2^{s-J}/u=o(1)`$. For fixed final template all remaining paths start on a common list of at most $`1+q2^{2\theta b+o(b)}`$ labels, by cancellation of the shared suffix and uniqueness of nonzero graph differences. Restoring the trimmed-away mass costs at most one indicator bit and $`(1-u)b`$ label bits. Equations (4) and (5) now give

```math
 H(Y)\le(q-1)K+2\theta b+o(b).
```

Use $`q-1\le m/L`$, set $`\theta=\alpha/4`$, let $`\lambda`$ increase to $`(1-\eta)\theta`$ and then let $`\eta`$ decrease to zero. This proves (2).

## Checks on the actual physical laws

[The signed checker](../experiments/fitting_independent_choices_on_enabled_physical_flags.py), `eb3b35462`, uses an odd field width and a common mode of probability $`1-\rho`$. In that mode a single enabled choice of bias $`31/32`$ outputs one of two graph points. In the rare mode it is disabled and the $`2b`$ graph coordinates are enabled, carrying the uniform graph law. The fitted product uses fair choices on those coordinates. The physical likelihood ratio there is $`2^b`$ and the dependence is $`\rho b`$. For $`\rho=1/16`$ it is 0.4375 bits at width seven, versus about 2.626 bits if disabled controls are filled with zeros. The independent product hits the graph with probability $`1921/2048`$ and refitting that conditional law gives $`7/1921`$ bits. On the original adaptive law, keeping only the rare mode gives seven bits of dependence at four bits of selection cost, exposing the missing hypothesis of the product-only bound. Widths three and five and the rarer seven-bit mode $`\rho=1/128`$ also passed.

Taking the likelihood cutoff too early can underpay the normalization in (5). Two free controls with probabilities $`(69,11,11,9)/100`$ on the four words have fitted one-probabilities $`1/5`$ each. Decode the first bit along a single graph difference from zero. Trimming ratios above two removes just the joint one. Weighted divergence then **increases** from about 0.06125 to 0.07977 bits. The sign is the integer inequality $`100^{91}4^9\gt91^{91}9^9`$.

All 56 further seven-bit laws check the exact physical lift and tape marginals. Of these, 53 change orientation, 48 lose mass at ratio two and five would overspend the original divergence. At ratio four, 29 lose mass and every weighted Gibbs comparison passes. The checker prices 5,996 conditioned prefixes and verifies the relabeled gates on every tape of positive fitted mass. Finite probabilities are rational, and real entropy comparisons use numerical tolerances. The signed archive passed both earlier sweep and rank suites.

[Lean](../lean/ReorientedGuardOdds.lean), `59a13d448`, checks `changeControl` without axioms, and `charge` and `prefixCharge` for rational control weights with `propext` and `Quot.sound`. Clean Lean 4.19.0 with `--trust=0 -DwarningAsError=true` passed. The KL, real-exponent and asymptotic arguments remain outside those declarations.
