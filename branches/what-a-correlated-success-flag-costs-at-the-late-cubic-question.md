# What a correlated success flag costs at the late cubic question

The [receiver information lower bound](information-received-after-a-late-cubic-parity-challenge.md) survives conditioning the input on an arbitrary earlier event. The order stays quadratic in both bias and input rank when the logarithms of the inverse bias and inverse success probability are small compared with rank. It matters that the question is fresh and that joint advice about the flags is priced. At the same bias, a rare early record can remove all later communication.

## Retained inputs and actual sends

Start with $m$ independent uniform bits $`W_i`$, one at each ordered site. The public affine value is $`x=x_0+\sum_i v_i W_i`$ in $`K=\mathbb F_{2^b}`$. Write $h$ for the binary rank of the columns. The success flag is drawn with any probability $`f(W)\in[0,1]`$ of mean $`p\gt0`$. On success the flags therefore have joint law $`\mu=f\pi/p`$, where $`\pi`$ denotes their original product law. The sites know success. The verifier then broadcasts an independent uniform binary linear functional $a$ on $K$. All answer bits count. Write $`\beta\gt0`$ for the expected product of their signs times $`(-1)^{a(x^3)}`$ on retained inputs.

Use the [same transmission model](information-received-after-a-late-cubic-parity-challenge.md#which-information-is-charged). Allow arbitrary prior shared entanglement independent of the inputs, local preprocessing on each site's own flags and a finite schedule given the question. Signals, including private changes of route, use that schedule. Keep the local environments of operations. Start each cut calculation with a purification of the **retained** flag density and let $R$ denote its inaccessible reference. Charge half the conditional mutual information of each crossing message with $R$, conditioned on the receiver's entire prior memory on its side. Sum over sends and all cuts, then average over questions to obtain $C$ bits. This counts a distant send once per cut. It gives no free copies of other sites' data.

Choose $h$ independent columns in the given order. Cut after each selected column except the last. For $`1\le j\lt h`$ set

```math
 l_j=\min(j,h-j),\qquad
 A_j=2^{-l_j}+2^{(1-h+l_j)/2}.
```

With $`y_+=\max(y,0)`$, the result is

```math
 C\ge
 \frac{\beta^2}{8}\sum_{j=1}^{h-1}
 \left(\log_2\frac{p\,\beta^4}{4e A_j}\right)_+ .
 \qquad (1)
```

In particular $`C\ge(5/192-o(1))\beta^2 h^2`$ for $`\log(1/(p\beta))=o(h)`$. This covers inverse-polynomial retention and bias at superlogarithmic rank. Indeed $`-\log_2 A_j`$ differs by a bounded amount from $`\min(l_j,(h-l_j)/2)`$. The sum of the latter is $`5h^2/24+O(h)`$, by splitting at one third and using symmetry. For independent flags the preceding argument using rank directly gives the stronger leading constant $`1/32`$.

## A conditional matrix at one cut

Take any cut. Denote the raw flags on the two sides by $`u,v`$, ranging over $`M,N`$ words respectively. Denote their field sums by $`L(u),D(v)`$, with ranks $`d_L,d_D`$. These maps may have repeated values and overlapping images. Set $`S_a(u,v)=(-1)^{a(x^3)}`$. Write $`\nu_v`$ for the right marginal of the retained law and $`c_{uv}=\mu(u,v)/\nu_v`$, taking zero on empty columns. Use

```math
 K_a(u,u')=\sum_v \nu_v c_{uv}c_{u'v} S_a(u,v)S_a(u',v),
 \qquad B_a=\sum_{u,u'} |K_a(u,u')|.
 \qquad (2)
```

This is a bound on **squared** bias. For vectors $`X_u,Y_v`$ of norm at most one, Cauchy–Schwarz gives

```math
 \left|\sum_{u,v}\mu(u,v)S_a(u,v)\langle X_u,Y_v\rangle\right|^2
 \le\sum_v \nu_v\left\|\sum_u c_{uv}S_a(u,v)X_u\right\|^2
 \le B_a.
```

The expression $`B_a`$ lies in $`(0,1]`$ by its diagonal and triangle inequality. It multiplies exactly under tensor products of the laws and sign tables. A copy with sign table identically one contributes one even if its input halves are correlated. Compare the established [Cleve, Slofstra, Unger and Upadhyay v2, Theorems 1 and 4](https://arxiv.org/pdf/quant-ph/0608146v2#page=4) on optimal entangled XOR bias and its vector representation. We need only this explicit upper bound, because we can estimate its average over questions.

We claim

```math
 \mathbb E_a B_a
 \le \frac{2^{-d_L}+2^{(1-d_D)/2}}p .
 \qquad (3)
```

For equal left totals, bound the signs by one. For fixed $`v,u'`$, at most $`M2^{-d_L}`$ choices of $u$ qualify, and each $`\nu_v c_{uv}\le 1/(pMN)`$. Sum against $`c_{u'v}`$ and then over $v$ to get $`2^{-d_L}/p`$.

For a pair with unequal totals let $`z_a(v)=S_a(u,v)S_a(u',v)`$ and $`\delta=L(u)+L(u')\ne0`$. The average of $`z_a(v)z_a(t)`$ is the indicator that

```math
 \delta\, (D(v)+D(t))\, (\delta+D(v)+D(t))=0 .
```

This follows by expanding the four cubes and averaging the binary character. Each row of the resulting symmetric matrix has at most $`2N2^{-d_D}`$ ones. Thus the mean square of the signed sum with coefficients $`x_v=\nu_v c_{uv}c_{u'v}`$ is at most $`2N2^{-d_D}\sum_v x_v^2`$, by pairing the two orders and using $`2x_vx_t\le x_v^2+x_t^2`$.

The key normalization is

```math
 \sum_{u,u'}(\nu_v c_{uv}c_{u'v})^2
 =\left(\sum_u \mu(u,v)c_{uv}\right)^2
 \le (pMN)^{-2}.
```

It works even with arbitrarily small positive column masses. Cauchy–Schwarz over all $`M^2`$ ordered pairs and the uniform question gives

```math
 \left(\mathbb E_a \sum_{L(u)\ne L(u')}|K_a(u,u')|\right)^2
 \le M^2(2N2^{-d_D})N(pMN)^{-2}.
```

This proves (3). [SelectedCubicRowPairs.schur, column and offDiagonal](../lean/SelectedCubicRowPairs.lean) check these last three inequalities with an explicit Gram row bound and an explicit joint atom cap, including empty columns. The character calculation and the application to the channel remain mathematical arguments. At selected cut $j$, choose the orientation with at least $`l_j`$ basis columns on the left and $`h-l_j`$ on the right. Extra columns stay in the law. The right side of (3) is at most $`A_j/p`$.

## From the conditional matrix to information

Fix the cut and question. Let $`\alpha_a`$ be the signed correlation and $`C_a`$ the information at this cut. With $`H_2`$ binary entropy, the [joint score proof](information-received-after-a-late-cubic-parity-challenge.md#a-cut-of-binary-rank) gives

```math
 2C_a\ \ge\ \frac{\alpha_a^2}{4}\log_2(1/B_a)-H_2(\alpha_a^2/4).
 \qquad (4)
```

Here is the change needed in that proof. Use [Touchette v1, equation (3.21), Definition 8 and Theorem 2](https://arxiv.org/pdf/1404.3733v1#page=11) on independent copies of the whole retained input pair. The two answer bits are the two local exclusive-ors. Simulation gives arbitrary fixed marginal accuracy including the reference of each copy, at amortized transmission arbitrarily close from above to $`C_a`$. Measuring the references gives the actual joint input law within each copy. No conditioning on an additional success in the simulator is allowed.

For $n$ copies let $F$ be the density of the simulator's correctness signs relative to uniform signs. For a subset $J$ the coefficient $`\widehat F(J)`$ tests the answer product on those copies. The [stacked path vectors](information-received-after-a-late-cubic-parity-challenge.md#a-cut-of-binary-rank) have norm at most $`2^{q/2}`$ on either side for a simulator sending $q$ qubits. Their pointwise construction is independent of the input distribution. Equation (2) on the tensor product therefore gives

```math
 |\widehat F(J)|\le 2^q B_a^{|J|/2}.
```

One can equivalently fix the idle input pairs jointly and average them under their original retained law. Replacing each by the product of its marginals can change the protocol's answers. Keeping the actual pairs charges the extra normalization only on selected copies.

The rest uses precisely the [signed density estimate](../lean/LateParityJointScore.lean) with rank replaced by $`\log_2(1/B_a)`$. In detail, a violation of (4) would give $`\theta`$ strictly between zero and $`\alpha_a^2/4`$ with $`\theta\log_2(1/B_a)-H_2(\theta)\gt2q/n`$ by a fixed margin. The squared Fourier tail above $`\theta n`$ then decays exponentially by the binomial bound. [O'Donnell, Theorem 9.22](https://arxiv.org/pdf/2105.10386v1#page=262) and the mean score estimate give squared average bias at most $`4\theta+o(1)`$, contradicting sufficiently accurate marginal simulation. This retains the original simulation accuracy on the entire law even when the correctness signs are dependent.

Set $`s=\mathbb E_a\alpha_a^2\ge\beta^2`$. Jensen with weights $`\alpha_a^2/s`$ gives

```math
 \mathbb E_a[\alpha_a^2\log_2(1/B_a)]
 \ge s\log_2\frac{s}{\mathbb E_a[\alpha_a^2 B_a]}
 \ge s\log_2\frac{sp}{A_j}.
```

Average (4) and use $`\mathbb E_a H_2(\alpha_a^2/4)\le H_2(s/4)\le(s/4)\log_2(4e/s)`$. The positive part of the resulting bound is increasing in $s$. Substituting $`\beta^2`$ and summing proves (1).

## A classical record supplied in advance

Suppose a classical label $T$ is correlated with the retained flags but drawn before the fresh question. It may specify shared advice and arbitrary prior resources that are input-independent once $T$ is fixed. Let $`I=I(W:T\mid\mathrm{success})`$ denote its mutual information in bits on the retained law. Either charge the conditional protocol given $T$, averaged over labels, or use the actual information of a common protocol with the entire classical input, including the labels, purified. In the latter case conditional costs are lower bounds on average by [Touchette v1, Lemma 6](https://arxiv.org/pdf/1404.3733v1#page=24), concavity in the input density for a fixed protocol. This also permits private classical labels lumped into $T$ for the analysis. States of initially supplied quantum systems that still depend jointly on the flags after fixing $T$ are outside this claim.

For any $`\tau\gt\log_2 e`$, set

```math
 \eta=\left(\beta-\frac{I}{\tau-\log_2 e}\right)_+ .
```

Then (1) holds with $`\beta`$ replaced by $`\eta`$ and $p$ replaced by $`p\,2^{-\tau}`$, taking zero when $`\eta=0`$.

Indeed let $P$ be the joint law of flags and label, $Q$ the product of its marginals. Put the pairs with $`P\gt2^\tau Q`$ in a bad event of mass $`b_0`$ under $P$. Binary data processing gives $`I\ge b_0\tau+(1-b_0)\log_2(1-b_0)\ge b_0(\tau-\log_2 e)`$. For label $t$ let $`g_t`$ be the conditional good probability. Ignore terms of zero good probability. The flags conditional on the label and good event have density at most $`2^\tau/(p g_t)`$ relative to their initial uniform law. All that (3) needed from selection was this density cap. Lemma 6 allows at least $`g_t`$ times the cost on this sublaw. Neither party has to recognize the good event.

If $`\beta_t`$ is the signed bias there, then $`\mathbb E_t[g_t\beta_t]\ge\beta-b_0`$. For each cut and label put $`z_t=g_t^2\beta_t^2`$. In the bound multiplied by $`g_t`$ the prefactor uses $`g_t\beta_t^2\ge z_t`$, and the logarithm uses $`g_t\beta_t^4\ge z_t^2`$. The function $`z\mapsto z(\log_2(k z^2))_+`$ extended by zero at zero is increasing and convex for any $`k\gt0`$. Jensen and $`\mathbb E z_t\ge\eta^2`$ give the claim. In particular $`I=o(\beta h)`$ preserves the leading estimate when $`\log(1/(p\beta))=o(h)`$, by choosing $`\tau=o(h)`$ sufficiently large.

This last scale is necessary up to constants. On any basis, send the full field cube as early advice with probability $`\beta`$, otherwise an erasure, independently of the input. With the cube the recipient answers exactly. With an erasure it gives a fair reply. The other parties answer zero. This costs at most $`\beta h`$ bits of mutual information on a retained support of size at most $`2^h`$, with zero charge after the question. It does not give a free physical method of acquiring the advice.

## Attempt cost and controls

For independent attempts that announce success, continue only on success. The retained bound $C$ then charges $`pC`$ in average late information per attempt. Equivalently there are $`(1-p)/p`$ rejected attempts in expectation before the single retained draw. If a fixed schedule pads rejected sends with vacuum and includes the announcement and flags in the purified input, concavity gives the same lower bound per attempt. The cost of generating and announcing the flag, any preselection communication and storage of advice must be accounted for separately. The analysis supplies none of them.

The [test program](../experiments/conditional_row_estimates_for_late_cubic_questions.py) gives the following distinctions.

* On nine basis flags at the fourth cut, retain the positive sign for question $`2`$. This keeps half the inputs. That particular question has binary rank four but is answered perfectly by zero. Substituting its rank directly into the old inequality would require positive cost. Under fresh questions the same all-zero replies have mean squared correlation $`1/256`$. The mean of (2) is $`0.356038`$, below the bound $`0.625`$. An empty column and a column of weight $`2^{-140}`$ also pass.
* Keeping exactly the pairs for which $`u=0`$ and $`v=0`$ agree as predicates leaves mass $`0.91015625`$. The matrix with entries $`\mu(u,v)S_a(u,v)/\sqrt{\mu_U(u)\mu_V(v)}`$ has norm one for every question due to its isolated entry. Its norm cannot exceed one by Cauchy–Schwarz. The mean of (2) is only $`0.126878`$. Repeated raw flags, overlapping spans and $`1024`$ tensor comparisons with all right responses optimized also pass.
* Allowing selection **after** the question, retain just the positive sign for each nonzero question and toss a fair coin for the zero question. The cube permutes this field, so every question keeps exactly half. The retained question marginal is still uniform yet zero replies are always exact. Independence from the selection is essential.
* At rank $`4097`$ on a basis, require equality in twelve disjoint pairs of flags. This keeps mass $`1/4096`$. Take $`\beta=2h/(1+h^2)`$. Using an integer fee $`63`$ against $`\lfloor\min(l_j,(h-l_j)/2)\rfloor`$ gives more than $`0.0965861`$ bits per success, or $`0.00002358`$ per attempt. The [coherent return](information-received-after-a-late-cubic-parity-challenge.md#what-the-return-costs) with activation $`1/(1+h^2)`$ still answers at exactly this bias for every flag word. The marginal wire entropy and hence half conditional information per send are at most $`H_2(t)+tj`$ at activation $t$ on prefix $j$. A sharper bound on both directions together, **after halving**, is $`tj+H_2(t)/2`$. Indeed the unhalved sum of entropies uses $`t H(U\mid V)`$ on the outward path and adds at most $`H_2(t)`$ to this on return, where $`U,V`$ are the two input halves. The message and right half have entropy $`H(V)+H_2(t)+tH(U\mid V)`$. The left half with message has entropy $`H(U)`$ outward and gains at most $`H_2(t)`$ on return because the phase can depend on the suffix. This gives at most $`0.5029823`$ bits per success. The independent check by the reviewer on ticket `challenging-the-conditional-information-bound-with-selective-filters` identified the conditional entropy term. Rare advice instead costs $`\beta(h-12)`$, about $`1.994142`$ bits, because cubing is injective at this odd width. These are bounds at large width. The small advice calculation checks every question directly at nine bits.

The scripts and Lean statements test an information inequality for a specific distributed verifier. There is no requirement that an algorithm for an unrestricted decision problem expose these registers or pay this distributed cost.
