# Charging the attempt when a cubic answer can abort

[Joint question dependence](when-a-uniform-cubic-question-is-correlated-with-the-private-input.md) permits a uniform mask coupled to both private registers. Its price uses the same three outcomes before any normalization.

**Question.** Suppose the protocol can decide after seeing the question which answers to keep. Is the information cost of bias $`\beta`$ on a fraction $p$ of the attempts comparable to the price of an unconditional answer of bias $`p\beta`$?

For the ordinary cubic parity task, with no prior leakage and $`\log_2(1/(p\beta))=o(h)`$, the summed half-normalized receiver information with local abort is at least

```math
 \left(\frac{3\sqrt3}{4096}-o(1)\right)p\beta^2h^2 .
```

The coherent return with an independent shared trigger attains this order. Converting every reject to a fair sign first loses a factor $p$ in the lower bound. The estimate counts all attempts, even when some word and mask combinations never give an answer.

## The execution and what the verifier can use

Use the [late cubic question and charge](pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md#which-input-is-charged) with the following change. Initially there are $m$ independent fair flags with law $`\pi_0`$. The label $`x=x_0+\sum_i v_iw_i`$ in $`\mathbb F_{2^b}`$ has binary rank $h$. The verifier supplies a fresh uniform linear functional $a$ asking for $`S_a(w)=(-1)^{a(x^3)}`$. A protocol on the actual input can interact before the question, and after the question on the public schedule for that mask. Count all communication, including announcements, on the entire purified trajectory. Grouping sites at a cut $j$, charge

```math
 C_j=\tfrac12\mathbb E_a\sum_{\rm sends} I(M:R\mid B)
```

in bits. The receiver $B$ is the entire receiving side before delivery of $M$, and $R$ purifies the whole input. Keep local environments. Independent prior entanglement is free. More general initial densities are considered below.

Each site can give a sign or abort. Keep the product sign only if every site responds. More generally the output verifier has effects $`D_+,D_-`$ depending on the public mask, acting on the supplied outputs, with $`0\preceq D_++D_-\preceq I`$. They report a positive sign, a negative sign, or rejection by the complementary effect. The true comparison with $`S_a`$ is external. The verifier sees only the supplied outputs and public mask. Let $p$ be the total probability of a sign, $`\beta\gt0`$ its bias conditional on a sign. Thus the masses of correct and incorrect replies are $`p(1\pm\beta)/2`$. These are averages over **all** masks before conditioning.

At a fixed cut charge the signed verifier observable $`O_a=D_+-D_-`$ by

```math
 \kappa=\big(\mathbb E_a g_{rc}(O_a)^2\big)^{1/2}
```

in the [row and column norm](approximating-an-interactive-protocol-by-rotating-the-two-directions.md#statement). Since $`O_a`$ is Hermitian, either orientation gives this norm. Local sign or abort has $`\kappa\le1`$ because its signed observable is the product of local signed contractions. A joint acceptance rule need not satisfy this bound.

[Laplante, Lerays and Roland, v2, Definition 4 and Theorem 5](https://arxiv.org/pdf/1203.4155v2#page=8) compare entangled zero-message simulation with abort to communication volume at a common per-input efficiency. Their [Definition 10 and Lemma 19](https://arxiv.org/pdf/1203.4155v2#page=17) relax constant efficiency to a minimum over inputs for classical simulation. Here the minimum may be zero. We use an actual receiver charge and just two accepted masses. The [classical information comparison](https://arxiv.org/abs/1204.1505) via zero-communication protocols also does not identify the receiver information of these coherent records.

## Comparing two accepted signs

Let $`u,v`$ be the roots of the actual correct and incorrect masses. Let $`c,d`$ be the corresponding roots for an approximate, possibly subnormalized, operation. Assume

```math
 u^2+v^2=p,\qquad u^2-v^2=p\beta,\qquad
 c^2-d^2\le p\gamma,\qquad 0\le\gamma\le\beta\le1.
```

There is no condition that $`c^2+d^2=p`$. For $`q=\beta-\gamma`$ the following holds.

```math
 (u-c)^2+(v-d)^2
 \ge\frac p2\big(1-\sqrt{1-q^2}\big)
 \ge\frac{pq^2}{4}.
 \qquad (1)
```

Indeed for $`0\le t\lt1`$ add $`t(c^2-d^2-p\gamma)`$ to the left side. Completing the two squares gives a lower bound for the original expression of

```math
 p\left(\frac{t(\beta-t)}{1-t^2}-t\gamma\right)
 \ge p\frac{t(q-t)}{1-t^2}.
```

Take $`t=q/(1+\sqrt{1-q^2})`$ or its limit for $`q=1`$. For $`\gamma=0`$, setting $`c=d=(u+v)/2`$ attains the first inequality. [Lean](../lean/TwoAcceptedSigns.lean) checks `TwoAcceptedSigns.angular` and `quadratic`, including the endpoint and arbitrary comparison mass.

For each mask independently use the [two-direction approximation](approximating-an-interactive-protocol-by-rotating-the-two-directions.md) to get a contraction $`T_a`$ with both oriented norms at most $`B_L`$. Write $`m_L=4(\ln 2) A_{L,y}^2\tan(\pi y)/\pi`$ using that lemma's $`L\ge4`$ and $`0\lt y\lt1/2`$. The mean squared vector error on the true purification is at most $`m_L C_j`$. Use the same two output effects on the true and approximate vectors. Put the two square roots of the effects in separate summands, ordering them by the target sign on the untouched reference copy of the flags. This map is contractive since the effects sum to at most the identity. Use orthogonal summands for masks with their probability amplitudes. The reverse triangle inequality in the correct and incorrect summands gives

```math
 m_L C_j\ge (u-c)^2+(v-d)^2 .
```

Consequently if the approximating signed mass is at most $`p\gamma`$, then

```math
 C_j\ge \frac{p}{2m_L}\big(1-\sqrt{1-(\beta-\gamma)^2}\big)
 \ge\frac p{4m_L}(\beta-\gamma)^2.
 \qquad (2)
```

All new filtering loss is tested on the two amplitudes in (1), without ever normalizing the approximation.

## A verifier price on the original product input

Take $h$ independent columns in site order and a cut after the $j$-th one, $`1\le j\lt h`$, $`l=\min(j,h-j)`$. Put $`R_j=(l-1)/2`$. Let $`r_a`$ be the binary rank of the form $`a(uv(u+v))`$ across the two selected spans. As in the [ordered-mask comparison](pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md#a-finite-price-with-two-different-input-tests), the spans are disjoint and $`\mathbb E_a2^{-r_a}\le2^{-2R_j}`$.

For this product input the signed mass of the approximation is at most

```math
 B_L^2\mathbb E_a\big[g_{rc}(O_a)2^{-r_a/2}\big]
 \le B_L^2\kappa\,2^{-R_j}.
 \qquad (3)
```

To see this, factor $`T_a^* O_a T_a`$ on the entire input space. Left row and right column norms have product at most $`B_L^2 g_{rc}(O_a)`$ up to arbitrary slack. Insert the local flag bras and kets and condition on the unused flags. These contractions preserve the two bounds for a common factor index. Stacking left adjoints and right factors on the independent shared resource gives vectors of the corresponding bounded norms. The sign matrix on the remaining uniform flags, divided by the square root of its number of entries, has operator norm $`2^{-r_a/2}`$. Local offsets change only row and column signs. This proves the first inequality and Cauchy gives the second.

For any $`0\lt\gamma\lt\beta`$ apply (2) wherever (3) is at most $`p\gamma`$. In particular set $`D=o(h)`$ growing faster than $`1+\log_2(1/(p\beta))`$ and take

```math
 L=\frac{\ln2}{2}\big(R_j-\log_2\max(1,\kappa)-D\big),
 \qquad y=1/(\sqrt3 L)
```

on cuts with $`L\ge\sqrt h`$. Since $`B_L\le e^L`$, one can take any fixed positive fraction $`\gamma/\beta\lt1`$ eventually. For local abort $`\sum L=(\ln2/16+o(1))h^2`$ and $`Lm_L\to64\ln2/(3\sqrt3)`$. Sum (2) and then let the fraction decrease to zero. This proves the headline bound. For $`m=h`$ the [coherent return](information-received-after-a-late-cubic-parity-challenge.md#what-the-return-costs) on an independent, coherently shared trigger of probability $p$ has the same order. With $`t=(1-\sqrt{1-\beta^2})/2`$ its charge is at most $`p(h-1)(ht+H_2(t))/2`$, with the full volume of its scheduled wires still available. The trigger copies are retained at both ends throughout.

**Finite comparison.** Set $`h=4097`$, $`p=2^{-12}`$, $`\beta=2h/(1+h^2)`$, $`\gamma=\beta/2`$ and $`\kappa\le1`$. Use $`L=(\ln2)(l-51)/4`$ for $`l\ge111`$, giving (3) at most $`2^{-25}\lt p\gamma`$. The [finite bound](pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md#a-receiver-price-where-the-block-bound-gives-zero) at $`y=1/(2L)`$ gives $`m_L\le19(\ln2)/L`$. The rational price is at least

```math
 \frac{p\beta^2}{1216}\sum_{l\ge111}(l-51)
 =\frac{1760906901963}{9232383635229900800}
 \gt1.9073\cdot10^{-7}
```

bits per attempt. The same quadratic calculation at unconditional bias $`p\beta`$ certifies only $`4.6565\cdot10^{-11}`$ bits with these bandwidths. The coherent upper is below $`0.000123`$ bits.

## Prior selection and memory

The input itself may already have been selected from the product distribution. Use $`\mu\le2^s\pi_0`$, with joint quantum advice of Holevo information $`\chi=I(W:E)`$ on this input, supplied independently of the subsequent mask. Now $p$ denotes the probability of reporting a sign **after** this initial selection. Charge all inherited work to $E$. For the contraction fitted to this true input, the [two-law comparison](pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md#a-finite-price-with-two-different-input-tests) gives the second-moment bound

```math
 \epsilon=2^s B_L^4\kappa^2\,2^{-R_j}
```

on the memory made independent of the flags. Indeed the two ordered masks contribute factors $`g_{rc}(O_a)g_{rc}(O_{a'})`$. Cauchy gives the root second moment $`\kappa^2`$ for their product by independence, and the factor $`2^{-R_j}`$ for the normalized sign norm at $`a+a'`$. Positivity of the averaged square is used before expanding the two masks.

The [spectral measurement bound (3)](when-a-public-question-forces-traffic-across-the-entire-line.md#a-sharp-scalar-inference) therefore permits (2) when

```math
 z=p\gamma-\sqrt{\epsilon}\gt0,\qquad
 z\big(\log_2(1/\epsilon)-\log_2(e/z)\big)\gt\chi .
```

For example if $`s+\log_2(1/(p\beta))+\max_j\log_2\max(1,\kappa_j)=o(h)`$ and $`\chi=o(p\beta h)`$, take $`D=o(h)`$ dominating those costs and $`\chi/(p\beta)`$, then $`L=(\ln2)(R_j-D)/4`$ on the same range of large bandwidths. The summed lower bound has coefficient $`3\sqrt3/8192`$ in place of $`3\sqrt3/4096`$. This allowance for advance information has the right order. On a uniform label of rank $h$, disclose the label to the first site with probability $`p\beta`$. Always answer correctly on disclosure. On erasure answer a fair sign with probability $`(p-p\beta)/(1-p\beta)`$, otherwise abort. The all-disclosure case is immediate. Other sites give constant positive replies. This needs no late traffic and has $`\chi=p\beta h`$.

## When a measured announcement can be used

Suppose a single shared classical success flag is created before the fresh question by the actual protocol. Count every earlier message, including the announcement. If each side keeps an orthogonal copy throughout the continuation at a cut, tracing the remaining sending side deletes cross terms between the two branches. The receiver's copy makes the conditional mutual information at delivery exactly the weighted sum of the two conditional costs. On a silent reject branch the message is fixed. Projection onto success gives the full pure trajectory for the accepted charge, including all work records and the original reference. Thus the full price is the earlier price plus $p$ times the conditional continuation price. This also describes a measured announcement with the same records. If a record is kept only on one side, this equality can fail. Independent restarts until a sign use $`1/p`$ attempts in expectation. The per-attempt bound includes failed ones.

The [replay](../experiments/counting_the_receiver_price_of_every_cubic_attempt.py) uses the original three flag positions and all eight masks. For each of two cuts it evaluates the traveling message on the outward and return passes with the full reference. In a three-site implementation the middle site appends its bit to a nonblank prefix on the outward pass and removes it on the return. The first site prepares the flag and optionally sends a copy to the last site. When flagged it uses coin probability $`t=1/10`$ for the actual prefix, otherwise the traveling register is blank. The last site phases a nonblank message and returns it. The first site clears the message and reads the coin in the sign basis on success.

| Success law | Total rate | Announcement cost | Full cost with announcement | Private coherent flag |
|---|---:|---:|---:|---:|
| Independent | $`1/64`$ | $`0`$ | $`0.00936339`$ | $`0.01531928`$ |
| First-bit rates $`1/4,3/4`$ | $`1/2`$ | $`0.18872188`$ | $`0.46947825`$ | $`0.32706141`$ |
| First-bit and mask-dependent | $`13/128`$ | $`0.08068490`$ | $`0.12435550`$ | $`0.07472158`$ |

All three give $`\beta=0.6`$. For the last row the rates on the two first-bit values are $`0,1/4`$ at even mask parity and $`1/32,1/8`$ otherwise. Announcement plus the weighted conditional costs agrees with the full calculation on every announced run. Deleting the active coin component as a comparison contraction gives zero signed mass, total accepted mass $`p(1-t)`$, and squared error $`pt`$, attaining (1). The code also checks $`14739`$ scalar configurations.

In a separate test mask parity changes both the rates and the reported signs. The two classes have rates $`1/8,1/32`$ and conditional biases $`0.6,-0.6`$. Averaging their biases would give zero. The actual rate is $`5/64`$, the accepted error mass is $`1/40`$, and $`\beta=0.36`$. With a true trigger of probability $`1/64`$, letting the detector report a fair sign on the otherwise rejected branch with probability $q$ gives $`p=(1+63q)/64`$, $`p\beta=0.6/64`$, and unchanged receiver cost. The four replayed false detection rates $`0,1/63,1/7,1`$ change $`p\beta^2`$ by a factor of $`64`$.

## What an unrestricted verifier could hide

If each site emits its own flag and a constant answer, a global verifier can choose exactly those trials on which the correct sign is positive. No interaction is needed. Take odd $`h=b=m`$ with the standard basis. Cubing permutes the field. Every nonzero mask then gives a balanced sign, so this verifier achieves $`p=(1+2^{-h})/2`$, $`\beta=1`$.

Its signed effect is the diagonal indicator $`(1+S_a)/2`$. The norm of the full diagonal sign equals $`2^{r_a/2}`$. The lower bound follows by pairing with the same sign as in (3). For the upper bound classify rows up to sign, one type per coset of the left kernel, then use signed unit vectors for the row labels and the corresponding $`2^{r_a}`$ signs per column. These are diagonal operator factors. Pairing the indicator with the sign gives a lower bound $`2^{r_a/2}/2`$ since the kept fraction is at least half. The triangle inequality gives the upper bound $`(1+2^{r_a/2})/2`$. Jensen and the rank bound above yield

```math
 2^{l-3}\le\kappa^2\le (1+2^{l/2})^2/4 .
```

Thus the logarithmic verifier cost $`l/2+O(1)`$ is precisely where the product-input estimate can lose its force. The replay computes the pairing and row decomposition on every mask at widths $`3,5,7,9`$. Even with a local verifier, allowing the exponentially rare event $`a=0`$ alone would give a perfect answer for free. The subexponential reciprocal success assumption excludes that case. The results concern a specified interaction and a stated output verifier, with no computational implementation of the approximations and no complexity-class conclusion.
