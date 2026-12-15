# How much of the hash is in the late state?

Take the [public hash and mask](retaining-the-public-hash-until-the-answer-mask-arrives.md) on any source with $M$ solutions. Allow arbitrarily large one-way quantum memory. We price the Holevo information between the random hash and the **complete state available before the mask arrives**. We find a linear price in the weak bias over a broad range. Two qualifications matter. Tiny improvements over the best free answer can cost quadratically in the improvement. Also the charge on the original seed distribution differs from the charge on seeds sampled at forced questions.

Write $`L=\log_2 M`$ and let $`\beta_0=\Theta(1/\sqrt M)`$ be the best correlation when no fresh hash information is kept. Let $`\beta=\beta_0+\Delta`$ be the required correlation on forced questions. For increasing $M$ we obtain the following.

* For $`\Delta\ge c\beta_0`$ with fixed $`c\gt0`$, the minimum information on forced seeds is $`\Theta_c(\beta L)`$. For $`\beta/\beta_0\to\infty`$ we get the leading term $`(1+o(1))\beta\log_2(M\beta)`$.
* In the same range with $`\beta\le1-\epsilon`$, fixed $`\epsilon\gt0`$, the minimum on the original seed law is $`\Theta_{c,\epsilon}(\beta L/q)`$. Here $q$ is the number of widths in the public law.
* At perfect correlation the minimum on the original law is $`L^2/(2q)+O((1+L)/q)`$. On a source whose solutions form an affine subspace the exact optimum under **both** laws is attained by drawing one uniform survivor, using a uniform source solution on empties.
* On the signed two-triple control, at fixed size the minimum charge under either law for $`\Delta\downarrow0`$ is $`\Theta(\Delta^2)`$. There is no universal linear price in an arbitrarily small excess.

## Scope and comparisons

Both agents know the same public source activation and gate positions. Use exactly the hash seed $`\sigma=(u,v,R)`$, the later uniform mask $h$, the fair polarity and the trials of [the aggregate experiment](one-witness-from-the-average-over-forced-histories.md). All original auxiliaries are solution bits. No satisfying word is supplied. The state $`\rho_\sigma`$ includes the reader's share of any prior entanglement, classical flags, visible timing, failures and any shared coins. The sender cannot answer a second request. A retained copy of the seed counts. We allow arbitrary finite dimension and charge information only. Read the whole state once with any mask-dependent measurement. An algorithm retaining the joint public input has a different budget.

Under the actual seed law $P$, a seed's forced fraction is $`p_\sigma=1/|A_\sigma|`$, where $`A_\sigma`$ is the affine hull of the surviving tags. Put $`p_\sigma=0`$ for a dead seed. Write $`p=\mathbb E_P p_\sigma`$. The second law is $`Q(\sigma)=P(\sigma)p_\sigma/p`$, the seed marginal after conditioning a full question on being forced. The memory is charged **before** receiving the mask, without disclosing which law is used in the analysis. In bits define

```math
I_R=\sum_\sigma R(\sigma)D_2(\rho_\sigma\Vert\tau_R),
\qquad \tau_R=\sum_\sigma R(\sigma)\rho_\sigma,
\qquad R\in\{P,Q\}.
```

Here $`D_2`$ denotes ordinary relative entropy with logarithm base two. The average relative entropy to any reference is minimized at the mean, by expansion of the logarithms. Thus $`I_P\ge pI_Q`$ since $`P\ge pQ`$. Grant the parent estimates $`3/(32q)\le p\le18/q`$.

The comparison used quantum substate bounds, information spectrum, measured smoothing, one-way compression and quantum privacy amplification.

* [Jain, Radhakrishnan and Sen, Result 2](https://arxiv.org/pdf/0705.2437#page=5) gives domination after a square-root loss in trace norm. Paying for that loss at a weak answer bias needlessly squares the bias. [Regula and Tomamichel, version five, Lemma 12](https://arxiv.org/pdf/2603.04493v5#page=24) deals with measured collision quantities for two-star universal hashing. Here the mask after conditioning depends on the bucket and need not give a universal hash of the selected word.
* Grant the [receiver information argument](pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md) on cubic questions and [the spectral comparison](when-a-public-question-forces-traffic-across-the-entire-line.md#a-sharp-scalar-inference). The needed estimate is a second moment of the **signed** mean observable under an independent memory, with the exact tilted seed law. We keep the independent signed mean as well to preserve the free threshold.

## A second moment despite the forced-mask restriction

Let $`B_h`$ be the Hermitian observable for the answer sign, corrected and averaged over polarity, with norm at most one. For each live seed take the conditional average of $`B_h`$ times the required corrected sign over its forced masks. This defines a contraction

```math
Y_\sigma=\sum_{a\in A_\sigma}\widehat B(a),
\qquad
\widehat B(a)=\mathbb E_h(-1)^{h\cdot a}B_h .
```

This is the parent's affine-hull identity divided by the forced fraction. Set the observable to zero on dead seeds. The mean of $`Y_\sigma`$ on the actual states under $Q$ is at least $`\beta`$. On the independent reference $`\tau=\tau_Q`$ its mean is at most $`\beta_0`$, since such a response needs no encoding of the seed. We claim

```math
V=\mathbb E_Q \mathrm{Tr}(\tau Y_\sigma^2)
\le M^{-1+o(1)}.
\qquad (1)
```

Fix a width $m$, put $`\pi=2^{-m}`$ and $`\lambda=M\pi`$, and let $X$ be the occupancy. Write $`s_a=\mathrm{Tr}(\tau\widehat B(a)^2)`$. Then $`\sum_a s_a\le1`$ by Parseval, and

```math
p_\sigma\mathrm{Tr}(\tau Y_\sigma^2)
\le\sum_{a\in A_\sigma}s_a .
```

This is Cauchy–Schwarz for the matrices $`\widehat B(a)\sqrt\tau`$, retaining all cross terms in the square. Each fixed $a$ occurring in the hull projects in its first field coordinate to a word passing the affine rows. This projected word need not satisfy the source. Thus the last expression has mean at most $`\pi`$. Moreover, on the event $`X\lt\lambda/2`$ the contribution is at most $`4/M`$. Indeed, conditional on passing the projected word, the bucket mean is at least $`\lambda`$ and the variance at most $`\lambda`$ by three-wise independence. Multiply the Chebyshev estimate by $`\pi`$.

Choose $`k=\min(t,\lceil L\rceil)`$ for $`M\ge2`$, where $t$ is the number of odd powers in the tag. For $`X\ge\lambda/2\ge k`$ we have

```math
|A_\sigma|\ge\binom Xk,\qquad
p_\sigma\le(2k/\lambda)^k .
```

All distinct $k$-subsets give different sums by independence of up to $`2t`$ tags. For even $k$ use the difference space, of the same cardinality. Use the bound $`\|Y_\sigma\|\le1`$ on these seeds.

At $`\lambda\lt2k M^{1/(k+1)}`$, summing the bound $`\pi`$ over these widths costs at most $`4k M^{-k/(k+1)}`$. At larger means the two contributions sum over widths to at most $`4(1+L)/M+2M^{-k/(k+1)}`$, by the geometric decay. Multiply the sum by at most $`5/(qp)\le160/3`$ to pass to $Q$. Since $k$ grows and is at most $`1+L`$, this proves (1). For example one may take the explicit upper bound

```math
V_*=\min\{1,600(1+L)M^{-k/(k+1)}\}.
```

## Information above the free answer

Measure each $`Y_\sigma`$ spectrally on both states while retaining the seed. [Müller-Hermes and Reeb, version three, Theorem 1](https://arxiv.org/pdf/1512.06117v3#page=2) gives classical relative entropy in natural units at most $`I_Q\ln2`$. For a tilt $`a\ge0`$ and each spectral value $`-1\le y\le1`$, use

```math
e^{ay}-1\le ay+(e^a-1-a)y^2.
```

This follows termwise from the series. For outcome probabilities $`u,v`$ on actual and independent inputs use $`u\ln(u/v)-u+v\ge uay-v(e^{ay}-1)`$, the tangent bound for the exponential. Omit joint null outcomes. Summing and taking $`a=\ln(1+\Delta/V_*)`$ gives

```math
I_Q\ln2\ge a\Delta-(e^a-1-a)V_*
=(V_*+\Delta)\ln(1+\Delta/V_*)-\Delta .
\qquad (2)
```

The same estimate uses any positive upper bound on $V$. When $`\Delta\ge c\beta_0`$, the zero-message result gives $`\log_2(M\Delta)\ge L/2-O_c(1)`$. Equations (1) and (2) therefore give

```math
I_Q\ge(1-o(1))\Delta\log_2(M\Delta).
```

In particular this estimate rules out a saving from noncommuting states of unbounded dimension at these biases. It does not give the same linear price arbitrarily close to the free optimum.

## Random substitutes and exact answers

Let $U$ be the uniform distribution on all $M$ source indices in a public ordering. For a live seed use a distribution $`S_\sigma`$ supported on the actual bucket. For a dead seed use $U$. Place just one index in memory with distribution

```math
(1-\alpha)U+\alpha S_\sigma .
```

The random choice between these laws is private, leaving no flag, branch timing, seed copy or other readable material. The receiver evaluates the masked tag of that index. A genuine survivor scores one whenever forced. Each substitute has nonnegative **average** score on the forced masks of each live seed, by the hull identity applied to its character. Thus $`\alpha=\beta`$ suffices. Relative entropy to $U$ per seed is at most $`\alpha\log_2(1+M\alpha)`$. In the expectation of the log likelihood ratio, the uniform part is nonpositive by Jensen and the other part has likelihood ratio at most $`1+M\alpha`$. This matches the leading forced information bound when $`\beta/\beta_0\to\infty`$.

For $`\beta\le1-\epsilon`$ choose a fixed width window $`|m-L|\le C_\epsilon`$ having at least $`1-\epsilon/2`$ of the forced mass. Indeed at width $m$ the expected forced fraction is bounded by $`\min(\lambda,6/\lambda)`$ as in the original occupancy proof. Both tails sum geometrically. Use $`\alpha=\beta/(1-\epsilon/2)`$ inside this window and zero outside. The original seed law gives this window mass $`O_\epsilon(1/q)`$. No width flag is retained. This gives the original-law upper bound claimed above.

There is also a useful flagged comparison. With independent probability $`\Delta/(1-\beta_0)`$ store an exact index and otherwise a flag directing the receiver to the optimal free rule. Its information is the same fraction of the exact method's cost. This comparison does not require that an uninformative random substitute achieve the free optimum.

### Why perfect answers have a different original-law cost

Fix the width, the linear parts of its $m$ rows and all other seed data except their right sides. There are $`2^m`$ possible right sides and let $s$ be the number with some survivor. Distinct live right sides give orthogonal memory supports. A mask reading a row of the linear part on the first field component is forced differently on any pair that disagree on that row. Perfect answers on this finite law require perfect discrimination by that same measurement. These special masks may have very small probability, so the argument requires exactness.

Conditional on a live right side the original law is uniform on those $s$ possibilities. By the information chain rule and the orthogonal supports, the contribution is at least $`(s/2^m)\log_2 s`$ bits. The chain rule allows conditioning first on the fixed data and then on liveness, both functions of the seed. Under $Q$ the corresponding lower bound is the entropy of the live right side given the fixed data. It may have unequal masses there.

For $`m\le L`$, the expected occupied fraction under random linear parts is at least $`1-1/\lambda`$ by Chebyshev on the original law. Using $`r\log_2 r\ge-1`$ for the occupied fraction $r$, the lower bound at this width is at least $`m-m/\lambda-1`$. For the matching upper bound take uniform survivors and $U$ on empties. Relative entropy to $U$ is $`\log_2(M/X)`$ on live seeds. The event $`X\lt\lambda/2`$ costs at most $`4L/\lambda`$ on average, and elsewhere the price is at most $`m+1`$. At larger widths the mean is at most $`L\lambda`$. Width zero needs no information. Positive widths each have original probability $`(q-4)/q^2`$. Summing gives

```math
\inf_{\mathrm{perfect}} I_P
=\frac{L^2}{2q}+O\left(\frac{1+L}{q}\right)
```

since $`L\le n\lt q`$. The leading term holds for arbitrary source geometry.

### Exact affine case

Suppose the solutions form a binary affine subspace. For fixed linear parts the nonempty buckets are translates of one another. The tag of $`x+c`$ is a fixed linear transform of the tag of $x$. Expand each odd power by the binomial formula, forming every positive even power by repeated Frobenius squaring of the corresponding odd power. The constant tag bit supplies the constant terms. Translation back gives the inverse on the tag span. Thus translated hulls have the same size. Both priors, conditional on the fixed data and liveness, give a uniform right side among the $s$ live choices. Uniform survivors cost exactly $`\log_2 s`$ relative to $U$ on each live seed, and the uniform substitute costs zero on empty seeds. The lower bounds are equalities simultaneously.

These are statements about retained information. On disjoint parity triples, binary elimination gives an affine parametrization and uniform sampling in polynomial time using private coins. Original gate variables are reconstructed from the index and request. On a general formula one can enumerate the solutions and sample with private randomness. Exact rational draws with arbitrary denominators allow variable private time, for instance rejection using fair bits. The information comparison assumes fixed release with no observation of this private time, or the exact channel itself. It offers no bounded polynomial procedure to find the needed word for arbitrary formulas.

## The $308$-bucket control

Use [the two priors](../experiments/relative_weights_in_a_retained_hash.py) and [the signed checker](../experiments/check_information_on_the_forced_and_uniform_hash_laws.py) on the $2087$-name two-triple input. The receiver gets the actual $7855$ activated triples and the empty-source gate chart. Selected joint requests check both polarities, forced and flexible answers, wrong-sign completions and dead histories. The calculation uses sparse right sides and grants the amplified matrix equivalence. All $308$ bucket weights and all $65536$ mask truth tables enter the information test.

| Encoding | Original bits | Forced bits | Correlation |
| --- | ---: | ---: | ---: |
| First surviving index with distinct dead flag | 2.001040 | 3.934932 | 1 |
| Uniform survivor with uniform substitute, exact optimum | 0.614665 | 3.489703 | 1 |
| Use genuine index only at singleton buckets | 0.228016 | 2.332091 | 0.647542 |
| Use genuine index only at sizes one and two | 0.421118 | 3.319586 | 0.935562 |
| Four signed qubit directions | 0.450511 | 0.977324 | 0.377794 |

The exact optimum also follows by starting at rank zero and advancing rank $j$ with probability $`1-2^{j-4}`$ on each new linear row. At width $m$, live fraction $`2^{j-m}`$ and forced fraction on a live seed $`2^{1-2^{4-j}}`$ give the two averages of rank. Here the sixteen tags are independent. The qubit row uses just the pairing $`(0,1),(2,3)`$ of the low two bits of the first surviving index, along $`+X,-X,+Z,-Z`$ respectively. Empty seeds give the maximally mixed state.

### Small changes at the free threshold

The optimal free answer has correlation about $0.30956007$. The independent signed target $H$ from the parent vanishes on exactly $12870$ of the truth tables. Scale the four Bloch vectors by $`r\in[0,1]`$. On every tie the best qubit measurement of that signed ensemble has gain exactly proportional to $r$. On all other tables a sufficiently small $r$ retains the old optimal constant response. In detail, if $`C_i`$ is the contribution to $H$ from residue $i$ of the first surviving index, then the score at that table is

```math
\max\left(|H|,r\sqrt{(C_0-C_1)^2+(C_2-C_3)^2}\right).
```

Averaging the tie coefficient gives about $0.04271804$. Its positivity can also be seen directly. The truth table giving plus on even indices and minus on odd ones is a tie by translation of the solution space interchanging the two halves. Its contribution $`C_0-C_1`$ is strictly positive already from singletons. The memory entropy at Bloch radius $r$ is $`1-r^2/(2\ln2)+O(r^4)`$. Subtracting the average entropy from the entropy of the mean gives order $`r^2`$ on either law, since neither prior has a constant direction. At $`r=1/128`$ the gain is $0.000333735$ for $0.000015585$ original bits and $0.000042651$ forced bits. Equation (2) with $`V_*=1`$ supplies the matching quadratic lower order at this fixed size.

[Lean](../lean/RetainedHashInformation.lean) checks the likelihood comparison, its threshold form and its signed sum with a supplied exponential majorant. The quantum data processing step, the moment bounds, the asymptotic conclusions and the exact endpoint proof are mathematical. The decimal controls are numerical. No unrestricted lower bound or witness search algorithm follows.
