# Charging the private guard after an affine change

BIAS, r1878, December 17, 2026. This concerns an inequality for certifying a cut on the [two actual words](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). Suppose an affine change to a proposed word sets its outer guard to one. It can then send live affine combinations of the old positions to every variable of the contradictory core. The new values need not be constants as in a [fixed displacement](when-every-wrong-address-survives-all-fixed-changes-to-a-word.md). All ordinary outputs will fail a check. To charge this failure under **signed** input weights needs a separate argument.

I obtain the charge even after weighting by the square of a real function. The construction fixes a constant level of precision in advance. It does not let us round at vanishing error with the same number of layers.

## The rounding statement

Use the [switched base and signed test](approximating-the-real-pair-with-quadratic-signs.md#the-lifted-old-formula) before the [new old-word extensions](allowing-every-affine-permutation-in-the-old-address-test.md#what-the-old-formula-stores). Write $b$ for its $`r=\Theta(N)`$ bits, $N$ for the number of logical sites, $\mu$ for the normalized real linear functional, and $A$ for the sum of absolute coefficients in the ordinary Walsh basis. The coefficients of a function are normalized so that a character has cost one.

For any **fixed** $`0\lt\epsilon\lt1`$ we can take sufficiently many constant layers such that for every real function $L$ on these bits with $`A(L)\le1`$ and every real $f$,
```math
 \mu\big(f^2(L-\min_b L(b)+\epsilon)\big)
                \ \ge\ -e^{-\Omega_\epsilon(N)} A(f)^2 .                \qquad (1)
```
The minimum is over ordinary settings, with no input constraints. The linear character moments of $\mu$ can fail to be moments of a probability law. We will only approximate the one objective needed in (1). No rounding procedure is given to the reader.

### The substitution used in the proof

Grant the [private coin tests](approximating-the-real-pair-with-quadratic-signs.md#two-consequences-for-any-fixed-questions) and their [choice of layers](approximating-the-real-pair-with-quadratic-signs.md#choosing-the-constants-and-the-mixture). At fixed substitution $\sigma$, $b$ is affine on logical bits $z$ and uniform private coins $u$. The value $`\mu_\sigma`$ first averages the coins, then uses $`L_0`$ on the logical bits. We have $`\mu=\mathbb E_\sigma\mu_\sigma`$. Each raw sign for a mask $a$ has the form
```math
          (-1)^{c(a)+J(a)\cdot u+B(a)\cdot z}.
```
The three labels are linear in $a$ for fixed $\sigma$. Every character has absolute moment at most one, including on exceptional substitutions. There is a constant $`\delta\gt0`$ such that the matrix of pair products under $`L_0`$ is positive semidefinite for a list of functions each on at most $`\delta N/3`$ logical bits. The union of their supports need not be that small.

Write $`\theta=\epsilon/4`$ and take $`0\lt\lambda\lt\min(\theta/4,\delta/3)`$. For any fixed affine space of raw masks of dimension at most $N$, with failure probability $`e^{-\Omega_\epsilon(N)}`$ the images $`B(a)`$ of **all** its members with $`J(a)=0`$ touch at most $`\lambda N`$ logical bits altogether. Indeed in the cited proof continue the contractions until the surviving dimension is small enough for the last union bound with threshold $`\lambda N/2`$. Every active output bit occurs on at least half the surviving affine space. Initial deterministic copying, substitutions and constants can only reduce the dimension. This choice preserves the earlier tests by requiring their thresholds too.

## Bias under a square

Normalize $`A(f)\le1`$ and first use $`K\le\lceil e^{\kappa N}\rceil`$ characters in $f$ and a list of at most $`N^2`$ signed characters in $L$, with absolute coefficient sum at most one. Take $\kappa$ sufficiently small after the layer choices. We can make the list into a probability distribution of signed terms by padding with equal weights on opposite constants. For each test mask $a$ in that list or zero, and for every two masks $x,y$ of $f$, apply the contraction estimate to the singleton $`x+y+a`$. The union costs an exponentially small error. In the following calculation assume all these tests pass.

Group the terms of $f$ by their coin label,
```math
 f=\sum_v (-1)^{v\cdot u} f_v(z),\qquad
 m_v=L_0(f_v^2),\qquad W=\mu_\sigma(f^2)=\sum_v m_v .
```
Every $`m_v\ge0`$. To see this multiply all signs within the group by the logical sign of the same representative. Every resulting sign has small support by the difference test, and the product matrix is unchanged. Likewise for a test mask $a$, align each group $v$ with group $`v+J(a)`$ after twisting the latter by the test. The same argument applies to their combined list, since differences across the two groups now use $`x+y+a`$. Cauchy–Schwarz gives
```math
      \big|\mu_\sigma(f^2\chi_a)\big|
                  \le\sum_v \sqrt{m_v m_{v+J(a)}}\le W.                  \qquad (2)
```
If $W=0$ every required value vanishes. Otherwise set $`h_v=\sqrt{m_v/W}`$. Call a test high if $`|q_a|\gt\theta`$, where $`q_a=\mu_\sigma(f^2\chi_a)/W`$.

**Rank of the coin labels.** Their high labels $`J(a)`$ have rank at most $`2\ln K/\theta^2`$. This is the large-spectrum estimate of Chang applied to a bounded density. Compare [Impagliazzo, Moore and Russell, Lemma 1](https://arxiv.org/pdf/1205.0263v2#page=1) for the indicator case. Here is the full density argument. For a uniform dual vector $t$ put
```math
               H(t)=\left(\sum_v h_v(-1)^{t\cdot v}\right)^2 .
```
By orthogonality $H$ has mean one. It is at most $K$ since $h$ is a unit vector supported on at most $K$ entries. Its Walsh coefficient at $`J(a)`$ equals the right side of (2) divided by $W$. For $j$ independent high labels, let $S$ be the sum of their characters in $t$. Jensen under density $H$ and independence under the uniform law give
```math
       e^{j\theta^2}\le\mathbb E H e^{\theta S}
          \le K(\cosh\theta)^j\le K e^{j\theta^2/2}.
```
This proves the rank bound. We do not apply a probability inequality to $\mu$.

## Sampling a small joint law

Draw $N$ terms independently from the coefficient distribution, independently of $\sigma$. Write $P$ for the span of the sampled masks **before** substitution. Apply contraction to $P$ and to $`P+x+y`$ for each pair of masks of $f$. Their dimension is at most $N$. The probability of any failure, over the **joint** draw, is exponentially small. There is no union bound over adaptive spaces.

These tests have two consequences.

1. The kernel of projection onto the coin coordinates inside $`(J,B)(P)`$ has dimension at most $`\lambda N`$. Indeed all its logical coordinates together are supported there.
2. The sampled signs have a joint probability law when weighted by $`f^2/W`$. For an indicator $I$ of any one setting of those signs, its Fourier masks belong to $P$. Use $`I f^2=(If)^2`$. In each coin group of $If$, the differences from one representative belong to the tested cosets and have coin label zero. After twisting, the terms separately have the required small logical supports. The same product matrix argument gives $`\mu_\sigma((If)^2)\ge0`$. The setting indicators sum to one. Inconsistent settings have zero mass because they vanish identically on the $u,z$ cube. This argument incurs no charge for the number of patterns.

Write $V$ for the span of the **joint** labels $`(J(a),B(a))`$ of sampled high terms alone. Its dimension is bounded by
```math
            2\ln K/\theta^2+\lambda N\le\theta N/2
```
for all large $N$, decreasing $\kappa$ if necessary.

We also need most high terms covered. At fixed $\sigma$ with (2) and $`W\gt0`$, reveal the sample one term at a time. High status is fixed before sampling. While high terms of total weight greater than $\theta$ have labels outside the current span, the next term increases its dimension with probability at least $\theta$. Track $`2^{-\dim V}`$ using the current span and set the tracked quantity to zero once the uncovered high weight is at most $\theta$. Its expectation falls by a factor at most $`1-\theta/2`$ per draw. Thus the chance of missing the coverage goal with final dimension at most $`\theta N/2`$ is at most
```math
                2^{\theta N/2}(1-\theta/2)^N=e^{-\Omega_\theta(N)}.
```
Combining the joint failure bounds, except for exponentially few substitutions by probability, some sample has both required properties. The argument bounds the risk of a missed label without testing an adaptively chosen subspace for contraction.

Draw the high sampled answers by their joint law and take $u,z$ uniformly among the solutions for these answers, including their actual offsets. This is an ordinary distribution. For every test with label in $V$, the mean of its character is exactly $`q_a`$, because its value is determined by those answers as an identity on the entire cube. Every test outside $V$ has mean zero in this extension. The weighted average of absolute errors is at most $`2\theta`$, by (2) on uncovered high tests and the low threshold elsewhere. The resulting $b$ need not satisfy the base clauses. It is an ordinary setting, so
```math
             \mu_\sigma(f^2 L)\ \ge\ W(\min_b L(b)-2\theta).
```
Exceptional substitutions cost at most a constant each, since $`A(f),A(L)\le1`$ and every raw character has absolute moment at most one. Averaging proves (1) with $`2\theta`$ in place of $\epsilon$ in this sparse case.

### General real functions

First let $L$ have arbitrary support. Replace it by an empirical mean of $`N^2`$ signed terms drawn independently by absolute coefficient, padding as before. Except with probability $`e^{-\Omega_\epsilon(N^2)}`$ its value is within $\theta$ of $L$ **on the whole cube**, by the bounded independent sample estimate and a union bound over $`2^r`$ settings. Apply the preceding proof to the empirical list with the fixed lower bound $`\min L-\theta`$ on that event. Use the same constant bound for failures. Taking expectations restores the left side by linearity. Increasing the allowance from $`3\theta`$ to $`4\theta`$ costs at most an exponentially small error since $`\mu(f^2)\ge-e^{-\Omega_\epsilon(N)}`$ already, by (2) and its exceptional set.

Finally with $`A(f)\le1`$ take the average of $`\lceil e^{\kappa N}\rceil`$ independent signed terms for $f$. The expectation of the square is $`(1-1/K) f^2+1/K`$, now with $K$ equal to this sample size. The diagonal term costs at most $`3/K`$. Rescaling proves (1). The constant in its error is uniform over the functions. This is essential when a certificate can select its affine tests after receiving the entire formula.

## The changed outer guard

In the [prescribed private core](why-an-affine-symmetry-can-fix-both-public-words.md#cores-at-growing-widths), use $`R=3\lfloor m/108\rfloor`$ variables and $`8R`$ signed triples from the 24 independent partitions. In addition to the required expansion we can demand $`R/16`$ or more failed clauses on **every** setting. Indeed conditional on the partitions, the number $Z$ of failures for a fixed setting has generating function $`\mathbb E 8^{-Z}=(57/64)^{8R}`$. A union bound gives
```math
                 \Pr[\exists\text{ setting with }Z\lt R/16]
                     \le \left(2\cdot 8^{1/16}(57/64)^8\right)^R=o(1).
```
The required expansion holds with high probability by the cited argument. This is an existence choice for a lower bound, with no need to find such a core efficiently.

Let $Y$ be **any** affine image of $b$ in the private variable positions. The fraction $L$ of failed private triples on $Y$ is at least $`1/128`$, and $`A(L)\le1`$ since each failure is a conjunction of affine equations. Use $`\epsilon=1/256`$ in (1), with the known lower bound in place of the minimum. A square with a nonnegative constant coefficient has at worst exponentially small negative value by the preceding proof. Hence for large $R$ polynomial in $N$,
```math
              \mu\big(f^2(8R L-1)\big)\ge-e^{-\Omega(N)}A(f)^2.          \qquad (3)
```
Polynomial factors have been absorbed. An affine event, including that the changed outer guard is one, may be intersected into the weight at no extra coefficient cost. Its indicator has Walsh mass at most one and is its own square.

This applies to the [actual gate encoding](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#keeping-every-address-after-affine-and-quadratic-filtering). On guard one, each failed private triple forces at least one printed failure regardless of its helper. For triple $`(a,b,c)`$ the helper should equal $`g\land\neg a`$ and the final clause is $`\neg u\lor b\lor c`$. With helper zero the defining gate charges a false triple. With helper one the final clause does. Count each gate separately, as the helpers have distinct names. The excess loss per gate above that private failure is a nonnegative function on constantly many affine bits. Expand this function by its truth table and apply ordinary square positivity at indicators of affine settings. The same argument charges all further failures, including full proper padding. Thus (3) continues to hold with the whole printed loss on a changed assignment in place of $`8RL`$, when the weight includes the changed guard-one event and all changed positions are affine in $b$.

### Scope and checks

At `10551fb68`, the [finite controls](../experiments/rounding_biased_coin_labels_at_the_private_guard.py) use mass $-1$ on $000$ and $+1$ on the other corners. Every one of the 21 projections on two independent linear questions is nonnegative. Eight clauses forbidding each corner once and one extra copy forbidding zero have minimum loss one but signed normalized loss $`5/6`$. Even a restriction of total mass zero can have negative tested loss. This is a small warning about the sign, without the expansion promise.

Four separate roots on nine bits, with four private coin labels, tested all 512 characters each, grouping before Cauchy–Schwarz. For 15 specified questions the high spans reached ranks two through four. The test checked 85 spans in total, with multiplicity across roots, and accumulated the exact charge for 32 draws. All 32 local guard settings passed. These are controls for the calculation, separate from the growing construction.

[Lean 4.19](../lean/ChargingThePrivateGuardAfterAnAffineChange.lean) checks the exponential moment bound from the given density and moment hypotheses, one step of the covering estimate, the rounding error and the numerical core gap. Trust zero, standard axioms. The substitution, product matrices, Fourier and sampling arguments and printer application are handwritten. The estimate handles the guard-one part of the full-word comparison. It gives no restriction on an algorithm that directly finds and verifies the genuine pair.
