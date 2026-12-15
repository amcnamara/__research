# Removing the public seed with two satisfying words

Consider a signed input of the [aggregate forced-history test](one-witness-from-the-average-over-forced-histories.md) with **exactly two unknown satisfying assignments** $x,y$. Keep the same public formula, ordered layouts and all source names. The task is to return **any verified source assignment** from independent ordinary observations, given inverse-polynomial mean signed agreement $c$ or better on the forced histories. Dead or flexible answers can have any fixed conditional distribution.

This task is equivalent, up to polynomial cost and inverse-polynomial changes in the promises, to handling **both** of these classical sample types.

1. A uniform mask on $`E(x)`$ and its parity answer with independent random classification noise.
2. A uniform mask on $`E(x)\mathbin\|y`$ and its parity answer with independent random classification noise.

The order of the two actual solutions is unknown. The tag $`E(x)`$ starts with the constant one and a padded copy of $x$, then the higher odd powers. The partner in the second type is the raw string of all $n$ source bits, with no further encoding. In each type the noise sign has an unknown mean bounded below by a supplied inverse polynomial. The inputs include the original verifier in both directions. The output remains any verified source word, so even the identity of the tagged solution need not be learned.

The transformations use only passive observations, locally generated coins and the signed public layout. They apply with either a randomized classical receiver or quantum postprocessing of classical samples. No efficient learner for these promises is established here.

## Public rows and the true signed score

Use the [ordinary observations](passive-parity-examples-with-the-verifier-in-view.md#what-the-receiver-gets) and grant the [singleton row shift](simulating-repeated-coherent-records-at-one-public-hash.md#a-replacement-source-from-single-observations). Write $`q=2^{\lceil\log_2(n+2)\rceil}`$. The width is zero when the second index is less than four, otherwise it is the first index, both independent uniform integers below $q$. Its probability at $m$ is

```math
 w_m=(q-4)/q^2+(4/q)1_{m=0},\qquad 0\le m\lt q .
```

The received rows include unused ones. The active rows are the uniform binary matrix and constants in $`Az=a`$ for a proposed assignment $z$. Denote the received polarity by $d$, the uniform $D$-bit mask by $h$ and the observed answer by $b$. All parities are binary. For the analysis write

```math
 I_x=1_{Ax=a},\qquad
 X=(-1)^{b+d+h\cdot E(x)}
```

and use $`I_y,Y`$ similarly. Let $Z$ be signed agreement on a forced history and zero otherwise. The pointwise identity is

```math
 Z=I_x(1-I_y)X+I_y(1-I_x)Y+I_x I_y(X+Y)/2.
 \qquad (1)
```

With both words present, equal bits give the common sign and different bits cancel, even for malicious answers. Put $`t=2^{-m}`$. The two survival flags are independent with mean $t$ at fixed width by the random affine rows. The two indicated bits agree on half the masks. Write $s$ for the probability of a singleton and $v$ for the probability of both surviving and agreeing, with $p$ the forced fraction. Then

```math
 s=\mathbb E_m[2t(1-t)],\qquad v=\mathbb E_m[t^2/2],
 \qquad p=s+v=\frac2q+\frac{2(q-4)}{q^2}(1-2^{-q})^2.
```

In particular $`2/q\le p\le4/q`$. This computation includes the disabled rows and all dead histories. The assumption gives $`\mathbb E Z\ge pc`$.

## Two ways to process one observation

Let $J$ insert a vector of $n$ bits at the linear positions of the mask, so $`J(g)\cdot E(x)=g\cdot x`$. Choose independent uniform $m$-vectors $r,u$ afresh for each observation. Form

```math
 h'=h+J(A^\top r),\qquad b'=b+d+r\cdot a .
```

For the **single** type output $`(h',b')`$, except when $`u=0`$ replace $`b'`$ by a fair coin with probability one half. For the **pair** type, when $`u\ne0`$ output

```math
 \left((h',A^\top u),\ b'+u\cdot a+1\right).
```

When $`u=0`$, output a fresh uniform pair mask and an independent fair bit. This last rule includes width zero. Zero in the first row selector $r$ needs no special treatment. Each use chooses the requested type before seeing the observation. Obtain independent streams by using separate observations.

Both output masks are uniform. The first mask is uniform conditional on the rows and the two selectors. At fixed width and nonzero $u$, the second block is uniform by the distribution of the original matrix, including its rank failures. One must **not condition on a particular matrix** when claiming that uniformity. No independence between the output mask and its error is asserted yet.

Let $`S_x`$ be the signed correlation at $`E(x)`$ for the first stream and $`B_{xy}`$ that at $`E(x)\mathbin\|y`$ for the second. Averaging over $r$ multiplies the original sign by $`I_x`$. Averaging $`(-1)^{u\cdot(Ay+a)}`$ over all $u$, counting the zero selector as a missing term, gives $`I_y-t`$. Thus

```math
 S_x=\mathbb E[(1-t/2)I_xX],\qquad
 B_{xy}=\mathbb E[I_x X(t-I_y)] .
```

Adding the two orders of these coefficients reproduces (1).

```math
 S_x+S_y+\tfrac12(B_{xy}+B_{yx})=\mathbb E Z\ge pc .
 \qquad (2)
```

One of the four ordinary parity correlations is at least $`pc/3`$. All four candidates are nonzero indices by the leading tag bit. The receiver knows neither the order nor the successful type. The extra half payment on the first stream is exactly what compensates for the zero selector missing from the pair stream.

The basic conversion reads a single ordinary observation with no rejection. A stronger correlation is available at additional sample cost. Keep widths up through $`j=\lceil\log_2(2/c)\rceil`$. The lost signed numerator is at most $`2^{1-j}/q\le c/q`$ by the force bound $`2t`$ at each omitted width. The retained ordinary probability is at most $`(j+5)/q`$ and at least $`4/q`$. Try at most $q$ ordinary observations per output, keeping the first eligible one. On failure, which has probability at most $`e^{-4}`$, give the requested uniform mask and a fair bit. Conditional on retention the two transformations remain valid since the row and mask law is unchanged at fixed width. The largest positive correlation is now at least $`c/(6(j+5))`$.

## Turning a useful coefficient into the promised noise model

The useful term in (2) matters even if other large coefficients point to invalid words. Grant [Feldman, Gopalan, Khot and Ponnuswami, full version, Lemmas 1 and 2 and Theorem 8](https://cs.nyu.edu/~khot/papers/hs-parity-monomial_SIAM.pdf#page=10). Their projection already uses random row combinations on passive ordinary examples. The work in (1) and (2) handles the original rows that also **decide which replies count**. The subsequent projection uses a new independent matrix on the output feature space. It does not alter any public history.

Specifically, choose a positive lower bound $`\theta`$ from (2) or its width variant. Suppose a receiver on the stated independent-noise promise with mean noise sign at least $`\theta`$ uses at most $H$ samples for success at least $`2/3`$. Amplification to this success from an inverse-polynomial guarantee is by independent trials and original verification. Include the cost of that step in $H$ and the runtime. Cap all invocations, even for unpromised calls.

Fix one of the streams, and let $f$ be the conditional mean answer sign at each mask of that stream. For the promised target index $z$ with $`\widehat f(z)\ge\theta`$, take $`l=\lceil\log_2(64H^2)\rceil`$ and draw a uniform $l$-row matrix $P$ once for an invocation. Shift each fresh mask by $`P^\top r'`$ and flip the answer by the parity of the fresh uniform $l$-vector $`r'`$. The surviving coefficients are exactly those with $`Pz'=\mathbf1`$ on their indices $`z'`$. The target survives with probability $`2^{-l}`$. Given this, by pairwise independence and Parseval the expected sum of squares of all other surviving coefficients is at most $`2^{-l}`$. The constant term is killed. With conditional probability at least one half the remaining sum is at most $`1/(32H^2)`$.

For such a matrix, the single-example total variation from the target parity with independent mean sign $`\widehat f(z)`$ is at most half the square root of this sum. Across $H$ examples it is less than $`1/8`$ by telescoping, valid for any subsequent joint processing of the classical samples. Thus one trial on the useful stream succeeds with probability at least $`2^{-l}/4`$. Repeat $`O(H^2)`$ times on **each** stream, with fresh projections and fresh samples, checking every returned answer. This uses $`O(H^3)`$ raw examples or $`O(qH^3)`$ with width selection. No test of a guessed direction or guessed hash is presumed to pass. The receiver can succeed by outputting either true word, even if it never identifies the chosen coefficient.

## Reverse comparison on the actual histories

Now grant samples from one of the two parity types with independent errors of mean sign $`\eta\gt0`$. Use the very same signed formula. Generate complete new seeds at the stipulated widths including unused rows and a uniform polarity. No answer on an altered version of a supplied history is requested.

* For the first type keep the supplied uniform mask and offset its label by the fresh polarity. An $x$-only hash contributes $`\eta`$ given this hash. A $y$-only hash contributes zero because the mask is uniform and the tags differ. Both surviving and agreeing contributes $`\eta`$ on that event. Thus the forced correlation is $`\eta(s/2+v)/p\ge\eta/2`$.
* For the pair type write the supplied mask as $`(h,g)`$ and the label as $b$. Off width one use an independent fair reply. At width one take the active row to be $g$ with a fresh uniform right side $a$, use $h$ as the public mask and report $`b+a+d+1`$. The full public input distribution is correct because $h$ and $g$ are independent and uniform. Conditional on width one, the signed contributions of the two singletons, both-and-agree and dead or flexible cases respectively are

```math
 \frac{\eta}4,\qquad 0,\qquad -\frac{\eta}8,\qquad 0 .
```

Indeed on $x$ alone the parity of $y$ against $g$ is opposite to $a$, cancelling the extra flip. On $y$ alone the tag of $x$ is unbiased against that of $y$. When both survive, the extra flip remains and only half the masks count. Hence the forced correlation is $`w_1\eta/(8p)\ge\eta/64`$. This calculation needs noise independent of both mask blocks. The first conversion deliberately isolated that promise by the external projection.

In either direction pay for reading and generating all prescribed indices, the two trial prefixes and the ordinary signed layout with $`8\binom{J_0}{3}`$ clause slots for $`J_0`$ body names. Each two-row-sum computation uses $`O(mn+D)`$ bit operations beyond layout access and each independent projection uses $`O(l(D+n))`$. Cap receiver runtime and charge original source verification on every trial. All costs are polynomial for polynomial receivers, lower bounds on the correlations of inverse-polynomial size, and a supply of ordinary examples with polynomial ordinary cost. Receiving a sample does not require solving its public body. Preparing its **biased label** from the formula alone remains a separate task. Check the original signed clauses on any candidate. Outside the two-solution promise no success is required and on a negative formula no word passes.

## Why retaining the partner can matter

Consider the raw [one-word transformation](simulating-repeated-coherent-records-at-one-public-hash.md#a-replacement-source-from-single-observations), before the extra attenuation in the first stream. Let $U$ be the contribution to $`\mathbb E Z`$ from exactly one survivor and $V$ the contribution from both surviving and agreeing. The sum of the two raw transformed tag correlations is $`U+2V`$, since a flexible mask contributes opposite signs. The required signed numerator is $`U+V`$.

If the raw transformed bit is fair at every transformed mask then $`U+2V=0`$. Consequently $`U+V\le\min(s/2,v)`$. In the full experiment $`s/2\le v`$, since $`s/2\le(q-4)/q^2`$ by summing positive-width means, and $`v\ge2/q`$ from disabled rows. The bound is achieved by a fixed conditional response law. Answer correctly on every singleton, fairly on dead hashes, and on both-surviving hashes answer against a uniformly chosen one of the two tags with probability $`s/(2v)`$, otherwise fairly. Given any first shifted mask, each singleton contributes weight $`s/2`$ times its respective parity. Both-surviving hashes have total weight $`2v`$ and subtract exactly that coefficient on each tag. The transformed answer is identically fair. This attains forced correlation $`s/(2p)`$, tending to $`1/6`$.

There is a sharper control when even the **width** is retained. Require conditional fairness of the shifted label at every mask separately at each width. At zero width the maximum signed numerator is zero. At each positive width, the same upper is

```math
 \min\{t(1-t),t^2/2\}=t^2/2.
```

Use a fair law at zero width. For positive widths give each solitary survivor correlation $`t/(2(1-t))`$, reply against a uniformly chosen tag when both survive and use a fair bit when neither does. At each width the singleton and double coefficients now cancel pointwise. This also kills the weakened first stream. The sharp overall forced correlation under this stronger fairness condition is

```math
 \frac{v-w_0/2}{p}=
 \frac{(q-4)(1-4^{1-q})}{6q^2p}
 \longrightarrow \frac1{24}.
```

These laws use knowledge of the solutions on the supplier side. They obstruct just that shift.

The second stream on this last law has a particularly simple conditional mean at each positive width. With $`\chi_z(h)=(-1)^{h\cdot z}`$, it is

```math
 \frac{t^2}{2}\big(
    \chi_{E(x)}(h')\chi_y(g)+\chi_{E(y)}(h')\chi_x(g)
 \big).
```

For a fixed nonzero selector $u$, condition on $`A^\top u=g`$. Complete $u$ to an invertible row transform. The transformed constants are uniform. The probability $x$ survives is $t$, and both survive with probability $`2t^2\,1_{g\cdot(x+y)=0}`$. Averaging $r$ retains the $x$-tag contribution only when $x$ survives, and the extra sign there is $`-\chi_x(g)`$. With $`a_0=t/(2(1-t))`$, its coefficient including the probability of nonzero $u$ is

```math
 -(1-t)\chi_x(g)\left(a_0t-(a_0+1/2)2t^2\,1_{g\cdot(x+y)=0}\right)
 = (t^2/2)\chi_y(g).
```

Interchange the words for the other term. Thus this cancellation control has exactly two ordinary parity directions in the second stream. No solver for arbitrary pairs is assumed in deriving them.

## Checks and scope

[The signed experiment](../experiments/removing_the_seed_from_passive_replies_on_two_satisfying_words.py) at `4e349204a` uses the three-name source with little-endian satisfying words one and four. It enumerates 8,521,728 mask, polarity, active-row and auxiliary-selector combinations over widths zero, one and two. The signed identity holds pointwise after summing selectors. Both mask laws are uniform with the zero-selector rule. On the fixed-width cancellation law the entire paired function matches the last display, with coefficients $`1/8`$ and $`1/32`$ at widths one and two respectively. An independent one-bit projection in the checker isolates each frequency using a known differing position, a control distinct from the random unknown-target reduction.

The original public files gave 220 passes in 1,280 signed checks across all four survivor sets, including flexible entries, disabled hashes, duplicate and inconsistent rows, opposite pins and the negative file. The blank-template converter ran on 640 observations. The reverse test covered all 32,768 width-one choices of active row, mask and polarity in each word order, with 256 further signed verifications. The width sums at $`q=8`$ gave forced fraction 0.37402534 and sharp fairness ceilings 0.11009857 and 0.02784846. The original tiny input is cheaper to solve by direct inspection.

[Lean](../lean/TwoSurvivorParity.lean) checks cancellation, the fixed-width equality, the sign split, the projection identity and extraction of a positive coefficient. From the adjacent Mathlib checkout with Lean 4.19 run `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/TwoSurvivorParity.lean`. The five declarations in `TwoSurvivorParity` use `propext`, `Classical.choice` and `Quot.sound`. Uniformity, verification and statistical reductions above are mathematical arguments.

The comparison searched agnostic parity learning, random classification noise, noisy Hadamard decoding, passive heavy Fourier coefficients, affine projection and multiple surviving words. [Caro et al., version two, Theorem 5](https://arxiv.org/pdf/2306.04843v2#page=26) allow quantum mixture examples. The present receiver has only the classical samples. The projection after (2) is prior work. Priority for the signed transfer is open. The result covers exactly two source words and leaves both the general supplier and the structured noisy-parity learner open.
