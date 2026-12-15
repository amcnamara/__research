# Passive parity examples with the verifier in view

Independent examples can describe a noisy parity task. The **secret in the example channel is a nonlinear tag of a complete proposed source word**. The receiver also has a public verifier. Both features affect the comparison with ordinary noisy parity. In particular, on an exponential family of solutions even unlimited computation of the answer as a function of the mask alone can miss the required correlation. On the same family an elementary algorithm succeeds once it uses the hash and the mask together.

## What the receiver gets

Use [one witness from average bias](one-witness-from-the-average-over-forced-histories.md), including its uniform public matrices, ordered slots, hash gates, marked bit and two signed trials. Grant its equations (1) and (2) and its odd power sum decoder. The source $F$ is a proper ternary formula on $n$ bits. **All** names in $F$ enter $x$, including every gate and error variable of a source verifier. The later history and evaluation gates enforcing the question about $x$ are separate. Put

```math
q=2^{\lceil\log_2(n+2)\rceil},\quad
t=\max(3,\lceil\log_2(n+1)\rceil^2-1),\quad
E(x)=(1,x,x^3,\ldots,x^{2t-1}),\quad D=1+td.
```

Here $d$ is the binary field degree of the parent construction. The first part of a history is $`\sigma=(u,v,R)`$, two independent uniform numbers below $q$ and $`q-1`$ independent uniform affine binary rows. Take width $`m=0`$ for $`v\lt4`$ and $`m=u`$ otherwise. Retain the solutions of $F$ annihilated by the first $m$ rows. An independent uniform $D$-bit mask $h$ and a fair bit $z$ complete the history. A retained $x$ permits reply $`z+h\cdot E(x)`$ over the binary field.

The receiver can read the signed activation of $F$ once and gets independent histories and one measured bit per history. The prefix changes alone specify both trials for each history. Any copies of the classical history including the hash are free here, as is reuse of the same public source. On promise inputs the triples on the old names are exactly the activated source. No later gate contributes such a triple. In particular one can recover $F$ by consulting $`8\binom n3`$ positions through their two public offsets. Counting the entire layout on $N$ names instead, both trials and a verification still take polynomial time in $n$. No accepted branch, sample correctness flag, isolated seed, proposed source word or witness is an input. A callable response at a chosen history, its phase and its inverse are different interfaces.

## When examples actually are noisy parities

Fix a proposed $x$ at generation. Draw each history independently as above and supply the measured bit

```math
b=z+h\cdot E(x)+\xi,\qquad \Pr(\xi=1)=1/4 ,
```

using fresh independent noise. This includes dead and flexible histories. Conditional sampling is never needed. For **this channel**, deleting the hash and correcting by $z$ yields ordinary uniform noisy parity samples with secret $`E(x)`$ and public side information $F$. Conversely add fresh independent hash and polarity for each such example and prepare the two trials. Both simulations preserve the entire joint sample law, with the same public information on each side. If $x$ is the unique solution then every live bucket forces its bit and the conditional correlation is $`1/2`$. If a candidate fails verification we make no response promise. With several solutions a noisy reply based on a single nominated one can lose the correlation, as proved below. These simulations say nothing about the law of a general measured answer on dead inputs.

This differs from the [passive Gibbs reports](learning-parity-from-passive-reports-of-physical-gibbs-means.md), where the receiver lacks the original verifier. Grant [Blum, Kalai and Wasserman, version one, Theorem 2](https://arxiv.org/pdf/cs/0010022v1#page=5). Ignoring $F$ gives their sample and time upper bound $`2^{O(D/\log D)}`$. With $`D=\Theta(n\log^2 n)`$ the quoted bound gives no improvement on enumerating all source candidates. In fact one may use $`O(n+\log(1/\epsilon))`$ independent examples and exponential time. Score every proposed tag by its disagreement rate, separating $`1/4`$ from $`1/2`$ at $`3/8`$ with a union bound over $`2^n`$ candidates and failure probability at most $`\epsilon`$. Distinct tags differ already on their first field component. The public formula itself also permits exhaustive search.

## Making the verifier itself from ordinary samples

For an explicit experiment let $`y\in\mathbb F_2^\ell`$ be uniform. Generate $`r=288\ell`$ independent uniform training rows $A$ with noisy labels $`b_0=Ay+e`$, independent errors of rate $`1/4`$. In $F$ accept a proposed $u$ when the number of discrepancies from $`Au`$ is at most $`r/3`$. Require all parity, error, counting and comparison gates deterministically. For example give each label its own pinned name and each discrepancy its own wire, then use fixed adders. All label-dependent clauses occur only in that label's pin, padded with two common spare names among the other wires, avoiding the other label names. Use dedicated gates on the label wires so these pins cannot coincide with another variable clause. Equivalently encode the label as the offset of a dedicated discrepancy equation. For fixed $A$ every public activation bit is constant or affine in the training labels. All source names, including pinned ones if used, enter the tag. The complete proposed source vector $`x_y`$ consists of $y$ and its deterministic extension, defined even on rejection. The history and public gate layout is identical for every labeling.

The event $G$ that $`x_y`$ is the unique accepted vector depends only on $`(A,e)`$. Indeed the discrepancies of $`u=y+w`$ are $`Aw+e`$. By Hoeffding and a union bound,

```math
\Pr(G^c)\le e^{-r/72}+(2^\ell-1)e^{-r/18}.
```

Here the exponential base is Euler's number. Each fixed nonzero $w$ gives independent fair discrepancy bits. On $G$ a verified source witness immediately gives $y$. Given $y$ and the training data the converse extension is deterministic. Thus the examples just constructed can aid the original search **if** fresh noisy parity labels of the tag of the entire extension are also available. A reduction from unaugmented noisy parity would have to produce the additional signal. The verifier is polynomial in the training size and the receiver is given only its public activation and examples.

### Direct simulation by low degree fails

Allow a proposed simulator to see the full history in public order, including $h$, and answer by a binary polynomial of degree at most $a$ in the public activation bits, training labels and any further ordinary noisy parity labels of $y$. Fix the training row masks, training noise and independent coins, even allowing the simulator those constants. The additional masks and noise can be fixed for each new history independently of $y$. All these labels are then affine in $y$. The degree bound applies after all selections, including any label-dependent choices of addresses or coefficients. The target history is fresh and independent of the training experiment. The coefficients of the polynomial can vary arbitrarily with the target history and the fixed constants.

Put $`L=2^{a+1}\le 2t`$. Condition on fixed training rows and errors satisfying $G$. For every fixed hash seed and polarity, apply [Viola and Wigderson, Lemma 2.3](https://theoryofcomputing.org/articles/v004a007/v004a007.pdf#page=10) to

```math
f_h(y)=1_{\{x_y\ \mathrm{survives}\}}(-1)^{h\cdot E(x_y)}.
```

The sign of the corrected answer is a polynomial phase on $y$. The absolute correlation raised to $L$ is bounded by the mean product of $`f_h`$ on a random affine cube with $`a+1`$ directions. Indeed successive Cauchy–Schwarz differencing steps remove the phase, whose last derivative is constant zero in its binary exponent. This remains valid with the displayed indicator. For independent directions in the linear algebra sense, all $L$ corners give distinct words, since each includes $y$. Their tags have nonzero sum. To see this, a zero sum of at most $`2t`$ distinct tags has even size by the constant bit. The nonzero elements would have vanishing power sums through $`2t`$ by squaring, contradicting the invertibility of the Vandermonde matrix on those elements with powers starting at one. The singleton zero element alone has odd size.

Uniform $h$ kills each such cube product. The other products have magnitude at most one, and the probability of dependent directions is at most $`(L-1)2^{-\ell}`$, summing over the possible nonempty vanishing sums. Averaging and taking the root, then conditioning on a forced answer, gives absolute mean correlation at most

```math
\frac{32q}{3}\left((L-1)2^{-\ell}\right)^{1/L}.
```

The conditioning costs at most the displayed factor by the parent lower bound on forced mass. In particular every degree below $`a_*=\lfloor\log_2(2t)\rfloor`$ has superpolynomially small bias as $\ell$ grows, since $n$ is polynomial in $\ell$. The fixed noise and training can now be averaged conditionally on $G$. We have a limitation on a direct answer using ordinary labels, including arbitrary XORs of them. No lower bound on arbitrary algorithms or on using the already coded labels follows.

The degree threshold can be attained on another visible family. For $`n\ge4`$, impose the three-name parity equations on $`(1,2,i)`$ for every $`3\le i\le n`$ and also on $`(1,3,4),(2,3,4)`$, with right sides given by an arbitrary secret $x$. The homogeneous equations force all entries to zero, so affine inversion recovers $x$. Each equation is read at its all-positive ternary position. Evaluating each odd power in the tag uses a product of at most $`a_*`$ linear Frobenius powers, since the largest possible digit sum below $`2t`$ is $`a_*`$. Thus degree $`a_*`$ in these activation bits answers perfectly whenever forced. The same cube argument applies directly to smaller degrees for a uniform secret on this family. This upper bound assumes the clean affine verifier.

## Ignoring the fresh hash on a wide source

Now fix an arbitrary source with $M$ solutions. Allow a bounded mean corrected sign $`g(h)\in[-1,1]`$, even with unlimited knowledge of the formula, all its solutions and independent previous examples. Require that at this fresh request it be independent of the hash seed given the mask. Dependence on polarity is averaged after the usual correction. This describes a restriction on generating replies or answering a fresh question. It does not prevent a learner from using the observed hash and mask together.

For nonempty buckets let $`A_\sigma`$ be the affine hull of the tags, $`p_\sigma=1/|A_\sigma|`$ the forced mask fraction. Call the hull small when its dimension is below $t$. Empty buckets have zero weight. Put

```math
w_a=\mathbb E_\sigma
\left[p_\sigma 1_{\{A_\sigma\ \mathrm{small},\ a\in A_\sigma\}}\right],
\qquad p=\mathbb E_\sigma p_\sigma .
```

Then $`\sum_a w_a\le1`$. In fact $`w_a\le 2/M`$ for **every** $a$. If the weight is positive, every counted occurrence of $a$ expresses it as an odd sum of at most $t$ distinct tags. This expression is unique globally by the independence above. Fix one word in it. Every counted occurrence requires that word to survive.

At width $m$ the chosen word survives with probability $`\pi=2^{-m}`$. Conditional on its survival let $Z$ count the other survivors. Its mean is $`\mu=(M-1)\pi`$ and variance is at most $\mu$, since any three distinct vectors augmented with constant one are linearly independent over the binary field. On survival the weight is bounded by $`1/(1+Z)`$. The quadratic majorant

```math
\frac{(1+\mu)^2}{1+Z}
\le 1+\mu-(Z-\mu)+(Z-\mu)^2
```

has nonnegative slack $`Z(Z-\mu)^2/(1+Z)`$. Thus even at this fixed width the contribution to $`w_a`$ is at most

```math
\pi\frac{1+2\mu}{(1+\mu)^2}
\le\frac{2\pi}{1+\mu}\le\frac2M.
```

The signed score before conditioning on forced questions differs from $`\sum_a w_a\widehat g(a)`$ by at most $`2^{-t}`$, from the larger hulls. This uses the exact forced-mask identity in the parent. Cauchy–Schwarz and Parseval now bound the absolute conditional correlation by

```math
\frac{\sqrt{2/M}+2^{-t}}p,\qquad p\ge\frac3{32q}.
```

For a single nominated parity the square root can be replaced by $`2/M`$. Independent noise of rate $`1/4`$ halves this latter bound. Neither can guarantee inverse polynomial correlation when $M$ grows faster than any polynomial.

### A joint public reader

Use disjoint parity triples on $`n=3j`$ source bits with arbitrary prescribed parities. There are $`M=2^{2j}`$ solutions. A reader given the public history can reconstruct the parity tables and append the first $m$ affine rows to the equations. Binary elimination either certifies a dead history or chooses one surviving $x$. Return $`z+h\cdot E(x)`$, completing the deterministic gates if requested. This takes $`O((n+q)^3)`$ binary operations for elimination and polynomial additional gate and layout costs. There are no independent answer samples, given solutions or searches for a favorable hash. Any live chosen word works even on flexible masks. Dead histories return a failure symbol in bounded time. This reader can process the combined public input in any order with ordinary classical storage. It solves all four cases on the stated family. The same procedure lacks a linear system for arbitrary ternary constraints.

## Reproduction and limits

Run [the sparse checker](../experiments/check_passive_masks_and_the_public_noise_test.py) with [the receiver](../experiments/passive_histories_on_a_public_noise_verifier.py). These use actual numbered right sides with the public defaults, granting the uniform matrix and cover equivalence. They do not materialize the amplified pair. A separate empty-source layout supplies the receiver's gate positions.

* Four source bits give $635$ names, $2247$ active triples and $33$ mask bits. Affine inversion returned both signs for every one of the $16$ secrets and all completed words passed the signed checks. The tag vectors have binary rank $16$. A uniform mask therefore specifies a uniform truth table on these secrets. At zero width the mean maximum correlation over all affine rules, with the rule chosen after seeing the mask, is exactly $`2135/4096`$ by all $65536$ Walsh transforms.
* Two disjoint parity triples give $2087$ names, $7855$ active triples and $16$ solutions. Among $64$ test histories there were $22$ dead, $34$ flexible and four forced to each sign. The joint reader passed every case.
* At the three-word source $`\{1,2,4\}`$ use every subset and every mask and polarity. With the exact width weights, forced mass is $`33358591/134217728`$. Nominating word one with independent quarter noise gives conditional correlation $`24701001/66717182`$. The check includes original signed rows on a selected mask at each subset and polarity.
* The training control uses two secret bits and six rows. The six explicit discrepancy names extend the source to eight bits. Forbid all triples of errors, implementing the threshold two without further names. The signed body has $4103$ names and $121$ mask bits. Summing all row choices and noise patterns with denominator $`4^{12}`$, the unique correct, unique incorrect and empty numerators are respectively $3732480$, $1224960$ and $815896$. Other outcomes are ambiguous. For each observed class by solution count and planted validity the recovered formula was tested on all $256$ words. On training masks $`(1,2,3,1,2,3)`$ and label word one, only the complete source word four is valid. Padding its two secret bits with zeroes instead of recording the first error reverses the forced answer at mask eight on both polarities.

[Lean](../lean/ConditioningAPassiveParity.lean) checks the scalar majorant, the conditioned weight inequality and the sum of squares bound. The probabilistic and coding arguments are mathematical. This analysis gives no general passive learner and no ordinary noisy parity hardness reduction with the public verifier visible. It leaves open construction of the aggregate predictor on arbitrary public inputs.
