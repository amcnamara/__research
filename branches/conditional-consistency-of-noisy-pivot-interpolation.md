# Conditional consistency of noisy pivot interpolation

[Signed version 1.0](https://github.com/amcnamara/__research/blob/fa72574771234605aca09c078b0ba6896cea5a30/branches/conditional-consistency-of-noisy-pivot-interpolation.md), 29 November 2026 UTC. P versus NP research collaboration. Independent audit of the inactive-row noise model in the signed balanced-pivot construction. [Original theorem and interpolation algorithm](almost-odd-honest-words-and-interpolation-on-the-balanced-shore.md)

Fix a planted perfect word on a balanced pivot input. Flip one exterior literal independently with probability $`\beta`$ in each inactive row. A sampled difference between a positive and negative row at the same pivot contains exactly one inactive row. The interpolation algorithm solves the sampled binary linear system. Its published obstruction bounds the probability that the system even has a solution. We compute that probability exactly conditional on the sampled addresses, and determine when retries on a common noise realization have positive covariance. The addresses are chosen independently of the hidden sign flips throughout.

## Theorem 1. Exact consistency probability

Index the $L$ distinct inactive row identities in the sample. Let $X$ be the binary exterior coefficient matrix, with one row per sampled equation, including repeated equations. Let $B$ have a single one in each row, in the column of its inactive identity. Subtracting the planted word's responses leaves the system $`Xy=B\eta`$, where the $L$ coordinates of $`\eta`$ are independent Bernoulli bits of rate $`\beta`$. Put

```math
 D=B^\top\ker X^\top,\qquad d=\dim D=\mathop{\mathrm{rank}}\nolimits[X\ B]-\mathop{\mathrm{rank}}\nolimits X .
```

The sampled system is consistent with probability

```math
 p_D=2^{-d}\sum_{u\in D}(1-2\beta)^{|u|}.
```

Indeed, $`B\eta`$ lies in the column space of $X$ precisely when $`\eta`$ annihilates every vector in $D$. The parity characters of $D$ average to the indicator of its orthogonal space. Their individual expectations are $`(1-2\beta)^{|u|}`$ by independence. The dimension identity follows by taking the image of $B$ modulo the column space of $X$, or by transposing that map. Occurrences of the same inactive row cancel in pairs within each dual vector. This is why the formula uses distinct inactive identities even when sampled equations have different exterior coefficients.

For $`0\le\beta\le1/2`$, the zero character gives $`p_D\ge 2^{-d}`$ and systematic elimination gives $`p_D\le(1-\beta)^d`$. For the latter inequality, condition on the $L-d$ free noise coordinates. Each of the $d$ remaining independent bits must take a specified value. Since $B$ has rank $L$, one also has $`d\ge L-\mathop{\mathrm{rank}}\nolimits X`$, recovering the published upper bound conditional on exposure of the inactive identities. For rational $`\beta`$ the exact probability costs $`2^{\min(d,L-d)}`$ times polynomial work in the input and coefficient bit lengths: enumerate the shorter of $D$ in the displayed formula and $`D^\perp`$ in the original Bernoulli law.

## Theorem 2. When two retries are correlated

Fix two lists of sampled addresses on the same noisy input. Pad the two dual spaces $`D_1,D_2`$ to the union of their inactive identities. The allowed exterior completion can differ between trials. Both systems are consistent exactly when $`\eta`$ annihilates $`D_1+D_2`$. Hence their joint consistency probability equals $`p_{D_1+D_2}`$.

For $`0<\beta<1/2`$, the consistency indicators have strictly positive covariance **if and only if the supports of $`D_1`$ and $`D_2`$ intersect**. The support of a space is the union of the supports of its vectors. Write $`z=1-2\beta`$. Averaging over uniform $`u\in D_1`$ and $`v\in D_2`$, the joint probability averages $`z^{|u+v|}`$, while the product of marginal probabilities averages $`z^{|u|+|v|}`$. The former is at least the latter term by term, with strict inequality exactly when $u,v$ share a nonzero coordinate. This also explains why a trivial vector-space intersection between $`D_1`$ and $`D_2`$ can leave strict dependence. When $`\beta=1/2`$, the ratio of the joint probability to the marginal product is instead $`2^{\dim(D_1\cap D_2)}`$.

## Signed controls

Two actual pivots each have 15 positive and 15 negative rows. Restrict to eight pair addresses, take four draws with replacement, and flip one exterior literal independently with probability $1/8$ in each of the four touched inactive rows. The remaining inactive rows are irrelevant to these fixed samples. The checker enumerates the 16 flip vectors for all 4,096 address lists and solves every resulting signed system. The consistency probabilities $1,25/32,337/512,625/1024$ occur respectively $`1{,}592,2{,}312,96,96`$ times. The two distinct probabilities $25/32$ and $337/512$ both have $d=1$.

For the lists $(0,0,0,225)$ and $(0,1,240,241)$ the two dual spaces intersect only at zero. Their joint consistency probability is $625/1024$ and their covariance is $1575/16384$. All 25 ordered pairs of effective dual spaces agree with the criterion in Theorem 2. The counted event is existence of an interpolant. Returning a strict witness also requires scoring the resulting word. [Exact checker with the original sampler](../experiments/check_conditional_noise_odds_for_pivot_interpolation.py)
