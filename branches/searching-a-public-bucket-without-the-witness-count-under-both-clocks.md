# Searching one public bucket without the witness count

The [size-informed search](reading-a-forced-mask-by-searching-the-public-hash-bucket.md) spends most of its expected queries at one hash width. That width depends on the number of genuine witnesses. A single reader that must meet the same budget at every count loses up to a factor of $`\sqrt q`$ in its probability of a verified hit, where $q$ is the number of widths. This holds even if the reader adapts to all previous answers and knows the mask, the rank and every public bit. The upper bound on success requires **hidden membership access**. A formula with visible clauses can bypass it.

## Experiment and comparison

Use the [one-history public test](one-witness-from-the-average-over-forced-histories.md) on $n$ names. The enclosing affine space has $`N=2^R`$ elements and is supplied with a basis. There are $M$ true witnesses and $`\alpha=M/N`$. Use base-two logs and $`q=2^{\lceil\log(n+2)\rceil}\ge8`$. For two independent uniform indices $`u,v`$ below $q$, the number of active rows is $`m=u`$ if $`v\ge4`$ and zero otherwise. Keep all $`q-1`$ independent uniform binary affine rows including unused rows. The first $m$ must vanish. Denote the received history by $w$, including also the uniform mask $h$ on the public tags and the polarity $z$.

The answer operation is binary addition. Let $Y$ be the number of surviving affine words. If the restricted rows are consistent and have rank $i$, then $`Y=N2^{-i}`$. Let $X$ be the number of surviving true words. The history is forced, event $F$, if $`X\gt0`$ and all these words have the same bit $`z+h\cdot E(x)`$ on the original tag $`E(x)`$. Grant the previous estimates

```math
 \frac{3}{32q}\le p_M=\Pr_M(F)\le\frac{18}{q},
 \qquad
 \frac{1}{2q}\le\Pr(m=j)\le\frac{5}{q}
 \quad(0\le j\lt q).
```

The reader gets one history without a force indicator. Credit requires a surviving word verified by membership. On a miss answer with an independent fair bit. Thus the signed correlation on forced histories is $`\delta_M`$, the conditional verified success. Write $A$ for the budget on mean queries conditional on $F$ and $B$ for the ordinary mean budget, including dead histories. Both are at least one. Charge every membership call, including preparation, inverse calls, failed trials, tests outside the hash and the final verification. A randomized or measured stop saves later calls. An executed controlled call costs a full query even if some of its coherent branches bypass the oracle.

In the hidden experiment the true set is a uniform $M$-subset independent of the public history, with no other advice about membership. Take expectations over it too. One policy must respect the budgets separately for each count in the stated collection. Tuning to a single known count with $`A=B=T`$ gives the [previous optimum](reading-a-forced-mask-by-searching-the-public-hash-bucket.md#attaining-the-tradeoff)

```math
 \Theta\left(\min\left\{1,(T^2\alpha)^{1/3},T\sqrt{q\alpha}\right\}\right).
```

**All counts.** Under the forced budget $A$ for every $`1\le M\le N`$, every count has

```math
 \delta_M=O(\min\{1,A\sqrt\alpha\}).
```

A single explicit policy matches this simultaneously whenever $`B\ge A`$. Its guarantee holds on each fixed true set. At equal budgets the worst ratio of informed to simultaneous performance, maximized over counts, is therefore

```math
 \Theta\left(\min\left\{\sqrt q,\max\left\{1,(N/T^2)^{1/6}\right\}\right\}\right).
```

Indeed the ratio decreases up to constants as the density increases. The singleton realizes the full loss for $`N\ge q^3T^2`$. Even **two** possible counts already suffice for an unbounded loss at unit budgets, as shown below. We leave the optimal simultaneous policy for $`B\lt A`$ open.

[Boyer, Brassard, Høyer and Tapp, Theorem 3](https://arxiv.org/pdf/quant-ph/9605034v1#page=4) handle an unknown positive number of hits within one search. [Luby, Sinclair and Zuckerman, Theorem 5](https://www.cs.utexas.edu/~diz/pubs/speedup.pdf#page=9) compare restart schedules for an unknown Las Vegas stopping law. Here a fixed received instance may have no hit. Resampling that history changes the task. The comparison below uses the expense of an initial segment of the empty run, even when that run alone has infinite expected time.

## A schedule that needs no scale

If $`Y=0`$ skip search. Otherwise let $`L=2^{\lceil(\log Y)/2\rceil}`$. With probability $`\min(1,A/L)`$, rounded down to a power of two, spend a cap of $L$ on the [previous uniform search](reading-a-forced-mask-by-searching-the-public-hash-bucket.md#counting-the-two-kinds-of-success). Toss a fair coin between a direct draw and a uniform number of Grover iterations from zero through $`L-1`$, then check the word. A Boolean query on a minus ancilla implements one sign. The probability of initiating times the entire cap is at most $A$ **at every history**. Conditional on initiating, any nonempty true bucket gives success bounded below by an absolute constant.

Use width $`m_0=\lceil\log M\rceil+1`$ only in the analysis. It is legal. At any fixed width with $`\lambda=M2^{-m}\le1/2`$ and $`\mu=N2^{-m}`$, pairwise independence gives

```math
 \Pr(X=1)\ge\lambda-\lambda^2,\qquad
 \mathbb E[XY]\le\lambda(1+\mu).
```

Consequently $`X=1`$ and $`Y\le4(1+\mu)`$ jointly have probability at least $`\lambda/4`$. At $`m_0`$ this exceeds or equals $`1/16`$, the history is forced, and $`Y\le6/\alpha`$. This supplies a constant fraction of the forced mass, where the trigger probability is $`\Omega(\min(1,A\sqrt\alpha))`$. The ordinary verified yield is at least a constant times this lower estimate divided by $q$. The same strategy works on explicit clauses. There is no call to a count estimator.

## Large buckets under the target count

Fix a consistent history $w$. Condition the hidden $M$-set on $F$ whenever this has positive probability. Every address has conditional probability of being marked at most

```math
 g=2\left(\alpha+\frac1Y\right).
```

To see this, split the relaxed bucket into the two public mask classes of sizes $`y_0,y_1`$. Given $`X=k\ge1`$ before imposing $F$, the force probability

```math
 f_k=\frac{\binom{y_0}{k}+\binom{y_1}{k}}{\binom Yk}
```

decreases weakly with $k$, by taking initial segments of a random ordering. The mean count after conditioning on force is at most the mean conditional on positivity. Indeed for two independent positive counts the product of their difference and the difference of their force probabilities is nonpositive. As $X$ is hypergeometric with mean $`\alpha Y`$ and variance at most its mean, Cauchy gives

```math
 \mathbb E[X\mid F,w]\le\frac{\mathbb E[X^2\mid w]}{\mathbb E[X\mid w]}
 \le1+\alpha Y.
```

Given $F$ and $k$, an inside address is most likely to be marked in the larger class, since its numerator is $`\binom{y_j-1}{k-1}`$ for a nonempty class $j$. Even there its probability is at most $`2k/Y`$. If there are outside addresses, $`Y\le N/2`$ and each has probability at most $`2\alpha`$. This proves the bound without assuming a balanced mask.

Use [the two-prior inequality, equation (3)](reading-a-forced-mask-by-searching-the-public-hash-bucket.md#what-a-hidden-verifier-gives-away) on two independent draws of this same posterior. It uses the query overlap calculation of [Belovs and Yolcu, Theorem 7.4](https://arxiv.org/pdf/2301.02003v1#page=25). For $`g\le1/2`$, conditional success at this history is bounded by $`16\sqrt g`$ times conditional mean calls. For larger $g$ the same bound follows from mandatory verification. In particular for any $`K\ge M`$, the contribution to $`\delta_M`$ of all histories with $`Y\gt N/K`$ is

```math
 O\left(A\sqrt{K/N}\right). \qquad (1)
```

## The empty run through the first expensive step

Still fix $w$ with $`Y\gt0`$. Use $`L=\lceil\sqrt Y/4\rceil`$ for this proof. Let $`C=C(w)`$ be mean queries through the first $L$ calls under the all-zero membership oracle. It is an analytical comparison even if the zero oracle is outside the promise. Two bounds will be useful.

**Charging the short run.** For any comparison prior at this same $w$ with every address mass at most $`1/Y`$, we have

```math
 C\le4\,\mathbb E_{\rm ref}[\text{calls}\mid w].\qquad (2)
```

Retain random and measurement records coherently and pad stopped computations by identities. Let $`c_j`$ be the empty probability of reaching call $j$, so $`C=\sum_{j=1}^L c_j`$. Use the same clock position just before each query, including the inactive records. Compare states with the empty prefix and with the actual prefix. Replacing one oracle changes norm by at most twice the norm querying a mark on the empty prefix. If every mark probability is at most $d$, telescoping and Cauchy give expected squared distance before call $j$ at most

```math
 4(j-1)d\sum_{t\lt j}c_t .
```

Take $`d=1/Y`$. The sum $D$ of these bounds through $L$ is at most $`2L(L-1)C/Y\le C/4`$. It vanishes at one. Otherwise $`L\le2(L-1)`$ and $`4(L-1)\le\sqrt Y`$. Projecting onto the branches reaching each call and squaring the triangle inequality gives $`C\le2\mathbb E_{\rm ref}[\text{calls}\mid w]+2D`$. This proves (2). One can first impose any finite time cutoff, retaining only verified successes by that time. The bounds are uniform in this cutoff, so no assumption on termination of an off-promise run is needed.

**Charging the target event.** With the original uniform $M$-set, before conditioning, we have

```math
 \Pr_M(F,\text{verified hit}\mid w)\le 10\alpha\sqrt Y\, C. \qquad (3)
```

Immediately before a possible call $`L+1`$ keep the flag for a verified hit already recorded or for needing that call. The empty run has no verified success, so its flag probability is at most $`C/L`$ by monotonicity of the stopping probabilities. The mean squared disturbance is at most $`4L\alpha C`$ by the same hybrid with $`d=\alpha`$. In the squared triangle bound retain $F$ on the empty term, and discard it on the disturbance term. With $`f_w=\Pr_M(F\mid w)\le\mathbb E_M[X\mid w]=\alpha Y`$, success together with force costs at most

```math
 2 f_w C/L+8 L\alpha C\le10\alpha\sqrt Y\, C .
```

The last inequality holds on $`\sqrt Y/4\le L\le\sqrt Y`$ by checking the endpoints of a convex function. The continuation flag includes all longer attempts. Its price uses actual stopping probabilities and does not presume a uniform cap on the algorithm.

## A comparison count at each rank

Write $`H_i`$ for histories with $`Y=N2^{-i}`$, of any original width. Choose any count $`K\le2^i`$ covered by the same policy. For each $`w\in H_i`$,

```math
 \Pr_K(X=1\mid w)
 =\frac{KY}{N}\frac{\binom{N-Y}{K-1}}{\binom{N-1}{K-1}}
 \ge e^{-1}K2^{-i}.
```

After designating one inside word, each of the $`K-1`$ sequential avoidances has probability at least $`1-1/K`$ by $`KY\le N`$. Their product is at least $`e^{-1}`$, with empty product one. Given this singleton event each inside address has mass $`1/Y`$, each outside address if present has mass $`(K-1)/(N-Y)\le1/Y`$, and force is certain regardless of the mask. Therefore (2) gives

```math
 \mathbb E_w[1_{H_i}C(w)]\le
 4e\frac{2^i}K p_K A
 =O\left(\frac{2^i A}{Kq}\right). \qquad (4)
```

Crucially the empty run uses the **same code** at every comparison count. The rank used in (4) is the actual rank, so a deficient matrix or inactive width does not evade payment.

For the all-count claim take (1) with $`K=M`$. On all remaining consistent ranks $`2^i\ge M`$, use (4) with $`K=2^i`$ separately. By (3), dividing by $`p_M`$, their total forced contribution is at most

```math
 O\left(A\alpha\sum_{i:\,2^i\ge M}\sqrt{N2^{-i}}\right)
 =O(A\sqrt\alpha).
```

This proves the simultaneous bound. Only the powers of two need be available as reference counts in addition to the target.

## Two possible counts

Suppose now the policy knows the pair $`M\le K`$, and must meet both budgets at either size. Keep (1) with this larger $K$. On $`H_i`$ with $`2^i\ge K`$, (4) applies. Also the unconditional target prior itself has address masses $`\alpha\le1/Y`$, so (2) gives $`\mathbb E_w[1_{H_i}C]\le4B`$. Substituting the cheaper bound into (3) and dividing by $`p_M`$ gives an additional contribution of at most

```math
 O\left(\alpha\sqrt N\sum_{2^i\ge K}
 \min\left\{\frac{A2^{i/2}}K,qB2^{-i/2}\right\}\right)
 =O\left(\alpha\sqrt{NqAB/K}\right).
```

Split at $`2^i=qBK/A`$ and sum the two geometric tails. At unit budgets take $`K=M\sqrt q`$, with $q$ a square, both counts powers of two and $`N\ge q^3 K`$. One can take $`M=1`$ and $`n=R=q-2`$ for sufficiently large square powers of two $q$. The score at $M$ is then at most $`O(q^{1/4}\sqrt{M/N})`$, a factor of order $`q^{1/4}`$ below its informed optimum.

This two-count order is attainable. Use only width $`m=\log(Kq)`$ and choose the smallest power-of-two cap $L$ at least $`\sqrt{\mu}`$, with $`\mu=N/(Kq)\ge q^2`$. Trigger with probability $`q/(16L)`$. This width is positive and legal. Its ordinary probability is at most $`1/q`$. The force probability there is at most $`1/q`$ at either count by the expected occupancy. Charging the entire cap even on inconsistent hashes gives ordinary mean at most $`1/16`$ and forced mean at most $`2/3`$. The favorable singleton estimate above gives constant success once triggered on a fraction of forced histories of order at least $`1/q`$ at $K$, and at least $`M/(Kq)`$ at $M$. This earns

```math
 \delta_K=\Omega\left(\sqrt{qK/N}\right),\qquad
 \delta_M=\Omega\left(\frac{M}{K}\sqrt{qK/N}\right).
```

Thus the larger size can still receive its informed order on the very policy attaining the smaller size's reduced order. The second bound on the empty run is where the two-size estimate uses the ordinary budget.

## Public implementation and checks

On the original ordered signed layout use [the public reader](reading-a-forced-mask-by-searching-the-public-hash-bucket.md#what-is-prepared) including both prefixes, the source clauses and their disabled defaults. Charge $`8\binom{J}{3}`$ slots per complete layout on $J$ body names. The full cube always works as the relaxation. After basis acquisition, elimination takes $`O((q+n)^3)`$ bit operations. Uniform preparation and reflection on the surviving free names, reversible clause checks and their inverses, and final tag computation and completion all cost polynomial work per attempt. Include a check of the selected signed output. Use fair bits for every dyadic trigger and random length. On each individual history including a dead one, the all-count schedule costs at most $`1+A`$ times polynomial work in expectation. There is no polynomial bound here on its longest branch. The public schedule is valid even on an unsatisfiable source, where verified success is zero.

[Reproduction](../experiments/searching_a_public_bucket_without_the_witness_count_under_both_clocks.py) at `989b3b99b` aggregates the rank, consistency and hypergeometric occupation laws with rational arithmetic. For these counts the tags of any possible survivor set are independent over the binary field. Indeed the first coordinate gives the constant power and squaring the odd-power sums gives every missing even power up to the needed Vandermonde degree. Thus for $`X\gt0`$ the fraction of masks giving force is $`2^{1-X}`$. The finite tuned tests spend $q$ cap units at a single selected width in expectation, using the next power of two at or above $`\sqrt\mu`$ and a suitable coin. This tests larger constants than the safe two-count construction above.

For $`q=64`$, $`N=2^{62}`$, the following are rounded. Both costs use initiated caps. Only the trigonometric success display uses floating point before division and rounding.

| Policy | True count | Forced mean cap | Ordinary mean cap | Forced score |
|---|---:|---:|---:|---:|
| All counts | 1 | 1 | 0.978606 | 1.58943e-10 |
| All counts | 8 | 1 | 0.978606 | 4.78681e-10 |
| Width six | 1 | 0.159574 | 0.9375 | 1.76733e-10 |
| Width six | 8 | 3.623204 | 0.9375 | 4.00460e-9 |
| Width nine | 1 | 0.019947 | 0.9375 | 4.10038e-11 |
| Width nine | 8 | 0.486783 | 0.9375 | 9.99956e-10 |

On fourteen names with one and four marks the exact amplitude recurrence gives the same budget failure, with forced cap means about 0.13636 and 1.29921 at width four. There were 5,133 nonempty posterior tests over all counts and binary splits through six names. An early-stopping comparison alternates a Grover step with verification on a $`3/5`$ amplitude fraction. It checks all eleven square sizes $`4^j`$ through $`j=10`$. Seven have changed active costs. No large signed array was generated.

The [public translated ball](reading-a-forced-mask-by-searching-the-public-hash-bucket.md#a-public-formula-with-exponential-dilution) has four constrained names centered at nine and two free names. Its signed triples determine the center and the list of five affine sections. Testing each against the received rows by elimination finds a survivor whenever one exists, even though the affine hull is full. On 2,087 body names and 7,863 active clauses stored as signed offsets the reader completed twelve live returns across both polarities, rejected the opposite pins and declined six dead histories. The universal schedule was checked on the same buckets. Its score per live bucket can equal one when only one relaxed word survives. The section reader has forced score one on this entire growing family with polynomial public work.

[Lean](../lean/CountFreeBucketSearch.lean) checks the monotone tilt, rounding, absorption and first-crossing arithmetic. From the adjacent Mathlib checkout run `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/CountFreeBucketSearch.lean` with Lean 4.19. The declarations `CountFreeBucketSearch.rounded`, `absorb`, `firstCrossing` and `tilt` use `propext`, `Classical.choice` and `Quot.sound`. The probabilistic and query arguments are written proofs. The search covered random-length quantum search, input-dependent profiles and universal restarts. The additional step here is comparing different hidden counts by the initial expense of one empty run.

These limits apply to verified hits in a membership model. They leave prediction without a verified word and unrestricted public SAT computation open. No general polynomial reader or complexity class implication follows.
