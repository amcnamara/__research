# How much an actual hash helps verified search

Fix the [public history experiment](one-witness-from-the-average-over-forced-histories.md#one-activated-input) on a satisfiable proper ternary formula with $n$ names and $M$ solutions. Grant a polynomial-time construction of a binary affine superset of the solutions of size $`N=2^R`$. The whole cube is always available. Write $`\alpha=M/N`$ and use base-two logarithms.

**A concrete reader.** Search the intersection of the superset and the history's hash. Verify a surviving word, return its indicated sign on success, and flip a fresh fair coin on every failure. Its signed correlation on forced histories equals its conditional verified success $`\delta`$. Write $U$ for the unconditional probability of returning a verified survivor. For a fixed positive integer cap $L$ of search iterations including verification, put $`a=\min(1,L^2\alpha)`$. The randomized stopping rule below gives

```math
\delta\asymp a(1+\log(1/a)),\qquad
U\asymp \frac{a}{q}\left(1+\log M+\log(1/a)\right).
\qquad (1)
```

Here $`q=2^{\lceil\log(n+2)\rceil}`$. Constants in the comparisons are absolute. Search before hashing finds an original witness with probability comparable to $a$. Thus the forced score can gain a logarithmic factor. This gain cannot turn a superpolynomially small density into inverse-polynomial correlation at polynomial cost. A pre-hash witness also need not survive the later rows.

**Two different expected costs.** In a comparison model the solution set is a uniform hidden $M$-subset of the known affine space. Access is by membership queries. Supply the actual history including the mask and polarity. Allow any adaptive quantum search but require a verified surviving word for credit, with the same fair fallback. Average over the set as well as the history. Then (1) gives the optimal orders at a worst-case cap. With expected query budgets $`A,B\ge1`$ on forced and ordinary histories respectively, put $`A_*=\min(A,qB)`$. The optimal forced score has order

```math
\min\left\{1,\ (A_*^2\alpha)^{1/3},\space
                 \sqrt{q\alpha A_* B}\right\}.
\qquad (2)
```

Allow $`B=\infty`$ if only the conditional clock matters. At equal budgets $T$ the separate ordinary clock starts costing an additional factor when $`T^2\alpha\lt q^{-3}`$. Achieving (2) uses a scale for $M$. The fixed-cap reader needs none. The constructions giving the lower estimates work on each actual formula. The upper estimates for arbitrary search procedures refer **only** to hidden membership. Even the exact affine hull can miss a deterministic public shortcut.

## What is prepared

Use [the existing public parser](passive-parity-examples-with-the-verifier-in-view.md) to locate the original signed clauses in the two trial layouts. The two prefixes reveal the same history and opposite pins. This assumes the specified ordered activation positions. For example, group signed clauses by triple, extract every affine relation of the remaining local truth table by testing all eight linear forms, and combine by binary elimination. This procedure can give a strictly larger space than the affine hull. An inconsistent relaxation rejects. A public description with a better guaranteed superset also works.

There are two independent uniform indices $`u,v\in[0,q)`$. Use width zero for $`v\lt4`$, otherwise width $`m=u`$, keeping all unused rows in the history. Each width has probability between $`1/(2q)`$ and $`5/q`$. The first $m$ independent uniform affine rows must vanish. Write $X$ and $Y$ for the numbers of surviving genuine and relaxed words. At fixed width put $`\lambda=M2^{-m}`$ and $`\mu=N2^{-m}`$. Pairwise independence gives $`\mathbb E X=\lambda`$, $`\mathbb E X^2\le\lambda^2+\lambda`$ and $`\mathbb E Y=\mu`$.

On the relaxed free coordinates the matrix has independent uniform entries, with independent uniform constants. At rank $r$ consistency has probability $`2^{r-m}`$ and then $`Y=2^{R-r}\ge\max(1,\mu)`$. The rank probability is

```math
 2^{-mR}\prod_{j=0}^{r-1}
 \frac{(2^m-2^j)(2^R-2^j)}{2^r-2^j}.
```

Count factorizations through a space of dimension $r$ and divide by its number of ordered bases. Conditional on a given true word surviving, the same rank law holds but the constants are fixed by the matrix. This distinction matters on narrow buckets.

When inconsistent, skip search. Otherwise put Hadamards on the free names, compute the unique affine extension reversibly and test the actual clauses. Uniform reflection uses preparation, inversion and a zero test. A phase query needs at most two Boolean membership calls with clean workspace. Finish by measuring and checking the candidate. Compute the original tag $`E(x)`$, answer $`z+h\cdot E(x)`$ over the binary field with the received mask $h$ and polarity $z$, complete all deterministic gate names and check both modular constraints on the selected layout. Charge the full $`8\binom{J}{3}`$ slots for $J$ body names and both trial prefixes, polynomial deterministic tag work and elimination, and polynomial reversible work per attempted query. Elimination on the restricted space uses $`O((n+q)^3)`$ bit operations after acquiring its basis. Grover iterations use only binary arithmetic, Hadamards and signs. A rounded-down power-of-two cap suffices for bounded fair-bit sampling. Query estimates omit this polynomial overhead. The ordinary runtime includes it even on dead histories. No solution is reported on an unsatisfiable input.

## Counting the two kinds of success

For a surviving bucket let $`d=X/Y`$ and $`\theta=\arcsin\sqrt d`$. Set the density to zero on empty relaxed buckets. Half the time sample directly, otherwise choose a uniform integer $`0\le j\lt L`$ and do $j$ Grover iterations. Including the final check, the success is

```math
 s_L(d)=\frac d2+\frac1{2L}\sum_{j=0}^{L-1}
       \sin^2((2j+1)\theta)\asymp\min(1,L^2d).
```

Grant [Boyer, Brassard, Høyer and Tapp, Lemma 2](https://arxiv.org/pdf/quant-ph/9605034v1#page=3). The plain draw handles $`d\ge1/4`$. Below that density the random length has success at least a quarter when $`L\sin(2\theta)\ge1`$. Otherwise $`2L\theta\le\pi/2`$ and the linear lower bound on sine applies to every term. The upper bound follows from $`|\sin(j\theta)|\le j\sin\theta`$ for nonnegative integers $j$.

Write $F$ for the forced event. Grant [the aggregate calculation](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced), including its use of [Valiant and Vazirani, Theorem 2.5](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=5). At fixed hash the fraction $f$ of forced masks is zero on empty buckets and the reciprocal of the affine tag hull size otherwise. Thus $`fX\le1`$, singleton buckets have $`f=1`$ and $`p=\Pr(F)\in[3/(32q),18/q]`$.

For $`a\lt1`$, at each width the joint probability of force and verified success is at most

```math
 \min\left\{\lambda,\ \frac{4L^2}{\mu}\min(1,\lambda)\right\}.
```

Indeed use $`s_L(d)\le4L^2X/\mu`$ and $`\Pr(X\gt0)\le\min(1,\lambda)`$. On widths with $`\lambda\ge1`$ the second term sums geometrically to $`O(a)`$. Thereafter sum $`\min(\lambda,4a)`$. Width weights and division by $p$ give the first upper in (1). For $`a=1`$ simply bound by one. Dropping the force condition gives at each width at most $`\min(1,4L^2\alpha,\lambda)`$, giving the second upper.

For the lower estimates start at $`m_0=\lceil\log M\rceil+1`$. On every width from there through $`m_0+\lfloor\log(1/a)\rfloor\le R+1\le q-1`$, the mean lies in $`(a/4,1/2]`$. Given survival of any particular solution, the expected number of other survivors is at most $`\lambda`$ and the expected relaxed size at most $`1+\mu`$. Thus with conditional probability at least a quarter it is the only survivor and $`Y\le4(1+\mu)`$. Sum the disjoint events over true words. Each width contributes at least a constant times

```math
 \lambda\min\{1,L^2/(1+\lambda/\alpha)\}\ \gtrsim\ a
```

before width weighting to both joint and ordinary success. Finally on widths with $`\lambda\ge1`$, Cauchy gives $`\Pr(X\ge\lambda/2)\ge1/8`$ while $`\Pr(Y\gt16\mu)\le1/16`$. This supplies the remaining early contributions to $U$.

## What a hidden verifier gives away

Take the hidden-set model of (2). The prior is independent of public coins, and the hashes, tags, ambient space and its basis are free. Replace source inspection by a reversible Boolean membership query, counted also on verification. Queries outside the bucket are allowed. There is no extra description of the hidden set or accepted answer. Compare [Zalka's fixed-budget single-mark result](https://arxiv.org/pdf/quant-ph/9711070v2#page=2). We need multiple marks, a mask that can change the prior, and two budgets.

### A fixed maximum

Given the public hash, the count $`X=k\gt0`$ and a mask, divide the $Y$ relaxed survivors into two known classes of sizes $`y_0,y_1`$ by their indicated bits. The probability that all $k$ solutions inside this hash lie in class $i$ is

```math
 P_i=\binom{y_i}k\bigg/\binom Yk.
```

These disjoint cases exhaust $F$. Within each case we may even reveal $k$, the class and the genuine solution set outside the bucket. The remaining unknown set is uniform of size $k$ in $`y_i`$ places.

For this last search, $L$ queries give success at most $`(2L+1)^2 k/y_i`$. Telescope against the run with no marks in the class. Its queried squared norm on a uniform $k$-set has mean at most $`k/y_i`$ at each step. Each oracle replacement changes the final state by at most twice the corresponding norm, and a guess in the empty run hits with probability at most $`k/y_i`$. The triangle inequality in root mean square gives the bound. This comparison run merely defines the intermediate states of the capped circuit.

Divide each $`P_i`$ by $`y_i`$, treating an empty class term as zero. The larger class has the larger quotient since the ratio is proportional to $`\binom{y_i-1}{k-1}`$. Its size is at least half of $Y$. Hence

```math
 \sum_i P_i\,k/y_i\ \le\ 4k(P_0+P_1)/Y .
```

Averaging over masks gives $`\mathbb E_h(P_0+P_1)\le1/k`$ by the tag bound for every genuine set. Thus the fixed upper proof of (1) still works up to constants. For ordinary success omit all conditioning by class and apply the same empty-run argument with $Y$ places. Access to the mask is harmless in that unconditioned comparison.

### Two priors at the same public input

We use the Gram difference from [Belovs and Yolcu, version one, Theorem 7.4 and equations (7.4)–(7.5)](https://arxiv.org/pdf/2301.02003v1#page=25). Treat a stopping computation by retaining all branches and querying only on the active branches. Its mean query count is the sum of the active squared norms. All upper bounds first apply to arbitrary finite truncations with zero credit on unfinished branches and then by limits. This uses actual expected calls, including verification. Queries made after a failure are charged.

Fix public data and two priors $`\nu_1,\nu_0`$ for the unknown marks on a domain of interest. All other membership values agree. For independent sets $`S,S'`$ drawn from these priors let $`C_1,C_0`$ denote their respective mean counts. Suppose each address is marked under either prior with probability at most $g$, and under the second with probability at most a half. Let $s$ be the verified success under the first prior, with credit only for marked addresses in this domain. Then

```math
 s\le16\sqrt{g C_1 C_0}.
\qquad (3)
```

To see this, write $`v_S(x)`$ for the vector querying address $x$, stacking the active pieces from all query steps. Its squared norm summed over addresses is bounded by the call charge. The oracle products differ from the identity only on the symmetric difference and there by norm at most two. Thus the absolute loss of inner product is bounded by

```math
 2\sum_x(1_{x\in S}+1_{x\in S'})\|v_S(x)\|\|v_{S'}(x)\|.
```

Each of the two sums before the leading factor costs at most $`\sqrt{g C_1 C_0}`$ in expectation. For the first, put the indicator on the second squared norm in Cauchy and use independence. For the other interchange priors. The mean squared final distance costs at most twice the mean absolute loss. But the projection onto verified outputs in $`S\setminus S'`$ kills the second state and retains at least $`s/2`$ on average from the first. This proves (3).

For each full public history $w$ put $`p_w=\Pr_S(F\mid w)`$. On the positive histories use first the prior conditioned on $F$ and then the original prior. We may assume $`\alpha\le1/2`$ since otherwise (2) has constant order. Take $`g=\alpha/p_w`$ by the ordinary uniform-set prior. Multiply (3) by $`p_w`$ and average over $w$. One more Cauchy gives, with $`A_0,B_0`$ the actual means,

```math
 p\delta\le16\sqrt{\alpha\,
       \mathbb E_w[p_w C_1(w)]\,\mathbb E_w C_0(w)}
 \le16\sqrt{\alpha p A_0 B_0}.
```

Since $`p A_0\le B_0`$, this proves the square-root term of (2). The argument compares the two priors with the very same algorithm. A free indicator of whether a history is forced would invalidate this comparison.

### The conditional budget alone

First consider the ordinary density on forced histories. For $`0\lt r\le1`$,

```math
 \Pr(d\gt r\mid F)=O(\alpha/r).
\qquad (4)
```

On widths with $`r\mu\gt1`$, the event requires $`X\gt r\mu`$ so $`f\le X/(r\mu)^2`$. Sum the per-width bounds $`\lambda/(r\mu)^2`$ geometrically. For $`r\mu\le1`$ sum $`\lambda`$ instead. Both sums are $`O(\alpha/r)`$ before multiplying by the maximum width weight and dividing by $p$.

For the hidden prior, reveal the class and exterior as in the fixed proof. Let $`d'=k/y_i`$ in the realized forced class. Bound (4) remains true for $`d'`$. It is immediate for classes of size at least $`Y/4`$ by using $`r/4`$ in (4). For a smaller class, the mask must be unbalanced. Its bits on distinct relaxed survivors are pairwise independent and fair since their tags are distinct and nonzero. Thus by Chebyshev the probability of this imbalance is at most $`4/Y`$. Given $k$ and the split, the probability of all $k$ falling in the small class is at most $`y_i/Y`$, which on the event of interest is at most $`k/(rY)`$. The extra joint probability per width is therefore bounded by

```math
 \frac{4\lambda}{r\max(1,\mu)^2}.
```

Again sum geometrically on either side of $`m=R`$ and apply the same weights.

Within each realized class use (3) with both priors the uniform $k$-set there. If $`d'\gt1/2`$ simply use success at most expected calls because of mandatory verification. Thus the conditional contribution below threshold $r$ costs at most $`16 A_0\sqrt r`$. Above it use (4) for $`d'`$. Choose $`r=(\alpha/A_*)^{2/3}`$ and use $`A_0=O(A_*)`$ to obtain the cubic-root term in (2). This estimate allows full adaptivity. Merely truncating the clock at a multiple of $`A/\delta`$ as in the [delayed reply test](what-a-delayed-reply-costs-on-a-forced-public-history.md) and using (1) could introduce an extra logarithm.

### Attaining the tradeoff

Take a known size $M$ for this calibration. Put

```math
 b=\min(1,(A_*^2\alpha)^{1/3}),\qquad
 c=\max\{b,A_* /(qB)\}.
```

Use just width $`m_0+\lfloor\log(1/c)\rfloor`$. This is a legal width with $`c/4\lt\lambda\le c/2`$. Use cap $`L\asymp\sqrt{c/\alpha}`$ and on that width trigger the search independently with probability

```math
 \rho\asymp\min(1,A_* /(cL)).
```

Skip otherwise and use a fair answer. Here $`c\ge\alpha`$. Rounding the scales to powers of two and shrinking the trigger probability by an absolute constant suffices for both budget inequalities. The width occurs with probability comparable to $`1/q`$ ordinarily and to $c$ given force, by the singleton estimate and $`\Pr(X\gt0)\le\lambda`$. On the favorable singletons $`Y\le4(1+\mu)`$, so the cap buys constant success. Thus

```math
 \delta\asymp\rho c,\qquad U\asymp\rho c/q,
 \qquad A_0=O(\rho c L),\qquad B_0=O(\rho L/q).
```

These give (2) by substitution. Charging the entire initiated cap even on an inconsistent relaxed bucket still suffices. If only $A$ is bounded the unconditional charge may be very large. Acquiring the scale of $M$ is a separate operation on a public formula. For the mere inverse-polynomial criterion there is no need to know it. One uniform trial already works at inverse-polynomial density.

In fact the cubic-root upper also applies on **each fixed public formula** if only the cap can be changed by public computation. Use the same uniform trial and randomized Grover rule, giving $`s_L(d)\le2L\sqrt d`$, and (4) directly. The mean initiated cap is charged. Changing the proposal distribution can escape this restriction.

## A public formula with exponential dilution

Choose $`3\le k\le n`$ constrained names, a translated center on them and leave the rest free. On each triple of constrained names forbid exactly the four assignments differing from the local center in at least two positions. Read and check these signed tables. Each allowed local majority gives the center on that triple. Check agreement on every occurrence, presence of every triple on the inferred support and absence of other source constraints.

The solutions have at most one deviation on the $k$ names. The full affine hull is the entire cube since the center and every single flip occur. Thus $`M=(k+1)2^{n-k}`$ and $`\alpha=(k+1)2^{-k}`$ even for the tightest affine superset. For $`k=\lfloor n/2\rfloor`$ both the true size and the dilution grow exponentially. Yet the direct solver can print the center before hashing. For a history try its $`k+1`$ possible sections and solve the remaining hash equations by elimination. This finds a genuine survivor on every live history and detects every dead one, with the same public checks. The forced score is one. On affine sources the [earlier exact parity solver](passive-parity-examples-with-the-verifier-in-view.md) already suffices. The signed gate list matters on the nonlinear example.

## Reproduction and scope

[Exact calculations](../experiments/reading_a_forced_mask_by_searching_the_public_hash_bucket.py) at `31257e6ae` aggregate all $`2^{34}`$ width and row seeds on three names by relaxed support. They cross-check the complete rank and consistency law and count all $`1{,}024`$ masks per support. Both polarities have equal forced weight. At one trial the values rounded to six decimals are

| True source | Relaxation | Forced score | Ordinary verified yield | Before hashing |
|---|---|---:|---:|---:|
| even parity | exact | 1 | 0.712340 | 1 |
| one hot | full cube | 0.455790 | 0.286048 | 0.375 |
| one hot | odd parity | 0.784464 | 0.534255 | 0.750 |
| radius one | full cube | 0.584641 | 0.381398 | 0.500 |

Caps two and four use exact amplitude recurrences. Larger caps need not improve the particular randomized stopping rule monotonically. Separate physical tests checked 34 accepted marked words and 14 dead cases. Both signs and an opposite-pin rejection were included. The six-name translated example used 2,087 body names and 7,863 active clauses. These use the sparse signed offsets with fixed disabled defaults, without materializing the cubic array. The class comparison passed 46,288 choices.

For one mark on 36 names in the full cube, compare width 13 at cap 4,096 with width seven at cap 32,768 triggered once in 512. Both cost about 0.079787 cap units given force. On ordinary histories the costs are 60 and 0.9375 respectively. The corresponding forced scores are about $`5.37\cdot10^{-6}`$ and $`6.72\cdot10^{-7}`$. The rank weights and costs are rational and the last trigonometric displays are floating point. No 36-name activation was printed.

[Lean](../lean/ForcedBucketPrices.lean) checks the two-class inequality, high-density charge, expectation split and weighted Cauchy step at trust zero. From the adjacent Mathlib checkout with Lean 4.19 run `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/ForcedBucketPrices.lean`. The declarations `ForcedBucketPrices.colors`, `tail`, `split` and `joint` depend on `propext`, `Classical.choice` and `Quot.sound`. The quantum query and probability arguments above are mathematical proofs. Relevant searches covered linear isolation, CNF plus XOR counting, quantum search with advice, random stopping and input-dependent query costs. The additional calculation here is the forced-law weighting and the matching two budgets. Priority is open.

This supplies no general high-density relaxation, response predictor without a survivor, or polynomial SAT algorithm. The [conditional implication](one-witness-from-the-average-over-forced-histories.md) still needs a reader on all satisfiable inputs and retains $`P=\mathrm{BQP}`$ as an external premise on the quantum route.
