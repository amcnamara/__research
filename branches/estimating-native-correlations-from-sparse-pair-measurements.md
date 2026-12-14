# Estimating the native Gram matrix from a sampled set of pairs

Let $n$ be the number of sites with positive endpoint weights $`w_i`$, where the weights sum to one. Let $G$ be their tracial correlation matrix, $`W=\mathop{\mathrm{diag}}\nolimits(w)`$, and $`K=W^{1/2}GW^{1/2}`$. Assume access to independent preparations that return a sign product $`Z\in\{-1,1\}`$ with mean $`G_{ij}`$ for a requested pair. For two sequential binary projective measurements at trace, the expectation is $`\tau(A_iA_j)`$ even if the two sites do not commute.

**Theorem.** For $`0<\epsilon\le1`$ and $`0<\alpha<1`$, an unbiased estimator of $K$ has operator error at most $`\epsilon`$ with probability at least $`1-\alpha`$ using $`O(n\log(2n/\alpha)/\epsilon^2)`$ pair measurements. This holds for arbitrary endpoint weights. For an input of length $`N\ge n`$, taking $`\epsilon=1/\sqrt{\log(N+2)}`$ and $`\alpha=(N+2)^{-c}`$ for any fixed $`c>0`$ uses $`O_c(n\log^2(N+2))`$ measurements. A single site gives $K=(1)$ directly.

## Sampling and concentration

For $`n\ge2`$, choose a site with law $w$ and a second site uniformly among the others. The unordered pair $i,j$ has probability $`q_{ij}=(w_i+w_j)/(n-1)`$. On each draw use a fresh preparation, including when a pair repeats. Record the symmetric matrix

```math
 X=\frac{\sqrt{w_iw_j}\,Z}{q_{ij}}
      (e_i e_j^\top+e_j e_i^\top).
```

Its mean is $B=K-W$. The two nonzero entries have absolute value at most $(n-1)/2$ by the arithmetic-geometric mean inequality, so this also bounds $`\|X\|_{\rm op}`$. The matrices $K,W$ are positive semidefinite with trace one, which gives $`-I\preceq B\preceq I`$ and $`\|X-B\|_{\rm op}\le n`$. Squaring a sample leaves just two diagonal entries. In particular,

```math
 (\mathbb E X^2)_{ii}
 = (n-1)\sum_{j\ne i}\frac{w_i w_j}{w_i+w_j}
 \le (n-1)\sum_{j\ne i}w_j \le n-1.
```

Centering gives $`\mathbb E(X-B)^2=\mathbb E X^2-B^2\preceq(n-1)I`$. Set $`\widehat K=W+M^{-1}\sum_{a=1}^M X_a`$ for $M$ independent draws. Apply matrix Bernstein to the centered sum and its negative. The resulting failure probability is at most

```math
 2n\exp\!\left(-\frac{M\epsilon^2}{2(n-1+n\epsilon/3)}\right).
```

This proves the sample bound. The classical computation can store the sampled entries and the known diagonal. With rational input weights the scale of each draw can be evaluated to additive $`o(\epsilon)`$ in polynomial bit time. This changes the operator norm of the final average by at most the same rounding tolerance. [Tropp, *User-friendly tail bounds for sums of random matrices*, Theorem 1.4](https://tropp.caltech.edu/papers/Tro11-User-Friendly-preprint.pdf)

## Scope of the measurement bound

Even rank-one data can require linearly many pair queries to estimate the matrix. Consider uniform endpoint weights and scalar observables $`s_i I`$ with independent fair hidden signs $`s_i`$. Then each pair answer is the exact product $`s_i s_j`$ and $`K_s=ss^\top/n`$. An adaptive algorithm making $M=o(n)$ queries touches at most $2M$ signs. Condition on its random coins and its complete transcript. In two independent draws $s,t$ from this conditional law, all untouched signs remain independently fair. The touched coordinates contribute at most $2M/n$ in absolute value to $`s^\top t/n`$, and the untouched sum divided by $n$ has variance at most $1/n$. Thus $`s^\top t/n\to0`$ in probability. The operator distance of these rank-one projectors is $`\sqrt{1-(s^\top t/n)^2}\to1`$.

If a transcript-based estimator were within $1/4$ of the true matrix with probability at least $2/3$, its probability of being within $1/4$ of both independent completions would be at least $(2/3)^2$, by conditioning and Jensen's inequality. Their distance would then be at most $1/2$, a contradiction. This lower bound concerns recovery of $K$ using only pair queries. A decoder with access to a printed formula has additional information.

For the signed ternary NAE decoder, the upper bound supplies the operator accuracy needed for five-direction reconstruction with arbitrary endpoint weights. If a uniform polynomial-time quantum constructor supplies independent pair circuits for a common tuple on every YES of the gap reduction, and its true weighted spectral tail past five, mean local commutator error and mean sequential rejection all tend to zero, the decoder gives SAT in BQP. Under the external premise $`P=\mathrm{BQP}`$ this would imply $P=NP$. The constructor remains open. [Weighted reconstruction](robust-extraction-from-five-tracial-coordinates.md#only-the-endpoint-weighted-spectrum-is-needed)

For four qubit observables and endpoint weights proportional to $1,4,9,64$, the exact control sums every pair and every possible outcome, tests unbiasedness entry by entry, and checks the two concentration parameters. [Exact control](../experiments/sparse_native_pair_measurements.py)
