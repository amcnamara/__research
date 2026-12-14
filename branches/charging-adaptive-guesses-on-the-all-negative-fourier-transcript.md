# Which adaptive guesses count against a hidden Fourier word?

This is the finite decision-tree step of [the hidden quadratic readout](listing-verified-words-after-a-quadratic-map-of-fourier-labels.md#adaptive-reads) at `2fc6771d`. A transcript with every equality reply set to negative may contain many more guesses than a real search that stops on success. An upper likelihood bound charges the former. A two-sided comparison also gives a bound in terms of actual stopped costs.

## The all-negative run

Let $M$ be the size of a nonempty target alphabet. The target $t$ is uniform. A sign table $x$ has law $`P_t`$ given this target. Choose a common reference $R$ on the same finite tables. Assume that for every cylinder $C$ specified by bits at $d$ distinct addresses,

```math
                   P_t(C)\le K(d) R(C).
```

A deterministic binary tree may read any sign bit, ask whether any proposed name equals the target, and return a finite set. It can continue on either answer, repeat an address and make arbitrarily many guesses up to its finite depth. Draw private coins independently to mix such trees.

Run the tree on $x$ using **negative answers to every equality**. Let $`d(x)`$ count the distinct sign sites on this path. Let $`U(x)`$ be the set of distinct equality proposals on the path together with the final list. Then

```math
    \Pr[\text{target returned}]
       \le \frac1M\mathbb E_{x\sim R,\ {\rm coins}}
                    [K(d(x))\,|U(x)|].                              \qquad (1)
```

The same bound applies to discovering the target early by changing a positive branch to return the confirmed guess. There is no independence assumption between the two factors inside the expectation.

**Formal argument.** Fix the coins. [Tree.caught](../lean/AdaptiveFourierGuesses.lean) proves that every real successful target belongs to $`U(x)`$. The first true equality encountered already puts that target in the all-negative set. If none occurs the runs agree. Record the ordered string of sign addresses and replies, and the entire set $`U(x)`$. Two tables give the same record precisely when one satisfies the other's address constraints. The forward implication is `Tree.follows` and the reverse uses structural induction in `Tree.same`. Equality nodes take their negative child on both runs. The resulting `Tree.leaf` statement holds even if an address is repeated.

For fixed target $t$, group tables by the realized record, as in `Tree.group`. Its total contribution to success is at most the sum of cylinder masses over records containing $t$. Apply the likelihood bound on each such cylinder, then sum over targets. This charges its reference weight exactly once per **distinct** proposed name. `AdaptiveFourier.adaptive` proves the resulting finite inequality, before division by $M$. It needs only nonnegative target weights and the cylinder premise. Equation (1) follows by division and averaging over coins. This gives the earlier worst-length result by taking uniform caps.

## If real trials stop on success

For a path, charge equality proposals in their actual order. At the end enumerate the output list in a fixed order as additional proposals. Stop on the first correct one. Repetitions of the same proposal are free for this lower bound. Write $Q$ for the resulting number of distinct proposals and $S$ for the number of distinct sign addresses read before stopping. This accounting permits the finder to send an entire list at a price of its length.

Suppose that on cylinders of at most $s$ distinct sign addresses,

```math
          R(C)/K\le P_t(C)\le K R(C),\qquad K\ge1.
```

Then, with real expectations under the uniform hidden target, its sign law and all private coins,

```math
 \Pr[\text{success}]
   \le \frac{2K^2}{M+1}\mathbb E Q
                 +\frac{\mathbb E S}{s+1}.                          \qquad (2)
```

First abort before a new distinct sign read would exceed $s$. This loses at most the second term by Markov and does not increase any actual charge. In the truncated all-negative run group by the sign history. The **order** of proposals is fixed once this history is known. Let $d$ now denote its number of distinct proposals. A target reached on new proposal number $j$ pays $j$, and every other target outside the list pays $d$. A real path can diverge earlier only at a correct guess, which stops it. Therefore the sum of the real charges over targets at any table in the cylinder equals

```math
          \sum_{i=0}^{d-1}(M-i)=d(2M+1-d)/2\ge d(M+1)/2.
```

The final bound is `AdaptiveFourier.stopped`. Apply the lower likelihood bound for that **whole all-negative cylinder** to each target's charge, including those whose real path ends before some of these signs are read. The charge is constant on the cylinder. Summing shows that the truncated real expected charge is at least $`(M+1)\mathbb E_R d/(2KM)`$. The upper comparison in (1) bounds its success by $`K\mathbb E_R d/M`$, proving (2). With a fixed global sign cap the tail term can be omitted.

For the [Gaussian orthant comparison](listing-verified-words-after-a-quadratic-map-of-fourier-labels.md#adaptive-reads) the lower estimate follows from the same eigenvalue sandwich. Use the larger determinant and the smaller covariance multiple in the exponential. Its orthant probability is again invariant under scalar rescaling. Thus the same factor works on both sides. In particular $K=2$ suffices under the parent's budget $`s^2\alpha/\gamma\le1/4`$. If measured heavy mass gives success probability at least $2p/3$ averaged over the hidden law as there, (2) forces either $`\mathbb E Q\ge p(M+1)/24`$ or $`\mathbb E S\ge p(s+1)/3`$. These are averages over that **whole** law. No cost promise just on its heavy subpopulation is used.

## Checks on the distinction

With the same uninformative sign law on every target, guess the complete alphabet in order. Success is one and the real stopped average is $`(M+1)/2`$. The sharp constant at $K=1$ in (2) is attained. At $M=16$ substituting the stopped average in (1) would give the false upper bound $17/32$.

An upper comparison alone also cannot in general replace the two-sided premise in (2) with any universal constant. Use a fair reference sign bit and make it positive exactly for target zero. The upper likelihood ratio is at most two. Propose zero if positive and give up otherwise. Both success and actual expected charge equal $1/M$, contradicting any fixed multiple of the latter divided by $M$ as the alphabet grows. Under the reference, the proposal is made with probability one half and (1) holds with equality.

[The exact test](../experiments/charging_the_all_negative_fourier_transcript.py) also uses eight targets and eight sign tables. Give table $t$ probability $3/10$ at target $t$ and every other table $1/10$. A search with repeated addresses and repeated equality proposals has four all-negative leaves at cap three. Its success is $29/80$ against reference upper bound $57/80$. Its actual average charge is $213/80$ against the leafwise lower bound $33/16$. The check compares every table and every target at caps zero through three.

Run the first command at repository root and the second in sibling `../math` at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

```sh
python3 -B experiments/charging_the_all_negative_fourier_transcript.py
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/AdaptiveFourierGuesses.lean
```

[Lean 4.19](../lean/AdaptiveFourierGuesses.lean) verifies seven declarations. `Tree.caught`, `Tree.follows` and `Tree.same` use `propext` and `Quot.sound`. The remaining four additionally use `Classical.choice`. [Captured question](../metrics/lean-search-benchmark/captures/charging-each-adaptive-equality-guess-by-the-all-negative-transcript.json). The Gaussian premise, coin averaging and two-sided charging argument beyond the stopped arithmetic are separate. This result charges a specific oracle interface. It gives no lower bound against inspection of the sign description.
