# Every adversarial ternary predicate on one critical support

Let $H$ be a uniform simple set of $`q\sim c n^{3/2}`$ proper triples for **any fixed** $`c>0`$. With probability tending to one this single support has the following property. Assign an arbitrary rational cost table in $`[0,1]^8`$ to every triple, including tables chosen after seeing all of $H$. For every fixed additive tolerance, a deterministic polynomial-time algorithm computes a named word and a lower bound on optimal cost whose difference is at most that tolerance times $q$. On arbitrary inputs its reported interval is sound. Only the high-probability guarantee of a narrow interval uses an external random-refutation theorem.

On a proper ordinary-clause input, put the same positive number of clauses on each sampled triple and choose every literal sign arbitrarily. With probability tending to one, the following conclusions hold simultaneously over all such signs and all indicated edits to the individual clauses. An edit is a replacement, insertion or deletion. The algorithm sees the edited input alone.

| Task | Fraction of original clauses that may be edited |
|---|---|
| Estimate the true unpinned mean at $`2^{-22}`$ on the numbered robust print and $`2^{-26}`$ on either anonymous microscopic print | $`2^{-17}`$ |
| Produce a word passing the original strict verifier on every satisfiable **received** input | $`30\%`$ |
| Produce a word passing the strict verifier if the original signing was satisfiable, allowing the received input to have positive minimum | $`7\%`$ |

This strengthens the preceding clean-plant transfer by allowing all signs on the same support. D'Orsi and Trevisan, CCC 2023, Theorems 3–4, already give randomized approximation with adversarial signs at sample count at least $`n^{k/2}/\epsilon^2`$ and additive error $`O(\epsilon)`$. Their local-to-global correlation argument motivates this test. Here the relaxation level can increase at fixed density constant, allowing arbitrarily small fixed error at that density. The argument gives a support-only sufficient condition, an a posteriori bound on every input, and a price for arbitrary new clauses. [Earlier physical certificate and external refutation dependency](certifying-the-physical-mean-after-adversarial-ordinary-clause-edits.md) · [D'Orsi and Trevisan, Theorems 3–4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol264-ccc2023/LIPIcs.CCC.2023.27/LIPIcs.CCC.2023.27.pdf)

## A sufficient condition on any unsigned support

Let $K$ be the uniform distribution on the $`\binom n3`$ proper triples. Write $H$ also for the observed scope distribution, and $`D[g]=\mathbb E_H g(e)-\mathbb E_K g(e)`$. For even $`d\ge6`$ use its unsigned cubic discrepancy
```math
              \beta=\sup_{\nu}\left|D[\nu(x_e)]\right|,\qquad x_e=\prod_{i\in e}x_i ,
```
over degree-$`d`$ normalized Boolean pseudoexpectations. One rational optimization bounds $`\beta`$ from the supplied scopes, since simultaneous spin reversal changes the sign. On simple uniform supports at the stated critical density, $`\beta`$ is at most any prescribed fixed positive number with high probability, for large enough fixed $d$. This uses the balanced disjoint-sample comparison in the preceding proof and Schmidhuber–Hastings v1, Theorem 2.5/Corollary 10.4. Neither the predicate tables nor the solution of their relaxation enters that event. [Support transfer and rational optimizer](certifying-the-physical-mean-after-adversarial-ordinary-clause-edits.md) · [External preprint](https://arxiv.org/html/2607.29672v1)

Given a feasible $`\nu`$, let $`\pi`$ be the true independent product law with its one-site marginals. Define $`u_S=\nu(x_S)-\pi(x_S)`$ for a set $S$. For any two degree-$`d`$ functionals with Boolean moment sequences $v,w$, the sequence $`(v_S w_S)_S`$ is again feasible. Its unit-diagonal moment matrix is the entrywise product of the two originals, a Gram matrix of tensor products of their Gram vectors. For triples, $`u_e^2`$ is the linear combination of the moment sequences of $`\nu*\nu,\nu*\pi,\pi*\pi`$ with coefficients $1,-2,1$. It follows that
```math
  |D[u_e^2]|\le4\beta. \qquad (1)
```

For the pair shadow, replace each spin independently by one or its original value with equal probabilities. Also average the two global orientations of the surviving original spins. For any functional these operations produce feasible functionals, by restriction, sign changes and convex averaging. Their average cubic on $e$ is $`(1+\sum_{p\subset e,|p|=2}\nu x_p)/8`$. The discrepancy of the constant is zero. Applying the resulting bound to the three product sequences gives
```math
    \left|D\left[\sum_{p\subset e,|p|=2}u_p^2\right]\right|\le32\beta. \qquad (2)
```
These two inequalities quantify over every feasible $`\nu`$, including one chosen using the predicates and pins.

## From entropy to a deterministic word

Optimize the received objective over Boolean moments of degree $d+2t$ to normalized additive precision $`\lambda`$. Keep the feasible solution and its rigorous dual upper on the negated loss. Choose $j$ uniformly from $`0,\ldots,t-1`$. For analysis sample $j$ independent uniform original indices with replacement and draw their bits from the common local marginal. Condition on that event of positive probability to obtain $`\nu`$ of degree at least $d$. Concretely multiply a polynomial by the pin indicator and divide by its mass. Positivity of the conditioned square follows by squaring the original polynomial times the pin indicator, which is idempotent. Averaging the conditioned laws restores the starting objective exactly, also for clauses on fresh sites.

Let $`h_j`$ be the expected conditional entropy in nats of a further uniform site's bit after $j$ sampled pins. The required marginals exist and are consistent because all local atom indicators are Boolean squares. The sequence decreases from at most $`\log2`$. For three more independent indices, the expected divergence of their joint law from the product of their marginals equals $`2h_j-h_{j+1}-h_{j+2}`$ by the chain rule, including index coincidences. Averaging in $j$ gives at most $`3\log(2)/t`$. The three indices are distinct with probability at least $1/2$ for $`n\ge6`$. Condition on distinctness and use nonnegativity of divergence. For any pair or triple inside these three, its spin expectation differs from the product expectation in square by at most twice that divergence (total variation and Pinsker). Consequently, for a complete proper triple, the expected sum of the four squared moment differences is at most $48/t$. Equations (1) and (2) transport this to $H$:
```math
     \mathbb E_{\rm pins}\mathbb E_H\left[u_e^2+\sum_{p\subset e,|p|=2}u_p^2\right]
                  \le 48/t+36\beta=:L^2 . \qquad (3)
```
For $`n<6`$ the original population can instead be completely pinned. The certificate may still use arbitrary fresh received names.

For a local table in $`[0,1]`$, the four Walsh coefficients on pairs and the triple have squared sum at most $1/4$, by Parseval and the variance bound. Singletons and constants have equal expectations under $`\nu`$ and $`\pi`$. Cauchy–Schwarz in its four terms, then over branches and scopes, shows that independent rounding costs at most $L/2$ more than the relaxed optimum per table, plus $`\lambda`$. An ordinary OR has four such coefficients of magnitude $1/8$, giving $L/4$. This bound also applies to any subcollection of retained original ORs, normalized by the **original** clause count: the average retained table on each scope has its four coefficients bounded by $1/8$ even when all its clauses were removed.

The deterministic algorithm enumerates every set of at most $t$ received names and all of its positive-mass value patterns. For each, it computes the exact singleton marginals and fixes the bits successively to minimize conditional expected total received cost under the independent product. The best scored word does at least as well as the average in the proof. Repeats in a pin list give the same branch as its distinct pins. Any original names lost through edits can be extended as independent fair signs. Pinning them does not change any received marginal, so all necessary branches still occur. The algorithm needs neither the old set of names nor the edits. Fixed degree, fixed $t$ and fixed precision give polynomial time on every input by the bounded rational optimizer. Tables are rational with input bit length accounted for. On arbitrary inputs the scored word and relaxed certificate still bracket the optimum. [Propagation rounding, exact marginals and support diagnostic](../experiments/rounding_adversarial_tables_on_one_ternary_support.py)

## What an arbitrary new clause costs

Write $`p_1,p_2,p_3`$ for the three false-literal marginals. The joint failure probability under $`\nu`$ is at least $`\max(0,p_1+p_2+p_3-2)`$. The independent product fails with probability $`p_1p_2p_3`$. Their difference is at most $8/27$. For sum at most two apply AM–GM. Above two the function $`p_1p_2p_3-\sum p_i+2`$ is nonincreasing in each coordinate, so reducing to sum two upper-bounds it. The distribution uniform on the three words with exactly two false literals attains equality. This is the sharp price for one arbitrary new OR for this rounding comparison.

If $m$ was the original count and $m'$ is the received count after at most $`\tau m`$ edits, at most $`\tau m'`$ received clauses are new or replaced. Indeed, if $D$ original clauses are deleted without replacement and $A$ new or replacement clauses remain, then $`A+D\le\tau m`$ and $`m'\ge m-D`$. Also $`m/m'\le1/(1-\tau)`$. Applying (3) to the retained clauses and the preceding one-clause inequality to the others gives the received normalized bracket width
```math
     (u-l)/m'\le L/[4(1-\tau)]+(8/27)\tau+\lambda . \qquad (4)
```
Here $l$ is the ceiling of the nonnegative certified lower on total cost and $u$ is the scored old OR word. Take $`t=2^{44}`$, $`\beta\le2^{-44}`$ and $`\lambda=2^{-25}`$. Then $`L\le\sqrt{84}\,2^{-22}`$. At $`\tau=2^{-17}`$, (4) is less than $`2^{-18}`$, which gives both registered physical tolerances by the previous calibration. On a satisfiable received input $l=0$, so $`\tau=3/10`$ gives $`u<3m'/32`$. If the pre-edit input is satisfiable, its word loses at most $`\tau m'`$ among the received rows. At $`\tau=7/100`$, adding this to (4) again gives the strict pass. At suitably increased fixed levels the respective sufficient strict rates are every $`\tau<81/256`$ and every $`\tau<81/1120`$. These are sufficient edit rates; optimality here is asserted only for the individual $8/27$ comparison. [Numbered and anonymous calibrations](certifying-the-physical-mean-after-adversarial-ordinary-clause-edits.md)

The density can vary. For fixed $`\gamma>0`$, $`n^{1+\gamma}\le q\le C n^{3/2}`$, choose $`\ell=O_{\gamma,\beta,C}(1+n^3/q^2)`$. This satisfies the external range for large $n$, taking its range exponent smaller than $`2\gamma`$ and one. Distinctness of the $q$ or $2q$ sampled scopes has probability bounded below. The unsigned comparison therefore still holds, with time $`n^{O_{\gamma,\mathrm{accuracy},C}(1+n^3/q^2)}`$. For larger $q$, randomly partition a simple sample into near-equal blocks of critical size. Each block marginally has the simple critical law. The expected fraction of bad mass tends to zero and every bad normalized discrepancy is at most two. Convexity and Markov transfer the bound to the whole sample, with the external threshold chosen at a smaller fixed tolerance. This partition is used only in the proof. [External sample-versus-level bound](https://arxiv.org/html/2607.29672v1)

The finite controls test nonclassical degree-six moments of the half-integral slice on seven spins, positive semidefiniteness of their Schur products, both masked orientations, exact conditioned singleton laws, rational table objectives, and independent rounding. They enumerate literal sign patterns, check the sharp new-clause price on local joint laws, and run the solver through both actual physical printers. [Reproducible checks](../experiments/check_rounding_adversarial_tables_on_one_ternary_support.py)
