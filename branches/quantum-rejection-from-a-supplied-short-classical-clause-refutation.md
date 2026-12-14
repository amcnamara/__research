# Quantum rejection from a supplied short classical clause refutation

The 168 private rows of each contradictory split square admit a degree-14 certificate of normalized mass at most $2696855312167$. Directly testing three unit vectors gives the sharp first detecting level two and a full-game bound $k/(547560000M)$ on $k$ contradictory blocks. [Constructed certificate](seven-quantum-word-levels-detect-the-split-parity-square-blocks.md) · [Second-level test](the-second-quantum-moment-level-detects-the-printed-parity-square.md)

Suppose a proper five-occurrence SAT formula has $M$ printed clauses and a collection of classical clause-assignment refutations. Refutation $j$ uses rows $`V_j`$, has degree at most $`2d_j`$ with $`d_j\ge2`$, and has normalized coefficient mass $`B_j`$ as defined below. Let $`\alpha_j\ge0`$ satisfy $`\sum_{j:r\in V_j}\alpha_j\le1`$ at every row. Every level $`t\ge\max_j d_j`$ of the unrestricted three-device singleton word hierarchy satisfies

```math
 \boxed{\displaystyle
 \delta\ \ge\ \frac1{81M}\sum_j
        \frac{\alpha_j}{(8d_j^3+2)^2 B_j^2}.}
```

Here $`\delta`$ is the mean rejection in the original pair experiment with its random hidden sites and independently sampled incident clauses. The certificate uses the actual occurrence distribution, including the possibility of two clauses meeting at multiple sites. A refutation of bounded degree and mass on a positive density of disjoint row sets already gives a constant quantum rejection bound at that degree. The exact zero-error correspondence by itself gave no bound on how fast a moment table could approach perfection. [Perfect finite-level correspondence](perfect-three-device-moments-and-classical-clause-moments-at-the-same-level.md) · [Game and hierarchy](the-first-detecting-quantum-moment-level-for-singleton-clause-answers.md)

## What is supplied

Use commuting real variables $`p_{r,a}`$ for the seven satisfying labels of each row. The allowed relations are completeness $`\sum_a p_{r,a}-1`$, within-row $`p_{r,a}p_{r,b}-\mathbf1_{a=b}p_{r,a}`$, and a product $`p_{r,a}p_{s,b}`$ for a conflict on a named site. The certificate is an identity of commutative polynomials before imposing these relations,

```math
       -1=\sum_i f_i^2+\sum_\nu h_\nu R_\nu,\qquad
       B=\sum_i\|f_i\|_1^2+\sum_\nu\|h_\nu\|_1\|R_\nu\|_1 .
```

The norm sums absolute monomial coefficients. A certified upper bound on $B$ suffices, including one obtained for a factored circuit by addition and multiplication of bounds. Each $`f_i`$ has degree at most $d$, and each product $`h_\nu R_\nu`$ has formal degree at most $2d$. Complex Hermitian squares work with conjugation. The constant on the left fixes the scale. A proof of $`-\kappa`$ with $`\kappa>0`$ has to be divided by $`\kappa`$, including the squared terms, before using the coefficient cost.

## Errors at the actual printed rows

Fix the second and third clauses of a line $`\ell`$. A device's first outcome at row $r$ is its whole legal first-row triple. For a support $V$ define $`E_{\ell,V}`$ by summing the same-question triple mismatch over $`r\in V`$ and over the three unordered device pairs. Define $`D_{\ell,V}`$ by summing the first-bit mismatch over those pairs and over ordered $(r,v,s)$ with $`r,s\in V`$, $v$ a named site of $r$ and $s$ incident to $v$. In each device pair use a fixed ordering of its devices to assign the endpoint questions. The reverse endpoint choice occurs separately in the sum. These are sums of probabilities on the fixed line.

For the full row set, $`E_{\ell,\rm all}/(3M)`$ is its mean same-question error. Under the line sampler there are $15M$ equiprobable ordered incidences $(r,v,s)$. Thus $`D_{\ell,\rm all}/(45M)`$ is its mean first-site test error. The second and third clauses are averaged uniformly. The centered three-device comparison gives

```math
 \mathbb E_\ell E_{\ell,\rm all}\le (27/2)M\delta,\qquad
 \mathbb E_\ell D_{\ell,\rm all}\le (135/2)M\delta .
```

The line comparison uses independent first endpoints even though its other two row names agree. Both inequalities apply to the finite root Gram vectors. [Same-question and partly coupled coefficients](sharp-same-question-agreement-for-three-quantum-clause-devices.md)

Write $`\epsilon=(E_{\ell,V}+D_{\ell,V})^{1/2}`$. Work in the finite Hilbert representation through degree $d$ and coarsen each line measurement by its first triple. The norm of matching root projectors' difference between different parties is at most $`\epsilon`$. Indeed its square is the probability that exactly one reports that particular outcome, contained in the full mismatch event. For conflicting row outcomes $x,y$ the root norm $`\|C_xA_y\psi\|`$ is at most $`\epsilon`$, since its square is one of the bad probabilities charged at their shared site. Therefore $`\|C_xC_y\psi\|\le2\epsilon`$. All individual projectors and their products are contractions.

## Approximate permutation of a full-degree moment

For a $C$-word $W$ of length $`k\le d`$, transporting one letter at a time from the right to an $A$ letter and commuting it to the left gives $`\|W_C\psi-W_A^{\rm rev}\psi\|\le k\epsilon`$. This uses exact different-party commutation at represented length at most $d$. With $`k\le d-1`$ it gives

```math
       \|C_x W_C\psi-B_x W_C\psi\|\le(2k+1)\epsilon .
```

Transport the suffix to $A$ and back, comparing the single root letter between $C,B$ while it is on the right. For an adjacent swap within one Gram word, first replace the inner letter at its suffix by its $B$ representative, commute it past the next $C$ letter, and then replace it back. At suffix length $`k\le d-2`$ the cost is at most $`(4k+4)\epsilon`$. At the boundary of the two Gram words, replace
$`\langle C_x W\psi,C_y Z\psi\rangle`$ by $`\langle B_x W\psi,C_y Z\psi\rangle`$, commute the central letters in the scalar functional, then replace $`B_x`$ by $`C_x`$ on $`Z\psi`$. This costs at most $`(2|W|+2|Z|+2)\epsilon`$. Thus every adjacent scalar interchange costs at most $`4d\epsilon`$, even at total degree $2d$. Fewer than $2d^2$ adjacent interchanges realize any permutation.

Evaluate a commutative monomial in a fixed sorted order of the $C$ projectors, taking the real part for real polynomials. The cost of choosing any other word order of the same monomial is at most $`\eta=8d^3\epsilon`$. For a square $f^2$ compare with the positive Gram value of the lifted $`f^*f`$. The lower error is bounded by $`\eta\|f\|_1^2`$. For a term $hR$ from one row, place its constrained projectors together in each word with the same ordering of its multiplier. The unsorted sum vanishes by the exact word identities, and reordering costs at most $`\eta\|h\|_1\|R\|_1`$. For a conflict place the pair at the right end. The remaining letters have expectation against that vector bounded by $`2\epsilon`$. To obtain this estimate, split into halves of lengths at most $d$ with both conflict letters on the ket, and use the contraction of all other factors. Its full cost is at most $`(\eta+2\epsilon)\|h\|_1`$. Applying the sorted functional to the normalized identity proves

```math
          E_{\ell,V}+D_{\ell,V}
             \ \ge\ \frac1{(8d^3+2)^2 B^2}
```

for every line individually. Finally sum with the supplied weights. A same-question error is charged by its row, and an ordered conflict error by its first row, so each is charged at most once. Averaging over lines gives the asserted bound. This argument uses a supplied algebraic proof, whose degree and coefficient mass are both charged. An efficiently checkable low-degree certificate for all hard inputs would require a further construction.

## Diluting private square contradictions

Print $q$ separate six-context parity squares and split their $24q$ ternary rows with the registered expanding filler schedule. Retain the odd last parity on $k$ squares. In every remaining square flip the first coordinate in each of its four last-context exclusions, making the all-zero assignment satisfy all its raw checks. The scopes and the resulting connected five-occurrence incidence graph are unchanged by these signs. Each contradictory block still has its 168 private rows, so every complete word loses at least $k$ clauses. All-zero loses exactly $k$ out of $M=240q$ including the actual guard and filler rows. [Original private blocks](constant-tripartite-soundness-on-connected-pauli-clause-blocks.md)

Give each responder the all-zero restriction except that each of those $k$ failed rows reports one chosen site as one. This makes all answers legal. The chosen sites are distinct private occurrence names. At each such site exactly one of five incident rows reports one. An independent incident pair disagrees with probability $8/25$ there. There are $3M/5$ variable sites, so the first-copy disagreement is $8k/(15M)$. The three copies are independent in this deterministic strategy. Its full rejection is

```math
                 1-(1-8k/(15M))^3\le 8k/(5M).
```

Thus a bound uniform in the amount of padding must price the density of the contradictory blocks. The finite checker scored 13 actual diluted prints and counted 331,200 endpoint draws. Separately, 284 of 900 full-degree GHZ moments changed under a middle interchange. The scalar error estimate held in all cases, including 89 changed moments for which its squared bound was below $1/100$. [Literal dilution and noncommuting perturbations](../experiments/check_the_error_cost_of_short_clause_refutations.py)
