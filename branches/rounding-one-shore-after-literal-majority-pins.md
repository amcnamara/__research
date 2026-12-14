# Rounding one shore after literal-majority pins

Consider proper tripartite OR clauses, one name from each of three shores. Fix the first shore. The unsatisfied pinned literals leave a bipartite binary residual with one literal on each remaining shore. Assume each pair of free names occurs at most once in the residual, as holds on a pairwise-linear ternary source. If the pin is the literal-majority value at each pinned name, then one can deterministically produce a raw word with fewer than $3s/32$ failures whenever the maximum residual degree on either remaining shore is at most **nine**. Here $`s>0`$ is the original ternary clause count. **Ten** already allows a connected, pairwise-linear, satisfiable source with a strict majority at every pinned site and no passing completion for that choice of shore. The degree condition concerns one side of the residual; occurrences on the opposite side can grow.

## Exact rounding bound

Choose independent fair bits on the left. Each right site can then set its bit to minimize its own number of failed clauses, independently of the other right sites. At a right site of degree $d$, let $b$ of its clauses have negative right literals. The numbers of active positive and negative requirements are independent binomials with parameters $(d-b,1/2)$ and $(b,1/2)$. Distinct left neighbors justify the independence, and no independence between right sites is needed. Using twice the minimum as the sum minus the absolute difference gives its exact mean loss
```math
 \frac d4-\frac12\mathbb E\left|\mathop{\mathrm{Bin}}\nolimits(d,1/2)-b\right|.
```
With $d=0$ the contribution vanishes. A median of the binomial maximizes this mean. Pairing binomial tails, or telescoping using $`(d-2j){d\choose j}=d[{d-1\choose j}-{d-1\choose j-1}]`$, gives the maximum
```math
 g_d=\frac d4(1-p_{d-1}),\qquad
 p_j=2^{-j}{j\choose\lfloor j/2\rfloor}.
```
The central mass $`p_j`$ is nonincreasing. Thus $e$ residual edges and right maximum degree $`D\ge1`$ suffice for a word of loss at most $`e(1-p_{D-1})/4`$, or the smaller sum of the signed means when the input sign counts are known.

Choose the left bits successively by conditional expectation. If a site already has $a,b$ active requirements charging right values zero and one, and $p,q$ remaining requirements of the two kinds, its exact conditional mean is
```math
 \tfrac12\left[a+b+(p+q)/2-\mathbb E\left|\mathop{\mathrm{Bin}}\nolimits(p+q,1/2)-(q+b-a)\right|\right].
```
Only adjacent sites change at a decision. All terms are dyadic with polynomial bit lengths in the printed list. Taking a minimizing conditional choice and finally filling each right site realizes the stated bound in deterministic polynomial time.

A majority pin leaves $`e\le s/2`$, including per-site ties. At $D=9$, $`p_8=70/256>1/4`$. Hence the constructed word strictly passes the ternary verifier. At degree ten $`p_9=126/512<1/4`$, and the following construction attains enough loss to prevent passage.

## Sharp original SAT examples

For $`d\in\{9,10\}`$ use $t$ disjoint copies of $`K_{d,2^d}`$. Write $`i=0,\ldots,d-1`$ for the left names in a copy and $`a=0,\ldots,2^d-1`$ for its right names. Put a positive left literal at $(i,a)$ when bit $i$ of $a$ is zero, and a negative one otherwise. On each right star use a positive right literal for the first $`\lfloor d/2\rfloor`$ neighbors and a negative one for the rest. For every fixed left word the masks of active requirements run over the entire cube once on its right stars. Thus the optimum on the right is identically $`2^d g_d`$ in each copy.

Introduce a common shore of $2^d$ distinct pin names. Append the positive pin of color $`(a+i)\bmod 2^d`$ to each residual edge. This is a proper edge coloring within a copy and left/right names differ between copies, so no two ternary clauses share a pair. Each pin occurs positively $dt$ times. For each pin append $dt+1$ negative-pin clauses, each with two fresh positive literals, one from each free shore. All pins strictly vote zero. These original sources are connected through the pin names and have perfect words with every pin and every fresh bit set to one. At a zero pin vector all added clauses are satisfied, leaving the exact optimum above.

At $d=10,t=10$ the source has 205,824 clauses, the strict verifier cutoff is 19,296, and the best completion loses 19,300. For all $`t\ge10`$ the same comparison holds: the excess over the cutoff is $10t-96$. At $d=9,t=10$ the optimum is 8,370 of 92,672. This controls a specified majority pin, with a known satisfiable original word. Other choices of pinned shore are outside the lower bound.

## The 17,152-row switched fixture

The 402-site linear fixture at random seed 992571 has two signed versions with the same scopes. On each one, compute the printed literal votes. For each of the three shores fix those votes or their complement. Try both directions for the free-shore rounding. All **24** returned words pass the strict cutoff of 1,608. In the table each pair orders the free shores by first rounding the lower-indexed shore, then reversing their roles.

| Signing | Pinned values | Shore 0 | Shore 1 | Shore 2 |
|---|---|---:|---:|---:|
| Original wrong-vote frame | Majority | 75, 364 | 523, 514 | 17, 77 |
| Original wrong-vote frame | Complement | 27, 27 | 17, 17 | 23, 23 |
| Balanced wrong-vote frame | Majority | 970, 966 | 951, 1,017 | 943, 947 |
| Balanced wrong-vote frame | Complement | 1,077, 1,083 | 1,100, 1,094 | 1,089, 1,087 |

The checker scores every word against the original clauses, then realizes the best word for each signing on both complete physical encodings. This accounts for 1,509,376 printed row evaluations. The calculation uses individual neighbors in the linear finite fixture. A large random family with the same local type counts can behave differently. [Decoder](../experiments/rounding_one_shore_of_binary_residuals.py) · [Signed fixture and sharp examples](../experiments/check_rounding_one_shore_of_binary_residuals.py) · [Original printed votes](signed-literal-votes-at-a-wrong-parity-minimum.md)
