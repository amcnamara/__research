# Classical information between the two partial sums before a cubic filter

The two **observed** partial sums themselves must share information. With polynomial tape length, inverse-polynomial success, linear success entropy $H$ and no side records, their mutual informations before selection sum to at least $`(1/2-o(1))pH^2`$. This holds for arbitrary joint laws of the flags, including mixtures and hidden rejection. Both field coordinates are read exactly.

[Terhal, Horodecki, Leung and DiVincenzo, v3, equation (28)](https://arxiv.org/pdf/quant-ph/0202044v3#page=6) give an upper bound on regularized classical mutual information by preparation cost. A lower bound on that preparation cost alone cannot prove this assertion. We use the distinct-label count at `7b08b1758` from [the separate factorization test](approximate-psd-ranks-of-the-two-cubic-totals.md#counting-across-a-nonempty-gap) and the [comparison against a marginal product](information-between-joined-source-blocks.md#the-proposal-information-at-a-given-moment). The present bound assumes no factorizations.

The independent reviewer 3033 suggested charging actual likelihood ratios above the product graph mass threshold, with the nonnegative relative entropy integrand at every cut. A common marginal threshold of $`2^{-2t}`$ would charge about $t$ bits while requiring lists of size $`2^{2t}`$. Here we use unequal marginal thresholds. A single minimum over all endpoint pairs, including coincident ones, lets us use lists of size $`2^t`$ at the useful levels. Summing those levels gives the factor one half.

## Finite statement

Use binary logs, $`m\ge1`$ binary flags of any joint law, columns $`h_i`$ and offset $c$ in $`\mathbb F_2^{2b}`$. For cuts $`0\le j\le m`$ write

```math
 U_j=\sum_{i\le j}X_i h_i,\qquad
 V_j=\sum_{i\gt j}X_i h_i,\qquad Y=c+U_j+V_j .
```

## Equal retained laws at different initial costs

Use $`m=2b`$ flags, the identity columns in field-coordinate order, zero offset and no records. First take the uniform product on both field coordinates. Filtering onto the graph gives $`H=b`$ at $`p=2^{-b}`$ with zero original mutual information at every cut. Hence a term depending on rarity matters, even for linear retained entropy.

Second, with probability $p$ draw the uniform graph point. Otherwise return the fixed pair $`(1,0)`$ outside the graph. Again use graph membership alone. The retained law is identical. At a cut the original information differs from $p$ times the graph-branch information by at most $`h_2(p)`$, the binary entropy of the branch, by the chain rule with that bit. On the graph branch, the information at cut $j$ lies between $`\min(j,2b-j)-\log_2 3`$ and $`\min(j,2b-j)`$. Indeed $x$ is uniform and every cube has at most three roots. Before the coordinate boundary the right side includes the entire cube. After that boundary the left side knows $x$ and the entropy of the remaining cube bits falls short of their length by at most $`\log_2 3`$. Thus

```math
 \left|\sum_j I(U_j\,;\,V_j)-p b^2\right|
 \le (2b-1)(p\log_2 3+h_2(p)).
```

In particular the order $`pH^2`$ is attained with leading coefficient one at inverse-polynomial success. The optimal universal coefficient between one half and one remains open. With odd $b$ cubing permutes the field so the always-successful information sum is exactly $`b^2`$. Conversely, giving each cut its entire left total as a conditioning record makes all the conditional costs zero. At the field boundary of the always-successful law the record then supplies the entire label. It is necessary to keep track of information supplied by the records.

## Reproduction and limits

Run `python3 -B experiments/measuring_information_between_cubic_partial_totals_before_selection.py` from the repository root. [The test](../experiments/measuring_information_between_cubic_partial_totals_before_selection.py) computes every marginal before rejection. It uses integer probabilities up to a common denominator for the lists, product tails, scores, gap minimizer and level checks. Entropies in the small diagnostics are floating point.

| Eight-bit field | Success | Retained entropy in bits | Original information sum in bits |
| --- | ---: | ---: | ---: |
| Product | $1/256$ | 8 | 0 |
| Shared branch at the same success | $1/256$ | 8 | 0.68977343 |
| Shared branch at inverse dimension | $1/8$ | 8 | 13.87765969 |
| Uniform graph alone | 1 | 8 | 58.95464709 |

* Fields of four and six bits give the same distinction. Another 96 tests with hidden rejection, varying columns, offsets and records check 141,037 product cells, including absent joint outcomes. The logarithmic penalties in the universal bound are large at these sizes.
* The exact odd-field profiles through 1,023 bits use the uniform permutation marginals, without enumerating the fields. At 1,023 bits the information sum is 1,046,529, the integer scores sum to 1,042,441 and 339 levels certify 516,128 before using an average bound on $A$.
* For $`b=1024`$, $`p=1/b`$, $`m=2b`$, $`H=b`$ and constant records, rounding both logarithms up to whole bits bounds the total deduction by 146 bits. This certifies at least 376.408203125 bits of summed information. This calculation is symbolic.
* The signed archive `e55836e67` passed the Python tests and `cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/MeasuredCutLayers.lean` with Lean 4.19. Both declarations use only `propext`, `Classical.choice` and `Quot.sound`.

For the [measured triangular decoder](compressing-cubic-crossings-by-their-actions-on-prefixes.md), one may take the crossing action as a suffix record. Then each total is a function of its own side and the record. By data processing the conditional information of the totals is bounded by that of the two measured tape halves given this record, itself at most their unconditional information because the record is a function of the suffix. The selected joint information must still be charged. The proof assumes a joint classical flag law across the cuts. A coherent protocol without such a measured tape requires a separate comparison. This result constrains distributions of exact cubic labels. It supplies neither a general SAT witness procedure nor a circuit lower bound.

## From the measured likelihood to a price at a cut

Fix one interior cut and one positive-mass record. Let $P$ be the original conditional joint law of the totals and $Q$ the product of its marginals. For a sampled cell use $`d=P/Q`$ and the integer score

```math
 w=\max\{0,\lfloor\log_2(d/3)\rfloor\}.
```

This is defined on the support of $P$. By [Sason and Verdú, equation (43) in v7](https://arxiv.org/pdf/1508.00335v7#page=9) ([journal version](https://doi.org/10.1109/TIT.2016.2603151)), relative entropy has the nonnegative generator $`f(d)=d\log_2 d+(1-d)\log_2 e`$. Indeed convexity gives the lower tangent at one and the added linear term sums to zero. On positive cells $`w\le f(d)/d`$ since $`e\lt3`$. The omitted zero cells have nonnegative contribution. Also $`2^{-w}\le6/d`$. Averaging the first inequality with the **original** weights gives $`\mathbb E w_j\le I(U_j\,;\,V_j\mid T_j)`$. This avoids any constant penalty per cut when discarding failed trials.

Suppress the cut index and form the integer

```math
 M=\min\{m,u,v,\lfloor\max(u,v)/2\rfloor\}.
```

For a positive integer $t$ the product mass on graph cells having $`M\ge t`$ is at most $`4\cdot2^{-t}`$. To see this, in one orientation the left marginal weights are each at most $`2^{-2t}`$ and the right weights each at most $`2^{-t}`$. Use those restricted weights without renormalizing. Let $Z$ be the product mass on the graph in this rectangle. For a left value, sum its neighboring right weights, square that sum and average against the left weights. It dominates $`Z^2`$ by Cauchy–Schwarz. The diagonal terms are at most $`2^{-t}Z`$. Each ordered pair of distinct right values has at most two common left neighbors by the cubic difference property, giving at most $`2\cdot 2^{-2t}`$ for the remaining terms. Solving this quadratic gives $`Z\le2\cdot2^{-t}`$. The opposite orientation covers the rest. This tests both coordinates of the graph even for cells with zero original mass.

Summing the tails of $`2^M`$ with successive increments $`2^{t-1}`$ gives $`\mathbb E_Q[2^M\,1_{\{Y\in S_b\}}]\le 1+2m`$. Use the second score inequality to change the measure back. Success need only imply graph membership, so hidden rejection causes no error. After averaging over the original records,

```math
 \mathbb E[1_D\,2^{M_j-w_j}]\le 6(1+2m).
```

Define $`A=\max(0,\max_{0\lt j\lt m}(M_j-w_j))`$, with zero at no interior cuts. One plus the sum of the exponentials bounds $`2^A`$. Jensen gives

```math
 \mathbb E_D A\le \log_2\!\left(1+6(m-1)(1+2m)/p\right).
```

## One gap forces many levels

Work on one retained word. Set $`n=\lfloor(\Gamma/3-A)_+\rfloor`$. At each integer level $`1\le s\le n`$, put $`t=s+A`$. Choose the first positive cut $j$ with $`v_j\lt t`$ and the last earlier cut $i$ with $`u_i\lt t`$. The empty sides ensure existence. The gap formula implies

```math
 j-i\ge 2\Gamma-3t\ge 6n-3s .
```

For every cut $k$ strictly between them both marginal prices are at least $t$. The candidate pair $`(k,k)`$ gives $`3\max(u_k,v_k)\ge2\Gamma\ge6t`$. Also $`t\le m`$ by the virtual pair. Thus $`M_k\ge t`$ and $`w_k\ge s`$. This is where using only one common list threshold loses information.

There are at least $`6n-3s-1`$ such cuts. Adding over levels charges each cut at most its score. For $`n\ge1`$ the resulting sum is $`(9n^2-5n)/2\ge (3n-1)^2/2`$. Including zero levels,

```math
 2\sum_j w_j\ge (3n-1)_+^2\ge (\Gamma-3A-4)_+^2.
```

Set both endpoint scores to zero. [MeasuredCutLayers.force and layers](../lean/MeasuredCutLayers.lean) check the integer implication from all gap and price inequalities through the first square when there is a positive level. With no levels the result follows from nonnegativity. Taking retained expectations, applying Jensen to the squared positive part and multiplying by $p$ proves the finite bound because the original scores are nonnegative. The likelihood, record and entropy calculations remain written proofs.

An event $D$ of probability $`p\gt0`$ ensures $`Y\in S_b=\{(x,x^3):x\in\mathbb F_{2^b}\}`$. Write $`H=H_D(Y)`$ under the retained law. Optionally include a discrete record $`T_j`$ at each cut, constant at both ends. The records can change with the cut and can be correlated with the success event. Unsubscripted probabilities and information costs are **unfiltered**.

At the actual sampled values let $`u_j`$ be the floor of the negative log probability of $`U_j`$ given $`T_j`$ and define $`v_j`$ likewise. Choose the lexicographically first minimizing pair and its level,

```math
 2\Gamma=\min_{0\le i\le j\le m}
 \bigl(3\max(u_i,v_j)+j-i\bigr),\qquad
 (i,j)=(I,J),\quad L=\max(u_I,v_J).
```

In particular $`2\Gamma\le m`$ by the virtual ends and $`3L\le m`$. Write $`B=(I,J,L,T_I,T_J)`$. Then

```math
 \sum_{j=1}^{m-1} I(U_j\,;\,V_j\mid T_j)
 \ \ge\ \frac p2
 \left(H-I_D(Y\,;\,B)-7
        -3\log_2\left(1+\frac{6(m-1)(1+2m)}p\right)\right)_+^2 .
```

For constant records the information term is at most the log of

```math
 \frac{(m+1)(m+2)}{2}\bigl(1+\lfloor m/3\rfloor\bigr).
```

For general records add the **joint** information in the two selected records given the indices and level. In particular the leading bound applies whenever $`\log_2(m/p)=o(H)`$ and that joint conditional information is $`o(H)`$. A one-cut unconditional cost can be zero. The lower bound is on the sum across the actual ordered computation.

## Why the minimum must be large

Fix $B$ in the success law. There are at most $`2^{L+1}`$ possible left totals at $I$ and at most that many right totals at $J$, since each has conditional probability above $`2^{-L-1}`$ under its corresponding original record. These are separate conditional marginals prior to the choice of cuts. Each label is the sum of the offset, the two totals and an element of the intervening column span of size at most $`2^{J-I}`$.

With $`M=2^{L+1}`$ and $`g=J-I`$, the [ordered difference count](approximate-psd-ranks-of-the-two-cubic-totals.md#counting-across-a-nonempty-gap) bounds the number $N$ of distinct labels by $`N^2\le M(N+2M^2 2^g)`$. The proof also holds at zero gap by taking the intervening space to be zero. Choose one representation per label. For two different labels sharing the right value, their difference is fixed by the two left choices and the gap difference. Each nonzero difference has at most two ordered representations, since fixing a nonzero first-coordinate difference reduces the second-coordinate equation to a quadratic. Summing squared class sizes and applying Cauchy–Schwarz yields the stated count. Thus $`N\le M+\sqrt{2M^3 2^g}\le 2^{\Gamma+3}`$, and

```math
 H-I_D(Y\,;\,B)\le \mathbb E_D\Gamma+3.
```
