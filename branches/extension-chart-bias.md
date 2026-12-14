# Positive sign bias for bounded extension-field charts and a binary obstruction

Iteration 29. A binary paired tensor that admits a bounded number of product charts of bounded order over a fixed finite field has bias bounded positively away from zero at sufficiently large arity. Here the bias is $1-2D$ for the ordinary uniform *binary* query. Correlations among its extension-field entries are part of the proof. These charts include every bounded-global-rank tensor. An explicit family of ordinary CNFs has unbounded global flattening rank, requires unboundedly many fixed-order *binary* charts, and nonetheless has bounded positive bias, explained by two quaternary charts. [Border-rank transfer and finite-field descent](grassmann-border-charts.md) · [Commuting normal form](commuting-cut-signs.md)

## EC-KERNEL. Correlated random centers have simultaneous large corank

Let $`K=\mathbb F_{2^e}`$. Suppose $T$, defined over the binary field, lies in $`\sum_{a=1}^q J_d(c_a)`$ over $K$. Choose any nonzero center vector $`(c_{ai0},c_{ai1})`$ at each site. Expose the first $N=n-1$ binary rows of the usual paired query, writing the two site columns as $`X_i,Y_i\in\mathbb F_2^N`$. The baseline map for center $a$ is the $`N\times n`$ matrix $`A_a`$ over $K$ with column $`c_{ai0}X_i+c_{ai1}Y_i`$. Set $s=d+1$, $h=eqs$, and assume $`N\ge h`$. We show the matrices simultaneously have **left** nullity at least $s$ with probability bounded below in terms of $e,q,s$ only. Their entries at a site may be highly correlated across all the centers.

Fix a binary basis for $K$. Count ordered vectors $`u_{a,t}\in K^N`$ for $`a\le q,t\le s`$, with all $h$ binary component vectors jointly independent, such that $`u_{a,t}^{\mathsf T} A_a=0`$. Call this random count $Z$. There are $`\prod_{i=0}^{h-1}(2^N-2^i)`$ candidates. At each physical site these vectors impose exactly $h$ independent binary equations on $`(X_i,Y_i)`$. A binary linear relation among them is a sum of field traces with scalar multipliers $`b_{a,t}\in K`$. For the coefficients of $`X_i`$ to vanish, independence of all component vectors and nondegeneracy of the field trace pairing force $`b_{a,t}c_{ai0}=0`$ for every $a,t$; the coefficients of $`Y_i`$ likewise force $`b_{a,t}c_{ai1}=0`$. No center vector is zero. Sites are independent, so
```math
            \mathbb E Z=2^{-hn}\prod_{i=0}^{h-1}(2^N-2^i)
                     \ \ge\ p_*2^{-h}.
```
Joint binary component independence implies the $s$ vectors at each center are $K$-linearly independent, by expanding any purported relation in the chosen basis.

For each individual matrix $`A_a`$, its left nullity $`k_a`$ is stochastically dominated by that of a uniform binary $`N\times n`$ matrix. Indeed, conditional on previous columns spanning a $K$-space of codimension $b$, the next column hits that space with probability at most $`2^{-b}`$. Condition on one of $`X_i,Y_i`$ and use the other with nonzero coefficient to obtain a uniform translate of a scaled binary cube $`c\mathbb F_2^N`$. In a full-rank system of $b$ field equations choose $b$ pivot coordinates. For fixed other binary entries at most one binary choice on these pivots is consistent. Couple the successive rank increments with the standard binary process whenever the ranks agree; a one-step increment can never reverse a strict rank advantage. Counting binary $k$-dimensional left kernel spaces gives
```math
           \Pr[k_a\ge k]\le p_*^{-1}2^{-k(k+1)} .
```
In particular $`Z^2\le2^{2es\sum_a k_a}`$. Hölder bounds its expectation by $`M=p_*^{-1}\sum_{k\ge0}2^{2esqk-k(k+1)}`$, a computable finite constant. By Cauchy–Schwarz, $`\Pr[Z>0]\ge (p_*2^{-h})^2/M=:\delta`$.

On this simultaneous event, the first $n-1$ rows of each center matrix have rank at most $n-1-s$. Replacing at most $d$ of its columns and adding the final row still gives rank at most $n-1$. All chart determinants vanish. Conditional on arbitrary first $n-1$ rows the final binary sign is a linear function of the last binary row, hence either zero or unbiased. Therefore
```math
                  1-2D(T)\ \ge\ \delta(e,q,d)>0
                  \qquad(n\ge eq(d+1)+1).
```
The argument works for arbitrary residual coefficients and does not assume that each chart polynomial individually evaluates in the binary subfield. There is no claim of an inverse theorem.

## EC-COMMUTING. Bounded global cut rank gives bounded jet order

The commuting normal form at global rank $`r>0`$ has at most $2r-2$ anchor sites, and commuting $`r\times r`$ transition matrices on the other sites. Extend the finite field to one splitting all their characteristic polynomials. Its degree over the initial field can be taken divisible by $`1,\ldots,r`$, so it depends only on $r$. Decompose the common module into simultaneous generalized eigenspaces: split successively on the primary factors of each commuting operator, with all other operators preserving the resulting summands. There are at most $r$ nonzero summands. On each, every transition is a scalar plus a nilpotent. The nilpotent parts commute and can be made simultaneously strictly upper triangular, for instance by simultaneous triangularization through common eigenvectors. A product of $r$ of these nilpotent parts vanishes.

The baseline covector used in CC-ANCHOR has transition equal to the identity at each site. Therefore the two literal eigenvalues on each summand form a nonzero local vector. Expanding the product recovers the scalar product center plus terms deviating on at most $r-1$ sites, independent of the anchor choice. Its coefficient at the anchors may be arbitrary; allowing deviations at all of those at most $2r-2$ sites absorbs their entire truth table. Thus $T$ is in at most $r$ local jets of order $3r-3$ over an extension bounded in $r$. GC-DESCENT can alternatively replace the field with $`\mathbb F_{2^{r!}}`$ at an additional bounded order. EC-KERNEL proves that any fixed bound on maximum flattening rank forces positive bias at all sufficiently large arities. [Normal form and its construction from clauses](commuting-cut-signs.md)

## EC-TRACE. Neither bounded binary charts nor bounded global cut rank suffice as explanations

Take $`m\ge4`$, $`j=\lfloor\log_2 m\rfloor`$, and use two groups of $m$ bits constrained by pairwise equality and by at most one selected index. Their satisfying set is
```math
                       B_m=\{(0,0)\}\cup\{(e_i,e_i):1\le i\le m\}.
```
It has a width-two CNF of size $O(m^2)$ and a rank-$`m+1`$ flattening between the two groups. Tensor it with the $j$-bit predicate $`C_j(z)=\mathop{\mathrm{Tr}}\nolimits_{4/2}(\omega^{|z|})`$, where $`\omega`$ has order three. Include one ordinary clause forbidding each $z$ of weight divisible by three. These are at most $`2^j\le m`$ clauses, with no new physical variables. The product is an explicit polynomial-size ordinary CNF of width at most $`\max(2,j)`$ on $2m+j$ sites. Assigning the trace sites to one shore leaves the indicated lower bound on its maximum flattening rank, since $`C_j`$ is nonzero.

The tensor of $`B_m`$ lies in the order-two product jet about the all-zero word. The tensor of $`C_j`$ is the sum of the two conjugate products with local vectors $`(1,\omega)`$ and $`(1,\omega^2)`$. Thus their tensor product uses just two order-two quaternary jets, and EC-KERNEL bounds its bias positively independently of $m$ for large $m$.

By contrast, for any $q,d$ with $`q(d+1)\lt j`$, the product cannot belong to any sum of $q$ binary product jets of order $d$. From the trace sites allocate $d+1$ disjoint positions per proposed center and contract each by a nonzero binary covector killing its local center line. Every proposed jet term dies. On the trace product every such nonzero binary covector evaluates the local quaternary vector at a nonzero element, and the conjugate value is its square. At least one uncontracted trace site still ranges over a binary basis of $`\mathbb F_4`$, so the trace of the remaining nonzero multiple of the product is a nonzero tensor. The unchanged $`B_m`$ is also nonzero, a contradiction. This excludes unbounded-cut-rank combined with failure of every fixed binary chart bound as a certificate of density tending to one half. The clause-width growth is explicit. [Finite kernel, cut-rank and trace checks](../experiments/extension_chart_bias.py)
