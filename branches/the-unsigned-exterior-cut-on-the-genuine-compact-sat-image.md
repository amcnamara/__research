# How much of the genuine compact SAT exterior can be bipartite?

On either nontrivial promise of the registered compact SAT reduction, the maximum cut of the **unsigned** exterior graph crosses at most
```math
                 \left(\frac K{2(K-1)}+11\eta\right)S
```
of its $S$ ordinary rows, where $`K\ge60`$ is the index bank and $`\eta=2^{-25}`$. Consequently at most $`(1/(K-1)+22\eta)S`$ rows belong to entire bipartite exterior components. This is less than $`1.695\%`$ of the rows even at $K=60$. The growing-shore solver therefore reaches only a small fraction of the genuine rows when applied directly by components. It covers all rows of its positive comparison family, including the version with an honest opposite bank and unavoidable odd defects. [Component constructor](a-signed-pivot-comparison-on-growing-bipartite-exterior-components.md) · [Honest positive family](locally-selected-shore-words-with-an-honest-opposite-bank.md) · [Compact SAT reduction](choosing-compatible-local-words-on-the-complete-balanced-printer.md)

## The unsigned right-query kernel

Give each old folded right name a real color in $`[-1,1]`$. At fixed right question and conjunction this defines a function $b(g)$ on independent uniform right-table entries at the satisfying local assignments. Ignoring the literal sign makes $b(-g)=b(g)$. Identifying names across conjunctions gives one such even function for each question. Write $`s_x=|\{y\in\beta:y|_U=x\}|`$ for a Fourier set $`\beta`$. In Håstad's Test $3S^e(u)$, averaging over $`g_1`$ leaves the diagonal coefficients $`\widehat b(\beta)^2`$. Averaging the independent $f(x)$ gives the multiplier
```math
             \Lambda_\beta=\prod_{x:s_x>0}
                   \frac{(-1)^{s_x}+(1-2e)^{s_x}}{2}.
```
Indeed $`g_2`$ is the forced negative of $`g_1`$ on one value of $f(x)$ and receives independent flips of probability $e$ on the other. Each odd fiber contributes a nonpositive factor and each even fiber a nonnegative one. If $`|\beta|`$ is even, the number of odd fibers is even. All occurring multipliers are therefore nonnegative, and $`\Lambda_\varnothing=1`$. The unsigned edge form satisfies
```math
           \mathbb E[b(g_1)b(g_2)\mid U,W,H,e]\ \ge\space
                            (\mathbb E_g b(g))^2 .
```
This uses the published channel formula at each noise level and requires no soundness hypothesis on the outer game. The even-name observation is also valid for vector colors by summing the coordinate inequalities. [Håstad, *Some Optimal Inapproximability Results*, JACM 48 (2001), §6, equations (36) and (39)](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=38) · [Signed-role calculation](unequal-pivot-stars-from-the-folded-three-query-test.md)

## From old edges to the received source

Write $Q(z)$ for the normalized **unsigned** edge product on retained old proper rows and let $`r\le\eta`$ be the fraction lost to right-name collision and sign-list trimming. For $`|z|\le1`$, removing those rows and normalizing leaves $`Q(z)\ge-r/(1-r)`$. The exact tuple multiplicities weight each old pivot in proportion to its retained list length. Each row has two distinct indices, uniform without replacement. For arbitrary clone signs $`z_v^{(j)}`$, let $`\bar z_v=K^{-1}\sum_j z_v^{(j)}`$. Directly subtracting the equal-index sum gives
```math
 Q_{\rm inj}
 =\frac{K Q(\bar z)-K^{-1}\sum_jQ(z^{(j)})}{K-1}
 \ \ge\ -\frac{1+Kr/(1-r)}{K-1}.
```
The other 58 indices in a full star leave this pair marginal unchanged. Removing tuples with a repeated right scope loses a fraction $`\beta\le\eta`$. For a product bounded by one, the new lower bound is $-A$, where
```math
 A=\frac{(1+Kr/(1-r))/(K-1)+\beta}{1-\beta}.
```
The argument permits choices that differ among clones of the same name. A bound confined to coherent old colorings would miss the finite $1/(K-1)$ term.

The square cloud changes a two-endpoint product by at most $`4\rho^\ell`$ on average. This follows by telescoping the two endpoint means, each with degree-weighted mean absolute error at most $`2\rho^\ell`$. The independent numeric-clone replacement changes a two-sign product by at most $`12\tau`$ from its four atom boxes, with $`\tau=\eta/2^{62}`$. These estimates apply directly to unsigned colors. Restrict final signs to each old connected-component copy. Identifying corresponding sites preserves this restriction. New joining and padding rows cost at most another $`\eta`$ in the one-sided lower bound and the degree-disclosing pendants add at most $`18\eta`$. With $`60\rho^\ell\le\eta`$ the final bound is
```math
         Q_{\rm final}\ge -A-4\rho^\ell-12\tau-19\eta
                    \ \ge\ -1/(K-1)-22\eta .
```
The numerical inequality is largest after subtracting $1/(K-1)$ at $K=60$, $`r=\beta=\eta`$. A cut crosses $`(1-Q_{\rm final})S/2`$ rows. The statement concerns the unsigned graph recovered after pivot deletion on the nontrivial reduction. The separate easy output for an empty residual SAT input is explicitly solvable. [Cloud, tuple and connection estimates](endpoint-votes-on-the-complete-complement-paired-printer.md) · [Final scope deletion and degree disclosure](choosing-compatible-local-words-on-the-complete-balanced-printer.md)

The leading finite-index term is attained before the final connections when $K$ is even. Color every copy by membership of its index in the same half of $`[K]`$ at every old site. The crossing probability for any pair is $K/(2(K-1))$. Filtering on the old scopes is independent of this ordered injection. Both subsequent lifts reproduce coherent ancestor colors with equal row multiplicities. Identical sites glued across copies inherit the same color. Whatever colors are used at new sites, the final cut is at least $`K/(2(K-1))-19\eta`$ as a fraction. This is an existence comparison on the old indexed construction. The upper bound applies even to a cut computed from all signs and names after reprinting.

If a collection of whole components of row mass $wS$ admits cuts crossing at least a $`1-\gamma`$ fraction there, use these cuts and color every other vertex by an independent fair bit. Every outside edge is proper, so the expected combined crossing fraction is at least $`1/2+w(1/2-\gamma)`$. For $`\gamma<1/2`$,
```math
                         w\le \frac{1/(K-1)+22\eta}{1-2\gamma}.
```
Taking $`\gamma=0`$ prices all whole bipartite components even when their number and size grow. Deleting individual rows to create one bipartite subgraph can retain at most the maximum cut itself.

There is a finite-palette variant. For any $a$ colors the original equality probability is at least $1/a$, by applying the even Fourier inequality to the one-hot coordinates and then Cauchy–Schwarz. This also holds for soft colors in the simplex. Deleting mass $r$, excluding equal indices, and deleting the repeated-scope tuples gives a lower bound for the equality probability using the displayed injection formula with inner products in place of products. The diagonal color agreement is at most one. The two later lift estimates are independent of $a$. Assign independent Rademacher signs to colors and average the resulting two-endpoint product, which is exactly the equality indicator. In particular the final equality fraction is at least
```math
                            \frac{K/a-1}{K-1}-22\eta .
```
When $a$ divides $K$, equal-sized index classes attain the leading term. The checker compares 672 literal eigenvalues, 2,512 unsigned colorings or real marks, and 252 direct colored index injections. The $K=60$ bounds are $0.508474905$ for the cut and $0.016949809$ for the mass of bipartite components, rounded up. [Exact folded and finite-index checks](../experiments/check_unsigned_cuts_on_folded_compact_exteriors.py)
