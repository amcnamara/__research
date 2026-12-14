# Critical scope count and the degree of the unsigned certificate

A deterministic connected family has the same critical scope density as the random positive theorem and retains the original complete SAT gap, with only **one** ordinary clause per distinct triple. In the opposite direction, below the critical scale the true unsigned discrepancy of a random hypergraph is small while its low-degree Boolean moment discrepancy approaches at least one. These controls distinguish the sample count, the actual wordwise discrepancy and its computational certificate. [Universal rounding from a support certificate](every-adversarial-ternary-predicate-on-one-critical-support.md)

## A connected hard input at any prescribed positive rational density

Start with the proper signed perfect-completeness Max-E3-SAT gap, choosing NO minimum loss at least $15/128$ of the clauses. Make it connected if necessary. Repeat every clause sixteen times and join consecutive components by one proper clause on a representative from each and a fresh literal that can satisfy it. There are at most as many links as starting clauses. The resulting connected formula on $`n_0\ge3`$ names with $`m_0`$ clauses retains zero on YES and minimum at least $`(7/64)m_0`$ on NO, since $`16(15/128)/17>7/64`$. Repeated scopes at this intermediate step are allowed. [Håstad, Theorem 6.5](https://johanhastad.se/optimalinap.pdf) · [Earlier proper-source and connectivity control](hidden-population-symmetry-and-the-ordinary-literal-majority.md)

Fix the target density $`c>0`$ rational. Take an odd prime $`p\ge\max(65537,m_0^2+1)`$ within twice that threshold, by deterministic trial division and Bertrand's bound. Glue $R$ copies of the connected formula at one common logical name, where
```math
            R=3\left\lceil m_0^2p^4/[3c^2(n_0-1)^3]\right\rceil .
```
There are $`R(n_0-1)+1`$ logical names. The minimum remains exactly $R$ times the old minimum: each copy pays at least the minimum, and copying one optimal word respects the identification.

Replace each logical name by addresses in $`G=\mathbb F_p^2`$. Order the names in each logical scope. Give each occurrence of that scope its own distinct vertical shift $`j\in\mathbb F_p`$, possible because its multiplicity is at most $`m_0`$. For each occurrence print its literal signs on exactly those addresses $a,b,w$ for which
```math
                     a+b+w\in S_j=\{(u,u^2+j):u\in\mathbb F_p\}.
```
There are $p^5$ physical triples per occurrence. Distinct shifts partition $G$, so the entire input has no repeated unsigned scope. Every pair of clones from two different positions of a logical row has a third neighbor. It follows that the lift of the connected logical incidence graph is connected. The literal counts and limiting density are
```math
  n=[R(n_0-1)+1]p^2,\qquad q=Rm_0p^5,\qquad q/n^{3/2}\longrightarrow c .
```
Here $`R\to\infty`$ with source size since $`n_0\le3m_0`$. All dimensions and the explicit print length are polynomial in the original input at fixed $c$.

On any arrays $`f,g,h:G\to[0,1]`$, the expected product under this address table differs from its independent-uniform counterpart by at most $`p^{-1/2}`$. To see this, average $f(a)g(b)h(s-a-b)$ over uniform independent $a,b,s$, with $s$ uniform in $`S_j`$. Fourier expansion gives a diagonal character sum. Each nontrivial character of the parabola has absolute bias at most $`1/\sqrt p`$. If the second frequency is zero the linear sum vanishes. Otherwise square the quadratic sum and group by shifts $u-v$. Every nonzero shift leaves a nonconstant linear sum in $v$, giving zero, so the squared magnitude before normalization is $p$. The remaining sum of products of absolute Fourier coefficients is at most one by Cauchy–Schwarz on two factors and the coefficient bound one on the third. Apply this with the three actual false-literal indicators at a given clone word. Independently sampling one representative per logical name gives a genuine old word in each copy. Summing the row bounds proves that the NO loss of **every** printed word is at least $`(7/64-p^{-1/2})q>3q/32`$. Coherent copies of a satisfying assignment have loss zero.

Thus constructing a strict pass on all YES inputs, or estimating either registered physical mean at the original precision on every input of this deterministic family, is SAT-hard. For example the decision threshold for a mean is $(4G+3q/32)/s$ on numbered rows or $(4G+3q/32)/N$ on microscopic rows. The YES mean upper has excess at most $`2q/(497s)+2^{-123}`$ above its numbered baseline. On NO the excess is at least $3q/(16s)$. The largest allowed scaling of a point error is $`39920\cdot2^{-22}q`$ numbered, or $`100\cdot39920\cdot2^{-26}q`$ microscopic, both inside the threshold margins, also after the negligible registered microscopic term. [Physical calibration and inverses](certifying-the-physical-mean-after-adversarial-ordinary-clause-edits.md)

An explicit ordinary word explains why the unsigned condition fails. Give two thirds of the copies all plus spins and the other third all minus, except that the common clone group stays plus everywhere. The empirical unsigned cubic mean is at least $1/3$. The global average spin tends to $1/3$, so the complete proper cubic tends to $1/27$. Even the pointwise discrepancy is at least $8/27-o(1)$. [Literal constructor and parameter tuning](../experiments/critical_size_clause_tables_and_small_boundary_moments.py)

## A low-degree unsigned obstruction on random scopes

Let $`n^{1+\gamma}\le q=o(n^{3/2})`$ for fixed $`\gamma>0`$, and set $h=n^3/q^2$. When $`h/\log n\to\infty`$, with high probability a uniform simple support admits the following two certificates of failure at degree $2r$ for $`r=\Omega(h/\log n)`$.

* For **every** signing the Boolean relaxation attains the perfect parity score. Under independent fair signs the true maximum advantage is $`O(\sqrt{n/q})`$ with high probability. In the four-clause reprint the relaxation allows zero loss and the true optimal loss fraction tends to $1/8$.
* For unsigned scopes the degree-$`2r`$ discrepancy from the complete proper cubic is at least $1-o(1)$. Its true maximum absolute value on all words is $`O(\sqrt{n/q})`$ with high probability.

The order of the random XOR refutation lower bound agrees, in this polynomial density regime, with the general Kothari–Mori–O'Donnell–Witmer result. We give the specialized construction to identify the degree obstruction of the **unsigned** comparison itself and the common event for arbitrary signs. The exponent $O(1+h)$ in the upper algorithm and this obstruction differ by a logarithm. They do not give a lower bound for unrestricted algorithms. [General sum-of-squares lower bounds for random CSP](https://arxiv.org/abs/1701.04521) · [Earlier simple-support boundary count](one-hidden-permutation-gauge-at-the-critical-loss-error.md)

For a set of $t$ distinct checks write $b$ for the number of sites appearing an odd number of times. If $3t-b$ is even and nonnegative, its expected count in the sample is at most
```math
        (C\sqrt{t/h})^t (3tn)^{b/2}. \qquad (1)
```
Select one exposed incidence at each odd site in at most $`\binom{3t}{b}`$ ways. Assign names to the exposed incidences and pair all other positions, assigning a name to each pair. Divide this upper bound by $`6^t t!`$ for the orderings of proper distinct triples and their sites. Multiply by the inclusion probability at most $`(q/\binom n3)^t`$. Bounding $`\binom{3t}{b}\le(3t)^b`$, the pairing count by $`(3t)^{(3t-b)/2}`$ and $`t!\ge(t/e)^t`$ gives (1) with an absolute $C$.

Take $`L=\lfloor ah\rfloor`$ with fixed $`a>0`$ small enough that $`C\sqrt{2a}\le1/4`$, and $`r=\lfloor L/(10\log n)\rfloor`$. With high probability there is no nonempty collection of at most $2L$ checks of empty boundary. Sum (1) for $b=0$, splitting at $`\sqrt h`$ so the first geometric base tends to zero and the remaining tail is at most a geometric tail of ratio $1/4$. There is also no collection of between $L$ and $2L$ checks with boundary at most $2r$. Its expected count is at most $`(2L+1)(2r+1)n^{3r}4^{-L}=o(1)`$, since $`L\le n`$ for large $n$. Finally the expected number of distinct triples representable as the boundary of fewer than $L$ checks is $`O(n^{3/2})`$ by summing (1) at $b=3$ and bounding $`\sum t^{3/2}4^{-t}`$. With high probability only $`o(\binom n3)`$ triples are represented.

For each $T$ of size at most $2r$, give $`\mu(x_T)`$ the product of the signs on its representing set of fewer than $L$ checks, or zero if there is none. Every such representation is unique, because two different ones have nonempty symmetric difference of zero boundary. On the degree-$`r`$ monomial indices declare $`A\sim B`$ when $`A\triangle B`$ has such a representation. Composing two related pairs costs fewer than $2L$ checks. The resulting boundary is at most $2r$, hence the composite representation must use fewer than $L$ checks after cancellation. This proves transitivity and multiplication of the associated signs along each block. The moment matrix is therefore the direct sum of signed rank-one Gram blocks. Its diagonal is one. Every check is its own representation, so its signed pseudoexpectation is one.

With all checks labeled plus, this functional gives unsigned empirical mean one, while its complete proper cubic mean is the fraction of represented triples, namely $o(1)$. Conversely, on any fixed true word Hoeffding's bound for sampling without replacement controls the empirical unsigned mean about its complete mean. A union bound over $2^n$ gives the asserted true discrepancy. Conditional on the scopes the signed maximum under fair labels has the same wordwise union bound by independent signs. All degree assertions refer to assignment moments, distinct from the degree of a statistic in the labels.

The finite checker evaluates 99,856 literal Gram entries for signed local representations and rejects both an empty-boundary Pasch and a double overlap. On the connected simple clone print it checks every coherent logical word, the cubic witness and exact density arithmetic. For the order-three parabola table it optimizes the third indicator exactly for all pairs of the first two. The maximum discrepancy over all $512^3$ triples of indicators is $1/27$. [Finite controls](../experiments/check_critical_size_clause_tables_and_small_boundary_moments.py)
