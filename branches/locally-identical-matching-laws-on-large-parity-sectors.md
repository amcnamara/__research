# Matching distributions on different parity sectors with identical local laws

Take a conflict graph on $s$ row names with maximum degree $`\Delta`$. A matching selects an independent set of these vertices. Let a binary check space on the $s$ bits have minimum nonzero weight at least $`\kappa s`$. For fixed $`\Delta`$, $`\kappa>0`$, and $`0<\tau<1`$, there are constants $`\beta,\gamma>0`$ with the following property for all sufficiently large $s$.

There is a single matching distribution $`\pi`$ with expected size at most $`\tau s/2`$. **For every group of at most $`\beta s`$ independent parity checks and every specified joint syndrome**, there is a distribution on actual matchings satisfying all those equations which agrees with $`\pi`$ on the entire marginal of every set of at most $`\gamma s`$ named rows. The distribution may depend on the check group and its syndrome. All its marginals up to the stated order agree simultaneously. The result below is an existence proof at linear orders; the separate colored-basis construction efficiently supplies any given group when only the one-bit means are required. [Constructive one-bit version and switched-source application](joint-matching-and-parity-hulls-after-row-decisions.md)

## A sparse reference distribution with full matching support

Seed each vertex independently with probability $`\tau`$. Keep a seed only if it has no seeded neighbor, forming a matching $X$. Thin the elements of $X$ independently with fair coins to obtain $`Y\sim\pi`$. Each row has mean at most $`\tau/2`$. Every matching occurs with positive probability, by seeding exactly that matching and retaining it all. For any independent $T$, putting $`\rho=\tau(1-\tau)^\Delta`$ gives
```math
\Pr(T\subseteq X)=\tau^{|T|}(1-\tau)^{|N(T)\setminus T|}\ge\rho^{|T|}.
```

Write $`w_T(Y)=\prod_{i\in T}Y_i`$ and $`\chi_S(Y)=(-1)^{\sum_{i\in S}Y_i}`$. Given $X$, one fair thinning coin on an element of $`X\cap(S\setminus T)`$ makes the conditional expectation of $`w_T\chi_S`$ zero. Greedily select at least $`|S\setminus T|/(1+\Delta^2)`$ vertices of $`S\setminus T`$ with disjoint closed neighborhoods: each choice removes only its radius-two ball. Their survival events in $X$ are independent, each of probability at least $`\rho`$. Hence
```math
|\mathbb E_\pi w_T\chi_S|\le (1-\rho)^{|S\setminus T|/(1+\Delta^2)}.
```
For $b$ independent checks $H$ and syndrome $z$, use the positive unnormalized measure $`\nu=2^b\mathbf1_{HY=z}\pi`$. Expand the indicator in its $2^b$ binary characters. If $`|T|\le 2d<\kappa s`$, the error in integrating $`w_T`$ against $`\nu`$ instead of $`\pi`$ is at most
```math
e_b=(2^b-1)(1-\rho)^{(\kappa s-2d)/(1+\Delta^2)}.
```
This includes the empty monomial, so it also controls the mass of the sector.

## Correcting all the moments exactly

Let $w$ list the $L$ independent-set monomials through degree $d$, including the constant. A crucial lower bound for their Gram matrix $`G=\mathbb E_\pi ww^T`$ is
```math
\lambda_{\min}(G)\ge \lambda_0=\rho^d/(4^d L^2).
```
To prove it, take a polynomial $`p=\sum a_T w_T`$. On a fixed $X$, the retained variables have the ordinary uniform-subcube Fourier expansion in $`2Y_i-1`$. Terms meeting the outside disappear. For every $`T\subseteq X`$ the coefficient of $`w_T`$ remains $`a_T`$. Reading it from that expansion gives
```math
a_T=2^{|T|}\sum_{U\supseteq T,\ U\subseteq X}(-1)^{|U|-|T|}\widehat p_X(U).
```
Only degrees at most $d$ occur. At most $L$ terms appear since $X$ is independent. Parseval and Cauchy give $`a_T^2\le 4^d L\,\mathbb E[p^2\mid X]`$ whenever $`T\subseteq X`$. Now average over $X$ using $`\Pr(T\subseteq X)\ge\rho^d`$, then sum over all $T$. This proves the bound for every coefficient vector.

Each entry of $`G'=\int ww^T\,d\nu`$ comes from a monomial of degree at most $2d$, or vanishes on every matching. Thus $`\|G'-G\|_2\le L e_b`$. If $`4Le_b<\lambda_0`$, solve
```math
a=(G')^{-1}(\mathbb E_\pi w-\textstyle\int w\,d\nu).
```
For every matching, $`|a^T w|\le Le_b/(\lambda_0-Le_b)<1/3`$. The measure $`(1+a^T w)\nu`$ is positive and has moments $`\mathbb E_\pi w`$ by construction. Its constant moment is one, and it stays in the specified joint syndrome. Inclusion-exclusion recovers every pattern of zeros and ones on every set of at most $d$ named rows. Incompatible monomials vanish under both measures.

To verify the linear orders, take $`b\le\beta s`$, $`d\le\gamma s`$, and use $`L\le\exp(s h(\gamma))`$ for $`\gamma<1/2`$, with natural binary entropy $h$. It suffices to make
```math
\beta\log 2+3h(\gamma)+\gamma\log(4/\rho)+
  (\kappa-2\gamma)\log(1-\rho)/(1+\Delta^2)<0 .
```
At $`\beta=\gamma=0`$ the last term is strictly negative. Small fixed positive choices therefore suffice. The orders can have very small coefficients on high-degree scopes.

## Branches on arbitrary functions of named rows

Apply the theorem to the row-dependency space on the bounded-degree connected high-girth switched sources. Its minimum weight is linear in $s$. Choose a planted error matching of size $`k\ge c s`$; the expansion proof makes it the unique attainable error matching, and the original signing admits a perfect source word. Choose fixed $`\tau`$ so that $`\tau s/2\le k/4`$. For each group of at most $`\beta s`$ checks impose the exact matching-plus-syndrome hull lifted to common joint marginals through order $`d'=\lfloor d/2\rfloor`$. The previous construction defeats this test at the root. [Original distance and soundness hypotheses](blind-parity-bases-on-sources-where-every-witness-is-near-parity.md#scopes-with-long-dependencies)

Suppose each branch can query an arbitrary Boolean function of at most $`w_0`$ named error bits, with adaptively chosen footprint. Fix a transcript of positive $`\pi`$ probability and let $U$ be the union of its informative footprints. Its event is a function of the bits on $U$. If $`|U|\le d-d'`$, the law for every check group has the same positive probability of that event as $`\pi`$ and conditioning preserves all common $d'$-row marginals. Each group's law is still supported on matchings that satisfy both its checks and the transcript.

Only seed and thinning bits on or adjacent to $U$ can affect the observed answers. Rows at distance greater than two from $U$ retain their original means under the conditioned reference law. Thus its expected matching size is at most $`\tau s/2+(1+\Delta^2)|U|`$. As long as $`|U|\le k/[4(1+\Delta^2)]`$ this is at most $k/2$. A dictated answer under $`\pi`$ on the current transcript is dictated for **all** matchings with that transcript, because $`\pi`$ has full support on matchings. Dictated branches can be contracted without remembering any new footprint. Every other query has two positive outcomes. The lifted local relaxation cannot close either branch while the footprint bounds persist. In particular a branch-and-bound proof using only that relaxation and those branch predicates has at least
```math
2^{\left\lfloor \min(d-d',k/[4(1+\Delta^2)]) / w_0\right\rfloor}
```
leaves for $`w_0\ge1`$. This statement concerns certifying the minimum matching-error count. It does not presume that producing a passing ordinary SAT word requires decoding these errors.

A necessary limit follows from any nonzero dependency of weight at most $d$: its parity is already determined in expectation by that full $d$-row marginal. Opposite syndromes for this check cannot have the same marginal. At the scale of this hierarchy the linear orders also have elementary upper endpoints. Sharing the entire joint distribution forces every imposed single check and matching condition on its support, and the globally consistent integer optimum returns. Alternatively a single group hashing all dependencies into $O(s)$ checks can exclude all cheaper matching words at once. These are statements about the strength of the local models, without an efficient implementation claim at linear width.

## Finite sector controls

The exact verifier uses ten conflict vertices obtained from the edges of a three-edge path and seven disjoint edges. Its 54 compatible monomials include all singles and pairs. It computes both random stages, the unnormalized sector laws, the Gram correction and the full pattern probabilities over the rationals. A single weight-ten check and two jointly imposed checks of dual distance six give six positive corrected sector laws in total. A weight-one check demonstrates the need for a distance assumption. The small inputs certify positivity by their actual matrices; the asymptotic entropy condition gives the growing-family result independently. [Exact rational sector checks](../experiments/check_common_local_matching_moments.py)

## Recovery of the planted matching by local draws

Let the true matching $E$ have $`k\ge c s`$ rows in the switched-source example. Any distribution with the common marginals above has $`\Pr(T\subseteq Y)\le(\tau/2)^t`$ for each $t$-subset $`T\subseteq E`$, $`t\le d`$: all its rows must be seeded and retained by the fair thinning. For $`t=\min(d,\lfloor k/4\rfloor)`$, averaging over $T$ gives
```math
\Pr\{|Y\cap E|\ge 3k/4\}
\le (\tau/2)^t\binom{k}{t}/\binom{\lceil3k/4\rceil}{t}
\le\tau^t .
```
Consequently, even choosing among $R$ conditionally valid group draws and making $k/4$ informed changes to their named row indicators recovers $E$ with probability at most $`R\tau^t`$. The optimizer can know the full signing. This is an exponential obstruction to exact error-mask recovery by these specific completion laws; a source word can pass its ordinary verifier without recovering that mask.
