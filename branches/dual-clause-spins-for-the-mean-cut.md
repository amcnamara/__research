# Computing the compiled mean cut with one spin per clause

On the [mean-cut compiler](mean-cut-of-uniform-perfect-words.md), one can deterministically approximate the physical cut fraction to additive error $`\varepsilon`$ in polynomial time on every read-twice source, at any fixed path multiplicity $r$. This includes arbitrary port signs on cubic expander clause graphs. The same algorithm handles linearly many sufficiently separated read-three sites and logarithmically many further bounded-occurrence sites. The restriction concerns source incidences before path replacement, counting every printed source triple separately.

## Integrating the literal rails

Write $`\beta=r\log(14/13)`$ and $`Z(\beta)=\sum_x e^{\beta k(x)}`$, summing the logical cut count over both literal rails at each variable. An occurrence-$`d_i`$ site has rail normalizer $`Z_i=2(1+e^{2d_i\beta})`$. Under its normalized law a single rail is fair. Two ports on identical rails have correlation $`c_{jp}=1`$, and two on opposite rails have $`c_{jp}=-\tanh(d_i\beta)`$. The triangle interaction of three rail signs is 1 when all three agree and $`e^{2\beta}`$ otherwise. Put
```math
 u=(1+3e^{2\beta})/4,\qquad a=(e^{2\beta}-1)/(1+3e^{2\beta})<1/3 .
```
For a fair sign $h$, the triangle weight is exactly $`u\,\mathbb E_h\prod_{j=1}^{3}(1+\mathrm{i}\sqrt a\,s_jh)`$. Averaging over independent clause signs $`h_c`$ and independent rail pairs gives
```math
 Z=u^m\prod_i Z_i\ \mathbb E_h\prod_i F_i(h),\qquad
 F_i(h)=\mathbb E_{\rm rails}\prod_{j\text{ at }i}(1+\mathrm{i}\sqrt a\,s_jh_{c_j}).
```
All odd terms vanish. At $`d_i\le3`$,
```math
 F_i=1-a\sum_{j\lt p} c_{jp}h_{c_j}h_{c_p}\ \ge 1-3a>0 .
```
One occurrence contributes 1. Two give an Ising edge with $`\tanh J=-a c_{12}`$. At three, global sign symmetry makes the Walsh expansion of $`\log F_i`$ a constant plus three real pair interactions. Precisely $`J_{jp}=2^{-3}\sum_h h_{c_j}h_{c_p}\log F_i(h)`$. Parallel couplings may be summed. This is a positive dual bit model throughout the fixed finite-temperature range. It sums the actual finite-strength rails, including their defects.

For its probability law $`\nu(h)\propto\prod_i F_i(h)`$, the cut statistic is given by local marginals:
```math
 \mathbb E k=m u'/u+\sum_i Z_i'/Z_i+\sum_i\mathbb E_\nu [F_i'/F_i],
 \qquad
 \mu=\frac8{13}+\frac{\mathbb E k}{91m}.
```
Primes denote $`\partial_\beta`$. At fixed $`\beta`$ the local logarithmic derivatives are bounded constants for $`d_i\le3`$. Three successive conditional spin queries give each local marginal. Additive $`O_\beta(\varepsilon)`$ precision in each query suffices for $`\mu`$, since the number of sites is at most $3m$.

## Contracting the dual conditional marginals

For a binary Ising graph, let $`L_v`$ be the log odds at $v$, with current external fields $H$. Delete $v$, order its neighbors and telescope the ratio of their partition functions with fields shifted by $`+J_{vu}`$ and $`-J_{vu}`$. The exact recursion is
```math
 L_v=2H_v+\sum_{u\sim v}
 \log\frac{\exp(J_{vu}+L_u^{(v,u)})+\exp(-J_{vu})}
               {\exp(-J_{vu}+L_u^{(v,u)})+\exp(J_{vu})}.
```
In the child graph the earlier neighbors have the positive shift and the later neighbors have the negative shift. The current $u$ gets neither shift from $v$. The derivative of each summand in its incoming log odds has magnitude at most $`|\tanh J_{vu}|`$, as follows by differentiating and maximizing at zero. Every branch visits distinct vertices. Pinning additional vertices deletes them and adds their fields to the remaining neighbors. In these subproblems absolute log odds are bounded by twice the original total absolute incident coupling at the queried vertex, since each removed neighbor supplies at most its incident coupling as a field. This gives a uniform constant $`B_\beta`$ at bounded degree. Stopping at depth $`\ell`$ with log odds zero therefore costs at most
```math
 B_\beta\sum_{\substack{P\text{ simple path from }v\\ |P|=\ell}}\ \prod_{e\in P}|\tanh J_e|.
```
This is the usual two-state tree recursion applied to the explicit dual. [Correlation-decay framework](https://link.springer.com/article/10.1007/s10955-021-02831-0)

When every site is read at most twice, the original clause graph has at most three ports and every port edge has weight at most $1/3$. Parallel edges cause no difficulty since $`|\tanh(\sum J_e)|\le\sum|\tanh J_e|`$. Expand each step of a simple path by an original port choice. The weight sum is at most $`(3/2)(2/3)^\ell`$. Any fixed $`\beta`$ works, including the strong compiler constants. A simple cubic graph of arbitrary topology is realizable by taking each graph edge as a twice-used source variable and each vertex as a triple.

Here is a polynomially recognizable extension. Mark the three clause vertices at every read-three site. Require the marked triples to be disjoint. In the graph containing only the weak read-two edges, require distinct marked vertices to be at distance at least 12, allowing infinite distance. This includes the three distinct vertices belonging to the same marked triple. The strong triangle edges have weights at most one. In a simple path of length $`\ell`$, at most $`3(1+\ell/12)`$ vertices are marked. Each consecutive run of marked vertices is contained in one triangle and uses at most three vertices, and consecutive runs are separated by at least 12 weak edges. At an ordinary noninitial vertex the total available step weight is at most $2/3$. At a marked vertex it is at most $2+2/3$, since at most two remaining clause ports are weak. At an ordinary root it is at most one. To sum over all paths, select each allowed continuation with probability proportional to its weight and bound the product of the step normalizers along any successful path. With the same port accounting for parallel edges this gives
```math
 \sum_{P}\prod_{e\in P}|\tanh J_e|
 \le \tfrac32\,4^3 \left[(2/3)4^{3/12}\right]^\ell .
```
The bracket is less than one. Thus $`\ell=O_\beta(\log(2/\varepsilon))`$ suffices in either class. The recursion has bounded degree, costs polynomial time in graph size and $`1/\varepsilon`$, and works with arbitrary additional dual pins. Rational approximations to the constant-size local functions with polynomially many precision bits suffice, since the computation tree has polynomial size and its log-message derivatives have magnitude at most one. Connected examples with linearly many strong triangles result by joining marked triples through weak paths of length 12 in any bounded-degree pattern using at most two weak ports per marked vertex. Fill any unused clause ports with fresh read-once sites.

## Exceptional sites and the accuracy of signed summation

Let $H$ contain $`h=O(\log m)`$ sites of maximum degree $D=O(1)$, and suppose the remaining dual factors satisfy either geometric criterion above. The exceptional factors can be signed. For example, with four uses of one rail and four equal clause spins one gets $`1-6a+a^2<0`$ once $`a>3-\sqrt8`$.

Omitting $`F_i`$ for $`i\in H`$ has a positive primal interpretation in the expression normalized by $`u^m\prod_i Z_i`$. Independently resample a fair rail sign at *each* of the exceptional occurrences instead of sharing their rail pairs. Only clauses meeting these occurrences change. Conditional on all other rail draws each affected triangle has weight in $`[1,e^{2\beta}]`$, and there are at most $Dh$ of them. Therefore, writing $`\nu_0`$ for the remaining positive dual,
```math
 \mathbb E_{\nu_0}\prod_{i\in H} F_i\ge e^{-2\beta Dh},
 \qquad
 \left|\prod_{i\in H} F_i\right|\le(1+a)^{Dh/2}.
```
List the $`2^{Dh}`$ or fewer assignments on the touched clause spins. The pinned recursion calculates their probabilities to any inverse-polynomial accuracy, so the two bounds permit relative approximation of the exceptional correction in polynomial time. Compute the normalizer of the positive factors by successively pinning a most likely sign (or any sign of probability bounded below by a constant) and dividing its final weight by the product of its conditional probabilities. Include the uniform $`2^{-m}`$ in the expectation. This gives $`\log Z`$ at arbitrary inverse-polynomial additive precision.

To extract the mean, take a forward difference in $`\beta`$ of step $`\delta=\Theta(\varepsilon/m)`$ with a sufficiently small constant. The derivative of $`\mathbb E k`$ is $`\mathop{\mathrm{Var}}\nolimits(k)\le(9m)^2`$; thus the step error is $`O(\varepsilon m)`$. Evaluate the two log normalizers to sufficiently small $`O(\varepsilon^2)`$ additive error. The geometric bounds above hold throughout this interval. This algorithm estimates the statistic on the actual printed mean-cut graphs of these source classes. General bounded occurrence in the SAT reduction permits a linear number of exceptional sites or adjacent strong triangles.

## A transpose identity on cubic raw sources

For the original signed NAE source with the two rails constrained to be opposite, each occurrence spin is $`\epsilon_{ci}s_i`$. Give a passing clause weight $`t=e^{2\beta}`$ and a failing one weight 1. On a cubic bipartite incidence graph there are equally many variables and clauses. The dual factor at $i$ is exactly $1/u$ times the same NAE weight of its three signed neighboring clause spins $`\epsilon_{ci}h_c`$. Indeed it has value $1-3a=1/u$ on equality and $1+a=t/u$ otherwise. The $m$ factors $u$ cancel, and the two uniform-spin normalizers are equal. Hence the signed instance and its signed incidence transpose have identical polynomials $`\sum_s t^{m-V(s)}`$, and identical numbers of words at every loss. The argument for real $`t>1`$ implies the polynomial identity. With finite compiler rails on a cubic site, the corresponding factor is the mixture of this table and the table obtained by reversing the signs of its negative ports, with reversing probability $`1/(1+e^{6\beta})`$. The finite-rail estimator uses this mixture.

Cubic regularity gives an incidence perfect matching, so the existing [distinct-pivot algorithm](consistent-source-repairs.md) already constructs a minimum-loss raw word in this case. The transpose identity compares all loss levels, and the dual marginal recursion computes a finite-temperature physical observable.

The [control](../experiments/dual_clause_spins_for_the_mean_cut.py) compares the dual partition and its logarithmic derivative with direct logical cut enumeration, checks the recursion under pins and checks the cubic transpose histogram on signed systems.
