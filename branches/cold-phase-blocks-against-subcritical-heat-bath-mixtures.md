# Cold phase blocks against mixtures of subcritical heat baths

There is a connected, bounded-occurrence, proper ternary YES family for which every polynomial mixture of uniformly Dobrushin-contractive binary Gibbs laws has full relative second moment $`\exp(\Omega(N))`$. The same construction supplies a gap-NO family. Here $N$ is the number of designated original spins, proportional to the printed size. Each component may introduce hidden bits and choose its own interaction graph after seeing the clauses. Its designated spins must be distinct sites of this graph. The bound survives an adaptive repair of up to $N/8$ designated spins, and any completion of the other variables. Both families have a polynomial-time exact native sampler and exact partition count.

## Two sufficient conditions for concentration

For the Gibbs version take any strictly positive law on finitely many binary sites. Let $`H_{ij}`$ be the maximum change in the conditional one-probability at $i$ from flipping $j$ alone, with $`H_{ii}=0`$. Assume $`Hv\le\rho v`$ for some $`1\le v_i\le B`$, uniformly with $`\rho<1`$ and $`B<\infty`$. There is no bound on the number of hidden sites or on degree in this version. Any random-map read matrix dominates $H$ entry by entry, since two inputs differing only at $j$ give equal outputs on every map that ignores $j$. Thus the one- and two-generation read certificates imply the stated hypothesis when their margins and weight ratios are uniform.

Fix a site $j$ to opposite values in two copies. Couple their random-site heat baths on the other sites using common update thresholds. Take a stationary law of this finite joint chain. Each marginal is its unique pinned Gibbs law. If $`d_i`$ is the stationary probability of a disagreement, stationarity at $`i\ne j`$ and a telescoping comparison over disagreeing neighbors give $`d_i\le\sum_l H_{il}d_l`$. Since $`d_j=1`$, we have $`d\le e_j+Hd`$ and therefore $`d_i\le[(I-H)^{-1}]_{ij}`$. The covariance of bits $i,j$ is the difference of the two pinned one-probabilities times the Bernoulli variance at $j$. Hence the absolute covariance is bounded by one fourth of this inverse entry, including on the diagonal.

For an agreement count $S$ on $N$ distinct designated sites, tilt the full law by $`\exp(\theta S)`$. Each one-site conditional probability $p$ changes to $ap/(1-p+ap)$ with $`a=e^{\theta},e^{-\theta}`$ or 1. The derivative in $p$ is bounded by $`e^{|\theta|}`$, so $`H^\theta v\le e^{|\theta|}\rho v`$. Choose a fixed $`\theta_0>0`$ with $`e^{\theta_0}\rho<1`$. At $`|\theta|\le\theta_0`$ each row sum of $`(I-H^\theta)^{-1}`$ is at most $`B/(1-e^{\theta_0}\rho)`$. Summing the covariance bounds just over the designated sites gives $`\mathrm{Var}_\theta S\le KN`$ with $`K=B/[4(1-e^{\theta_0}\rho)]`$. This variance is the second derivative of the log moment generating function. Integrating twice and applying the exponential Markov bound at $`\theta=\min(\theta_0,u/K)`$ yields

```math
\Pr(S\ge\mathbb ES+uN)\le\exp[-u\min(\theta_0,u/K)N/2]\qquad(u>0).
```

Coupling concentration estimates in the Dobrushin regime are established results. The application below uses a signed statistic chosen simultaneously for a menu on a finite printed SAT input. [Külske, concentration for functions of Gibbs fields](https://www.wias-berlin.de/publications/wias-publ/run.jsp?number=742&template=abstract&type=Preprint&year=2002)

There is also a direct version for random update procedures with local histories, including procedures given without compatible Gibbs conditionals.

Assume the candidate has an undirected read graph of maximum degree $D$ and uses a cyclic heat-bath schedule with independent random maps at distinct writes. The number of distinct writes required to determine any one bit has a uniform tail tending to zero. In particular, the one- or two-generation hypotheses in the [deterministic counting theorem](deterministic-counting-from-subcritical-update-histories.md) suffice with fixed degree and drift margin. All estimates below require only a fixed $L$ such that the probability of needing more than $L$ inspections is at most $1/32$, uniformly over the components, inputs, times and designated bits.

Prescribe an arbitrary sign at each of the $N$ designated sites and let $`Y_i`$ indicate agreement. Explore the actual update dependencies of each site backwards from a common end of scan. For a completed history record $`Y_i`$; for an incomplete history record one. This upper bound $`Y_i^+`$ has expectation at most $`\mathbb EY_i+1/32`$. It is determined entirely by the update tapes within graph distance $L$ of $i$. Repeated visits to the same site-time use its original map. Sets of such upper bounds whose centers are pairwise farther than $2L$ are independent.

Color the designated sites so that centers within distance $2L$ have different colors. At most $`\chi=1+D+\cdots+D^{2L}`$ colors suffice. For a positive exponential moment, apply Hölder to the color classes with exponent $`\chi`$ and apply the usual independent bounded-variable estimate within each class. This gives

```math
\Pr\!\left(\sum_i Y_i\ge \sum_i\mathbb EY_i+N/32+uN\right)
\le \exp(-2u^2N/\chi).
```

The neighborhood and the bound on $`\chi`$ may be unrelated to the printed SAT wiring. No assumption about the candidate's spin means is required.

## A connected input with many phase choices

Take a connected bounded-degree expander with $b$ vertices such that every set of at most $b/2$ vertices has at least its own cardinality in outgoing edges, counting multiplicity. An explicit expander of fixed positive edge expansion suffices after a fixed number of copies per edge. Loops may be omitted. Such blocks may also be supplied with a spectral certificate. Make $k=2^b$ copies and join successive copies by a single equality edge. Every bridge is a genuine coupling of adjacent blocks. [Jimbo and Maruoka, explicit expanders from affine transformations](https://doi.org/10.1145/22145.22155)

At each internal edge and bridge print the four proper clauses obtained by taking $`(\neg x\lor y)`$ and $`(x\lor\neg y)`$, and appending both signs of its fresh helper to each. Exactly one row fails when the endpoints differ, and all rows pass otherwise, for either helper value. The YES family has the constant satisfying word on its spins. For the NO variant add all eight signed triples on the two endpoints of each **internal** edge and another fresh helper. Exactly one of those eight rows fails at every complete word. With $e$ internal edges the NO minimum is $e$, and the printed size is $`12e+4(k-1)\le16e`$. Thus the original NO gap is at least $1/16$. The helper and NO factors contribute only known constants to the spin marginal.

At $`t=2^{-256}`$ the spin law has weight $`t^{\#\mathrm{disagreements}}`$. For one isolated block, the total weight with minority size at least $b/8$ is at most $`2^b t^{b/8}=2^{-31b}`$. Complement symmetry and the two constant words give probability at least $1/4$ to each prescribed orientation with fewer than $b/8$ exceptions. Under independent isolated blocks, any list of $k$ orientations thus has probability at least $`4^{-k}`$ of simultaneous agreement to that accuracy. Adding the bridges multiplies each spin weight by a number in $`[t^{k-1},1]`$. Consequently for every list $s$ of block signs the true connected law $`\pi`$ satisfies

```math
\pi(E_s)\ge t^{k-1}4^{-k},\qquad
E_s=\{\text{at least }7N/8\text{ spins have their prescribed block sign}\},
\qquad N=kb .
```

## One event for all components

Let $`Q_j`$ be component $j$ before any repair. For each block $d$, write $`m_{jd}\in[-1,1]`$ for its mean signed magnetization per spin under $`Q_j`$. For independent fair signs $`s_d`$, the chance that $`|\sum_d s_dm_{jd}|\ge k/4`$ is at most $`2\exp(-k/32)`$. The union bound supplies one sign list with absolute score below $k/4$ on every one of the $R$ components, for all sufficiently large $k$ and $`R\le\exp(k/64)`$. In particular, each component then expects at most $5N/8$ agreements.

To reach $`E_s`$ with at most $N/8$ changes requires at least $3N/4$ agreements in the original draw. This exceeds each component's mean by at least $N/8$. Use the tilted Gibbs bound with $u=1/8$, or the direct local history bound with $u=3/32$. Each gives a uniform probability at most $`\exp(-cN)`$ for some $`c>0`$, hence also for the mixture $Q$ after any allowed edits. An arbitrary completion preserves this event bound. Cauchy–Schwarz on $`E_s`$ now yields

```math
C(\pi,Q)=\sum_x\frac{\pi(x)^2}{Q(x)}
\ \ge\ \frac{\pi(E_s)^2}{Q(E_s)}
\ \ge\ t^{2(k-1)}16^{-k}\exp(cN).
```

Both concentration estimates give a fixed $`c>0`$ under their respective uniform hypotheses. As $`b\to\infty`$, $k=o(N)$, giving exponential growth in the printed size. This also rules out an exact representation in the stated class. The estimate concerns approximation of the full law. A passing word on the YES construction is available immediately.

The tilted estimate also quantifies the required loss of contraction. Put $`\delta=1-\rho`$ and take $`\theta_0=\delta/2`$. Then $`1-e^{\theta_0}\rho\ge1-e^{-\delta/2}\ge\delta/4`$, so $`K\le B/\delta`$. At $u=1/8$ one may use $`c=\delta/(128B)`$. For a menu with a common $`\delta`$ and $B$ that may depend on size, polynomial full cost requires $`\delta/B=O(1/b)`$ in the family $k=2^b$. This follows by taking logarithms in the same event bound. The condition is necessary. It does not supply a sampler when the contraction gap is small.

## Exact count and sampler on the same input

Let $`Z_d`$ be the isolated partition over spins in block $d$, without helpers. Enumerating its $2^b=k$ spin words computes $`Z_d`$ exactly. Relative to independent block laws, specifying the difference on each incoming bridge leaves exactly one of the two complementary orientations of its new block. Therefore the spin partition on the chain is

```math
\left(\prod_d Z_d\right)\left(\frac{1+t}{2}\right)^{k-1}.
```

Multiply by $`2^{e+k-1}`$ for the ordinary helpers, and on NO by $(2t)^e$ for the additional helpers and forced failures. For sampling, draw each isolated block independently by its exact weights. Keep the first orientation. At each bridge pick an independent disagreement with probability $t/(1+t)$ and orient the next block by a whole-block flip to realize it. The isolated law gives fair orientations conditional on its shape, so this samples the tilted law exactly, including on both ends of every bridge. All helpers are fair. The table computation and the expected number of bit operations for exact discrete sampling are polynomial in the printed input length. The whole-block flip is a nonlocal decoding operation. The result identifies a specific obstruction to obtaining full-law proposals from local read certificates on every satisfiable input.

## Finite checks

With NetworkX available, run both controls from the repository root.

~~~sh
python3 -B experiments/check_cold_phase_read_obstruction.py
python3 -B experiments/independent_native_phase_blocks.py
~~~

Exact tests included 5,120 pin comparisons under tilted laws, 1,280 susceptibility bounds, and all 15,625 common update tapes for two separated truncated histories. The native comparator checked 67,200 complete words, 512 two-block spin masses and 1,024 prescribed sampler trajectories. One explicit menu of six product proposals on 1,728 coupled tetrahedra at the registered temperature gives a second moment of at least $`2^{256}/9`$ on a single visible word before any edits. The general mixture and edit bounds above are asymptotic. [Influence and coupling checks](../experiments/check_cold_phase_read_obstruction.py) · [Native generator, exact sampler and finite mixture comparison](../experiments/independent_native_phase_blocks.py)
