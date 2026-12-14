# A conditional tail bound for native SAT loss after a uniform affine fill

Fix any feasible set of retained signed parity equations before drawing the new exterior word. Partition the exterior names by the connected components of the retained four-site marks. Give each unused name its own component. On the registered signed SAT lift at degree $`D=3{,}571{,}320`$, suppose the scored stars avoid all components larger than $`J\ge1`$ marks. If the expected optimized loss on those stars exceeds the full cutoff and allowed edit improvement by $`\eta P`$, then

```math
 \Pr(\text{a native pass after the edits}\mid F)
 \ \le\ 2\exp\!\left[-\frac{2\eta^2P}{15D(3J+1)}\right].
```

Here $P$ counts all pivots, and the factor two allows a choice between the exterior and its global complement when the same mean bound holds in each orientation. The registered marks all have even weight, so both orientations have the same law. The result also gives a conditional lower-tail certificate on arbitrary component sizes from their actual occurrence counts. [Signed retention law](affine-heat-baths-and-fresh-rank-on-the-original-signed-sat-marks.md) · [Native threshold and retained-component obstruction](local-affine-prices-and-component-size-at-the-native-sat-verifier.md)

## Charging a genuine change of exterior

Select a set $S$ of complete original stars, allowing the selection to depend on the past and on $F$. For an exterior $x$, let $`L_S(x)`$ be the sum over $S$ of the smaller of the two vulnerable-row counts in its two banks. Optimizing every pivot gives precisely this score on those ordinary clauses. It is a lower bound on the optimized loss on all the clauses. The verified native extension preserves the optimum for the named ordinary bits on either printer. Write $T=45P/16$ for the full strict cutoff.

For any exterior subset $U$, count the rows in each bank at each $`i\in S`$ that contain at least one site in $U$, calling the two counts $`n_{i,+}(U),n_{i,-}(U)`$. Let $`d_+(v),d_-(v)`$ count the two signs of the literal at site $v$ on the scored rows. A valid range of possible changes when only $U$ is resampled is

```math
 c_S(U)=\min\!\left\{\sum_{i\in S}\max(n_{i,+}(U),n_{i,-}(U)),
                   \ \sum_{v\in U}\max(d_+(v),d_-(v))\right\}.
```

The bank counts change by at most their respective numbers of touched rows, and their minimum changes by at most the larger of the two bounds. For the second charge, hold the optimizing pivots for the new exterior fixed while comparing to the old exterior. Every row that changes from false to true consumes a newly true exterior literal. A change of site $v$ can make only one literal sign newly true. Interchanging the two exteriors bounds the reverse change as well. Consequently $e$ informed exterior edits improve the minimized loss by at most $De/2$ on the original sign-balanced print, for any locations chosen after seeing the word. In particular $De$ is also a valid charge on the parent edit budget. [Literal ordinary-to-native comparison](local-degree-transfer-for-five-row-source-loss.md)

The affine fiber is a Cartesian product across the site components: each equation uses just one component and all right sides were fixed before the draw. Uniform sampling gives independent component *words*, including independent fair unused sites. Let $`V_S=\sum_U c_S(U)^2`$. Changing one component changes $`L_S`$ by at most $`c_S(U)`$. The bounded-differences inequality gives

```math
      \Pr\{L_S\le {\mathbb E}[L_S\mid F]-s\mid F\}
                 \le \exp(-2s^2/V_S),\qquad s>0 .
```

If $`V_S=0`$, the loss is constant. One derivation exposes the independent components in any order. The conditional mean as a function of the next component has range at most $`c_S(U)`$ by coupling the remaining components identically. Hoeffding's one-variable bound gives an exponential moment factor at most $`\exp(\theta^2 c_S(U)^2/8)`$ for each martingale increment. Taking $`\theta=4s/V_S`$ gives the stated tail. [McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics (1989)](https://doi.org/10.1017/CBO9781107359949.008)

Each connected set of $j$ four-site marks uses at most $3j+1$ distinct exterior sites. Start with four and add marks sharing at least one previously used site. Each of the two literal signs occurs at most $D/2$ times per site. Thus $`c_S(U)\le D(3J+1)/2`$ on the scored components and $`\sum_U c_S(U)\le DN/2=30P`$, with $N=60P/D$. Multiplication gives $`V_S\le15DP(3J+1)`$. The threshold implication in the opening follows because an edited pass requires the unedited restricted score to be at most $T+De/2$. If the kept set or the retained equations are chosen using the fresh word, one must account for that selection in the law.

## Consequences at the original cutoff

On the successful logarithmic-girth lift, keep the parent's cap $`|F|\le P/10000`$ and put $`J=\lfloor H/2\rfloor`$, where $`H=\lfloor(100D)^{-64}L\rfloor`$. If all components have size at most $J$, the verified one-star projection has mean at least $(45/16+0.0046)P$ on all stars. Take $`\eta=0.004`$ with $`e\le P/(2000D)`$. If larger components occur but touch at most $P/1000$ complete stars, discard their stars and all retained centers. The remaining mean is at least $`0.9989\mu P>(45/16+0.0015)P`$, where $`\mu`$ is the unconditioned one-star mean. Now $`\eta=0.001`$ works, with the same edits. These are joint bounds on a passing fresh word and the component condition. The registered opportunity bound adds at most $`\exp(-P/200000)`$ for exceeding the retention cap. A union bound covers a polynomial number of adaptive updates with uniform conditional fills and trial-wise preselected deletions. [Kernel-checked local marginal](kernel-checking-the-forest-projection-on-distant-native-sat-stars.md)

For $m$ base stars and $L$ copies, $P=mL$. At $`J=\lfloor H/2\rfloor`$ the exponent is $`\Omega_D(m)`$. On the registered constructor with fixed replication power $`q\ge4`$ the first candidate for $L$ already meets its doubling tests for all sufficiently large $m$. Indeed this candidate is $`\Theta_D(m^q)`$, since the separated-repair floor is a constant in $m$. There are at most $60m$ sign pools. Its exploration sizes are $`O_D(L^{1/16})`$ and $`O_D(L^{1/8})`$ at separated overlaps. The repair budget is $`\Omega_D(L^{15/16})`$. The two largest collision tests require $`O_D(mL^{1/8})`$ within that budget and $`O_D(m L^{1/2})\lt L`$, both satisfied at $`q\ge4`$. The clone-count and entropy tests also hold since $L/D$ grows polynomially, the fixed per-pivot rate is positive and $mL$ dominates $`m\log(mL)`$. Thus the tail is $`\exp[-\Omega_D(P^{1/(q+1)})]`$, in particular $`\exp[-\Omega_D(P^{1/5})]`$ at the default power four. For an externally enlarged replication the bound in $P/(3J+1)$ applies directly. The original $`H=\Omega_D(P^{4/5})`$ alone would give no such upper bound on $H$. [Registered size calculation](../experiments/repeated_star_parities_in_the_signed_socket_lift.py)

The finite checker scored 23,480 changed-block ranges, 1,120 affine words and 29 lower-tail comparisons after fixing or deleting components. Six calls to the original separated sizing procedure, including base counts with 35,001 bits at replication powers four and six, returned the first rounded multiple of the registered degree. [Literal scores and sizing checks](../experiments/check_native_affine_component_exposures.py)
