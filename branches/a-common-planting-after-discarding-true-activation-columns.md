# A common planting after discarding true activation columns

**Result.** The lower bound on [tiny shifts at planted activations](tiny-shifts-on-the-planted-public-activation-rows.md) persists on every rectangle retaining enough of each side. In particular, a random choice of a small common linear test before seeing the activation cannot be accurate on both distributions below with the required margin. The proof first checks which choices may depend on a completed planting in the original argument.

## Parameters

Use the same public trial, graph, signed clauses and columns as in the [parent statement](tiny-shifts-on-the-planted-public-activation-rows.md#statement-and-public-input). A row is an injection of the $m$ edge roles of the graph into $N$ free names. A column is an assignment of those names. The trial makes the parity requests inconsistent, and the sibling trial permits the zero assignment. Each failed predicate loses exactly one clause. Write $H$ for the matrix of numbers of failed predicates and $v$ for the number of vertices. Write $J$ for the all-ones matrix.

Take integers $`m\ge 2^{19}`$ and $`z\ge 1`$ in the parent construction and set

```math
L=mz,\qquad N\ge m^2 2^{2^{25}z},\qquad
2^{-6L}\le\epsilon\le 1.
```

For an arbitrary set of injections $F$ of uniform probability at least $`2^{-2^{20}z}`$ and an arbitrary set of assignments $A$ of uniform probability $`\alpha\ge 2^{-L}`$,

```math
\mathrm{rank}_+\big((H-\epsilon J)_{F,A}\big)\gt 2^L.
```

The measure on rows counts injections, so repeated presentations of a row cause no problem. There is no independence assumption on the choices of the sets. We require all entries of their Cartesian product.

## Which adaptive choices are valid

Set $`D=\lfloor m/256\rfloor`$. On edge signs let $`\Lambda`$ have moments through degree $D$ from moving one defect to the giant component, and all higher moments zero. For a set of at most $D$ exposed edges, the giant exists because otherwise expansion gives $`v/32\le 2D`$. Defect positions in that component have identical marginals by a path flip. The giant can only shrink under further deletions. Thus these marginals are consistent and obey every fully exposed star. Cycle flips kill every noncut moment. The signed density has absolute value at most $`2^m`$. For an injection $`\phi`$, the functional $`\Lambda_\phi`$ first averages the unused signs away.

I checked the following strengthened reading of the [common injection argument](tiny-shifts-on-the-planted-public-activation-rows.md#one-injection-for-all-factors). Fix at most $`2^L`$ nonnegative densities of mean one and maximum at most $`2^{12L}`$ on the entire ambient cube. Except on a set of injections of probability at most $`2^{-8L}`$, **every** one satisfies

```math
\Lambda_\phi(q)\ \ge\ -2^{-10L}-2^{-15L}.
\qquad (1)
```

Here are the details that affect this exceptional probability.

1. Write $u$ for cut edges deliberately queried and $B$ for all queried roles, including pruning. The exposure cutoff is $`l=\lfloor m/2^{18}\rfloor`$. Grant the initial expansion $`h=1/32`$ and bridgelessness. Prune small shores of current boundary at most one or below a quarter of the initial expansion ratio, as in the parent. For a removed shore $U$, the number of its original internal edges is at most half its original degree sum minus one by bridgelessness. Adding the current boundary costs at most one plus $`h|U|/4`$. For the accumulated deleted set of size $r$, every original edge touching it has been exposed. Comparing the lower and upper counts cancels half its degree sum, giving $`2h\min(r,v-r)\le 4u+hr`$. Until a first crossing of half the vertices this implies $`r\le4u/h`$. At the crossing $`r\le v/2+4u/h`$, hence $`4u\ge hv/8`$, impossible before the cutoff. Thus $`|B|\le194u\le D/2`$ whenever the next move is tested.
2. A nonempty residual cut of size $t$ has a smaller side with at most $`128t`$ vertices. Each connected component of that side costs at least two boundary edges. Listing component sizes, roots and tree walks gives at most $`2^{128t}m^{t/2}3^{256t}\le (2^{536}\sqrt m)^t`$ possibilities. The same estimate applies before any exposure.
3. Put $`R=2^{2^{14}z}`$. Give a cut weight $`R^t|\widehat q_{\mathrm{cond}}(\phi(T))|`$ under the current conditional law and weight zero if the exposed event has probability below $`2^{-12L}`$. The remaining conditional densities have maximum at most $`2^{24L}`$. Before revealing a **specified** next cut's images, [Boolean hypercontractivity](https://arxiv.org/pdf/2105.10386#page=261) at squared noise $`t/(48L)`$ bounds the squared Fourier mass on level $t$ by $`(48L/t)^t2^t`$. Divide by at least $`(N/(2t))^t`$ possible image sets and take the square root. Thus the conditional expectation of the sum of the weights over **all** cuts of size $t$ is at most

```math
(2^{541}R\sqrt{mL/N})^t\le 2^{-2^{23}zt}.
\qquad (2)
```

Indeed $`\log_2 z\le z-1`$. The estimate uses the uniform injection on remaining names conditional on prescribed images. It need not hold for the weight of one cut chosen by looking at those names.

4. Sum the products of the weights of paths that first hit the cutoff, with a unit terminal cost. Include light nodes among the possible internal nodes. A sum below one permits a strategy that stops at weight sum at most one and otherwise has a positive-weight move with successful continuations for **all** its answers. If every such move had a failing answer, induction would charge at least the sum of the move weights. The strategy may be selected after seeing the entire injection.
5. For the expectation, fix a composition of the total deliberate charge and a full string of answers on roles. At a prescribed prefix, condition only on its images. Each candidate next weight is determined after revealing that cut's images. Reveal the extra pruning images too, apply the suffix bound uniformly there, then sum the first weights using (2). No conditioning on successful or unsuccessful earlier stopping tests is involved. This bounds the expectation by the product of the level bounds. Each real path is counted at least once. The $`2^m`$ possible compositions, $`2^m`$ answer strings and all densities together cost at most $`2^{L+2m-2^{23}zl}\le 2^{-8L}`$ since $`l\ge m/2^{19}`$. Markov at one gives the claimed common exception.
6. Each leaf has its ordinary probability times a normalized cylinder and a conditional density. Rare leaves cost at most $`2^{2m-12L}`$ in total. On a light leaf only residual cuts contribute. The constant term absorbs the other terms up to degree $`D-|B|`$ by positivity on the exposed union. The absolute cost above that level is at most $`2^mR^{-D/2}\le 2^{-15L}`$ because $`D/2\ge m/1024`$. This argument retains the tail even for a cylinder of zero signed mass. These estimates prove (1).

## What restricting columns does to the separating functional

Write $`f=1_A/\alpha`$ and, on the unplanted roles, let $`P=H/v`$ denote the fraction of failed requests as a function of the role assignment. Use $`P_\phi`$ after placement. A vertex with star $S$ and required parity sign $`\sigma`$ contributes $`(1-\sigma\chi_S)/2`$ to the count. Since stars are cuts and cuts form a binary space, $`\Lambda(P\chi_T)`$ can be nonzero only for a cut $T$. Two additional cancellations are essential.

* If $`|T|\le D-3`$, each star and $T$ together fit inside a consistent local law satisfying that star. Its contribution vanishes.
* If $`|T|\gt D+3`$, both $T$ and each symmetric difference with a star exceed the truncation degree.

Each remaining value has magnitude at most one by the moment bound and the coefficients of $P$. This confines the loss of the restricted columns to a narrow band. Write $`a=2^{23}z`$. Expansion in characters, followed by (2) at the initial node with density $f$ and the weight multiplier dropped, gives

```math
\begin{aligned}
\mathbb E_\phi|\Lambda_\phi(f)-1| &\le \sum_{t\ge 2} 2^{-at}\le 2^{1-2a},\\[0pt]
\mathbb E_\phi|\Lambda_\phi(fP_\phi)| &\le \sum_{t\ge D-2}2^{-at}\le 2^{1-16384L}.
\end{aligned}
```

The first sum uses absence of bridges. The second uses $`D-2\ge m/512`$. Signs of these functionals can vary.

Suppose a nonnegative factorization of width at most $`2^L`$ exists on the rectangle. Scale the matrix by $`1/(v\alpha)`$ and extend the columns by zero. For every $`\phi\in F`$ its resulting row is

```math
f(P_\phi-\eta)=\sum_i w_i(\phi) q_i,\qquad \eta=\epsilon/v .
```

Normalize nonzero factors to have ambient mean one. The nonnegative weights sum to at most one by averaging the row. The pointwise cap is now $`1/\alpha\le2^L`$. Consequently each omitted density with maximum above $`2^{12L}`$ has coefficient at most $`2^{-11L}`$. Their combined absolute signed cost is at most $`2^{m-10L}\le2^{-9L}`$.

Choose the same injection in $F$ for (1), for $`\Lambda_\phi(f)\ge1/2`$ and for $`|\Lambda_\phi(fP_\phi)|\le2^{-10L}`$. Indeed the sum of the three exceptional probabilities is at most

```math
2^{-8L}+2^{2-2a}+2^{1-16384L+10L}\lt 2^{-2^{20}z}.
```

The last two bounds are Markov's inequality. Even the first exponent has $`8L\ge2^{22}z`$. Applying the functional to the row identity would require

```math
\eta/2\le 2^{-10L}+(2^{-10L}+2^{-15L})+2^{-9L}.
```

This contradicts $`\eta\ge2^{-7L}`$, using $`v\le m`$. This proves the rectangle bound. [Lean 4.19 at trust zero](../lean/ClippingAPlantedRow.lean) checks the cut band and the final factor comparison under the stated support, perfect local law, weight and gap hypotheses. The probability and pruning arguments are mathematical checks.

## Consequence for the public decision test

Use the [fixed body with activated zero faces](decision-faces-for-the-public-clause-activations.md#the-input-and-the-real-comparison). Count acceptance on maximal true masks obtained by activating every proper clause satisfied by a word with the fixed trial bit. Each forces precisely that word. Count a rejection of a false planted row only when the **normalized** minimum total loss is at least $`\epsilon`$. The planted sibling has a witness, so neither side asks for behavior at an ambiguous choice.

For each accepted word choose a feasible point. Scale each slack down to at most one on these points and add a variable in the unit interval dominating it. The chosen points lift to the exact clause violation vectors. On each row counted as rejected the sum of its activated variables minus the shift is a valid nonnegative affine function. By Farkas it is a nonnegative combination of the new and old slacks and a constant, evaluated at those lifts. Thus the rectangle has rank at most $`s+3b+1`$ for $s$ original inequalities and $`b=8\binom{N+1}{3}`$ slots.

Suppose this size bound is at most $`2^L`$. For each fixed body, either the accepted fraction of true masks is below $`2^{-L}`$ or the fraction of false plantings rejected with margin is below $`2^{-2^{20}z}`$. Their sum is at most one plus the larger threshold. Averaging over any distribution of bodies chosen independently of the activation preserves this inequality. In particular two success rates of two thirds are impossible. This is a restriction on a specific linear decision model and margin. It permits no inference about a general solver, an input-dependent selection of the body, or arbitrarily small positive gaps.

## Independent controls and prior comparison

The [finite replay](../experiments/a_single_planting_against_answer_dependent_cuts.py) uses the complete graph on four vertices with one edge subdivided. It enumerates solutions after each possible defect placement and computes the signed density from their marginals at $`D=4`$. All 16,384 cylinder and character tests passed. The 3,991 low tests obeyed relative positivity. Ten high tests on cylinders of width at most two survived at zero mass. In particular fixing both root edges to zero has signed mass zero and moment one against the star at vertex two. Both public trial signs give the direct failure counts.

The eight-name test has a first exposure at the two root edges. After these map to names zero and one, the sign at zero selects a bias on one of the triples $`\{2,3,4\}`$ and $`\{2,5,6\}`$. Each prescribed residual three-cut sees that triple with probability $`1/20`$. The maximum over four such cuts hits with probability $`1/5`$. At weight base two, the mean full charge of the composition $`(2,3)`$ is $`(1/28)\cdot 2\cdot4\cdot(4/20)\cdot4=8/35`$. The full tree check with cutoff five on two permuted densities certifies 22,864 of 40,320 injections by a combined charge below one. Direct search succeeds on another 2,896. Each density alone succeeds where the other fails on 6,608 placements. These finite thresholds test the induction independently of the large-graph expansion assumptions.

Among all 254 affine half-cubes on the role bits, 228 preserve signed mass one and cost zero. A cut of size six has moment zero but gives opposite costs of one half in absolute value on its two halves for the unnormalized violation count. This detects the need to include terms above the truncation degree after restriction.

[Part, version one, Proposition 4.4](https://arxiv.org/pdf/2611.01055v1#page=50) studies a common planting at the stated sampling threshold. [Kothari, Meka and Raghavendra, version four, Lemmas 4.2–4.3](https://arxiv.org/pdf/1610.02704v4#page=14) motivated the relative low-frequency check. [Hrubeš, CCC 2024, Theorem 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol300-ccc2024/LIPIcs.CCC.2024.13/LIPIcs.CCC.2024.13.pdf#page=2) already extracts some hard submatrices. This removed an existence-only comparison. Here the rank guarantee holds for every rectangle above the stated fractions. The prior search included dense models, planted constraints and robust nonnegative rank. Priority is open.
