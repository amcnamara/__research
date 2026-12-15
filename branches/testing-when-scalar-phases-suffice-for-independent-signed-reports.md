# One complex phase per failure pattern suffices on independent single-target groups

**Result.** In the [signed preparation model](preparing-a-signed-witness-from-the-failure-pattern-alone.md#which-operation-sees-the-controls), consider independent groups each with a single target bit. A product of scalar phase functions of the reports reaches the best verified probability, even against arbitrary joint quantum work depending on the entire report. There is an explicit multiplicative approximation algorithm polynomial in the sizes of the local address tables and the inverse error after identifying the grouping and the verified word. For a group with many hidden controls, building its table may itself cost exponential time.

## Input and scope

The public input consists of signed clauses, target names or a public rule for locating them, and optionally a pin checked at the end. For this comparison the unpinned formula has one satisfying word $w$. Existence of the optimum uses that word. Efficient preparation also charges the cost of obtaining it. On the actual inputs below a direct signed solver already supplies it. A pin contradicting the solution has zero verified success.

Initialize every named bit in the uniform positive state. The first operation preserves the computational word and produces a unit vector depending only on which individual clauses failed. This includes the option of a single complex phase and excludes a free read of the remaining control bits. The second operation is any unitary commuting separately with Pauli $X$ on the target sites. Measure the word and check every original clause. Count any rejection as a failed attempt.

For group $i$ let $`u_i`$ denote its private controls and $`x_i`$ its one target. First consider disjoint groups of clauses. The local report $`Y_i(u_i,x_i)`$ records the complete failure vector within a group. Background rows omit the target. Other rows contain one occurrence of its literal. Controls can overlap arbitrarily **within** a group.

Here is a sufficient extension allowing a connected formula. The full report must determine each local report. Conversely, fixing a separate set of core bits $r$ must make the full report a function of the tuple of local reports. These local reports do not depend on $r$. They must retain the single-target structure below. In particular they may pool background rows in a fixed way independent of the target. For the upper bound condition on the computational value of $r$ in calculating the $X$ probabilities. For the lower bound use phases independent of $r$ and restore the uniform core separately. In using this extension one must check **both** determination conditions. Independent visibility events alone do not give them.

## Reduction to a plane

Suppress $i$. For every control value draw an edge between the two reports $`Y(u,0)`$ and $`Y(u,1)`$ with its probability weight. Keep repetitions and loops. Reports at different background values have no edge between them. At each fixed background the two sets of possible endpoint names intersect in **at most one** name. Any failed target row identifies the target value by its sign. Only the empty list of target failures can be common.

A work assignment attaches a unit vector $`v_j`$ to each report $j$. Use the real inner product on the underlying real space, so that the inner product of complex vectors here means the real part of the Hermitian one. The minus probability is

```math
 q=\frac14\mathbb E_u\|v_{Y(u,0)}-v_{Y(u,1)}\|^2 .
```

Within one background take the common vector as unit axis $a$. If no common name exists choose any unit axis. Write $`v_j=c_j a+r_j`$ with $`r_j\perp a`$. Replace $`v_j`$ by the scalar

```math
 z_j=c_j+i\sigma_j\|r_j\|,
 \qquad \sigma_j\in\{1,-1\}.
```

Take the first sign on the zero side and the second on the one side. The common name becomes one either way. On an edge from $j$ to $k$ the new real dot product is $`c_jc_k-\|r_j\|\|r_k\|`$, no greater than the old one by Cauchy–Schwarz. This handles a common loop too. [Lean](../lean/SignedPhaseProjection.lean) verifies the identity, unit lengths, agreement on the common axis and the edge inequality for arbitrary real inner product spaces.

Write $M$ for the maximum of $q$. The argument gives a scalar maximizer. All values from zero to $M$ are attainable by scaling the principal arguments of its phases continuously from zero to full size. For one target the best choice is therefore $`p=\min(M,1/2)`$. Its verified probability is $`1/2+\sqrt{p(1-p)}`$ by the [sector erasure formula](preparing-a-signed-witness-from-the-failure-pattern-alone.md#which-operation-sees-the-controls). Maximizing just the minus probability could overshoot.

## Joint retained work

For one table let $`a_u,b_u`$ be the two standard basis vectors indexed by its ordered endpoints. Define positive matrices

```math
 K_{\pm}=\tfrac14\mathbb E_u (a_u\pm b_u)(a_u\pm b_u)^T .
```

Their sum is diagonal of trace one. The Gram matrix $G$ of arbitrary real work is positive semidefinite with diagonal entries one, and conversely any such matrix can be realized. Its pairing with $`K_-`$ gives $q$. The identity Gram is strictly feasible. If $M=0$ then $`K_-`$ is positive with zero trace and vanishes. Thus that minus label remains impossible even under arbitrary joint work.

Let $S$ be the set of minus sites, $`P_S`$ its probability, and put $`p_i=\min(M_i,1/2)`$. For nonzero $`M_i`$ choose

```math
 t_i=\sqrt{(1-p_i)/p_i}\ge1,\qquad
 J_i=K_{i,+}+t_i K_{i,-}.
```

For a zero maximum set $`t_i=1`$ and omit that minus label from the sum below. Write $`t_S=\prod_{i\in S}t_i`$. Because the controls are independent, the matrix paired with the **joint** report Gram to give $`\sum_S P_S t_S`$ is $`\bigotimes_i J_i`$. To see this, for fixed controls the Walsh coefficient of each target string uses a product of local signs. Collecting each report gives the tensor product of the local sums or differences divided by two. The outer products average independently. Conditioning on extra core bits merely permits a separate Gram per core value.

The local objective has value $`1+(t_i-1)M_i`$. Grant [Mittal and Szegedy, Theorem 1](https://www.cse.iitk.ac.in/users/rmittal/others/mario.pdf#page=4). The local equality matrices test diagonal entries, so their tensor products impose exactly the joint diagonal constraints. The objectives are positive semidefinite. Strict feasibility and boundedness hold, and a sufficiently large diagonal is strictly dual feasible. Thus even with all joint work the moment is bounded by the product of the local values. Cauchy–Schwarz gives, for $m$ targets,

```math
\begin{aligned}
 2^{-m}\left(\sum_S\sqrt{P_S}\right)^2
 &\le 2^{-m}\left(\sum_S P_S t_S\right)
                   \left(\sum_{S\ \mathrm{possible}}t_S^{-1}\right)\\[0pt]
 &\le \prod_{i=1}^m \left(\tfrac12+\sqrt{p_i(1-p_i)}\right).
\end{aligned}
```

The possible sets in that upper bound range over all subsets of the indices with positive maximum. A site with zero maximum contributes just $1/2$. The product of the scalar choices above, followed by local sector erasures and fixed core preparation, attains the right side. This proves the product formula for a unique verified word.

## Computing phases with explicit local tables

There is a direct approximation algorithm avoiding any assumption about convergence of a numerical semidefinite solver. At fixed background keep the common projection at one and use a real variable $`c_j\in[-1,1]`$ for every other report. If the common name is absent there is no forced projection. The planar edge contributions for nonloops are

```math
 \frac{1-c_jc_k+\sqrt{1-c_j^2}\sqrt{1-c_k^2}}2 .
```

Their weighted sum $F$ is concave. Given two points, stack their phase vectors in orthogonal spaces using square roots of the mixing weights. Use the identically mixed real axes. The resulting projections are the convex combination and the edge payoffs mix linearly. The plane replacement can only increase those payoffs. This proves concavity including the boundary and multiple disconnected backgrounds.

For detail, let $d$ count the free variables and take dyadic $`0\lt\delta\lt1/4`$. Constant objectives can be handled directly. Clip each free variable to $`[-1+\eta,1-\eta]`$ where $`\eta=\delta^2/64`$. Each vector changes by at most $`\sqrt{3\eta}`$ since the squared vertical change is at most $`2\eta`$. This also bounds the change of $F$. On the box the gradient has norm at most $`2/\sqrt\eta`$ by summing absolute derivatives with the edge weights. Compute approximations to within $`\delta/(16d)`$ per coordinate. Only square roots of rationals bounded below by $`\eta`$ and elementary operations are needed.

Take projected ascent steps of size $`h=\delta\eta/128`$ from zero, clipping back into the box. With dyadic gradients on a fixed grid even exact iterates have polynomial bit length. For $`T\ge1024d/(\delta^2\eta)`$ steps the average of the pre-step points has gap to the clipped maximum at most

```math
 \frac{2d}{hT}+\frac{9h}{2\eta}+\frac{\delta}{8}.
```

Indeed, expand squared distances to a clipped optimizer after each step. Clipping never increases that distance. The squared diameter is at most $4d$, the approximate gradient norm at most $`3/\sqrt\eta`$, and its dot product error against any point difference is at most $`\delta/8`$. Sum and apply concavity. Including the clipping loss gives gap less than $`\delta`$ to $M$.

If necessary, bisect on the path scaling the arguments from zero, keeping endpoints on opposite sides of $1/2$. Stop near equality if a sign is uncertain at accuracy $`\delta/4`$. The path is $`\pi`$-Lipschitz in payoff because each phase angle moves at speed at most $`\pi`$. This requires logarithmically many evaluations and gives a minus probability within $`3\delta`$ of $`p_i`$. Square roots, arguments and unit phases to this precision are computable by rational interval arithmetic, for example by bisection in the two half circles with a cosine tolerance quadratic in the requested angular error.

For relative loss $`0\lt\epsilon\lt1`$ choose dyadic $`\delta\le(\epsilon/(64m))^2`$ within a factor two of this bound. A selected minus probability below $`4\delta`$ can be replaced by zero, using the constant phase. With estimates to $`\delta/2`$, every implemented sector then has probability at least $`\delta`$ or is omitted, and each minus probability differs from its goal by at most $`8\delta`$. The difference of the corresponding single-site verified probabilities is at most $`\sqrt{8\delta}`$ because the square root is Hölder of order one half and $`q(1-q)`$ is 1-Lipschitz on the unit interval.

Evaluate and uncompute each reported pattern coherently, controlling the scalar on that pattern alone. For each present label, tabulate the signed sum or difference of the phases on every control address and normalize. Erase the resulting vector by the inverse of a state preparation on those addresses, controlling it in the $X$ basis. Write the required controls and include the relative label sign for the target. Missing sectors admit arbitrary unitary completion. The inverse reverses all the operations. A table of length $D$ permits this at polynomial cost in $D$ and inverse precision. For instance, round each complex component to absolute error $`\epsilon\sqrt\delta/(1024mD)`$ before normalizing. Each nonzero norm is at least $`\sqrt\delta`$. Sum squared rounded weights on the binary address tree, generate each conditional split and then its leaf phase. A zero-weight subtree needs no ratio. All nonzero rounded weights are at least the square of the rounding grid, and the ratios use polynomial bit length.

The remaining synthesis can use [Dawson and Nielsen, Theorem 1](https://arxiv.org/pdf/quant-ph/0505030#page=4), keeping report controls and sector controls exact as in the [previous construction](preparing-a-signed-witness-from-the-failure-pattern-alone.md#cost-and-checks). Use per-operation error at most $`\epsilon/(1024mG)`$ for $G$ local elementary gates with exact conditional controls. Including rounding and telescoping gives less than $`\epsilon/(16m)`$ absolute additional loss per group. Because the construction is a product, the local success floors of $1/2$ for the ideal optima convert these errors to total relative loss below $`\epsilon`$. No division by an exponentially small global probability is needed. The end-to-end cost is polynomial in the explicit local tables, input length and inverse relative error, plus finding the decomposition and the unique verified word. Neither the word nor small tables are promised for arbitrary SAT. Exact synthesis over a specified finite gate set remains separate.

## Signed comparison

The [checker](../experiments/testing_when_scalar_phases_suffice_for_independent_signed_reports.py) builds two connected 52-site, 119-clause prints using the [monitored guards](preparing-a-signed-witness-from-the-failure-pattern-alone.md#connected-clauses-that-separate-the-two-models) with different numbers of positive and opposite private pairs. It recovers the attachments by removing the switch in the co-occurrence graph, testing the six monitor rows and identifying the sole private site outside the link rows. The signed reader finds the original word, certifies the dead trial, and verifies every returned target combination. It is cheaper than this preparation.

Combining the monitor hits by OR gives a local flag independent of the switch. Conversely, given the switch, this OR alone need **not** identify the failed monitor. Include the two guard values in the hidden report by decoding the failed monitor's signed literals. When none failed both guards are fixed. This satisfies both determination conditions. In the hidden branch all link rows are silent and the private controls are independent of the guard values. Hence all three hidden guard choices give identical conditional tables. The numerical calculation merges those three identical optimizations, and the resulting phase uses just the OR.

Let $`a,b`$ count the positive and opposite pairs of controls. There is a second exact calculation of the local optimum. Put $`u=(3/4)^a`$ and $`v=(3/4)^b`$. In the hidden branch, the endpoint reports are independent. Their empty masses are $`u,v`$. Apart from the common unit vector $e$ the two sides have disjoint names. For fixed opposite mean choose all nonempty positive vectors alike, opposite that mean, to minimize the dot product of the two means. The same applies to the opposite side. Thus an optimum has positive mean $`U=u e+(1-u)x`$ with unit $x$. At norm $z$ its dot product with $e$ is $`(z^2+2u-1)/(2u)`$. Choose the other nonempty direction opposite $U$, arbitrarily if $U$ vanishes. The minimum dot and unconditional minus maximum are

```math
\begin{aligned}
 z &= \min(1,\max(|2u-1|,u(1-v)/v)),\\[0pt]
 D_{\min} &= v(z^2+2u-1)/(2u)-(1-v)z,\\[0pt]
 M &= 3(1-D_{\min})/8+(1-uv)/4 .
\end{aligned}
```

Here $z$ minimizes the displayed quadratic on the attainable interval. Disclosure permits opposite phases at every exposure. The independent calculation agrees with numerical coordinate updates and diagonal dual checks on all four tables. No guarantee on the convergence of those updates enters the general algorithm.

| Positive and opposite pairs | Merged reports | Minus maximum | Used minus probability |
|---|---:|---:|---:|
| $`1,0`$ | 7 | $1/4$ | $1/4$ |
| $`1,1`$ | 26 | $25/64$ | $25/64$ |
| $`2,1`$ | 106 | $509/1024$ | $509/1024$ |
| $`2,2`$ | 438 | $2287/4096$ | $1/2$ |

Both signs gave $0.921706444100$ raw verified probability and $0.385444040374$ on the inherited four-bin clock. Its longest branch uses seven attempts or inverses, plus the reflections and verification. Wrong pins always gave zero. Fifty further joint complex work tables on three small report graphs passed the product moment check, including an absent minus label and a group above half.

## Why individual clause names matter

Searches included positive semidefinite product rules, parallel repetition, quantum hedging, antiferromagnetic spin configurations and rank-constrained Max-Cut. A close boundary example comes from [Bhardwaj and Narayanan, preprint version 1, Theorem 4.1](https://arxiv.org/pdf/2610.34324v1#page=6). Their five-cycle with a universal hub has a unique optimal Max-Cut Gram matrix of rank three. This changes the test for an arbitrary label oracle. Use 32 equiprobable control settings, one ordered flip pair for each of its ten edges and the remaining 22 settings constant at the hub. The maximum minus probability is

```math
 \frac{23+4\varphi}{128},\qquad \varphi=(1+\sqrt5)/2 .
```

It is below half. Complex phases have real rank at most two, so compactness and the unique optimum give a strict loss in verified probability for a designated word. The checker evaluates the rank-three assignment and verifies that deleting any single vertex leaves a nonbipartite graph. A connected graph from a signed single target has one background and becomes bipartite after removing at most the empty name. The oracle example therefore lies outside the theorem.

```sh
python3 -B experiments/testing_when_scalar_phases_suffice_for_independent_signed_reports.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/SignedPhaseProjection.lean
```

The four Lean 4.19 declarations used only `propext`, `Classical.choice` and `Quot.sound`. The product, complexity and verification arguments are outside the formalized projection step. The work-register search is settled here only for the stated independent one-target reports. This yields no SAT algorithm for unknown general witnesses or implication from $P=BQP$.
