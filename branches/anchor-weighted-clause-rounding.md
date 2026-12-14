# A linear flatness gap for pure clause states

On the [Peres clause subspace](pure-states-in-clause-subspaces.md), let $`\delta`$ be the total variation distance between the computational-basis distribution of a normalized pure state in the subspace and the uniform law on its $N=480m$ coordinates. A deterministic decoder finds a word violating at most $`4800\delta m`$ of the $m$ raw clauses. If every word violates a fraction $`\gamma`$, then $`\delta\ge\gamma/4800`$. Every YES still has an exactly flat real sign state, and every input still has an explicitly constructible rank-at-most-two mixed state with exactly uniform probabilities. The linear dependence comes from giving less weight to rounding directions that nearly bisect the common origin phase.

## One rounding direction for all occurrences

First take arbitrary unit complex phases for the variable names, with the two marks antipodal. Rotate the origin phase to $1$. Draw a direction $`\theta\in[-\pi/2,\pi/2]`$ with density $`\cos(\theta)/2`$. Set a bit to one when its phase has negative projection on the direction. Negating a phase complements its bit, apart from probability-zero ties.

For a phase $z$, the probability of a one is $`u=(1-\mathop{\mathrm{Re}}\nolimits z)/2`$. In the uniform coordinate $`T=(1+\sin\theta)/2`$, its event is the initial interval of length $u$ for $`\mathop{\mathrm{Im}}\nolimits z\ge0`$, or the final interval of that length otherwise. For two phases $z,w$ with event lengths $u,v$, put
```math
 d=\mathop{\mathrm{Re}}\nolimits\big((1-z)\overline{(1-w)}\big)/4
   =uv\ \pm\sqrt{uv(1-u)(1-v)}.
```
Their overlap has probability at most $`2\max(d,0)`$. For intervals at the same end take $`u\le v`$. The plus expression is at least $u$ because $`v(1-u)\ge u(1-v)`$. For opposite ends the overlap is zero unless $`u+v>1`$. In that case the minus expression is $`(u+v-1)/(1+\sqrt{(1-u)(1-v)/(uv)})`$, at least half the overlap. This also gives the endpoint cases by continuity.

Write a gate $a+b=c$ as an exact-one test on the three phases $`z_1=z_a,z_2=z_b,z_3=-z_c`$. Write $`e=z_1+z_2+z_3-1`$. For each pair $i,j$ with remaining index $k$,
```math
 8d_{ij}=|z_i+z_j-1|^2-1=|e|^2-2\mathop{\mathrm{Re}}\nolimits(e\bar z_k).
```
If $`|e|\le1`$, each pair overlap thus has probability at most $`3|e|/4`$. If $J$ is the number of ones, $`\mathbb E J=1-\mathop{\mathrm{Re}}\nolimits(e)/2`$. On $J=0,1,2,3$ the pointwise inequality $`\mathbf1[J\ne1]\le 1-J+2\binom J2`$ holds. It follows that $`\Pr[J\ne1]\le5|e|`$, also for $`|e|>1`$ by the probability bound of one.

For a near-tangent check take $`z_a,z_b=e^{\pm i\alpha}`$, $`z_c=1`$, and $`0<\alpha<\pi/2`$. The two small error intervals are disjoint. A uniform diameter fails with probability $`2\alpha/\pi`$; the anchor-weighted one fails with probability $`1-\cos\alpha=|e|/2`$. Linear order is sharp for this local estimate.

## From radial errors to old clauses

Scale the input pure vector by $`\sqrt N`$, obtaining $v$. Assign phases $`z_i=v_i/|v_i|`$ on nonzero entries and choose phases consistently on equal zero copies, with opposite phases on the two marks if both vanish. For each gate, the exact linear row on $v$ gives $`|e|\le\sum_{i\text{ in gate}}||v_i|-1|`$ after rotating the origin phase. Every one of the $N$ occurrence coordinates belongs to exactly one four-entry gate, including repeated uses of the marks. Therefore
```math
 \sum_{\rm gates}|e|\le\sum_i ||v_i|-1|
       \le\sum_i\big||v_i|^2-1\big|=2N\delta .
```
The expected number of failed gates is at most $`10N\delta=4800m\delta`$. Every violated raw clause forces a failed gate in its own private block by the explicit flag relations and Peres uncolorability. Inspect the intervals between the at most $2N$ phase sign changes to select the best decoded raw word. For $`4800m\delta<1`$ this even recovers an exact satisfying assignment without a gap promise. For a fixed gap it suffices that an efficiently prepared YES state have $`\delta\le\gamma/9600`$, leaving slack for tomography, projection and rounding as in the original construction. A verified word below the NO threshold decides the gap reduction.

Two equivalent search directions gain quantitative tests. On gap-NO the maximum of $`\|\Pi_S z\|_2/\sqrt N`$ over unit-modulus words is at most $`\sqrt{1-(\gamma/4800)^2}`$, by the fidelity bound and the subspace duality in the original proof. For any supplied real unit-vector frame satisfying the rows, project its vectors onto a best two-dimensional plane. Write $`\rho`$ for the fraction of total squared length lost, computable from the top two eigenvalues of the frame covariance. The compressed planar vectors still satisfy the rows, and their radial deficits sum to at most $`N\rho`$, since $`1-r\le1-r^2`$ on $`[0,1]`$. The same proof gives a word with at most $`2400\rho m`$ failed clauses. This tests a candidate frame without access to a witness. Constructing frames with sufficiently low tail, or sufficiently flat pure states, on every YES remains open.

The [finite tests](../experiments/anchor_weighted_clause_rounding.py) integrate the weighted sign events exactly for rational phases, test the near-tangent family, and round actual projected Peres gates for a violated raw clause.
