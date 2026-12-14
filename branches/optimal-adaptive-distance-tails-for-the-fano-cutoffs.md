# Optimal adaptive distance tails for the Fano score cutoffs

In each successive seven-site block choose any ordering of the seven names and any decreasing function of its ordered binary score. The choice can use the full sampling history. For each resulting word let $d$ be its Hamming distance to the local perfect code, taking either all eight words or just its seven nonzero preferred words. For a single complete candidate, reaching that Cartesian product in at most $B$ informed source edits is equivalent to $`\sum d_i\le B`$. The statements below price that event. The probability of individual imperfect microscopic outputs requires the positive-temperature analysis. [Physical edit bound](the-signed-distance-budget-on-the-stitched-fano-source.md)

## Two actions suffice

Over all score prefixes, the only stochastically undominated distance laws, with entries at $0,1,2,3$, are
```math
F=(4,15,12,1)/32,\qquad H=(5,30,26,1)/62 .
```
For either perfect set, the finite checker forms all 357 retained pair multisets, computes the distances of the 128 original words, and compares the cumulative histogram at every cutoff. There are 2,835 prefixes per target. At least one of these two laws has cumulative probabilities at least as large as those of each elementary competitor. Both are attainable; 84 prefixes yield $F$. General decreasing profiles are mixtures of prefixes. In particular the same two controls work for both choices of the perfect set. [Exact enumeration and finite recursion](../experiments/optimal_cutoff_distances_on_fano_blocks.py)

Write $F(z),H(z)$ for the generating polynomials. Their difference is
```math
F(z)-H(z)=(1-z^2)(44-15z)/992.
```
Thus $F$ uniquely maximizes the generating polynomial as a distance distribution for $`0\lt z<1`$. First-order dominance changes with the budget: $H$ has probability $61/62$ of distance at most two, above $31/32$ for $F$. Set $`V_0(j)=\mathbf1_{j\ge0}`$ and recursively
```math
V_{m+1}(j)=\max_{A\in\{F,H\}}\sum_{d=0}^3 A_d V_m(j-d).
```
Monotonicity in the remaining budget and conditioning on the next exposed block prove that $`V_m(B)`$ is the exact optimum over all adaptive proposals. Choosing the maximizing elementary prefix at each remaining budget attains it. The four-block optima at budgets four and five are $303855789/1007681536$ and $71800459/125960192$.

## Sharp tails, including the polynomial factor

Fix $`0\lt b<\mu=21/16`$ and take $`B=\lfloor bm\rfloor`$. Let $`z\in(0,1)`$ be the solution $zF'(z)/F(z)=b$. It exists uniquely because the tilted law has positive variance. Then
```math
V_m(B)=\Theta_b\!\left(m^{-1/2} F(z)^m z^{-B}\right).
```
In particular adaptive orders or profiles do not improve the power of $m$ in this tail. Here is a proof including the possible dependence between actions and earlier draws.

It is enough to analyze deterministic $F,H$ policies on the remaining budget by the exact recursion. Replace the conditional law of each selected $A$ by its tilt $`A_dz^d/A(z)`$. Draw on the same space an independent sequence of reference distances with the tilted $F$ law, copying the reference distance when the chosen action is $F$ and using a fresh tilted draw for $H$. If $K$ of the actions used $H$, the actual sum $S$ and reference sum $`S^*`$ differ by at most $3K$ pointwise. With $`\rho=H(z)/F(z)<1`$, the change of density for the target event is
```math
F(z)^m z^{-B}\,\mathbb E_{\rm tilted}
\left[\rho^K z^{B-S}\mathbf1_{S\le B}\right].
```
Decompose by $K=k$ and $`B-S=j\ge0`$. On that event $`S^*`$ lies in an interval of at most $6k+1$ consecutive integers centered at $B-j$. Each atom of $`S^*`$ has probability at most $`c_b/\sqrt m`$. The expectation is bounded by $`c_b m^{-1/2}\sum_{k,j\ge0}\rho^k z^j(6k+1)`$. The all-$`F`$ policy gives the matching lower bound by retaining just its $`S^*=B`$ term.

For the needed lattice estimates, let $`\phi(t)`$ be the characteristic function of one tilted $F$ distance. Its masses at 0 and 1 are positive, so $`|\phi(t)|<1`$ for $`0<|t|\le\pi`$, and $`|\phi(t)|\le e^{-c_b t^2}`$ near zero. Fourier inversion gives the uniform $`O_b(m^{-1/2})`$ atom bound. At $`B=\lfloor bm\rfloor`$, rescale the same integral by $`t=v/\sqrt m`$. Centering by $b$ leaves a pointwise Gaussian integrand and an integrable Gaussian bound, with exponentially small contribution away from zero. The leading coefficient is the positive $`1/\sqrt{2\pi\mathop{\mathrm{Var}}\nolimits_{z}(F)}`$.

At the central scale, couple un-tilted $F$ draws to the policy in the same way. Write $`S_t^*`$ for their sum. At an $H$ step the independent increments satisfy
```math
\mathbb E[(15/16)^{H-F'}]=44157919/44236800<1,
```
where $F'$ is the same-step reference draw. Other steps leave the difference unchanged. The nonnegative supermartingale $`(15/16)^{S_t-S_t^*}`$ gives $`\Pr(\inf_t(S_t-S_t^*)\le-j)\le(15/16)^j`$. Stopping at a finite horizon proves it directly, then monotone convergence permits all horizons. For the optimal CDF this yields, uniformly in $B$,
```math
0\le V_m(B)-\Pr\{S_m^*\le B\}=O(\log(m+2)/\sqrt m)
```
by taking $j$ a sufficiently large multiple of $`\log(m+2)`$ and using the un-tilted atom bound. Thus throughout the central $`\sqrt m`$ window the best adaptive success probability has the same Gaussian limit as the attainable fixed prefix with law $F$.

## Transfer to the physical cycle

For either choice of target code let $G$ retain just its rows in the actual two-state transfer $M$. The physical probability that all blocks are in the set is $`\mathop{\mathrm{tr}}\nolimits(G^m)/\mathop{\mathrm{tr}}\nolimits(M^m)`$. For at most $R$ complete candidate attempts and arbitrary completion after edits, Cauchy gives the whole-word lower bound
```math
C(P_m,Q)\ge \frac{[\mathop{\mathrm{tr}}\nolimits(G^m)/\mathop{\mathrm{tr}}\nolimits(M^m)]^2}{R V_m(B)} .
```
This formula uses the true stitched weight even if the stitching changes the loss of a word that is perfect within every separate block. The positive transfer enclosures independently evaluate this target rate on both printers. For budgets close to the mean the signed-distance observable detects the rare zero-word effect more sensitively. [Transfer enclosures and signed observable](the-signed-distance-budget-on-the-stitched-fano-source.md)
