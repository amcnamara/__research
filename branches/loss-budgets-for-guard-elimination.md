# Sharp local loss budgets for guard elimination

The [free-pole test](greedy-affine-elimination-of-native-guards.md) preserves the remaining data while paying zero gated violations. On the native linear verifier there is a sharp price for eliminating **any** one guard in this way. The price in gated violations is a binary code covering radius. When reverse reconstruction fixes every future right-site bit, the raw price has a direct expression in terms of shared endpoints. Both yield order algorithms and physical assignments, including on cores where no zero-price removal is possible.

## Gated price

Write $V$ for the binary span of all potential surviving right-edge rows. For the guard being removed, let $`H_b`$ have the $`d_b`$ matching rows of pole $b$, with signed targets $`s_b`$. At any later right word $y$, the freedom preserving those future parity evaluations is $`y+V^\perp`$. The minimum number of violations required on choosing pole $b$ is
```math
         \mathrm{dist}(H_b y+s_b,L_b),\qquad L_b=H_b(V^\perp).
```
The code $`L_b`$ is the cut space on the $`d_b`$ pole edges after contracting each future right component. Component flips are its vertex variables. A loop has a zero coordinate in every cut. Define its covering radius $`r_b=\max_t\mathrm{dist}(t,L_b)`$, zero on an empty pole. Maximize over all parity evaluations induced by a right word, allowing the choice of pole after seeing the data. The exact worst-case number of gate violations is
```math
                             r_g=\min(r_0,r_1).
```
Each distance depends only on its coset modulo $`L_b`$. The two cosets can be prescribed independently, since all right endpoints at the guard are disjoint, so the joint row map $`(H_0,H_1)`$ is surjective before quotienting. The signs only translate the cosets. This proves the lower bound as well as the upper bound. A restricted set of residual solutions can expose fewer cosets. Compute the radii by enumerating the at most $`2^{d_b}`$ binary syndromes/words on a pole and its cut code, polynomial at fixed native occurrence. Equivalently, from a parity-check matrix for $`L_b`$, breadth-first search in its quotient by single-coordinate flips computes every minimum distance in $`O(d_b 2^{d_b-\dim L_b})`$ operations after binary preprocessing. Reverse elimination uses the nearest coset word and solves for the corresponding right component flips.

## Raw price

To preserve *raw* future information, fix the right sites used by any remaining guard. Each pair of the removed guard with an unfixed endpoint can be completed with zero raw violations for either left setting: an active pair needs equal signed literals, while an inactive pair needs at least one false literal. These completions are independent because the pairs form a matching. Let $`h_g`$ be the number of pairs having both endpoints still in use. On each fully fixed pair, unequal right literals cost one rejected clause when active and zero when inactive. Two true literals cost one when inactive and zero when active. Two false literals always cost zero. Accordingly its two pole costs can be $(1,0),(0,1)$ or $(0,0)$, in the appropriate left-bit order, and these choices are jointly attainable across the $`h_g`$ pairs. The exact minimax raw cost in rejected clauses is
```math
                                b_g=\lfloor h_g/2\rfloor .
```
The smaller pole cost is at most half the number of fully fixed pairs since each pair charges at most one pole. Assign opposite charges on two groups of sizes differing by at most one to attain the bound. The matching makes these assignments simultaneous. A guard with one fully shared right pair can be removed at zero raw cost even when that pair's values are fixed adversarially. This calculation uses the three grouped native clauses representing Not-2. The raw denominator is $3M$ for $M$ blocks.

## Orders, bounds and comparison with the NO threshold

Both prices decrease or stay fixed when more guards have already been eliminated: fewer surviving rows enlarge $`V^\perp`$, and fewer surviving sites decrease $`h_g`$. Given nonnegative per-guard ceilings, repeatedly remove **any** guard whose price meets its own ceiling. This reaches the same maximal set in any tie order. Indeed any removal possible in one sequence is still possible after removing a superset of its predecessors. Thus one can find a full order respecting the ceilings or certify that none exists. Varying a common ceiling (or a common additive allowance above prescribed ceilings) finds a minimax order for those prices. Optimality here concerns the largest local price; minimizing the sum of all order-dependent prices is a different optimization.

Leave a residual set $C$ with $`M_C`$ blocks and reconstruct in reverse. Native conditional expectation on independent fair core bits attains at most $`M_C/4`$ gated failures or $`3M_C/8`$ rejected raw clauses. The two procedures preserve their respective kinds of future data. Their proved total counts are, separately,
```math
 \#\text{gated failures}\le M_C/4+\sum_{g\notin C}r_g,\qquad
 \#\text{rejected clauses}\le 3M_C/8+\sum_{g\notin C}b_g .
```
Any better known core word can replace its corresponding starting bound. For $`d_g`$ incident blocks per guard and tolerance $`\alpha`$, either of the following strict conditions gives a word below the original raw NO threshold:
```math
 \sum_{g\notin C}(d_g/4-r_g)>10\alpha M,qquad
 \sum_{g\notin C}(3d_g/8-b_g)>3\alpha M .
```
Use the gated-to-raw transfer for the first inequality; the second already counts the original clauses. The core assignment and the reverse extensions are polynomial-time operations. For example impose $`r_g\le\lfloor(1/4-\beta)d_g\rfloor`$ with fixed $`\beta>0`$ and compute the maximal removable set. This gives a certified gated gain of at least $`\beta`$ per removed block. The local price is sharp for an arbitrary specified future interface; a jointly optimized right word can cost less.

For a finite separation from zero-cost removal, put each guard once on each of two simple cycles of right edges on disjoint site sets, one occurrence per pole, and give it two further private edges at each pole. At the initial cut the cycle edge of each pole is a loop after contracting all other guards, and the new private edges are independent. Both local covering radii are one, so the zero-gated-price algorithm cannot start. Every guard has six blocks. The ceiling of one removes every guard and guarantees $`u\le1/6`$ for every signing. This is a graph example of the price rule; an arbitrary signing need not satisfy the stronger all-word tracking promises of the native SAT reduction.

The finite checker compares 1,536 minimax prices against direct enumeration, reconstructs words in 576 orders, and verifies 176 forest signing/interface cases. Eight private triangles on the eight forbidden guard patterns give an exact cyclic control with gated minima zero or one under two right signings. [Checker](../experiments/loss_budgets_for_guard_elimination.py) · [Native loss transfer](switching-expander-covers-for-sat.md)

## Limits imposed by the number of sites

These order certificates admit bounds on the original support. In the raw calculation, each removed pair not counted in $`h_g`$ has at least one right site occurring for the last time. Since the pairs of a guard are disjoint, all such charges use different sites across the entire order. Thus if $`M_P`$ blocks were removed,
```math
     \sum_{g\notin C}(3d_g/8-b_g)\le (n_R+n_L)/2-M_P/8.
```
Indeed $`b_g\ge(h_g-1)/2`$, and the sum of $`d_g-h_g`$ charges at most $`n_R`$ distinct sites. The number of removed guards is at most $`n_L`$. Here $`n_R,n_L`$ count used right and left sites. A small site-to-block ratio limits the improvement even when the actual signing was used to select the order.

For gate costs write $`k_g`$ for the rank of the removed guard's entire right-edge set modulo all future rows. These rank drops sum to at most $`n_R`$. A pole code $`L_b`$ has dimension at most $`k_g`$. A uniformly random target on $`d_b`$ coordinates has probability at most $`2^{k_g}\exp(-2t^2/d_b)`$ of lying within $`d_b/2-t`$ of any codeword. Hence $`r_b\ge d_b/2-\sqrt{d_b k_g\ln2/2}`$ (take a limit from strict bounds; $`d_b=0`$ is immediate). With $`B=\sum_g|d_{g0}-d_{g1}|`$, Cauchy–Schwarz gives the simultaneous bound
```math
               \sum_{g\notin C}(d_g/4-r_g)
                  \le B/4+\sqrt{M n_R\ln 2/2}.
```
At zero-price steps there is the sharper elementary $`M_P\le B+2n_R`$, since some full pole of size at least $`(d_g-|d_{g0}-d_{g1}|)/2`$ contributes independent rows modulo the future. Native tracking gives $`B\le24\alpha M`$ by averaging the all-word lower-order identity over independent fair right bits and choosing left bits aligned with each polarity imbalance. For example, if $`n_R/M<32\alpha^2/\ln2`$, the displayed bound prevents even the graded single-guard gate criterion from crossing $`10\alpha M`$ in **any** order. An instance-specific better core word or a lower cost on the actually encountered interface can still succeed.

## Why grouped forest prices also lose the relevant signs

Consider a more expensive relaxation: remove a whole batch of guards, compute its **exact** minimax gated price (the maximum over future parity evaluations of the best local right extension and left settings), then charge that number. If the graph of *all possible* right edges in the batch is a forest, the price is independent of the signed right targets. Given two target signings, a single vertex flip pattern changes the first to the second throughout that forest. This bijection permutes the set of future parity evaluations and preserves each batch cost under the corresponding target change. It fixes the activation literals. Thus even a batch chosen after seeing every sign has the same price when evaluated on an adversarial re-signing of that very support with its left activation signs retained.

One hard re-signing suffices simultaneously for every order and every forest batch partition. Choose independent fair right equality targets. For a fixed complete word the $K$ active edges have independent fair violations, where $`K\ge(M-B)/2`$. Using $`K\le M`$, Hoeffding and a union bound over the $`2^{n_L+n_R}`$ words give a signing with every gated failure count at least
```math
              (M-B)/4-\sqrt{M(n_L+n_R+1)\ln2/2}.
```
For any proposed forest peeling sequence add its worst-interface prices to a residual bound that is valid for all right signings and depends only on the support and left polarities (the fair baseline is one example). This quantity upper bounds the optimum even for the hard re-signing. It cannot be smaller than the displayed floor, regardless of how that sequence was chosen on the actual YES. The adversarial signing is an analytic witness; it need not be an output of the annotated reduction or satisfy its tracking promise. The charging argument and its sign invariance hold without tracking.

On a source with $`B\le24\alpha M`$ and $`(n_L+n_R+1)/M<32\alpha^2/\ln2`$, the floor exceeds $`(1/4-10\alpha)M`$. Thus this entire class of certificates cannot cross the native gate threshold even on satisfiable outputs. The [equal-size high-girth lift](high-girth-near-parity-gap.md#growing-girth) allows an arbitrarily small fixed site-to-block ratio by duplicating base occurrences before the final lift; apply it to the [grouped Not-2 blocks](high-girth-near-parity-moments.md). On a block-site incidence graph of girth $G$, any right cycle uses at least $G/2$ blocks. In particular any batch with fewer than $G/2$ blocks is covered by this limitation. Larger batches forming a forest are covered too. Exploiting a signed cycle inside a batch, scoring the actual interface in place of its worst case, or using a genuinely sign-dependent residual solver are possible ways past this bound.
