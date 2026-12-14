# Sparse physical parity observations with a short feasible word

Let $A$ be a list of truth tables on the edge parities of the connected unsigned 24-copy physical XOR path. Each table has bounded arity $w$, and each free edge shares a table with at most eight other free edges. Allow any original fixed compiler strengths, any private-letter order, and supplied pins on parents or edge parities. For feasible evidence let $h$ be the minimum number of **unpinned** odd edges in a satisfying word. Write $L$ for the printed input length, including the tables.

The full physical conditional has an exact sampler of expected bit cost $`\exp(O_a(h))\mathop{\mathrm{poly}}\nolimits_a(L)`$. Its unnormalized mass, likelihood and compatible complete-atom probabilities have deterministic relative enclosures in $`\exp(O_a(h))\mathop{\mathrm{poly}}\nolimits_a(L,1/\epsilon)`$ bit operations. The constants can depend on the fixed compiler strengths and table arity. The center is computed from the printed observations. In particular the costs are polynomial for $`h=O(\log L)`$, including nonlinear constraints on nonplanar graphs of growing treewidth.

The dependence on $h$ is attained by the particular tilted proposal below. On a connected grid with attached ternary observations, that proposal has full relative second moment $`\exp(\Omega_a(h))`$ and the correction uses $`\exp(\Omega_a(h))`$ draws. This lower bound allows arbitrary computation to generate the exact proposal.

## Finding a center

Start with the supplied edge pins and set all free edges to zero. If a table fails and the current support is a subset of a feasible extension's support, at least one currently zero free bit of the table belongs to the extension. Branch on adding each of those bits. Stop on success or when a depth budget is exhausted. By induction one branch reaches any feasible support within budget. Iterating the budget from zero therefore produces a minimum center $c$ in $`\max(2,w)^{O(h)}\mathop{\mathrm{poly}}\nolimits(L)`$ time. Searching to the number of free bits also decides infeasibility, with exponential worst-case cost on empty evidence. A supplied feasible center gives the same subsequent bounds with its own free weight.

Let $H$ be the free positions where $`c_e=1`$. For an allowed word $z$ put $`J(z)=|\{e\in H:z_e=0\}|`$. Let $`W(\omega)`$ denote the original microscopic weight of a complete configuration and $`z(\omega)`$ its output parities. Define
```math
 P(t)=\sum_{\omega:\, A(z(\omega))}W(\omega)t^{J(z(\omega))}.
```
All sums here respect the supplied pins. $P$ has nonnegative coefficients and degree at most $h$. The target normalizer is $P(1)$.

## Physical counting at small positive fugacity

In the closed homogeneous phase $b$, write $`r_b`$ for the odds of an odd parity on an unsigned 24-copy edge. These odds are positive, at most $`2^{-89}`$, independent of its endpoint values and constant at each fixed strength. Give the empty support its actual fixed-syndrome prefactor at $c$. A marker at an even free edge now flips it to one with rate $`r_b`$. A marker at $`e\in H`$ flips it to zero with rate $`t/r_b`$. In both cases the rate is the exact ratio of the two homogeneous weights, including the factor $t$. [Original closed edge probabilities](observing-the-parity-of-the-physical-xor-outputs.md#summing-the-marked-physical-table)

For maximum free table degree $`\Delta`$ take $`\sigma=1/[16\max(2,\Delta+1)]`$ and, when $`h>0`$, $`u=\min(1,\sigma\min_b r_b)`$. For $`0\lt t\le u`$ each flip rate is at most $`\sigma`$. A physical vertex touches at most two markers and has closed-neighborhood rate at most $`1/64+2\sigma<1/8`$. A marker touches physical sites of total rate at most $`120\lambda+1008a\theta`$, plus at most $`(\Delta+1)\sigma\le1/16`$ on markers including itself. The sum is below $1/8$ at every original strength. When $h=0$ there are only the original small odd rates and we take $u=1$. [Physical degree and rate bounds](overlapping-parity-exclusions-on-the-physical-xor-path.md#adding-odd-edge-parities-to-the-physical-expansion)

Use the fixed-syndrome host of selector changes and opened spacers, join a marker to its own work zone, and join the free sites sharing a table. For a connected occupied component $C$ with marker set $I$ and physical marks $D$, test the tables at $`c\oplus{\bf1}_I`$. Multiply the indicator by the product of its marker rates and the physical marked coefficient at that word, normalized by its own fixed-syndrome empty term. At a table all occupied sites belong to one component, and a table outside the occupied sites sees the feasible center. A mark that reads a flipped edge has joined its marker. The same factorization and component cap as for an all-even center therefore reproduce the coefficient for every canonical configuration. The usual bound on the excess at fixed syndrome can be multiplied by its tilted prefactor and summed over words. The original bit and color conditionals given a complete syndrome retain their physical weights. [Component proof and canonical correction](overlapping-parity-exclusions-on-the-physical-xor-path.md#generating-and-scoring-the-full-configuration)

This gives a deterministic relative interval for $P(t)$ and an exact tilted syndrome draw by the weighted gas algorithms. Below we only call them for $`u/2\le t\le u`$. Rates then have fixed positive lower bounds at each original strength. The high-precision direct-enumeration branch of the count costs $`\exp(O_a(N))\mathop{\mathrm{poly}}\nolimits(L)`$ when the required inverse tolerance is already $`\Omega(2^N)`$, where $N$ is the number of physical selectors. All auxiliary fugacities and all arithmetic can be rational. [Weighted insertion and exact chart draws](physical-xor-tables-with-the-parents-supplied.md#exact-draws-within-one-chart)

## Relative precision and exact full draws at the original weights

For $`h>0`$ evaluate at $`t_j=u/2+uj/(2h)`$ for $`0\le j\le h`$. Use the Lagrange coefficients $`\ell_j`$ at one. Each numerator factor has absolute value at most one and the denominator has magnitude $`(u/(2h))^h j!(h-j)!`$. Consequently
```math
  \Lambda=\sum_j|\ell_j|\le \frac{(4h/u)^h}{h!}\le(4e/u)^h.
```
Take each node interval at relative tolerance $`\epsilon/(4\Lambda)`$ and combine endpoints according to the signs of $`\ell_j`$. Since $`P(t_j)\le P(1)`$, the resulting interval contains $P(1)$ and has absolute width at most $`\epsilon P(1)/4`$. Its lower endpoint is positive and the upper-to-lower ratio is at most $`1+\epsilon`$ for $`0<\epsilon\le1`$. The rational interpolation weights have polynomial bit length in $h$ at fixed strength. The original gas cost is polynomial in inverse tolerance, giving the stated parameter dependence. For degree zero a single call suffices. Dividing by the unobserved mass with its stated pins yields the observation likelihood. For a compatible atom divide its original integer weight by the constrained mass.

An independent identity at one node uses $`P_u(E_S)`$, the unnormalized tilted mass with all center sites in $S$ kept at one. It reads
```math
   u^h P(1)=\sum_{S\subseteq H}(u-1)^{|S|}P_u(E_S).
```
A word with $J$ omissions contributes the factor $`u^J\sum_{S\subseteq H\cap\mathop{\mathrm{supp}}\nolimits(z)}(u-1)^{|S|}=u^h`$. The pins in every term preserve the center.

For exact generation draw the syndrome at $u$ and accept with probability $`u^{h-J(z)}`$. Each accepted word then carries its original mass times the same $u^h$. The mean success probability is $`u^hP(1)/P(u)\ge u^h`$. Complete the accepted syndrome by the exact fixed-word physical sampler, which returns the parents, selectors, gate and reward bits and every color. This accepted full proposal has relative second moment one. For the uncorrected tilted full proposal $`q_u(\omega)=\pi(\omega)u^{J(z(\omega))}P(1)/P(u)`$, where $`\pi`$ is the original conditional, the likelihood ratio is bounded by $`u^{-h}`$. [Fixed-syndrome physical completion](observing-the-parity-of-the-physical-xor-outputs.md)

## An extensive minimum incurs exponential tilted-proposal cost

Use one path edge parity for each vertex of a square grid and of a $`K_{3,3}`$ joined to one grid corner by a bridge. On each graph edge forbid adjacent ones. At any $h$ distinct grid sites $`x_i`$ attach two private parity coordinates $`v_i,w_i`$. Regardless of $`x_i`$, their table accepts $01$ and $10$, and it also accepts $11$ exactly when $`x_i=0`$. Every feasible word uses at least one odd private coordinate per pair. Taking exactly one in each pair and all core bits zero attains weight $h$. Every minimum center has this form. The observation graph is connected, contains the grid and $`K_{3,3}`$, and has maximum degree at most six. The ternary tables genuinely depend on all three inputs and include the nonlinear binary OR at $`x_i=0`$. The physical path can place these coordinates in any order.

Freeze the physical exterior of the individual output bits of the $h$ private pairs. It fixes all $`x_i`$. The raw output bits on different edges are independent at this exterior before the observations. Each parity value has probability at least
```math
 \beta=\tfrac12\left[1-\left(\frac{B-1}{B+1}\right)^{24}\right]\gt 0,\qquad
 B=(342/341)^{9a}.
```
After applying the ternary tables the different pairs remain conditionally independent. In each, the opposite singleton orientations both remain allowed and had unconditioned probability at least $`\delta=\beta^2`$. Thus the probability $`p_i`$ that its center site is omitted in the original conditional lies in $`[\delta,1-\delta]`$ at every positive exterior. [Literal exterior odds](conditioning-the-physical-xor-path-on-coupled-parities.md#the-conditional-output-law)

In one pair the conditional relative second moment against the tilted law is
```math
   (1-p_i+p_i u)(1-p_i+p_i/u)
     =1+p_i(1-p_i)(1-u)^2/u.
```
The conditional moments multiply. Summing over exteriors with weights $`\pi(E)^2/q_u(E)`$, whose sum is at least one, gives the full bound
```math
   C(\pi\Vert q_u)\ge[1+\delta(1-\delta)(1-u)^2/u]^h.
```
Also $`P(u)/P(1)=\mathbb E_{\pi}[u^J]\ge[u+(1-u)\delta]^h`$ by conditional independence. The exact correction accepts with probability at most $`[u/(u+(1-u)\delta)]^h`$. Taking $h$ proportional to the number of grid sites gives exponential costs in the path length at each original fixed strength. These bounds concern the specified tilt and correction. The hard two-round SAT construction has its own extensive minimum, already proportional to the number of encoded clauses on either promise. [Two-round weight identity and open first-bit inference](two-rounds-of-observations-on-the-physical-xor-path.md)

## Reproduction

Run `python3 -B experiments/check_short_support_physical_parity_tables.py`. It checks 1,008 bounded center searches against exhaustive minima, 192 polynomial enclosures, 96 independent pinned reconstructions, and 36 exterior mixtures for the moment and rejection bounds. Four connected nonplanar cases have $(k,h)$ equal to $(12,1),(23,4),(34,6),(58,8)$. The printed six-edge layout has 10,112 host sites and twelve exact centered reference ratios. On a dispersed three-edge miniature, 80 component products, four physical mass or likelihood enclosures and sixteen atom scores agree with literal native contractions. Two draws return every original bit and color. The nonlinear OR control uses a supplied nonminimum center to keep both free flip rates inside the established gas regime at the miniature's warm strength. The original-strength bound uses the minimum center. [Implementation](../experiments/short_support_physical_parity_tables.py) · [Independent controls](../experiments/check_short_support_physical_parity_tables.py)
