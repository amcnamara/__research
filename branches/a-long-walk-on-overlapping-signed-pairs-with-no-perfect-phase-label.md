# A long walk on overlapping signed pairs with no perfect phase label

[When the phase sites meet the retained equations](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md), a product of whole-star parity phases cannot supply a verified witness through a single near-linear power on typical signed lifts. The cycle's pair phase breaks that argument.

**One linear power passes the native verifier with probability tending to one half.** On a connected family, the unphased or dephased walk has exponentially small passage at every clock length. All walk tests start with the hot state. The extra operation computes a phase from overlapping literal pairs in the received clauses. An odd sign around the cycle makes at least one pair failure compulsory. The quantum test keeps every work outcome and typically returns a linear number of pair failures, including on its passing branch.

At the one fixed temperature, any ordinary sequence of hold and conditional redraw steps is stationary. Exponentially small passage along all polynomially many ordinary prefixes transfers by the polynomial price for [short coherent blocks](when-a-fresh-quantum-walk-step-selects-a-classical-sat-word.md) with logarithmic coherent excess. The cycle admits both an exact polynomial classical contraction of the quantum distribution and a cheaper classical zero-loss assignment. The thinning and numbered cost are the original ones. The scopes repeat, the degree is irregular and the system falls outside the genuine random socket ensemble.

## The signed input

For $`n\ge2`$ use $`d=58n`$ exterior sites in a cycle, $n$ groups of 60 additional sites and one hub. The total is $`N=118n+1`$. Split the alternate edges of the cycle into two matchings. In each matching take consecutive groups of 29 edges, giving $`2n`$ groups called frames. Each edge occurs in one frame. Write
```math
 F(x)=\sum_{i=0}^{d-1}(x_i\oplus x_{i+1}\oplus g_i), \qquad
 \bigoplus_i g_i=1.
```
Indices wrap around. The edge bit is one when the two exterior literals have **equal** truth values. In the generator all signs $`g_i`$ are zero except one. Site sign switches preserve the odd total. The phase costs one unit per failed opposition. Counting clauses unsatisfied by a fixed pivot would give a different observable.

In each frame use 64 stars with the [usual two banks](sat-loss-at-five-row-private-junctions.md). Put 15 data edges on one side and 14 on the other, with one hub pair completing the second side. The other endpoint of the hub pair is one additional site, different for each frame. Assign the two frames at position $j$ to the first two sites in additional group $j$. Use seeds $`(b,a)\in\mathbb F_2\times\mathbb F_2^5`$. The first literal sign on data edge number $i$ within a frame uses bit $`b+a\cdot i`$ for $`0\le i<29`$. The other sign realizes the required $g$. Use outputs 29 and 30 of the same rule as the two hub-pair signs. Thus every two distinct outputs are independent fair bits over the 64 seeds. Each additional group supplies six stars of its own with opposite signs on every pair, in three complementary copies. The two outer endpoints of the hub pairs are distinct within each additional group. The generator has $`P=134n`$ pivots overall. Every site is sign balanced.

After [recovery from the numbered input](../experiments/recovering_signed_five_row_paths.py), pivots are the unique degree-30 variables in their rows. The hub is the only exterior of degree above 128. Pairs avoiding it with multiplicity 64 give the cycle and their relative signs give $g$. Multiplicity six identifies the remaining paired sites. The [received implementation](../experiments/verified_outputs_of_a_long_scan_on_overlapping_prism_pairs.py) at `3dc59298a` uses neither slot order nor the names of the original groups to compute the phase.

### Actual thinning and state preparation

Choose $`\lceil26N/25\rceil`$ stars uniformly without replacement. Delete selected stars meeting a site of selected degree above 128. The hub's selected degree is at least $`\lceil26N/25\rceil-6n>128`$. Every other site's total degree is at most 128. Exactly the selected additional stars survive. Their number is linear except with exponentially small probability by hypergeometric concentration. Keep their [received signs](observation-noise-moves-the-full-named-sat-witness-transition.md) including the independent error probability $`1/1025`$. All the following bounds hold for every draw and sign pattern.

Use weight $w$ at cell 2777 both for the state and the kernel. The actual positive square-root amplitudes factor into a uniform state on the hub and cycle and independent positive states on the additional groups. If the two possible parities incur $`l_0,l_1`$ errors in one group, load its parity with probabilities proportional to $`w^{l_0},w^{l_1}`$, then use 59 fair bits and solve for the last bit reversibly. Uncompute the parity register. Empty groups are uniform. These instructions prepare the state without knowing any satisfying word.

Let $B$ redraw one uniformly chosen exterior bit from its Gibbs conditional. Put $`K=(I+B)/2`$, let $T$ load its row in square-root amplitudes, and $S$ swap the arc endpoints. Use precisely $`U=S(2TT^\dagger-I)`$. The computation is

1. Apply $`e^{i\pi F/4}`$ to the hot state by testing the received pairs, phasing and uncomputing the tests.
2. Load by $T$, apply $`U^t`$ and discard the work.
3. Measure all site bits. Optimize the pivots, complete the private variables and test the actual printed word.

The power uses
```math
 \theta(k)=\arccos(1-k/(2N)),\qquad
 t=\mathrm{round}\!\left(\tfrac{\pi N}{2}\sin\theta(d/4)\right).
```
Rounding to within one suffices. The public phase takes linear many two-site tests after the polynomial-time inverse. The power takes linear many controlled row reflections and swaps. Row loads can compute all $`N+1`$ probabilities as in the [fixed scan](what-a-fixed-site-walk-can-read-on-a-signed-sat-restriction.md#the-symmetry-of-the-complete-experiment). Approximate the full initialization and each subsequent operation to norm error $`O(N^{-3})`$ for $`O(N^{-2})`$ error in the final event, by telescoping. More generally use polynomially many precision bits for exponentially small implementation error in the direct comparison. Parsing, arithmetic, and final checks are polynomial on either promise. A cap on parsing and rejection of malformed instances is harmless. A constant number of independent attempts suffices for constant success on the large members of this family. Any other input still requires actual verified success.

## Why the work gives two rotations

Grant [Moore and Russell, Theorem 1](https://arxiv.org/pdf/quant-ph/0104137v1#page=4) on instantaneous mixing from a cube vertex and [Apers and Sarlette, Proposition 1](https://arxiv.org/pdf/1804.02321v2#page=6) on the projected walk. Here the initial phase has overlapping edges, and we need all arcs, including failure to return to the loaded subspace.

Use the orthonormal site functions $`\chi_A`$ on cycle bits relative to the positive Gibbs vector, for all $`A\subseteq[d]`$. Their eigenvalues under $K$ are $`\lambda_A=1-|A|/(2N)`$. Denote the loaded vector by $`e_A`$, and define
```math
 r_A=\frac{Se_A-\lambda_A e_A}{\sin\theta(|A|)},\qquad
 U^t e_A=\cos(t\theta(|A|))e_A+\sin(t\theta(|A|))r_A .
```
For the empty set just retain $`e_A`$. These identities follow by reflection and $`T^\dagger S T`$ being the symmetric discriminant. More explicitly, relative to the stationary arc amplitude, $`e_A`$ has value $`\chi_A(x)`$ and $`Se_A`$ has value $`\chi_A(y)`$. For a cycle bit the probability of flipping it is exactly $`1/(4N)`$. All other moves leave the cycle bits unchanged. Thus the site law on the additional groups and hub still factors out in their original probabilities, including when some additional equations are reversed.

Take a measured site character $`\chi_D(x)`$ on at most a constant number of cycle sites. Only $`A'=A\triangle D`$ contributes to its matrix element against $A$. The loaded-to-residual and residual-to-loaded terms vanish by conditional expectation. The residual overlap with the character inserted is
```math
 R=\frac{1-|D|/(2N)-\lambda_A\lambda_{A'}}
          {\sin\theta(|A|)\sin\theta(|A'|)}.
```
This follows by taking the product of the two centered flip signs. When $`|A|=d/4+O(d^{2/3})`$, both denominators stay bounded away from zero, $`R=1+O(1/N)`$. The full scalar multiplier for this pair of Fourier coefficients is therefore
```math
 \begin{aligned}
 &\cos(t\theta(|A|))\cos(t\theta(|A'|))
       +R\sin(t\theta(|A|))\sin(t\theta(|A'|))\\[0pt]
 &\hspace{8mm}=\cos\!\left(\tfrac\pi4(|A|-|A'|)\right)+o(1).
 \end{aligned}
```
Indeed $`t\theta'(d/4)=\pi/4+O(1/N)`$ and $`\theta''=O(N^{-2})`$ in that window. Only the angle **difference** enters. Linearizing each angle separately on a typical Fourier support would incur a nonvanishing error.

To see the window, measuring the phased uniform state in the character basis gives mean weight $`d/4`$. At each site the expectation of $`X_i`$ is $`\cos^2(\pi/4)=1/2`$, by comparing the phases before and after one flip and averaging its two neighbors. The variance of the weight is $`O(d)`$ because the conjugated observables have disjoint supports at distance greater than two. Chebyshev bounds the discarded squared coefficients by $`O(d^{-1/3})`$. Products with translated coefficients have vanishing total error by Cauchy–Schwarz. For the omitted weight pairs use the norm bound one on each original and comparison character matrix element. All bounds are uniform over sets $D$ of bounded size.

Consequently the expectation of every such character agrees up to $`o(1)`$ with an equal mixture of the two rotations
```math
 \exp\!\left(\pm i\tfrac{\pi}{8}\sum_i X_i\right)
 e^{i\pi F/4}|+\rangle^{\otimes d}.
```
In particular this holds for any bounded-size joint test and normalized averages of them. This local conclusion does not assert convergence of the full word in total variation.

### From local tests to a threshold

Grant the [ring calculation of Farhi, Goldstone and Gutmann](https://arxiv.org/pdf/1411.4028v1#page=7) and [Wang et al., Corollary 1, equation 15](https://arxiv.org/pdf/1706.02998v2#page=4) for one phase and a transverse rotation. On every two-neighborhood we can switch signs to read $F$ as the cut count there. The odd obstruction only occurs around the entire cycle. The two conditional means of an edge failure are $`(1\pm\sin(\pi/4)\cos(\pi/4))/2`$, hence $`1/4`$ and $`3/4`$. Well-separated tests in either rotation are independent by the disjoint supports after conjugating them back to the product input.

Write $`Y=F/d`$. The two rotations concentrate by bounded dependence. The actual walk therefore has
```math
 {\mathbb E}[(Y-1/4)^2(Y-3/4)^2]=o(1)
```
by expanding into tests on at most eight sites. Flipping alternate cycle bits sends $F$ to $`d-F`$. It commutes with the walk up to the corresponding permutation of arcs, and changes the initial phase to its conjugate times a constant. Since the walk matrices are real, the distribution is symmetric **exactly**. Thus the events $`Y\le1/3`$ and $`Y\ge2/3`$ each have probability tending to $`1/2`$.

For a frame let $`L_+,L_-`$ be its counts of failed data edges in the two banks. Use $`L=L_++L_-`$, $`\Delta=L_+-L_-`$ and $`J=\sum_{\rm frames}\Delta^2`$. Under each rotation $`|{\mathbb E}\Delta|\le1`$. Of the other data edges in the frame only the two nearest can have overlapping supports with a given edge after conjugation. Therefore
```math
 {\mathbb E}\Delta^2\le 1+3\cdot29/4<23.
```
The frame averages concentrate by bounded dependence, and the two means are below 23. More explicitly, the squared deviation of $`J/(2n)`$ from the corresponding mean tends to zero within each rotation. Apply the same fourth-degree polynomial argument to the two means, now expanding into tests on at most 16 sites. It follows that $`J\le48n`$ with probability tending to one in the actual walk.

Let $C$ be the optimized native loss. Over the 64 sign settings the counts $`a,b`$ of vulnerable data rows in the two banks satisfy
```math
 \sum (a+b)=32L,\qquad \sum(a-b)^2=16(L+\Delta^2).
```
This uses the pairwise independence above. The hub pair is vulnerable on 16 of these settings for every assignment. Upper-bound the optimized cost by half the total vulnerable count. For the lower bound omit the hub pair and use
```math
 \min(a,b)\ge (a+b)/2-1-(a-b)^2/16 .
```
The two stars of any complementary pair on the additional sites cost together at most 15 since the sum of their vulnerable counts is at most 30. Summing the frame and group inequalities gives
```math
 15 F-128n-J\ \le\ C\ \le\ 16 F+61n .
```
Thus the low band passes the strict $`45P/16`$ test. The high band fails it whenever $`J\le48n`$. Complementing all exterior bits permutes sign mates and cannot rescue that band. This proves the claimed half limit without a clean-work postselection.

### Dephasing and the cheaper classical choice

Stop before the walk and the cycle is fair. Omit the phase and the state is stationary. Dephasing the site input leaves a law invariant under all cycle and hub translations and every additional group translation of even parity. This remains true at every clock by the [scan symmetry](what-a-fixed-site-walk-can-read-on-a-signed-sat-restriction.md). Condition on the hub and all additional parities. The bits are uniform subject to those conditions. In each main star 59 independent fair bits remain, and the hub literal is balanced across its 64 copies. Hence the average expected cost exceeds 2.8171, as does every additional star even at fixed parity by the [bank count](../experiments/shared_ports_and_flat_native_prices_after_fixed_walks.py). The margin over $`45/16`$ is fixed. Conditional on the hub and those parities, changing one independent group of cycle and additional bits affects boundedly many frames. Bounded differences gives passage $`\exp[-\Omega(n)]`$. Any polynomial number of direct ordinary scan checks has the same obstruction at this weight.

On the identical received rows, a graph traversal already finds zero loss. Pick one data edge that occurs on the hub side at all its pivots, then propagate every other opposition along the remaining path. The single failure is in the same bank as the only other possible vulnerable row in each affected star. On additional sites simply oppose every pair. This also explains why counting full edges conditionally on a known answer would misstate the input cost.

## Finite controls and classical cost

The [exact transfer](../experiments/long_heat_bath_power_on_a_frustrated_signed_cycle.py) at `ab235c570` checks the first two frames per matching without a limiting approximation. For edge $i$, the constant and parity coefficients of its phase are
```math
 w_i(0)=(1+\zeta)/2,\qquad w_i(1)=(-1)^{g_i}(1-\zeta)/2,\qquad
 \zeta=e^{i\pi/4}.
```
An edge selection $a$ contributes $`\prod_i w_i(a_i)`$ on site support $`\partial a`$ with $`(\partial a)_i=a_{i-1}\oplus a_i`$. For a product of two distinct signed edge characters let $j$ mark the two edges. The contributing bra edge sets are $`a\oplus j`$ and its complement, since the boundary map on the cycle has precisely two preimages on its image. The edge signs from the observable cancel all sign factors in the first case and leave minus one in the second. A cyclic transfer sums simultaneously over all such $j$. Keep the two boundary weights $`k,h`$ and their site Hamming distance $m$.

In the arc basis $`T,ST`$ compute $`A_k,B_k`$ by starting at $`(1,0)`$ and iterating
```math
 (A_k,B_k)\mapsto (-B_k,A_k+(2-k/N)B_k).
```
The output moment multiplier on this pair is exactly
```math
 A_k A_h + (1-k/(2N)) B_k A_h
  +(1-h/(2N)) A_k B_h +(1-m/(2N)) B_k B_h .
```
The script clears denominators and compares integer pairs representing elements of $`\mathbb Q(\sqrt2)`$. For $`d=116,N=237,t=128`$, the variance is about .0601346137. If $`q=\Pr(Y\le1/3)`$, symmetry gives $`\mathrm{Var}(Y)\le(1-2q)/36+2q/4`$. The exact comparison gives $`q>72/1000`$. The [Lean 4.19 check](../lean/LongScanCutoff.lean) at `efa240d7f` verifies the deterministic sign and threshold inequalities under their stated moment inputs. Running `lean --trust=0 lean/LongScanCutoff.lean` with mathlib gives five reports using only `propext`, `Classical.choice` and `Quot.sound`. The spectral and asymptotic steps are analytic.

For a classical sample, first choose between the arc categories. For moves leaving the cycle unchanged the site amplitude filter at weight $k$ is $`A_k+B_k`$, with category factor $`1-d/(4N)`$ in probability. At a flip of site $i$ use $`A_k+(-1)^{(\partial a)_i}B_k`$ and factor $`1/(4N)`$. The category masses include the filtered squared norms. All $d$ flip categories have equal norm by rotation and site switching, since any rotated $g$ differs by a cycle gradient. The code picks a random candidate flip site, then samples the correct probability of a flip. Conditional on the category, maintain the previous and closing edge labels and accumulated weight, separately in ket and bra. Sum unmeasured sites in the character basis. Fixing a site value $`x_i`$ inserts $`(-1)^{x_i(\partial a)_i}/\sqrt2`$ on each amplitude. This gives each next probability by a prefix and suffix contraction. Additional sites and the hub can be sampled independently.

There are $`O(d^2)`$ paired states per site and $`O(d^3)`$ arithmetic operations with suffix tables. Unnormalized prefix masses computed from scratch also suffice. Their bit lengths stay polynomial since the phases lie in a fixed number field, denominators divide powers of two and $N$ of polynomial exponent, and the sum has only exponentially many terms. Comparisons with fair-bit uniforms give exact draws in expected polynomial time, or bounded-cost draws up to any inverse-polynomial error by truncating the comparison precision. The numerical implementation uses floating point and tests all 320 output probabilities of the 6- and 8-cycles against direct amplitude propagation. Its maximum error is below $`7\cdot10^{-17}`$. Its large draws are numerical controls. The stated finite lower bound uses the separate exact transfer.

On the two shuffled and switched prints with 268 pivots, 247 stars were sampled, 10 and 11 survived respectively, and neither draw flipped a sign. Strict cutoff is 753.75. In order, the first three quantum-law draws per print produced these optimized ordinary costs. The first pass and first miss were also backtraced and checked on every numbered clause, as were the direct comparison and classical zero-loss words.

| Layout | Printed clauses | Cycle failures | Costs | Direct pass and miss | Propagation |
| --- | ---: | --- | --- | --- | ---: |
| Bare | 152,760 | 81, 79, 21 | 1089, 1033, **260** | 724, 884 | 0 |
| Decorated | 201,000 | 23, 29, 89 | **187**, 372, 1219 | 624, 877 | 0 |

A clean signed archive at `efa240d7f` reproduced both outputs byte for byte. These small direct draws have both outcomes, as is consistent with the small asymptotic margin. Beyond this model, an activating equation that touches the phase sites can change the discriminant eigenvectors. The local comparison there still requires proof.
