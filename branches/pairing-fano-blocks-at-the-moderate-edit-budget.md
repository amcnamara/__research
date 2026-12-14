# What two adjacent Fano blocks can save at a fixed edit budget

Consider the two connected stitched Fano printers with 1,024 repeats per block and thermal activity $`2^{-256}`$. Let $m$ be even. Each candidate draws all $7m$ source bits by choosing a local clause order and a decreasing score cutoff at each successive block. The proposal can use the history, make up to $B$ source edits and draw every private variable conditional on the reported source. Write $P$ for the positive physical law and $`C=\sum_zP(z)^2/Q(z)`$ for the cost of the full returned proposal. The exact endpoint is $`b_*=21/16-\bar f`$, where
```math
 D=\{29,39,58,78,83,105,116\},\qquad
 f(y)=\min\{d_H(y,D),\ |y|-2/3\}
```
and $`\bar f`$ is the mean in the stationary physical transfer. Coordinates are least significant bit first. Both printers already have a direct exact sampler. Here the ordered-cutoff and edit restrictions define the question. [Endpoint and original one-block coupling](the-exact-edit-threshold-for-local-fano-cutoffs.md)

Set $`B=\lfloor mb_*-u\rfloor`$ with $`\sqrt m\ll u\ll m`$. A single candidate with the same local cutoff policies admits the following cost including its fallback output. The entries enclose $`\lim (m/u^2)\log C`$, using natural logarithms.

| Printer | One-block coupling | Coupling on adjacent blocks |
|---|---:|---:|
| Bare | $(.98039156,.98039157)$ | $(.96610574,.96610575)$ |
| Decorated | $(.96335678,.96335679)$ | $(.95690440,.95690441)$ |

In particular these are polynomial exponents at $`u=\sqrt{m\log m}`$. Every allowable scheme selecting from $R$ candidates satisfies $`\liminf (m/u^2)\log(RC)\ge128/135`$. The best coefficient between this bound and the constructed values remains open. [Universal converse and one-block coefficients](finite-edit-deficits-on-the-positive-thermal-fano-cycle.md)

## A change to the joint law with fixed outer seams

Write $`a(y)=(y\mathbin{\gg}2)\mathbin{\&}1`$ for the seam bit. Let $A(y,b)$ be the product of thermal factors owned by the block given the next seam $b$, and $`M_{ab}=\sum_{a(y)=a}A(y,b)`$. Conditional on the anchor $`a_0`$ and the right seam $b$, the old normalized joint mass $`J_i^b(x,y)`$ of candidate $x$ and target $y$ has target weights $`(M^i)_{a_0,a(y)}A(y,b)`$. Draw in reverse order. Leave positions 0 through 3 as independent uniform candidates with the original target conditionals. Use disjoint pairs $(i,i+1)$ for even $`i\ge4`$. Write $(u,v)$ for their candidates and $(l,z)$ for their targets, in left-to-right order. Conditional on the exposed suffix the original pair atom is
```math
 J_{i+1}^b(v,z) J_i^{a(z)}(u,l).
```
The terminal pair uses the anchor as its right seam. [One-block joint law and exact disintegration](../experiments/reverse_cutoff_transport_on_fano_blocks.py)

The following rational construction works for every normal prefix and anchor. Put $`S=2^{24}`$, $`O=\{z\in D:a(z)=1\}`$ and $`Z=D\setminus O`$. For each seam bit $b$, preferred label $`y\in D`$ and candidate $x$, compute the probability $`J^{b,0}(x,y;\rho)`$ for the one-block interpolation on the seven preferred labels at the indicated prefix ratio $`\rho`$. Take its minimum over the two endpoints $.258,.262$ on the bare printer and $.237,.243$ on the decorated one. Define the integer capacity
```math
 c_{b,y,x}=\left\lfloor S\left(\min_{\rho\text{ endpoint}}J^{b,0}(x,y;\rho)-2^{-56}\right)_+\right\rfloor .
```
At each seam the nominal joint probability, target probability, and distance distribution conditional on a preferred label are fractional-linear in $`\rho`$ with positive denominator. This follows by inserting the preferred weights into the interpolation. At seam zero its three zero-side weights coincide and the singleton correction vanishes. At seam one the interpolation is affine before normalization. Hence the endpoints bound the full prefix interval. The actual ratio lies in that interval for every $`i\ge4`$. For fixed $`\rho`$, a preferred residual weight changes by at most $`5w_0`$ on reinstating the zero and imperfect labels, where $`w_0<2^{-100}\min_{y\in D}w_y`$. The minimum, singleton corrections and two interpolations in the endpoint proof change all component weights in total by less than $`10^5\cdot5w_0`$. Each probability assigned by a component to a singleton or cost bin is at most one. Dividing by the total mass or by the appropriate preferred label weight gives less than $`2^{-60}`$ absolute change in the joint atoms, label probabilities and conditional cost bins. This also covers the uniform arrival and its removed imperfect atoms. In particular $`c_{b,y,x}/S\le J_i^b(x,y)`$. [Prefix ratios, interpolation coefficients and thermal perturbation](the-exact-edit-threshold-for-local-fano-cutoffs.md)

In each group fix $b,l,v$. Select the following two disjoint sets of right targets. The order of the sets assigns the high and low sides of the exchange.

| Right seam | Fixed left target | High right targets | Low right targets |
|---|---|---|---|
| 1 | every $`l\in D`$ | $`\{58\}`$ | $O$ |
| 0 | $l=58$ | $O$ | $Z$ |
| 0 | $`l\in O`$ | $Z$ | $O$ |

Leave the remaining groups unchanged. A record $(z,u)$ on either side has capacity $`c_{b,z,v}c_{a(z),l,u}`$. Ignore zero capacities. Sort the high side by decreasing $`d_H(u,l)`$ and the low side by increasing $`d_H(u,l)`$, breaking ties on each side by increasing $(z,u)$. While the largest remaining high distance exceeds the smallest low distance, remove the smaller of the two available integer capacities and continue with their residuals. For matched records $`(z_H,u_H),(z_L,u_L)`$ of size $n$, move probability $`n\alpha_b/S^2`$ out of each diagonal entry and into each opposite entry of the rectangle
```math
 \{(l,z_H),(l,z_L)\}\ \times\ \{(u_H,v),(u_L,v)\}.
```
Take $`(\alpha_0,\alpha_1)=(5/16,1)`$ on bare and $(7/32,2/3)$ on decorated. The floor budgets and $`0\le\alpha_b\le1`$ leave every atom nonnegative. The algorithm gives 2,808 and 3,048 rectangles respectively. For an example of the underlying exchange, the two target pairs $(29,58),(29,29)$ and candidate pairs $(127,63),(29,63)$ at $b=1$ admit both matchings. Assigning the latter left candidate in place of the former drops the cost on the first target by three.

Each of the four cells of every used rectangle satisfies
```math
 d_H(u,l)+d_H(v,z)=f(u)+f(v)-f(l)-f(z).
```
Indeed both original preferred decoders are tight, the left target stays fixed, and $v$ is a nearest word input for both right targets. In particular $`d_H(v,z_H)=d_H(v,z_L)>0`$. Thus no cost-zero atom changes. Summing the four signed corrections shows that the target pair marginal and the joint marginal of the candidate pair with the left target are preserved given $b$. The distribution of total cost jointly with the two outer seams is also preserved. The checker verifies each equality over the whole menu. [Construction and posterior sampler](../experiments/paired_cutoff_transports_on_the_fano_cycle.py)

To see admissibility, first use the original forward construction inside the pair. It draws the right cutoff candidate, decodes a temporary right target, then uses that temporary seam for the left cutoff. Keep both candidates and the left target, and resample the actual right target from the changed joint law conditional on these three values. Their joint marginal is unchanged. Continue into the next pair at the retained left seam. This realizes the new coupling with one legal candidate and the original causal cutoff choices. Its complete candidate marginal is the original one, by induction over pairs including the four boundary blocks.

For sampling it is simpler to draw the physical target first. Given the entire target, start with the independent original candidate posteriors. On a used diagonal atom redirect its left candidate to one of the removed atom's destinations with probability equal to the corresponding outgoing mass divided by the original joint atom. Retain its old value with the remaining probability. Separate pairs use independent randomness. The implementation encloses the two normalized one-block joint probabilities using the positive transfer and the interpolation. For per-weight absolute error $e$, $10^6e$ bounds the numerator error by the same component slope bounds, and $128e$ bounds the normalizer error. A directed precision race decides the redirect exactly. All used unscaled diagonal atoms are at least $1/S^2$ uniformly in the prefix, so the precision refinement has expected polynomial cost. Return the entire desired source when the total edit cost meets the cap, otherwise the candidate. Draw all physical variables conditional on the returned source.

## Effect on the conditional mean and noise

Use a stationary reverse pair ending at $b$ with $`\rho`$ the left Perron ratio of $M$. Let $`\pi_b`$ be the stationary seam law, $`p=p_{b,l,z}`$ the probability of a specified target pair conditional on $b$, and
```math
 H_0(l,z,b)=H(l,a(z))+H(z,b)
```
its former conditional mean edit cost. The function $H$ comes from the one-block posterior. Let $`k_{b,l,z}`$ be the total signed change in the first cost moment at that pair, still weighted by $p$. The new conditional mean is $`H_0+k/p`$. The menu gives $`\sum_z k_{b,l,z}=0`$ for every $l,b$. Write $v$ for the stationary per-site conditional noise variance and $`v_H`$ for the asymptotic variance per site of the sum of conditional means in the old construction.

Let $K$ be the one-step reverse seam transition. The solution $g$ of $`g-Kg=\mathbb E[H\mid b]-b_*`$ is also the compensator for the old pair mean under $K^2$, by adding the two one-step identities. It remains valid for the new mean by the preceding cancellation. In the squared compensated pair increment, the cross term of $k/p$ with $`g(a(l))-g(b)-2b_*`$ sums to zero at fixed $l,b$. Telescoping the compensator along the stationary chain therefore changes the per-site variance of the sum of the means by exactly
```math
 \Delta=\frac12\sum_b\pi_b\sum_{l,z}\left(2 H_0(l,z,b)k_{b,l,z}+\frac{k_{b,l,z}^2}{p_{b,l,z}}\right).
```
Conditional second raw moments summed over the target pair are unchanged, by preservation of the cost distribution. The new per-site mean conditional variance and per-site asymptotic variance of conditional means are consequently $`v'=v-\Delta`$ and $`v_H'=v_H+\Delta`$. The stationary mean per site remains $`b_*`$. The full physical transfer with outward rational arithmetic gives
```math
 -.003770692<\Delta_{\rm bare}<-.003770690,\qquad
 -.001749866<\Delta_{\rm decorated}<-.001749864 .
```
Only preferred pairs have $`k\ne0`$. At the Perron ratio we enclose each $p$ and $`H_0`$ there using the actual two-state transfer and the certified thermal perturbation. No division is required at an atom with $k=0$. Both $`v'_H`$ and $`v'-v'_H`$ are strictly positive. [Intervals and old variance calculation](../experiments/finite_edit_costs_on_the_thermal_fano_cycle.py)

## Averaging over every physical word

Let $`H_m,V_m`$ be the conditional mean and variance of the total number of edits given the desired word. Distances are independent between pairs given that word. The prefix ratios converge geometrically to the left Perron ratio. All local posterior probabilities are locally Lipschitz there, including the terms divided by $p$, since every physical label has positive fixed weight. The total finite-prefix error in each of $`H_m,V_m`$ relative to its stationary cyclic sum is uniformly $O(1)$, including the four boundary blocks. For any stationary pair function $h$, the moment generating matrix for a pair is
```math
 T_h(s)_{ab}=\sum_{l:a(l)=a}\sum_z A(l,a(z))A(z,b)\exp(sh(l,z,b)).
```
The ring uses $`\mathop{\mathrm{tr}}\nolimits(T_h(s)^{m/2})/\mathop{\mathrm{tr}}\nolimits(M^m)`$. Its positive simple leading root near zero gives the same local Gaussian rate argument as for one block, with per-site pressure $`\tfrac12\log\lambda(T_h(s))-\log\lambda(M)`$. Set $`a_m=u^2/m`$ and $`Z_m=(H_m-mb_*)/u`$. Small fixed neighborhoods of $x$ have limiting rate $`x^2/(2v'_H)`$ as their radii shrink, on speed $`a_m`$. Deviations $`|V_m/m-v'|>\delta`$ have probability at most $`e^{-c_\delta m}`$. These statements follow by the exponential Markov inequality, differentiation of the leading-root expansion, and a tilt of order $u/m$ for the local lower bound.

Let $`F_y`$ be the conditional delivery probability. On $`|Z_m|\le L`$ with $`V_m/m`$ bounded away from zero, Taylor expansion of the independent, bounded pair costs gives uniformly
```math
 -a_m^{-1}\log F_y=\frac{(1+Z_m)_+^2}{2(V_m/m)}+o(1).
```
The total third cumulant is $O(m)$ uniformly on a small tilt interval. For the lower delivery bound tilt to mean $`\min(B,H_m)-8\sqrt m`$, apply Chebyshev on a window of radius $`8\sqrt m`$, and undo the tilt there. The error $`O(1+u/\sqrt m+u^3/m^2)`$ is $`o(a_m)`$ on the fixed central window. [Details of the independent-sum estimate](finite-edit-deficits-on-the-positive-thermal-fano-cycle.md)

A uniform reciprocal bound is needed because a physical word outside this window can have small delivery probability. Here are explicit constants. For each of the 98 preferred pair types (including $b$), convolve the two one-block posterior distance laws. Add the exact signed cost histogram of the exchanges for this target, divided by its true $p$. Enclose each old conditional law and $p$ at the endpoints of the appropriate prefix intervals with the thermal allowance above. For $`q=e^{-t}\in[1/3,1]`$, and perturbed pair probabilities $`s_j`$, the tilted variance is
```math
 \frac{\sum_{j>k}s_js_k(j-k)^2q^{j+k}}{(\sum_j s_j q^j)^2}.
```
On each of 64 equal rational subintervals take lower endpoints in the numerator and upper endpoints in the denominator. Across all normal prefixes this certifies an untilted mean strictly between $9/4$ and $3$ and a variance above $.51$ throughout the tilt range on both printers. The smallest certified tilted variance is above $.6721$ bare and $.6948$ decorated.

Let $r$ count nonpreferred normal labels and $`\xi=2^{-20000}`$. The earlier reverse exposure gives $`\Pr(r>m/1000)\le2^{-19m}`$, and $`F_y\ge128^{-m}`$ because every original zero-cost pair atom persists. At $`r\le m/1000`$ there are at least $m/2-2-r$ good pairs. The tilted variance is then at least $m/4$ for large $m$, and $`H_m\le1.5m+6m/1000+28`$. Write $`d=(H_m-B)_+`$, so $`d<.21m`$ for large $m$. The tilt giving mean $`\min(B,H_m)-8\sqrt m`$ satisfies $`t\le(d+8\sqrt m)/(m/4)<\log3`$ by integrating the variance lower bound. Independent pair costs lie in $`[0,6]`$ and the four boundary costs are binomial, so variance at the tilt is less than $5m$ for large $m$. The corresponding $`8\sqrt m`$ window has probability above $3/4$. The centered log moment of the negative tilt is at least $mt^2/8$. Undoing the tilt on the window gives
```math
 F_y^{-1}\le 2\exp\!\left(\frac{(d+16\sqrt m)^2}{2(m/4)}\right).
```

To control large values of $`H_m`$, expose pairs in reverse order and center their finite-prefix means plus $g(a(l))$ on the history. The sum of these martingale differences differs from $`H_m-mb_*`$ by a bounded constant, using the same summable prefix errors and telescoping $g$. The oscillation of $g$ is at most $`24\xi`$. Off a conditional event of probability at most $`2\xi`$, the uncentered increment has range at most $`.75+24\xi<.76`$. All increments before centering lie within 7 of the conditional good mean. For $`0\le s\le4`$, Hoeffding's bounded-variable estimate on the good set and the Taylor remainder on the rare set give a conditional centered log moment at most
```math
 \big(.76^2/8+49 e^{28}\xi\big)s^2\lt s^2/12.
```
Indeed the linear contribution of the rare component is canceled on centering at the overall mean, using $`\log x\le x-1`$ on the residual mixture factor after removing the good bound. With $`w=(H_m-mb_*-c_0)_+`$ for a fixed sufficiently large $`c_0`$, optimize $s=12t/m$ over at most $m/2$ increments to get $`\Pr(w>t)\le e^{-6t^2/m}`$ for $`0\le t\le m/3`$. On the small-$`r`$ event $`w\lt m/4`$. In the reciprocal bound use $`(w+s')^2\le2w^2+2(s')^2`$ for $`s'=u+O(\sqrt m)`$. The resulting coefficient of $w^2/m$ is 4. Integrating the tail for $`w>Lu-O(1)`$ costs $`e^{-\Omega(L^2 a_m)}`$ for sufficiently large $L$. The large-$`r`$ contribution costs at most $`2^{-12m}`$. On $`Z_m<-L`$ for $`L>1`$, Chebyshev gives $`F_y=1-o(1)`$ uniformly. The remaining central variance exceptions cost at most $`e^{-c_\delta m+O_L(a_m)}`$.

Integrating over the central window, shrinking its mesh and $`\delta`$, gives
```math
 \lim a_m^{-1}\log\mathbb E_P(1/F_Y)
 =\sup_x\left(\frac{(1+x)_+^2}{2v'}-\frac{x^2}{2v_H'}\right)
 =\frac1{2(v-v_H-2\Delta)}.
```
The maximizer $`x=v_H'/(v'-v_H')`$ is finite. The actual source proposal is $`Q(y)=P(y)F_y+q_{\mathrm{fail}}(y)`$ with the failed candidate returned. On a fixed central neighborhood of the maximizer with small $r$ and typical $`V_m`$, the reduction of the reverse moment from fallback is bounded by $`\sum_y q_{\mathrm{fail}}(y)/F_y^2`$. Its candidate mass is $`e^{-\Omega(m)}`$ since the complete candidate marginal is preserved and each original conditional cutoff assigns probability at most $1/8$ to $D$. On this neighborhood $`F_y^{-2}\le e^{O(a_m)}`$. Thus the same supremum gives the actual cost, and exact completion conditional on the reported source makes the full microscopic reverse moment equal to the source moment.

The checker enumerates all 5,856 rectangles and tests all four entries. It compares 3,312 capacities to finite-prefix physical joints, forces eight redirections, verifies ten hard-cap outputs, and certifies the stationary coefficients and 12,544 negative-tilt intervals. Its full option drew 7,741,483 named coordinates on the bare six-block output and 10,063,915 on decorated, checking 6,102 dispersed native clause groups in each. [Exact checks](../experiments/check_paired_cutoff_transports_on_the_fano_cycle.py)

    python3 -Bu experiments/check_paired_cutoff_transports_on_the_fano_cycle.py --registered-full
