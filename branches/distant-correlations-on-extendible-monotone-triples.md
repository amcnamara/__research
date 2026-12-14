# Distant pair inference when every data word has a satisfying extension

Fix any rational physical weight $`0\lt b<1`$ for a failed NAE clause. There is a SAT decision reduction using **only positive, unsigned, proper NAE triples, each with its own degree-one variable**. Every assignment of the other variables extends to a perfect word on every query, including queries coming from NO. A satisfying word is available by a single pass. All one-site thermal marginals are fair. What the decision requires is constant accuracy in one average of distant two-site marginals. Integrating the leaves instead gives ordinary unweighted, zero-field antiferromagnetic Ising graphs at one fixed edge coupling. All degrees are bounded by constants independent of input size.

## Realizing the two signs with positive triples

Print $`\mathop{\mathrm{NAE}}\nolimits(x,y,z_e)`$ for one physical edge, with $`z_e`$ private. If $`x\ne y`$ both values of $`z_e`$ work, and if $x=y$ one works and one fails. Its effective edge weight is twice $`c^{[x=y]}`$, with $c=(1+b)/2$. In spin notation this is a constant times $`\exp(J_0 s_xs_y)`$ with $`J_0=(\log c)/2<0`$. Put $`\theta=(1-c)/(1+c)>0`$. On a length-$`L`$ path the effective interaction strength is
```math
                   J_L=\mathop{\mathrm{arctanh}}\nolimits((-\theta)^L).
```
Indeed each normalized zero-field transition matrix has eigenvalues $`1,-\theta`$, and multiplying the matrices gives endpoint weights proportional to $`1+(-\theta)^Ls_xs_y`$. Use internally disjoint paths in parallel to add their strengths. Lengths of either parity at least two keep all physical edges distinct.

Take the dense signed NAE source and the clause-prefix observable of the [preceding reduction](held-out-pair-correlations-on-signed-nae.md). Fix its reference weight $a=1/2$, gap $`g>0`$, and arrange $`n\log2/[m(1-a)]\le g/8`$. Choose a positive error $`\xi`$ with $`2\xi/(1-a)\le g/8`$ and $`2\xi/\log(1/a)\le g/8`$. In each triple the desired three signed pair couplings have magnitude $`|\log a|/4`$. Choose a fixed even length and a fixed odd length with $`|J_L|<\xi/3`$, and for each desired sign use a nonnegative integer number of those paths to approximate the desired magnitude within $`\xi/3`$. Existence follows from $`|J_L|\to0`$; these constant choices can be made with strict slack and rational interval arithmetic. This uses large constants if the required accuracy is small. All internal path sites and all leaf sites are private to their gadget.

After integrating them, rescale each positive triple gadget by a known configuration-independent factor so its effective three-site weight $`\widetilde w_C`$ satisfies
```math
                 e^{-\xi} w_C(x)\le\widetilde w_C(x)\le e^{\xi}w_C(x),
       \qquad w_C(x)=a^{[C\text{ fails}]} .
```
Here a triple gadget means the collection of paths for the three pairs, including their leaf constraints. Adding complete gadgets one at a time keeps the same rescaling throughout. For an arbitrary choice of all path sites and original variables, a perfect extension chooses each private leaf opposite its endpoints when they agree. This constructive property is independent of all the approximation estimates.

## Why a fixed local precision suffices

Let $`f_t`$ be the probability that the next original signed triple fails, under the **actual effective gadget prefix distribution**. The partition ratio for its insertion lies between $`e^{\pm\xi}`$ times $`r_t=1-(1-a)f_t`$, using the normalized gadget weights. The final normalized partition differs multiplicatively from the ideal $`Z_m`$ by at most $`e^{\pm m\xi}`$. Taking logs and telescoping gives
```math
        \left|\sum_t -\log r_t -(n\log2-\log Z_m)\right|\le2m\xi .
```
It follows from the tangent and chord inequalities that $`\bar f\le g/4`$ on YES and $`\bar f\ge7g/8`$ on NO. This argument does not assume individual prefix Gibbs states or their individual correlations are stable under the change of couplings.

The signed pair product of a random pair in the next clause on a random prefix now has mean at most $(g-1)/3$ on YES and at least $(7g/2-1)/3$ on NO. The separation is $5g/6$. Endpoints stay at distance at least $G/2-1$ in the graph on data and path sites, or are disconnected, since contracting each simulated path can only shorten a route. The private leaves yield no shorter route between its endpoints than the underlying edge in the primal graph. The old block incidence girth $G$ grows; the gadgets themselves may contain short cycles.

A procedure estimating this mean to error $g/3$ suffices, with constant repetition to control sampling error at fixed $g$. Its accuracy is needed only on the displayed satisfiable family. An estimator of individual unsigned physical pair correlations can also be used by applying the known sign when scoring. If an unsigned correlation is required even in the mean, for a negative requested sign append a fresh antiferromagnetic edge at one measured endpoint and measure its new endpoint. This multiplies that correlation by $`-\theta`$. For a positive requested sign use the old pair with probability $`\theta`$ and two isolated fair sites otherwise. The new mean is exactly $`\theta`$ times the signed mean. The added edge can itself be a single positive NAE with a private leaf. Connectivity is allowed to vary and both kinds of queries preserve the perfect-extension property. In quantum polynomial time a bounded estimator with this guarantee would put SAT in BQP; the external premise $P=BQP$ would then give $P=NP$. Computing the thermal response on every query distribution remains open.

Hardness of approximate counting and sampling for antiferromagnetic two-spin models is established in earlier work. Here the reduction isolates a distant zero-field pair observable at fixed absolute accuracy and gives the monotone clause presentation with pointwise perfect extensions. [Sly and Sun on two-spin counting](https://arxiv.org/abs/1203.2602) · [Finite path, perturbation and distance controls](../experiments/distant_correlations_on_extendible_monotone_triples.py)
