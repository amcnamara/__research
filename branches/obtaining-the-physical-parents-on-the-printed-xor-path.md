# Obtaining the physical parents on the printed XOR path

The physical parent vector of the 24-copy XOR path has an exact expected-polynomial sampler and a deterministic relative probability evaluator at every originally allowed fixed $a,J,K$, in every private-edge order. Both algorithms allow pins to *any subset of the parents*, with all outputs initially free. Given the emitted parents, the known-parent conditional algorithm completes the entire positive physical law exactly in expected polynomial bit time. In particular $C=D=1$ is executable on this connected family. A rare exact branch implements the proper-partition policy at the sharp shared-label order $`k/M_{\rm target}`$, now starting from the printed instance alone. This is a family of satisfiable path sources with a special homogeneous parent law. The general SAT reduction still needs a passing-word construction on arbitrary YES sources. [Known-parent theorem and gas algorithms](physical-xor-tables-with-the-parents-supplied.md) · [Shared-label policy](shared-information-for-partitioned-xor-writes.md) · [Causal homogeneous charts](causal-polymer-rejection.md)

The ordered private-edge clauses suffice to identify the roles. A binary implication occurring in both directions is a selector equality. Every selector occurs on such an edge, and the other binary rows give the pins with their private repetition counts. In each ternary guard scope there is one selector, one pinned raw output and one private gate bit. The tail of that gate identifies both parent names and the signs of its forbidden input row. The four tails for an output recover the four parent settings; the 24 outputs with the same pair recover the path edge. The remaining pinned variables are rewards, and the unit probe specifies the measured selector. These local operations use the actual indices of the printed private edges, including dispersed repetitions. They require no parent sample, canonical expander labeling or selector assignment from outside the instance.

## The right endpoint gives an extra spacer step

Write $`W=1024=3A+1,\ A=341`$. A private edge with Boolean control $c$, left color $u$, right color $v$ and left field $d(u)$ has table $`D_c(u,v)=d(u)(A+\mathbf1[u=cv])`$. This includes the neutral probe with $`d\equiv1`$. Put $`H_c(u)=\sum_vD_c(u,v)`$. Conditional on $u,c$, the right color is uniform if $c=0$. If $c=1$, it is a mixture of the uniform law with weight $1-1/W$ and the atom at $u$ with weight $1/W$. The length-$`K`$ spacer from $v$ to the next left color $z$ is $`(W^K-1)/3+\mathbf1[v=z+d_e\bmod3]`$. Therefore its contraction with the private edge is exactly
```math
 \sum_v D_c(u,v)\left((W^K-1)/3+\mathbf1[v=z+d_e]\right)
   =H_c(u)\,\frac{W^{K+1}-1}{3W}\,
              \big(1+\theta f_e(c,u,z)\big),\qquad
 \theta=\frac{3}{W^{K+1}-1}, \qquad (1)
```
where $`f_e(0,u,z)=1/3`$ and $`f_e(1,u,z)=\mathbf1[u=z+d_e\bmod3]`$. In particular, $`\theta=\kappa/(W+A\kappa)<\kappa/W`$ for $`\kappa=3/(W^K-1)`$. This is a positive expansion with the original *printed* fields, demands and spacer length. Dropping the constant in (1) leaves the original isolated mass $`\sum_u H_c(u)=\sum_{u,v}D_c(u,v)`$. Restore this known constant once per private letter in absolute masses. [Original edge tables](interior-selector-marginal.md)

## Integrating parents locally

Let $h$ be a parent word with a supplied pin mask. At fixed $h$ use the groups of the known-parent theorem. Each output and its four private gates own $21a$ letters and read two consecutive parents. Each pinned-to-$`h`$ variable pin for a parent is a singleton letter, reading that one parent; other groups read no parents. Here $`Z_g(\tau;h)`$ is the isolated sum of group $g$ over its free Boolean bits and its left colors using the factors $`H_c`$. At homogeneous selector value $b$, every output group's normalizer is independent of its two parent values. Indeed the active four-gate sum gives $`A_0=(1+\lambda)^3(1+\lambda^2)`$ on the correct output and $`B_0=(1+\lambda)^3\,2\lambda`$ on the incorrect one, up to common true-letter factors. The output pin is always true, so summing gives $`A_0+B_0`$. In the passive reference both outputs have the same four-gate sum $`A_0`$; their pin gives respective weights $`1,\lambda`$. Parent pins themselves supply odds $1$ when active and $`\lambda`$ when passive. Consequently the homogeneous law $`P_b`$ on the unpinned parents is independent, with one-probability $1/2$ or $`\lambda/(1+\lambda)`$ respectively, for *every* assignment of the pinned parents. If $h^0$ fills the $p$ unpinned parents with zero, the exact reference prefactors are
```math
 E_1=2^p\prod_g Z_g(1;h^0),\qquad E_0=(1+\lambda)^p\prod_g Z_g(0;h^0). \qquad (2)
```

Flip the selector set $S$ from $b$, set $`\tau=b^S`$, and open a subset $T$ of the new factors in (1). With $h$ fixed, generate the free bits and private left colors in each group under its independent isolated law $`\mu_{g,\tau,h}`$. The coefficient relative to (2) is
```math
 \theta^{|T|}\,\mathbb E_{h\sim P_b}\left[
    \prod_g\frac{Z_g(\tau;h)}{Z_g(b;h)}
    \ \mathbb E_{\otimes_g\mu_{g,\tau,h}}\!
             \prod_{e\in T} f_e(c_e,u_e,u_{e+1})\right]. \qquad (3)
```
Only groups touched by a changed selector or an open incident spacer enter the integrand. An untouched conditional group may still depend on $h$, but its normalized law integrates to one at every $h$.

Start from the fixed-parent host, where each group's selectors and incident spacers form a clique. For each free parent, combine the zones of every group reading it into another clique. A group touched by a support is assigned to just one connected component. A free parent reaching a touched group is also assigned to just one component by the new clique. Now the $`P_b`$ expectations factor over components. This proves (3) is the gas expansion with single connected activities $`w_b(C)`$, capped at zero for $`|S_C|>N/2`$. For fixed $h$ and any compatible Boolean word, the isolated selector flip costs at least $`(Jh_0-5)|S_C|\ge |S_C|`$ net violations. Summing the Boolean words preserves the bound, independently of $h$ and the parent pins. Since $`0\le f_e\le1`$,
```math
        w_b(C)\le\lambda^{|S_C|}\theta^{|T_C|}=\prod_{v\in C}r_v . \qquad (4)
```

One free parent belongs to at most 48 copies. Each copy zone contains at most five selectors and $42a$ spacers. Its own pin adds one selector and at most $2a$ spacers, counting **all** repetitions even when they are dispersed among donor runs. Each parent clique thus uses at most 241 selectors and $2018a$ spacers. An individual spacer touches at most two groups, each reading at most two parents. A selector controls at most one parent-dependent group of copies or repetitions of its own parent pin. Hence an object lies in at most four new cliques. With the fixed-parent incidence estimates and $`aJ\kappa\le1/700`$,
```math
 \begin{split}
 \max_v\sum_{u\in N[v]} r_u
 &\le 977\lambda+
        \big[8072a+\max(84a,(32J+44)a+2)\big]\theta\\[0pt]
 &<1/64. \qquad (5)
 \end{split}
```
Indeed $`J\ge1,\ a>96`$, and the spacer term is bounded by $(8156+2/96)/(700W)$ after dividing the coefficient by $aJ$. The unweighted degree is still a compiler constant. The parent cliques can only shrink under more pins.

## Relative scoring and exact sampling

Each occupied object touches groups reading at most four free parents. To evaluate a size-$`s`$ activity, enumerate at most $4s$ parent bits and at most $`2|T_C|`$ left colors incident to its marked spacers. With these fixed, every $`f_e`$ belongs to the group controlling its outgoing private letter. Sum its local work variables (at most 32 possibilities) and any unspecified left colors. Sum the products with their $`P_b`$ weights. This costs at most $`2^{4s}3^{2|T_C|}\mathop{\mathrm{poly}}\nolimits(L)`$. The known integer physical scale and the finitely many rational group tables give polynomial bit lengths at fixed strengths. The weighted insertion-ratio recursion applies by (5). Its work induction can enlarge its fixed exponential base to accommodate the $144^s$ work per candidate. At logarithmic budget the running time remains polynomial in printed length $L$ and inverse relative precision. The canonical-majority correction is at most $`2^N\lambda^{N/2}(1+\theta)^{M_{\rm edges}}<2^{-N}`$ relative to each empty term, since $`\theta<\kappa`$. For precision below $`4\,2^{-N}`$, direct Boolean enumeration and three-state transfer cost polynomial in inverse precision. This gives a deterministic FPTAS for every unnormalized parent-pin mass. [Recursion, error and majority correction](physical-xor-tables-with-the-parents-supplied.md#deterministic-relative-evaluation)

A two-mark control detects the new parent clique. Take two distant repetitions of the same free parent's pin, each followed by a true work letter across an ordinary spacer in the passive reference. For a zero parent the two independent left colors at either mark have law $(1,2,2)/5$, giving mean $`f_e=9/25`$. For a one parent the mean is $1/3$. If $`p=\lambda/(1+\lambda)`$, the joint two-mark coefficient exceeds the product of the two single-mark coefficients by exactly $`\theta^2p(1-p)(2/75)^2`$. Fixing either parent value makes that difference zero.

For large components use an exact thinning coin in place of enumerating their tables. Draw their touched parent values from $`P_b`$. Compute the product of isolated ratios in (3), divide by $`\lambda^{|S_C|}`$, and accept with that rational probability. It lies in $`[0,1]`$ for each parent word. Draw touched groups from their independent normalized laws at the resulting $`\tau,h`$, and accept with the product of the $`f_e`$'s. The success probability is exactly $`w_b(C)/\prod_{v\in C}r_v`$. Drawing the parent bits and testing these two factors takes expected polynomial bit time even for a component occupying the entire host.

The weighted rooted-tree proposals, birth/deletion coupling and exact two-chart race now apply on every induced host with these activities. In particular the uncertainty offspring coefficient is at most $`\zeta/(1-4\zeta)^2`$, with $`\zeta<1/64`$, and the scaled vacancy coins have gap $1/(9m)$ on $m$ host objects. The exact choice between $`E_bZ_b^{\rm gas}`$ has expected polynomial bit cost using only inverse-polynomial deterministic precision. Apply the canonical majority test to the selected gas, restarting chart choice on failure. [Exact gas and chart choice](physical-xor-tables-with-the-parents-supplied.md#exact-draws-within-one-chart)

To recover the parent word, run the thinning trial to first success independently inside each selected component and retain its successful parent values. Their conditional density includes the isolated *selector ratio* as well as the open-spacer tests. Every other free parent retains its independent reference law. The probability that $C$ is present is at most $`w_b(C)`$ by deleting it. Thus the expected number of internal decoding trials, summed over components before the majority filter, is at most $`\sum_C\prod_{v\in C}r_v\le2\sum_v r_v`$; the filter costs at most a constant factor. Equation (3) then gives exactly the physical parent marginal conditional on the original supplied pins.

Dividing two pin masses scores an entire parent word or a specified child of any parent prefix to uniform relative error. A normalized binary-write proposal with child-weight error $`\delta=\epsilon/[8(k+1)]`$ incurs cumulative likelihood distortion at most $`e^\epsilon`$ for $`0<\epsilon\le1`$, even on the least probable word. The exact parent draw gives distortion one. Follow it with the exact known-parent output and completion kernels to obtain the full physical law. Alternatively combine numerical parent and output writes at respective tolerances for $`\epsilon/2`$ to keep the total pointwise distortion at most $`e^\epsilon`$, using exact terminal completion. This order generates the parents before any output. Conditioning on an already observed output while some parents remain unknown changes the homogeneous parent law in (2).

The implementation reads the cyclic signed controls with `from_private_clauses`. It returns the printed parent identifiers and a stage supporting `count_interval(epsilon)` and `prepare_sampler()`. After an exact parent draw $h$, `stage.fixed_parents(h).prepare_sampler()` supplies the physical completion. [Implementation](../experiments/physical_xor_parent_law.py)

Run `python3 -B experiments/check_physical_xor_parent_law.py`. It compares (1) with 432 original matrix entries, checks 48 dispersed chart coefficients by matrix subtraction and tests the shared-parent covariance above. It checks 35,842 parent-aware host neighborhoods, including four instances of a free parent with 48 copies, 16 conditional word probabilities on nine pin masks, and 108 parent draws. Under arbitrary variable renaming and reordered clauses and literals, the decoder agrees with 13,656 literal Boolean evaluations. [Exact controls](../experiments/check_physical_xor_parent_law.py)
