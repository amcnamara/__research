# A barrier for collective majority moves on a regular cut lift

There is an explicit family of satisfiable bounded-occurrence signed NAE inputs for which a stationary chain can change a positive fraction of the source majority bits per step and still require exponentially many steps to correct the mean of the anonymous two-leaf wedge from a specified initialization. The exponent is proportional to the number of physical edges. The chain can replace every data spin and every private leaf simultaneously, subject only to the majority-distance restriction below. The initialization samples exactly from one publicly specified source sector in expected polynomial time. A satisfying orientation of these examples is also explicit.

## Comparing the exact weights of any two majority sectors

Use the whole-expander logarithmic-girth cut compilation, with batch degree $T$, cloud size $K$ and consistency weight $W$. Write $k$ for the physical cut count, $V(s)$ for the original NAE loss, $`t_s`$ for the synchronized data word, and $`Z_s=\sum_{x\in S_s}2^{k(x)}`$ for the sector mass after integrating private leaves. Fix a distinguished data site of each variable fiber. At equal numbers of gauged signs in a fiber, take the sign of its distinguished site as its majority. The admissible sets $D$ of defects relative to $`t_s`$ are then independent of $s$. In each fiber they occupy less than half its sites, or exactly half with the distinguished site outside $D$. [Sampler for a prescribed majority sector](majority-sectors-of-the-regular-perfect-word-law.md)

For a physical edge $e=uv$ put $`I_e(D)=1`$ when precisely one endpoint belongs to $D$. All synchronized consistency edges are cut. For triangle edges put $`a_e(s)=t_s(u)t_s(v)`$. Flipping one endpoint of an uncut edge gains a cut, and flipping one endpoint of a cut edge loses a cut. Consequently
```math
 Z_s=2^{k(t_s)}\mathcal Z(a(s)),\qquad
 \mathcal Z(a)=\sum_D 2^{-\sum_{e\ {\rm consistency}}I_e(D)+
                               \sum_{e\ {\rm triangle}}a_e I_e(D)} .
```
For real $`a_e\in[-1,1]`$, the derivative $`\partial_{a_e}\log_2\mathcal Z`$ equals $`\Pr_a[I_e(D)=1]`$. The same one-site minority bound holds throughout this entire box. Removing the component of a named defect in its within-fiber consistency graph is injective for a given component and stays in the allowed domain. For a component of size $j$ the internal boundary gains at least $`WT(1-\delta)j/2`$, by the one-sided normalized spectral bound $`\delta`$. Changing its incident triangle terms costs at most $2Tj$, also for interpolated coefficients. The connected-set count rooted at that site is at most $`(WT)^{2(j-1)}`$. Thus
```math
 \Pr_a[v\in D]\le\eta=\frac{2^{-\mathcal B}}{1-(WT)^2 2^{-\mathcal B}},
 \qquad \mathcal B=T[W(1-\delta)/2-2] .
```
Use sufficiently large fixed compiler constants so the denominator is positive. Each derivative is between zero and $`2\eta`$. [Consistency expansion and the named-site estimate](decoding-regular-cuts-from-private-leaves.md#two-leaves-around-a-uniformly-chosen-vertex-distinguish-the-gap)

Let $U$ be the set of variables where $s,s'$ differ. Write $r(U)$ for the number of original clauses meeting both $U$ and its complement, counting multiplicity. Each such clause toggles the sign of exactly two edge batches in each of its two triangles. All other coefficients agree. The toggled physical edge count is exactly $4TK r(U)$. Integrating along the segment between the coefficient vectors costs at most $`4\eta`$ per toggled physical edge. Using $`k(t_s)=AM-4TK V(s)`$ gives
```math
 \left|\log_2\frac{Z_{s'}}{Z_s}+4TK(V(s')-V(s))\right|
                     \le16\eta TK r(U). \qquad (1)
```
This comparison holds on an arbitrary signing. In particular any coordinate flip with positive integer increase in $V$ decreases the sector mass exponentially in $TK$ when $`4\eta D_0<1`$, where $`D_0`$ bounds original variable occurrence. The estimate controls aggregate changes as well.

## A native satisfiable source with a collective barrier

Let $H$ be a simple $d$-regular graph on $n$ sites, with $`|\partial Q|\ge h|Q|`$ for $`|Q|\le n/2`$ and a fixed $`h>1`$. There are explicit infinite families. For example take the connected degree-$`14`$ LPS family with fixed $p=13$. The second largest adjacency eigenvalue is at most $`2\sqrt{13}`$, giving $`h=(14-2\sqrt{13})/2>1`$ by the centered-indicator bound. The same spectral argument works on its bipartite members. [Lubotzky, Phillips and Sarnak, *Ramanujan graphs*](https://doi.org/10.1007/BF02126799)

Use two copies of the sites, $`A_i,B_i`$. Impose equality on every edge inside each copy, and inequality on each matched pair $`A_i,B_i`$. For a desired relation $`x_u x_v=p`$ use the two NAE rows with literal spins $`(x_u,-p x_v,x_z)`$ and $`(x_u,-p x_v,-x_z)`$. They incur zero failures when the relation holds and exactly one otherwise, for either spectator spin. All spectators are existing source sites. Orient each internal edge by a fixed ordering and use the cross-copy mate of its tail as spectator. For a cross pair indexed by $i$ use $`A_{i+1\bmod n}`$. These fixed-point-free maps yield three distinct sites per row. A site is an endpoint of $d+1$ pairs, the spectator of at most $d$ internal pairs and of at most one cross pair. After replacing every pair by two rows the maximum occurrence is at most $`D_0=4(d+1)`$, and $m=2(d+1)n$.

Opposite uniform spins on the two copies pass every row. Let $`s_0`$ assign $+1$ throughout, giving $`V(s_0)=n`$. For $U$ of size $`j\le n/2`$, changing exactly its spins violates at least $hj$ internal pair constraints, while repairing at most $j$ cross pairs. Also $`r(U)\le D_0 j`$. Thus for $`c=4(h-1)-16\eta D_0>0`$, attained by fixing $T$ sufficiently large, (1) gives
```math
             Z_{s_0^U}/Z_{s_0}\le 2^{-cTKj}. \qquad (2)
```
The barrier is in the signed input's actual NAE violations. Neither a new source score nor a per-clause independence assumption enters the interpolation.

## A wrong two-leaf mean for exponential time

Let $`\pi`$ be the uniform law on complete perfect words, and $A$ the union of the source sectors of Hamming distance at most $`R=\lfloor n/4\rfloor`$ from $`s_0`$. Any Markov kernel $P$ preserving $`\pi`$ may be used, provided each transition changes at most $`q=\lfloor n/8\rfloor`$ of the $2n$ majority bits. It can update an arbitrary number of data or leaf bits and use all source and graph labels. Let $`\pi_A=\pi(\cdot\mid A)`$. Only distances $`j>R-q`$ can exit $A$ in one step. Since $`R-q+1\ge n/8`$, (2) gives
```math
 \pi_A P(A^c)\le \phi=2^{2n-cTKn/8},\qquad
 \|\pi_A-\pi(\cdot\mid S_{s_0})\|_{\mathrm{TV}}
 \le \epsilon=(1+2^{-cTK})^{2n}-1 .
```
The denominator in both estimates includes $`Z_{s_0}`$. Stationarity gives $`\pi_A P\le\pi/\pi(A)`$ pointwise, so the one-step total variation distance from $`\pi_A`$ equals its outgoing mass. Contraction and telescoping give $`\|\pi_A P^t-\pi_A\|_{\mathrm{TV}}\le t\phi`$. The same proof works for a prescribed sequence of kernels that separately satisfy the hypotheses.

Start from $`\mu=\pi(\cdot\mid S_{s_0})`$ using the prescribed-sector sampler. Then $`\|\mu P^t-\mu\|_{\mathrm{TV}}\le2\epsilon+t\phi`$. In the sector $`s_0`$ the anonymous two-leaf product mean is at least $`\beta_0+b/[2(d+1)]-3\eta`$, whereas its full equilibrium mean on this YES input is at most $`\beta_0+3b/(2T)+3\eta`$. Here $`b=\beta_1-\beta_0`$ is the explicit positive wedge slope of the physical reduction and has a positive limit at fixed $W$. Choose fixed $T$ so these bounds have a strict constant separation, in addition to $`c>0`$. The product lies in $`[-1,1]`$, so its mean error relative to the start is at most $`2(2\epsilon+t\phi)`$. The physical lift has $`K\gg\log n`$, hence $`\epsilon=o(1)`$. For all sufficiently large $n$ and $`t\le2^{cTKn/32}`$, a constant wedge gap from equilibrium survives. The physical edge count is $`M=3(W+2)mTK=\Theta(nTK)`$. The same conclusion holds for the probability that the two signs agree, with half the product gap. [Equilibrium wedge formula](decoding-regular-cuts-from-private-leaves.md#two-leaves-around-a-uniformly-chosen-vertex-distinguish-the-gap)

Flipping an entire copy in $`s_0`$ recovers a perfect assignment deterministically. The obstruction concerns stationary chains with the stated majority-move bound from this initialization. [Finite interpolation and basin controls](../experiments/collective_moves_on_regular_source_sectors.py)
