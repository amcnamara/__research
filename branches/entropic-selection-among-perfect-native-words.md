# Minority roles bias the majority projection among equally good words

At fixed degree the majority projection of a uniform physical perfect word can be at total variation distance tending to one from a uniform native optimizer. This occurs on the actual [regular logarithmic-girth compilation](gluing-high-girth-expanders-on-cut-edges.md), after erasing every physical defect. The effect persists for arbitrarily large fixed values of the batch degree. A two-clause component with tied perfect native assignments suffices to produce an exponential ratio in the cloud size. The [degree lower bound from synchronization](optimal-source-words-from-regular-leaf-pairs.md) alone would allow its majority law to be exactly uniform.

## The leading free-energy difference

Take two positive proper NAE clauses $(x,a,b)$ and $(x,c,d)$ on five distinct sites. In a perfect clause, one literal is the minority. Compare a *mixed* perfect source word, on which $x$ is the minority in exactly one clause, with any *unmixed* perfect word on which it is the minority in neither or both. All have exactly the same synchronized cut count.

Take $`W\ge24`$ divisible by the source occurrence counts and sufficiently large fixed $T$ with centered normalized batch spectral norm at most $1/10$. Put $`d_G=(W+2)T`$, $N=12K$ for the number of physical vertices in this component, $`r=2^{-WT}`$ and $`u=2^{-(W+2)T}`$. A singleton flip at any clone of either rail of a minority occurrence has relative weight $u$. Its two logical triangle neighbors both disagree, so it breaks $2T$ cut triangle edges. At either rail of a majority occurrence it breaks as many triangle edges as it gains, giving relative weight $r$. Denote these weights by $`r_v`$.

In the defect gas relative to a synchronized perfect assignment, introduce one auxiliary factor $z$ per flipped site. The first two coefficients of the natural log partition function with its synchronized weight divided out are
```math
 c_1=\sum_v r_v,\qquad
 c_2=-\tfrac12\sum_v r_v^2+
             \sum_{vw\in E}(2^{2b_{vw}}-1) r_v r_w ,
```
where $`b_{vw}=1`$ on cut synchronized edges and $-1$ on uncut edges. Indeed the weight of a two-site flip is the product of the singleton weights times $`2^{2b_{vw}}`$ if the sites are neighbors. This uses simplicity even between different batches. Nonneighbors cancel in the second log coefficient. For $`K\ge6`$ every one- or two-site pattern meets the majority caps.

All contributions from individual sites and triangle edges have the same total on every perfect phase. Every clause has one minority site, two majority sites, one uncut edge and two cut edges in each of its two triangles. For variable $i$ of occurrence $`d_i`$, the consistency edges contribute
```math
               3WTK\, d_i \bar r_i^2,\qquad
        \bar r_i=d_i^{-1}\sum_{j\text{ occurrence of }i}r_j .
```
In fact between the positive rail of any occurrence and the negative rail of any occurrence in the same fiber there are $`(W/d_i)TK`$ edges. Both rails of the same occurrence have the same singleton weight. The sum of all occurrence squares is constant, and replacing them by their within-variable means subtracts their within-variable sum of squared deviations. Only $x$ can have a nonzero deviation. It follows that the unmixed minus mixed difference in $`c_2`$ is exactly
```math
                         \tfrac32 WTK(r-u)^2.
```

## Controlling the rest at the physical value of the fugacity

Use connected defect polymers with individual intersections in each variable fiber at most half the fiber, and exact activity $`w_C=2^{k(t^C)-k(t)}`$. Nonadjacent components multiply. The earlier [majority-sector proof](majority-sectors-of-the-regular-perfect-word-law.md#exact-sampling-inside-a-prescribed-phase) gives $`w_C\le 2^{-B|C|}`$ with $B=T(.45W-2)$. Conditioning on the aggregate cap and anchor tie rule changes the log partition by $`O(e^{-cK})`$ on this five-variable component. Its exponential moment proof bounds the probability of even reaching half a fiber. Constants here may depend on the fixed $W,T$.

First discard all polymers with six or more sites at $z=1$. Their total log-partition effect is nonnegative and at most
```math
           N\sum_{j\ge6} d_G^{2(j-1)}2^{-Bj}.
```
For this upper bound include each discarded polymer independently with its activity, forgetting its exclusions. There are at most $`d_G^{2(j-1)}`$ rooted connected $j$-sets per root, by a depth-first traversal. Since $`6(.45W-2)>2W`$, this error is $`o_T(Nr^2)`$ as $T$ grows at fixed $W$. All subsequent asymptotic choices of $T$ are made **before** increasing $K$.

For the remaining polymers of size $`j\le5`$, each edge within the flipped set corrects the product of singleton activities by at most four. Thus $`w_C\le r^j2^{j(j-1)}\le(16r)^j`$. Here is a short bound on the Taylor remainder of the small-polymer gas. Set $`R=[2000(d_G+1)^3r]^{-1}`$ and take $T$ large enough that $`R>2`$. For an induced vertex subset $U$ write $Z(U)$ for its complex partition with these polymers and fugacity $z$. For $`v\in U`$ its deletion ratio is one plus
```math
  \sum_{C\ni v,\, C\subseteq U}z^{|C|} w_C
        Z(U\setminus N[C])/ Z(U\setminus\{v\}).
```
On $`|z|\le R`$, inductively assume inverse deletion ratios on smaller subsets have modulus at most $`\exp(1/(d_G+1))`$. Removing the closed neighborhood of a $j$-site polymer then costs at most $e^j$. The absolute sum in the display is bounded by
$`\sum_{j\ge1}d_G^{2(j-1)}(16e rR)^j\le1/[2(d_G+1)]`$.
The new ratio is nonzero and its reciprocal satisfies the inductive bound. Its logarithm around one has modulus at most $`1/(d_G+1)`$. Telescoping gives an analytic log partition of modulus at most $N$ on the disk. Cauchy's estimate bounds all terms from degree three up, evaluated at one, by $`N R^{-3}/(1-1/R)=o_T(Nr^2)`$. The coefficients through degree two are the ones computed above.

Combining the three estimates, choose $T$ large enough, and subsequently $K$ large enough, that each unmixed sector has at least $`\exp(c_{W,T}K)`$ times the mass of each mixed one, with $`c_{W,T}>0`$. The constant can be extremely small. The theorem concerns the asymptotic family.

## Consequence for sampling and for the leaf experiment

Append a linear number of disjoint copies of this always-satisfiable component to a bounded-occurrence gap source, diluting its fixed NO gap by at most a constant. Choose common regular lift parameters and a cloud size $K$ growing polynomially with source size. Disconnected components factor under both the true physical law and the uniform optimizer law. In a uniform optimal word, conditioned on $x$, each clause has three equally likely passing assignments of its other two sites. The two choices are independent, giving mixed probability $4/9$ per component. In the physical majority law the probability of a **perfect mixed** component is at most $`8e^{-c_{W,T}K}`$ by comparison with just one unmixed sector. With probability tending to one the uniform optimum projection has at least one perfect mixed component, and the true majority projection has none with probability tending to one, by a union bound. This proves the total-variation claim on either side of a still complete reduction. Structural preprocessing can recognize and remove the padding.

Sector weights thus retain information about *where* a literal is the minority, even when optimal native loss and the synchronized wedge value agree. The fixed-degree leaf estimate remains a valid approximation to the optimum fraction. A proposal to sample the native optimizers uniformly at fixed degree solely by projecting the physical law fails. Recovering an optimizer or its loss, which does not require uniformity among optimizers, remains a separate task. [Exact defect coefficient controls](../experiments/entropic_selection_among_perfect_native_words.py)
