# Relative LP approximation near a single grid witness

## RT-LOCAL. An error bound independent of the window radius

Let $P$ be the correlation polytope of the $`k\times k`$ grid, in its binary vertex and edge-product coordinates, or the supported zero-energy cut face of either grid instance in ZF-GRID and ZF-CUBIC. Write $`D=\Theta(k^2)`$ for its ambient coordinate count, fix **any supplied integral vertex** $v$, and fix any real radius $`0<\tau\le1`$. Let a projection $K$ of an LP with $s$ inequalities contain $`P\cap B_\infty(v,\tau)`$. Assume for every $`y\in K\cap B_\infty(v,\tau)`$ that

```math
\mathop{\mathrm{dist}}\nolimits_\infty(y,v+T_P(v))\le\delta\,\|y-v\|_\infty,
\qquad T_P(v)=\mathop{\mathrm{cone}}\nolimits(P-v).
```

The stronger distance guarantee with $P$ in place of its translated tangent cone also suffices. There are absolute constants such that for each integer $`r_0\le r\le k`$,

```math
 s+2D+1 \ \ge\ 2^{\Omega(r/(1+r^2\delta))}.
```

In particular the exponent can be taken $`\Omega(\min\{k,1/\sqrt\delta\})`$ in the small-error range. At $`\delta=O(k^{-2})`$ this forces $`2^{\Omega(k)}`$ inequalities. For $`D\to\infty`$ and $`\delta=o((\log D)^{-2})`$ it forces superpolynomial size. The proof even allows an absolute window error $`\delta\tau`$. The radius cancels exactly, including for polyhedra chosen afresh for each radius. The basic metric is the maximum error in the original displayed coordinates. [Zero-face coordinates and cubic completion](walsh-zero-face-lifts.md)

### A planar crossing with local integral penalties

Build a fixed planar crossing directly in binary correlation coordinates. Place ports $W,S,E,N$ in this cyclic order around a disk and a bit $U$ at the center. In each triangular sector $WSU,WNU,SEU$, put a private carry $p$ inside the triangle and join all four bits as a planar $`K_4`$. For inputs $x,y$ and output $s$, charge $(x+y-s-2p)^2$, expanded by replacing each Boolean square with its singleton and each cross term with its edge-product coordinate. The charge is a valid integer affine slack on the correlation polytope. It vanishes exactly when $`s=x\oplus y`$ and $p=xy$. In the three sectors successively compute

```math
 U=W\oplus S, \qquad N=U\oplus W=S, \qquad E=U\oplus S=W .
```

All four inputs lift uniquely. The product $WS$ is already available on the corner edge. The published planar grid-to-correlation construction supplied the crossbar topology. This eight-vertex tile makes its penalties and their scale explicit. [Aboulker, Fiorini, Huynh, Macchia and Seif, Theorem 6](https://arxiv.org/pdf/1806.00541#page=3)

Tile a square by independent copies of the disk and join neighboring ports by edges charged with endpoint disagreement. A fixed disk has a minor model in a constant-size square grid with attachments in the prescribed order. Thicken the vertices and disjoint open edge arcs of its plane drawing into vertex disks and edge strips, meeting only at their given incidences, then rasterize on a sufficiently fine fixed mesh. Each disk contributes a connected branch set and every strip supplies a path. Paths can be absorbed into branch sets up to one joining edge. Tiling this fixed mesh gives $`h+1=\Theta(r)`$ row and column wires inside an $`r\times r`$ subgrid.

Index rows and columns by $`0,\ldots,h`$. At tile $(i,i)$, require the incoming signals $u,v'$ to agree by charging $`x_u+x_{v'}-2z_{uv'}`$. At tile $(0,i)$, $`1\le i\le h`$, require its column bit to imply its row bit by charging $`x_{v'}-z_{uv'}`$. Both are nonnegative on every Boolean assignment. Let $`P_H`$ be the sum of these checks and all native crossover and wire checks on the tile graph $H$, with integral normalization. Each check has constant support, each coordinate occurs in constantly many checks, and every positive violation costs at least one. The input $`B_i`$ is read at the west boundary of row $i$ and $`Z_{ij}`$ is the actual edge-product observation at crossing $(i,j)$.

For an arbitrary Boolean assignment declare an index damaged if a failed check touches its row or column. For a connecting wire one can mark all indices of both incident cells. At most a constant number of indices is marked per unit of $`P_H`$. Every undamaged index $i$ propagates on its *entire* row and column, and the diagonal check identifies the two values with $`B_i`$. Hence $`Z_{ij}=B_i B_j`$ for all undamaged $i,j$. With zero penalty $`B_0=0`$ forces every other $`B_i=0`$. With $`B_0=1`$, all other $`B_i`$ are freely choosable. The satisfying lifts can be constructed tile by tile by a fixed finite lookup table.

### Passing to the original grid

Choose a representative vertex in each disjoint connected branch set $`T_u`$ of a minor model, a spanning tree in each $`T_u`$, and a physical edge for each product edge of $H$. For a Boolean grid word $w$ form the nominal $H$ word $`x_u=w_{\mathrm{rep}(u)}`$. Let $`D_u`$ sum disagreements $`w_i+w_j-2z_{ij}`$ over the branch tree. Whenever $`D_u=0`$, all its copies agree. In the linear expression $`P_H`$, substitute the representatives and the chosen physical edge-product coordinates to obtain $`\widetilde P_H`$. A single product can differ from the nominal value only if some endpoint has $`D_u\ge1`$. Each term has bounded coefficient and each vertex in $H$ has bounded degree and participates in constantly many checks. Therefore a fixed constant $`L_0`$ gives

```math
 P_G=\widetilde P_H+(L_0+1)\sum_u D_u
 \ \ge\ P_H(x)+\sum_u D_u .
```

This bound holds at every Boolean grid word. The displayed coordinates are integral. Mark also the indices of each product-observation tile whose physical edge uses a branch set with $`D_u>0`$. There are at most $`C P_G`$ damaged indices altogether for an absolute $C$. Every observed product with both indices undamaged is correct with respect to the nominal row inputs. Every physical product, including a damaged one, is nonnegative. A zero of $`P_G`$ satisfies the nominal wiring and selector, and every consistent nominal word lifts by filling its branch sets constantly. Vertices outside these branch sets can be filled arbitrarily.

### Valid inequalities through the anchor

For each $`a\in\{0,1\}^h`$ form

```math
 \ell_a=B_0-\sum_{i=1}^h a_i B_i+
        2\sum_{1\le i\lt j\le h}a_i a_j Z_{ij},
 \qquad g_a=\ell_a+(C+1)P_G .
```

If $`P_G>0`$, let $t$ count selected undamaged indices with $`B_i=1`$. Their full contribution aside from $`B_0`$ is $`-t+2\binom t2\ge-1`$. The damaged indices can cost at most one each in the negative singleton terms. All remaining pair terms are nonnegative. Thus $`g_a\ge-1-C P_G+(C+1)P_G\ge0`$. With zero penalty the off word has $`g_a=0`$, and each selector-on word with input $b$ has

```math
 g_a(w_b)=(1-a\cdot b)^2 .
```

Consequently $`g_a\ge0`$ on the entire grid correlation polytope. Its linear coefficient norm satisfies $`\|\nabla g_a\|_1\le L r^2`$ for an absolute $L$. The sum of branch tree sizes is bounded by the area of the chosen subgrid. Every other coefficient comes from a bounded number per tile and per product. This accounting is why fixing many exact face equations without a stability argument would be insufficient here.

Choose an off word $`v_0`$. Any prescribed grid vertex can be mapped to $`v_0`$ by complementing a subset of input bits. Under this affine automorphism a product coordinate becomes one of $`z_{ij},x_i-z_{ij},x_j-z_{ij},1-x_i-x_j+z_{ij}`$, with linear coefficient norm at most three. Pull back the rows and use the inverse images of $`w_b`$. For either zero-energy cut face, first project by $`x_i=d_{0v_i},z_e=1-d_{0z_e}`$, using designated copies in the cubic case. This projection sends the supplied cut vertex to a grid vertex and every grid vertex has a cut-vertex lift. These substitutions preserve the $O(r^2)$ norm bound. In each model the resulting $`g_a`$ vanish at the specified $v$, so they are valid throughout $`v+T_P(v)`$. [Projection and witness extension](walsh-zero-face-lifts.md)

### The shifted slack matrix

Intersect the given lift with the $2D$ coordinate inequalities of the box. For all its points the asserted distance bound gives $`g_a(y)+Lr^2\delta\tau\ge0`$, uniformly in $a$ after increasing $L$ for the substitutions. Since all displayed vertices are binary, $`v+\tau(w_b-v)`$ belongs to the box and has a lift. Evaluating the inequalities at these lifts and dividing by $`\tau`$ yields the nonnegative matrix

```math
 M_{ab}=(1-a\cdot b)^2+Lr^2\delta .
```

Farkas' lemma writes each valid affine inequality as a nonnegative combination of the $s+2D$ lift inequalities and a nonnegative constant, modulo lift equations. Evaluating gives $`\mathop{\mathrm{rank}}\nolimits_+(M)\le s+2D+1`$. Braun and Pokutta, Theorem 4.4, give $`\mathop{\mathrm{rank}}\nolimits_+(M)\ge2^{h/(8\rho)}`$ when the entries at intersections of sizes zero and one are $`\rho,\rho-1`$ respectively and other entries are nonnegative. Here $`\rho=1+Lr^2\delta`$. Optimizing the subgrid side proves RT-LOCAL. This establishes an unconditional restriction on a single LP representing the local geometry of an always-feasible family. The displayed matrix itself has PSD rank at most $h+2$ because the squared inner product of $(1,-a)$ and $(1,b)$ has a rank-one Gram factorization and a scalar block gives the shift. An approximate SDP lower bound requires another argument. [Braun and Pokutta, Theorems 2.7 and 4.4](https://eccc.weizmann.ac.il/report/2013/056/revision/5/download/)

## RT-STRIPS. A constructive relative outer approximation

For each $`1\le m\le k`$ there is a single constructible outer LP with $`\mathop{\mathrm{poly}}\nolimits(k)2^{O(m)}`$ inequalities for the grid with

```math
 \mathop{\mathrm{dist}}\nolimits_\infty(y,P)\le (3/m)\|y-v\|_\infty
```

at **every** integral grid vertex $v$ and for every feasible $y$. For each of the $m$ offsets, remove the horizontal edges with left column in that residue modulo $m$. The remaining vertical strips have width at most $m$. Require the restriction of the same $y$ to each strip to belong to its exact correlation polytope, using consecutive two-row bag marginals, equality on their overlap, normalization and nonnegativity. All restrictions for all offsets are imposed simultaneously, together with the unit coordinate box. Gluing strip bag distributions realizes the prescribed moments within each strip. Taking their independent product supplies a global distribution for that offset. It realizes every singleton and every uncut edge.

Let $`t=\|y-v\|_\infty`$. Under any of these global distributions, the probability that an endpoint differs from its prescribed anchor bit is at most $t$. Thus the expected product of two neighbors differs from its anchor by at most $2t$ and from $`y_{ij}`$ by at most $3t$. Averaging all $m$ global distributions matches every singleton and vertical edge exactly. Each horizontal edge is ignored for only one offset, so its error costs at most $3t/m$. The average is a single point of $P$, proving the claim. If $m=k$, an offset with no seam already enforces the whole exact grid.

For the unfilled supported hexagon cut face, apply the affine isomorphism of ZF-GRID. Each cut coordinate is an affine function of only constantly many neighboring correlation coordinates with fixed coefficients, and the inverse reads signed individual coordinates. The same argument thus yields a uniform $O(1/m)$ relative outer error, with an absolute constant. The surjective cubic completion alone is insufficient for this upper bound because it does not control extra coordinates. Taking $`m=\Theta(\log D)`$ gives polynomial-size LPs at $`O(1/\log D)`$ error on the grid and unfilled face. The gap to RT-LOCAL is between the inverse logarithm and its square.

**The strip formulation attains its order of error.** For $`2\le m\lt k`$ take the perimeter $C$ of a $`3\times(m+1)`$ rectangle in the grid. It is an induced cycle of length $2(m+2)$. Give every vertex singleton $1/2$. On perimeter edges prescribe pairwise equality, except on one edge $`e_*`$ prescribe disagreement. On all remaining edges prescribe product $1/4$. Every offset cuts at least one column gap of the rectangle. Within its strips the prescribed sign edges form disjoint paths. Independent fair root bits per path, propagated with the prescribed signs, and fresh fair bits elsewhere realize all its strip moments. The induced-cycle property ensures that every remaining uncut edge has independent endpoints. Thus the LP accepts these coordinates. Mix with the all-zero anchor with weight $`\epsilon`$ on the constructed point, obtaining $y$ with $`t=\|y\|_\infty=\epsilon/2`$. Write $`d_{ij}=x_i+x_j-2z_{ij}`$. The valid cycle inequality $`d_{e_*}\le\sum_{e\in C\setminus\{e_*\}}d_e`$ is tight at the anchor and has violation $`\epsilon`$ at $y$. Its slope has norm at most $`4|C|`$. Hence even the distance to the translated tangent is at least $`t/[4(m+2)]`$. This is a lower bound for RT-STRIPS specifically. Additional cycle inequalities can eliminate this example.

Finite validation covered all 256 tile assignments and all 65,536 four-terminal configurations on a two-by-two array with optimal internal fills. It also checked 76 clean selector-on lifts, 4,176 shifted radial slacks, 270 perturbed larger crossbars with split branch copies, and 40 strip distribution mixtures, including ten planted cycle violations through the given anchor. The asymptotic nonnegative-rank estimate comes from the cited theorem. [Checker](../experiments/robust_walsh_tangent.py)
