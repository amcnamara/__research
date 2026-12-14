# What the full Gram margin forces in the raw SAT relaxation

Let $G$ be the anchored Gram matrix of the [averaged guard metric](averaged-guard-metrics.md), $p$ the number of guard vertices and $M=3p/2$. Its scalar Fourier space has dimension $H$. A satisfying assignment gives a Boolean cut column $b$ for which $`G-bb^\top/H`$ is positive semidefinite. The size of this coefficient matters even for low-degree tests.

Use real Boolean sum-of-squares moments of order $D$. These are normalized linear functionals on polynomials through degree $2D$ that are positive on squares of degree-$`D`$ polynomials and impose $`b_i^2=b_i`$. Pin $`b_O=0,b_I=1`$. For the metric require all nonnegative remaining distances and triangle slacks after subtraction of the cut at weight $1/512$, with their usual square multipliers. For the matrix require $`L[z^\top(G-\alpha bb^\top)z]\ge0`$ for polynomial column vectors $z$ whenever the degree bound permits. The two weights can be specified independently. For $`H\ge512`$ the exact PSD coefficient $1/H$ is also the smaller of the two weights, and the results below hold if the ordinary constraints use that smaller positive coefficient.

At every sufficiently large *constant* order, the moments of each raw false pattern satisfy
```math
           L(g_c)\ \le\ \frac{1/\alpha-H}{8M}.
```
At $`\alpha=1/H`$ the cut relaxation projects to genuine raw **pseudo**expectations imposing all the original SAT equations, with at most a constant-factor degree loss. Conversely raw SAT pseudoexpectations lift to the full metric and matrix relaxations at both true YES margins with at most a constant-factor degree loss and an additive constant. This identifies the surviving algebraic problem even on unsatisfiable inputs.

## Orthogonal edge coordinates charge each false clause

Factor $`G=AA^\top`$ using the compiler's raw Fourier and star coordinates. The row span includes the $H$ pure scalar characters. There is a linear combination $`u_S`$ of the named bits recovering each scalar character as a feature: use a signed sum of the eight pattern flags of any representative containing $S$, or the input bit and the anchor for a lone input. Here and below, the feature of a linear form $`v^\top b`$ means the fixed vector $`A^\top v`$.

The local distribution on the labels of any fixed clause's pattern gates makes every printed row pass. Indeed the cut slack on a tight row equals twice its failure indicator, so the metric constraint with positive coefficient and its nonnegative Boolean indicator force zero expected failure. A Boolean pseudoexpectation gives a genuine table on any fixed set of at most $D$ labels, since each atom is its own square. Take $D$ larger than the constant number of labels in the clause's pattern gates and one incident star's private gates. Thus the scalar character $`u_S`$ equals $`\chi_S(x)`$ in mean square on its representative gates, with $x$ the raw bit labels. In particular $`L(u_S^2)=1`$. Likewise a clause's false flag $`g_c`$ equals the raw false-pattern indicator in mean square.

For each edge $e$ in this particular clause, let $`b_{ce}`$ be its shared negative-sign event. The local sum gates enforce $`b_{ce}\le g_c`$ on their finite table. Hence the linear readout $`z_{ce}=g_c-2b_{ce}`$ satisfies $`L(z_{ce}^2)=L(g_c)`$. Its feature is the raw function $`g_c(X)`$ in edge coordinate $e$, with zero scalar part: conditional on activation the readout represents the sign itself. These $M$ features are mutually orthogonal and orthogonal to all pure scalar characters. Each has squared norm $`\mathbb E_X g_c(X)^2=1/8`$.

Write $`\ell=b^\top G^+b`$, where $G^+$ is the Moore–Penrose inverse. Constant-vector matrix tests in the kernel of $G$ give $`L((v^\top b)^2)=0`$ there. Consequently $`L(bb^\top)`$ is supported on the range of $G$. The matrix test with $z=G^+b$ gives $`L(\ell-\alpha\ell^2)\ge0`$, so $`L(\ell)\le1/\alpha`$ by variance positivity. For any linear forms with orthonormal features, their summed second moments are at most $`L(\ell)`$: on the range of $G$ they are orthonormal projections of the whitened coordinate $`(G^+)^{1/2}b`$. Apply this to all $`u_S`$ and to $`\sqrt8\,z_{ce}`$ for one clause. It gives
```math
             H+8M L(g_c)\ \le\ L(\ell)\ \le\ 1/\alpha .
```
Thus the specified canonical charts, which have $`L(g_c)=1/8`$, already fail whenever $`1/\alpha\lt H+M`$.

There is a joint version. Let $`Q_{cd}=\mathbb E_X g_c(X)g_d(X)`$, a polynomially computable Gram matrix on the forbidden raw patterns. At every edge the $`z_{ce}`$ have feature Gram $Q$, and distinct edges give orthogonal feature spaces. For each fixed $e$ the sum of squared projections onto these unnormalized rows is at most $`\lambda_{\max}(Q)`$ times the squared norm in their subspace. Consequently
```math
        L\!\left(\sum_c g_c\right)
            \ \le\ \frac{\lambda_{\max}(Q)}{M}\,(1/\alpha-H).
```
In fact $`\mathop{\mathrm{rank}}\nolimits G=H+M\mathop{\mathrm{rank}}\nolimits Q`$. Each edge supplies a copy of the span of all the raw $`g_c`$ from these very readouts, and every other feature has its nonscalar coordinates in the same spans. For the canonical chart moments, $`L(bb^\top)=G`$ by the pair laws, so $`L(\ell)=\mathop{\mathrm{rank}}\nolimits G`$. They require $`\alpha\le1/\mathop{\mathrm{rank}}\nolimits G`$ even without the quantitative clause estimate.

At the exact margin, $`L(g_c)=0`$ and the raw indicator $`g_c(x)`$ is Boolean with $`L(g_c(x)^2)=0`$. Positivity and Cauchy–Schwarz now give $`L(g_c(x)f(x))=0`$ for every raw polynomial $f$ of degree at most $D$, assuming $`D\ge3`$. The restriction to raw bits is a SAT pseudoexpectation at order $`\lfloor D/2\rfloor`$, with every equality and square test at that order. Only constant-order evidence was needed to force the individual false-pattern means to zero.

## Lifting in the opposite direction

Given raw SAT moments, substitute for each named $`b_i`$ its fixed **scalar coordinate function** $`a_i(x)`$ of degree at most three from the compiler. A private event is a constant multiple of its clause's raw false-pattern indicator. It vanishes modulo that SAT equation. The old scalar events, including the pattern flags, already take Boolean values. The substitution respects quotient labels, the Boolean equations and the marks. Raw order $3D+12$ suffices for all target tests of order $D$.

For any triangle or pair read by the metric constraints, restrict its at most nine raw variables to one assignment. If every private guard read there is inactive, the named features on this cylinder are all the scalar Boolean values just substituted. The cylinder under independent fair raw bits has probability at least $1/512$. Averaging its nonnegative metric slacks and those off the cylinder proves the remaining slack at ordinary weight $1/512$ nonnegative on this assignment. Thus the pulled-back inequality has a nonnegative value on every local atom except possibly atoms violating one of the read raw clauses. For a square multiplier, expand over these at most $2^9$ atoms using their idempotent indicators. Each term with nonnegative coefficient is a square modulo Boolean equations. Every other indicator is a multiple of a forbidden raw pattern and vanishes by a raw SAT equation. The degree allowance covers the atom indicators as well as the substituted multipliers.

For the matrix constraint write $`A_{i,S}`$ for the scalar Fourier entries and set $`w_S=\sum_i A_{i,S}z_i`$ after substitution. Then $`\sum_i b_i z_i=\sum_S\chi_S(x)w_S`$, whereas $`z^\top Gz`$ is $`\sum_S w_S^2`$ plus squares from the nonscalar coordinates. On the Boolean cube,
```math
 H\sum_S w_S^2-\left(\sum_S\chi_S(x)w_S\right)^2
       =\sum_{S\lt T}\big(\chi_S(x)w_T-\chi_T(x)w_S\big)^2 .
```
The raw square tests prove the matrix constraint at $`\alpha=1/H`$. This argument also works for inverse-polynomially smaller positive PSD coefficients.

In particular take as the raw SAT formula the four proper clauses per vertex of an odd-charge Tseitin system on a three-connected cubic expander. There are $`\Theta(n)`$ variables and clauses. The edge-character block argument gives raw Boolean pseudoexpectations up to order $c n$ on this NO family. Its smaller-shore moments impose each parity, since every local star has its legal atom law. To check the equality times any allowed monomial, the small shore for its boundary can be toggled by the star vertex while remaining below half the graph. Equivalently include that vertex when choosing the corrected chart for all edges in the product, keeping the correction in the giant off their endpoints. These moments therefore lift to order $`\Omega(n)`$ on the averaged metric even with both exact YES margins and all tight and nontight triangles imposed. This degree is measured in the number of *raw* variables. It applies to the specified hierarchy. The underlying parity source itself can be decided by multiplying its charges. [Small-shore moment proof](testing-guarded-cut-charts.md) · [High-degree spectral recognition of this source](guard-fourier-cycle.md)

The [exact checker](../experiments/exact_psd_guard_margin.py) constructed the scalar and edge readouts from three strict four-vertex guard tables. Its orthogonal directions attained the predicted ranks 14, 50 and 56. It verified 320 full square decompositions at satisfying raw assignments and 636 cross-clause Gram and local signed-port identities, including overlapping and incompatible false patterns.
