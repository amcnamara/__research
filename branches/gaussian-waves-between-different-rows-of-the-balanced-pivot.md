# Gaussian waves between different rows of the balanced pivot

On every signed 15+15 instance of maximum exterior occurrence **1,337,313** and ordinary incidence girth greater than **518**, a deterministic polynomial-time algorithm returns an original word of loss strictly below $3s/32$. Here $s$ counts original clauses, the pivot designation is available and the sixty exterior names at each pivot are distinct. The two native printers give complete words with the same loss. Using only the two sites in each exterior pair had given a degree cap of 890,378. The improvement comes from assigning different Gaussian correlations to two sites in the same row, in different rows of the same pivot polarity and on opposite polarities. [Earlier pair-only theorem](rounding-the-exterior-pairs-before-optimizing-thirty-pivot-rows.md) · [Constructor and rational price](../experiments/cross_row_gaussian_waves_on_balanced_pivot_stars.py)

There is also an upper limit on this method. At regular exterior degree $`D\ge1{,}352{,}000`$, any fixed-radius linear Gaussian field built from independent local seeds, with centered unit-variance marginals and one common covariance for each of those three kinds of literal pairs, gives expected optimized loss *above* the cutoff on sufficiently high-girth inputs. Its strict passage probability is exponentially small at fixed degree and radius. This includes fresh Gaussian draws on the registered regular degree-29,236,594 hard source, even on its perfect inputs. The hypothesis concerns the joint covariance of one star and permits arbitrary Gaussian correlations among different stars consistent with the local construction. The deterministic constructor on the lower side can reuse seeds globally when enumerating sign chambers. The full reduced YES witness remains open. [Regular hard source and its success probabilities](a-regular-exterior-shore-in-the-randomized-balanced-gap-reduction.md)

## What the signed clauses price

Write $`y_i=+1`$ if exterior literal $i$ is false. Arrange the sixty slots of a pivot into its two banks of fifteen pairs. A pair is critical when both entries are $+1$. Let $`F(y)=\min(X,Y)`$ for the critical counts on the two banks. Choosing the better value at each pivot makes the total loss exactly the sum of these $`F`$'s. At independent fair bits the normalized mean is $`\mu=h_{15}(1/4)`$. Walsh coefficients use the uniform measure on all sixty bits.

For a selected subset of slots hitting $a,b$ distinct rows on the two banks define
```math
 H_a(t)=(3+t)^{15-a}(t-1)^a,\qquad
 f_{ab}=2^{-60}\sum_{i,j=0}^{15}\min(i,j)[t^i]H_a(t)[t^j]H_b(t).
```
This is the Walsh coefficient of $F$ on that subset. An untouched pair has three noncritical assignments and one critical assignment. On a touched pair the character sums to zero, with its critical entry contributing $+1$, whether one or both slots are selected. Thus the three second-level coefficients $`h=(f_{10},f_{20},f_{11})`$, in the order mate, same bank, opposite bank, have exact numerators
```math
 (131601328998721864,\ -12200320166200200,\ 12513859077134008)
```
over $`2^{60}`$. A site has $k=(1,28,30)$ possible partners of these types. Put $`w_h=\sum k_i h_i^2`$. The two cross-row coefficients increase $`w_h`$ by a factor of $`1.5119051\ldots`$ relative to $`h_1^2`$.

## A linear field on the entire star

Use the bipartite graph joining every pivot to its sixty exterior sites. Its local traversals through a pivot can choose any distinct exit site. In literal coordinates take the symmetric matrix $B$ with diagonal zero and entries $(-10,1,-1)$ on the three types. In raw coordinates multiply an entry by both literal signs. Equivalently $`B=ee^\top-I-11M`$, where $e$ is $+1$ on the first bank and $-1$ on the second and $M$ interchanges mates. Each row has squared norm $w=158$. Its eigenvalues are $48,-12,10$, with multiplicities $1,29,30$. Deficient sites can be padded with private factor trees to a fixed exterior degree $D$.

Give each variable vertex an independent standard normal. The linear form at a root sums the normals out to $R$ pivot traversals. Multiply a seed by the product of the raw $B$-weights on the unique reduced path and by $`a_t`$ at traversal distance $t$. In a neighborhood of a fixed pivot, deleting that pivot gives sixty disjoint rooted branches. At depth $t$ in any one branch the sum of squared path weights is $`\kappa^t`$, where $`\kappa=(D-1)w`$. Distinct branch and depth pairs use disjoint seeds. A root at slot $i$ has its own direct sum on branch $i$ and, for each $`j\ne i`$, the same sum on branch $j$ shifted by one depth and multiplied by its $i,j$ transfer. Switching the root signs to literal coordinates gives the exact local covariance before normalization
```math
 A_0 I+2A_1 B+A_2 B^2,\qquad
 A_0=\sum_{t=0}^R a_t^2\kappa^t,\quad
 A_1=\sum_{t=0}^{R-1}a_t a_{t+1}\kappa^t,\quad
 A_2=\sum_{t=0}^{R-1}a_{t+1}^2\kappa^t .
```
The diagonal is $`A_0+wA_2`$. This calculation includes the common third branches of two sites at the same pivot. All other signs outside this pivot disappear from the squared path weights. Take
```math
 D_0=1+158\cdot92^2=1{,}337{,}313,\qquad R=64,\qquad
 a_t=(t+1)(R+1-t)/(\sqrt\kappa)^t .
```
The square root of $`\kappa`$ is an integer. Divide the covariance by its diagonal and write the result as $I+A$, with off-diagonal entries $`\rho=(\rho_1,\rho_2,\rho_3)`$.

A pivot-centered radius-$`(2R+1)`$ ball in the bipartite graph suffices for this local law. A cycle obstructing the ball has a simple cycle of length at most $4R+3$. Each simple pivot–exterior cycle lifts to an ordinary incidence cycle of at most twice its length. Two successive exterior sites in a star are joined by a path of length two if in one row, or four if in different rows. The distinct pivots of the cycle have disjoint internal paths. Thus ordinary girth $`>8R+6`$ suffices. The implementation can directly check the smaller actual balls, and uses shorter certified profiles at smaller degrees.

## A rational enclosure for all sixty signs

Let $`L_t`$ be the density of $N(0,I+tA)$ relative to the independent standard normal $G$. For a formal vector $u$,
```math
 \mathbb E[L_t\exp(u^\top G-\|u\|^2/2)]=\exp(tu^\top A u/2).
```
The Hermite projection in degree $2j$ therefore scales as $t^j$. Integrating the two normal densities after diagonalizing $A$ gives $`\mathbb E[L_tL_v]=\det(I-tvA^2)^{-1/2}`$ whenever the covariances and integrals exist. In particular, at $`\|A\|<1`$, the squared norms of degrees zero, two and four are respectively
```math
 1,\qquad T/2,\qquad T^2/8+\mathop{\mathrm{tr}}\nolimits(A^4)/4,\quad T=\mathop{\mathrm{tr}}\nolimits(A^2).
```
Each standard normal conditioned on its sign has mean equal to its sign times $`\sqrt{2/\pi}`$. Its centered Hermite polynomial of positive even degree has conditional mean zero. The degree-two contribution to the expected $F$ is $`(2/\pi)\sum_{i\lt j}A_{ij}\widehat F(ij)`$. In degree four the contributing two covariance pairs have disjoint endpoints. A repeated endpoint would have degree two, and the diagonal of $A$ is zero. The contribution is $`(2/\pi)^2`$ times
```math
 \sum_{i\lt j\lt k\lt l}\widehat F(ijkl)
 (A_{ij}A_{kl}+A_{ik}A_{jl}+A_{il}A_{jk}).
```
The Walsh formula above evaluates it using just the numbers of double and single touched pairs in each bank. The absolute remaining error is at most
```math
 \sqrt{\mathop{\mathrm{Var}}\nolimits_{0}(F)
 [\det(I-A^2)^{-1/2}-1-T/2-T^2/8-\mathop{\mathrm{tr}}\nolimits(A^4)/4]} .
```
Here $`\mathop{\mathrm{Var}}\nolimits_0(F)=1.6980194\ldots`$ is an exact binomial sum. The three eigenvalues of $A$ come directly from the displayed polynomial in $B$. Using rational square-root brackets and $`333/106<\pi<355/113`$, the certified normalized mean at $`D_0,R=64`$ is between $`3/32-307\cdot10^{-9}`$ and $`3/32-264\cdot10^{-9}`$. The normalized remainder is below $`19\cdot10^{-9}`$.

## Producing a named word

Pad every input of degree at most $`D_0`$ to a certified degree between its actual maximum and $`D_0`$. The choice $`D_0,R=64`$ alone works for this entire range. Compute the real paths and their integer coefficients after a common scaling. At a real vertex of degree $d$ the aggregate variance in the missing branches at depth $`h\ge1`$ is $`(D-d)w\kappa^{h-1}`$. Express $(D-d)w$ as a sum of integer squares using its base-four digits. Multiplication of these coefficients by $`(\sqrt\kappa)^{h-1}`$ supplies the full variance. Share each such group of labels among all real roots that see that sphere. This implements the complete local covariance with a finite number of integer seed coefficients.

Greedily color the seed labels so all distinct labels visible at one pivot receive distinct colors. With degree and radius fixed, each label can conflict with only a constant number of others. Using one independent normal per color preserves that pivot's sixty-dimensional marginal, and hence preserves the strict mean. Some open sign chamber gives a strictly passing word. With $C$ colors and integer coefficient height $H$, the previous chamber bound gives an integral direction of maximum norm at most $`(C+1)!\,H^C`$ in that chamber. Enumerate directions, optimize every pivot, and evaluate the actual clauses. The cap, radius, color bound and coefficient heights are constants independent of the input length. This deterministic construction runs in polynomial time, with large constants, and checks its degree and neighborhood hypotheses before enumeration. An input-supplied designation is sufficient. Existing signed-multiplicity recognition also works when it identifies the shore. On either full printer parse the ordinary labels, recover the original name map and lift the word with its exact old loss. [Integer chambers](the-minimum-gaussian-radius-for-the-ordinary-clause-cutoff.md) · [Original-to-native loss identity](local-degree-transfer-for-five-row-source-loss.md)

## A common covariance has a finite-degree limit

Fix a regular high-girth layout. At each site draw a centered unit-variance Gaussian field linear in independent local Gaussian seeds. Assume the vector of the sixty *literal* fields has one covariance $`\rho_i`$ on each of the three pair types, the same at every pivot. Other local coefficients and correlations can be different. Group the independent seeds by location, with each group affecting sites within a fixed radius of that location. Take girth sufficiently large that the support of each seed and its incident interactions lie in a factor tree. Independent blocks at variables, factors or incidences all satisfy the locality requirement when their radii are fixed.

For any symmetric zero-diagonal slot test $H$ with entries $`h'_j`$ on the three types, put $`w'=\sum_j k_j(h'_j)^2`$. Form the raw weighted adjacency that sums its signed conjugate over the pivots. On a tree orient toward a fixed end. Each variable has $D-1$ child factors, with one distinct parent for each child variable. The squared weights from a parent variable to all its children sum to $(D-1)w'$. The parent-to-child shift has norm at most $`\sqrt{(D-1)w'}`$, since child lists are disjoint. Add its transpose. Sibling interactions are block diagonal, each block a signed principal submatrix of $H$ with one port removed. For every finitely supported vector the resulting quadratic form per squared norm lies between $`-2\sqrt{(D-1)w'}+\lambda_{\min}(H)`$ and $`2\sqrt{(D-1)w'}+\lambda_{\max}(H)`$. A finite tree neighborhood embeds into this oriented extension.

Apply the lower bound to each local seed profile on the actual graph and sum. The sum of their squared norms equals the number $2s/D$ of exterior sites. Each unordered pair contributes twice to the quadratic form, and $s=30P$ for $P$ pivot stars. Consequently
```math
 \sum_j k_j h'_j\rho_j
 \ \ge\ \frac{-2\sqrt{(D-1)w'}+\lambda_{\min}(H)}{D}
```
with the corresponding upper bound. Taking $`h'_j=\rho_j`$ in the upper inequality and using $`\|H\|\le\sum k_j|\rho_j|\le\sqrt{59\sum k_j\rho_j^2}`$ gives
```math
 T=60\sum_j k_j\rho_j^2
 \ \le\ 60\big[(2\sqrt{D-1}+\sqrt{59})/D\big]^2 .
```
Taking $h'=h$, the true Walsh coefficients, gives the needed lower bound on the normalized degree-two contribution. The least eigenvalue of the corresponding slot test is the minimum of $`h_1+28h_2\pm30h_3,\ h_1-2h_2,\ -h_1`$, by the bank, mate-even and mate-odd subspaces.

The normalized fourth-degree contraction prior to the factor $`(2/\pi)^2`$ is a **positive definite quadratic form** in the three covariances. Compute its matrix by evaluating the displayed four-slot sum at the unit vectors and their sums. Its first two leading principal minors exceed $7/1000$ and $8/1000$, respectively, and its determinant lies between $33/10^6$ and $34/10^6$, by rational arithmetic. It can only raise the price. The remaining squared Gaussian-density tail is at most $`5T^3/[16(1-T)]`$ for $`T<1`$. Indeed $`\mathop{\mathrm{tr}}\nolimits(A^{2j})\le T^j`$, so coefficientwise the series for $`\det(I-zA^2)^{-1/2}`$ is bounded by $`(1-zT)^{-1/2}`$, by taking logarithms and exponentiating nonnegative coefficients. Its coefficients from order three on are at most $(5/16)T^j$.

At $`D=1{,}352{,}000`$, these estimates give a normalized mean exceeding $`3/32+18\cdot10^{-9}`$. The lower bound increases at larger $D$. At $`D=29{,}236{,}594`$ it exceeds $3/32+0.0001209$. Changing one independent local block affects only a bounded number of optimized star costs at fixed degree and locality radius. Bounded differences therefore gives $`\exp[-\Omega(s)]`$ probability of a strict pass from fresh seeds, also after polynomially many trials with uniformly bounded radius. The proof applies to every such layout and every signing with the stated field symmetry. Detected global sign patterns and algorithms using more general local laws are outside this upper-limit theorem.

The leading improvement coefficient is sharp within these common-covariance local Gaussian fields. For any fixed rational slot matrix $B$ with constant squared row norm, first let the field radius grow at fixed $D$ and use normalized coefficients slowly varying between adjacent shells. The two leading covariance terms above give $`\rho_j=2B_j/\sqrt{Dw}+O(D^{-1})`$ in the radius limit as $D$ grows. Real coefficients may be approximated by rational ones at each fixed $D,R$. Choose $`B_j=-h_j`$. The price becomes
```math
 \mu-\frac{4\sqrt{w_h}}{\pi\sqrt D}+O(D^{-1}).
```
The tree lower bound with $h'=h$ and $`T=O(D^{-1})`$ gives the matching leading term uniformly in the local field radius once the girth contains its support. For growing-girth families with optimum at least $`\mu-\epsilon`$, the constructive direction requires $`\liminf_{\epsilon\downarrow0}\epsilon^2D(\epsilon)\ge16w_h/\pi^2=0.0319349212\ldots`$, in the convention of taking arbitrarily large instances at each fixed degree. The earlier squared coefficient was $`0.0211223\ldots`$. The registered randomized hardness construction gives a sufficient coefficient $`\log 2`$. [Degree construction and comparison](a-regular-exterior-shore-in-the-randomized-balanced-gap-reduction.md)

The regular-tree linear-factor approximation is established in Csóka, Gerencsér, Harangi and Virág (2015, Theorem 3). Chen, Huang and Marwaha (APPROX/RANDOM 2026) study nonlinear message passing for random CSPs at large density, including a quantum comparison for even predicates under their Assumption 1. Here the three signed coefficients, finite-degree price, all-signing constructor and covariance-class lower bound are proved directly on the ordinary balanced rows. [Regular-tree Gaussian factors](https://doi.org/10.1002/rsa.20547) · [Random-CSP theorem and hypotheses](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.78)

## Finite checks

Direct Walsh transforms on every word through three pairs per bank checked 4,368 coefficients and 1,132 quartic contractions. The density enclosure contained 28 independently priced binomial/angle laws. Explicit signed sums of sixty independent branches checked 5,490 covariance entries, including the stated degree and radius. The degree selection and upper price passed 184 bracket checks.

For literal outputs take 120 pivot stars indexed by the vertices of $`K_{60,60}`$. Its 3,600 edge names are the exterior sites, each used twice. Shuffle the pairs, signs and slots within each balanced star. Both constant exterior words lose 480 clauses after optimal pivot repair. The computed covariance agreed in 12,810 comparisons on the actual colored linear forms. Against the strict cutoff 337.5, the named ordinary word lost 323 of 3,600 clauses. After independent site gauges, identifier permutations and row shuffles, the bare word lost 335 of 68,400 microscopic clauses and the decorated word lost 320 of 90,000. The next radius correctly rejected this finite graph's short cycles. The 1,337,313-degree endpoint is certified by the rational tree calculation. [Exact verifier and physical replay](../experiments/check_cross_row_gaussian_waves_on_balanced_pivot_stars.py)
