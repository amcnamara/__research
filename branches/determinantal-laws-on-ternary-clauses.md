# Determinantal occupation laws on signed ternary clauses

Let $K$ be any finite Hermitian matrix with $`0\preceq K\preceq I`$ and $`K_{ii}=1/2`$. Its determinantal occupation bits $`N_i`$ satisfy $`\Pr[N_i=1\ (i\in T)]=\det K_T`$. Permit arbitrary site flips $`g_i\in\{\pm1\}`$ and use physical spins $`X_i=g_i(2N_i-1)`$. If one also flips **all** spins with one independent fair coin, its marginals on every set of at most three sites can be reproduced simultaneously by a mixture of fair signed matching charts. Without this final symmetry genuine three-site effects exist. Nevertheless on the even-order Latin carry clauses every such unsymmetrized occupation law has mean at least $(q^2-2q)/8$, and its probability of achieving the angular sampler's mean $q^2/16$ is exponentially small in $q$. All bounds allow the kernel and site flips to depend on the entire signed input. [Determinantal probability measures, Lyons](https://arxiv.org/abs/math/0204325) · [Native angular sampler](rounding-circle-clause-parities.md)

## The matching polytope controls the symmetric means

Set $A=2K-I$. It is Hermitian, zero-diagonal and has spectrum in $`[-1,1]`$. Expanding the determinant in principal minors gives $`\mathbb E\prod_{i\in T}(2N_i-1)=\det A_T`$. Thus the singles vanish, and the pair moments before the site flips are $`-x_{ij}`$ with $`x_{ij}=|A_{ij}|^2`$. These nonnegative edge weights lie in the ordinary matching polytope. The vertex sum is $`(A^2)_{ii}\le1`$. For an odd vertex subset $U$, the compression $`A_U`$ is a traceless Hermitian contraction. Its eigenvalues have equal total positive and negative magnitude, each total at most the smaller number of positive and negative eigenvalues. Thus $`\mathop{\mathrm{tr}}\nolimits(A_U^2)\le\sum|\lambda|\le |U|-1`$, giving $`\sum_{i\lt j\in U}x_{ij}\le (|U|-1)/2`$. These are precisely Edmonds' remaining inequalities. [Edmonds, maximum matching polytope](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p125_A1b.pdf)

Take a distribution of matchings with edge marginals $`x_{ij}`$. For every selected pair prescribe spin product $`-g_i g_j`$, and orient the pairs and unmatched sites independently and fairly. This recreates every signed pair moment. Singles and triple moments vanish in both symmetric laws, so the complete ternary marginals agree by Walsh inversion. Conversely each individual matching chart comes from a balanced determinantal kernel. Use the $`2\times 2`$ rank-one projection with all entries $1/2$ at each matched pair and the scalar $1/2$ at each other site. Choose a flip at one endpoint of each pair to realize its prescribed sign.

For raw weights $`w_C\ge0`$, forbidden signs $`b_{Ci}`$, total weight $W$ and $`J_{ij}=\sum_{C\supset ij}w_C b_{Ci}b_{Cj}`$, the minimum mean loss over the symmetric determinantal class is therefore exactly
```math
\frac18\left(W-\max_{M\text{ matching}}\sum_{ij\in M}|J_{ij}|\right).
```
The convex hulls of the two families of ternary marginal tables agree. A single determinantal kernel need only give the one-way representation above to establish the optimization identity. [Constructing the weighted chart and an actual word](constructing-source-flats.md)

## A computable bound for the cubic term

For $`C=\{i,j,k\}`$ the unsymmetrized triple moment before the flips is
```math
t_C=\det A_C=2\mathop{\mathrm{Re}}\nolimits(A_{ij}A_{jk}A_{ki}).
```
Up to negation the eigenvalues of $`A_C`$ are $u,v,-u-v$ with $`u,v\ge0`$ and $`u+v\le1`$. In particular
```math
|t_C|\le\tfrac14,\qquad
|t_C|\le\tfrac13(u^2+uv+v^2)=\tfrac13\sum_{ij\subset C}x_{ij}.
```
The first bound uses $`uv(u+v)\le (u+v)^3/4`$; the second uses $`3uv\le u^2+uv+v^2`$. Both are sharp. Expanding each actual clause indicator as $`2^{-3}\prod_{i\in C}(1+b_{Ci}X_i)`$ and writing $`W_{ij}=\sum_{C\supset ij} w_C`$, the matching-polytope inclusion gives, without the global flip,
```math
\mathbb E V\ \ge\ \frac18\left(W-\max_{M\text{ matching}}\sum_{ij\in M} (|J_{ij}|+W_{ij}/3)\right).
```
For unweighted linear scopes any pair occurs at most once. On $m$ clauses and $n$ sites this gives $`\mathbb EV\ge m/8-n/12`$. On the full cyclic Latin table $`(A_i,B_j,C_{i+j\bmod q})`$ the bound is $(q^2-2q)/8$. For every signing whose preferred parities are the even-order carries, the angular law has mean $q^2/16$. It strictly improves on every balanced Hermitian determinantal occupation law for $`q>4`$. [The carry construction on the same scopes](rounding-circle-clause-parities.md)

## Sharpness and the effect of keeping the odd moments

Take $q=2h$ with $h$ odd. For each $`i=0,\ldots,h-1`$ group together the two $A$ modes at $i,i+h$, the two $B$ modes at $i,i+h$, and the two $C$ modes at $`2i\bmod h,(2i\bmod h)+h`$. These are disjoint six-mode groups because doubling permutes the residues mod $h$. In each of its three pairs take the orthonormal modes $+$ and $-$ with vectors $`(1,1)/\sqrt2`$ and $`(1,-1)/\sqrt2`$. Define $A$ to interchange $`A_+`$ with $`B_+`$, $`A_-`$ with $`C_+`$, and $`B_-`$ with $`C_-`$. One may negate both directions of any interchange. In the physical basis $A$ is a real zero-diagonal involution and $K=(I+A)/2$ a balanced projection. Cross-layer entries within each block have modulus $1/2$. All others vanish.

Each fully internal Latin triple has $`|t_C|=1/4`$. Its sign is constant on the four such triples of a block: with within-layer indices $`\alpha,\beta,\kappa\in\{0,1\}`$ it is $`(-1)^{\alpha+\beta+\kappa}`$ times the product of interchange signs, and $`\kappa=\alpha+\beta+\lfloor2i/h\rfloor\pmod2`$. Choose the interchange sign to make it positive. If the forbidden patterns are all minus on all $q^2$ clauses, then $`|J_{ij}|=1`$ on every cross-layer edge. Their squared entries sum to $3q/2$ since $A^2=I$, and the sum of the native triple moments is $h=q/2$. Thus $`\mathbb EV=(q^2-2q)/8`$ attains the bound exactly. At $q=2$ this gives a zero-loss determinantal law on four distinct linear triples, while the least symmetric mean is $1/8$. For all these $q$ the best symmetric mean is $(q^2-3q/2)/8$, since the complete tripartite edge graph has a perfect matching (use $h$ disjoint edges between each pair of layers).

For a calibration with the carry parity itself, set all three forbidden spins on a cell equal to $`-(-1)^{\lfloor(i+j)/q\rfloor}`$. The pair coefficients stay positive. Within each of the $h$ blocks the four target parities have odd product, hence a three-to-one majority. Choose the sign of $`t_C`$ to agree with the majority. Each block then contributes $1/2$ to the signed cubic gain, giving raw mean $(q^2-7q/4)/8$. The unsymmetrized gain over the best symmetric chart is $q/32$, even on these carry signings. The angular law has an order-$`q^2`$ gain over these determinantal proposals. The examples with arbitrary signs and with prescribed carries concern means; the following estimate also applies to the measured words.

## A lower-tail bound using the native occurrence weights

Let $`D=\max_i\sum_{C\ni i}w_C`$. For any determinantal kernel and deterministic site flips,
```math
\Pr[V\le\mathbb EV-t]\le \exp\!\left(-\frac{t^2}{2nD^2}\right)\qquad(t>0,D>0).
```
Balance is required for the preceding mean bounds. The concentration argument itself permits biased kernels.

To prove it reveal occupations sequentially. At any history the remaining kernel is still a Hermitian positive contraction. If the next diagonal is $`s\in(0,1)`$ and its column off that site is $v$, conditioning the bit to one gives $`K_1=K_{\rm rest}-vv^*/s`$ by the Schur complement on inclusion events. Conditioning to zero gives $`K_0=K_{\rm rest}+vv^*/(1-s)`$ by total probability on the same events (the determinant is affine under a rank-one update). Both are positive contractions by the Schur complements in $K$ and $I-K$ and the respective one-sided updates. With $`B=K_0-K_1`$ we have $`B\succeq0`$ and $`\mathop{\mathrm{tr}}\nolimits B=\|v\|^2/[s(1-s)]\le1`$ by $`K^2\preceq K`$. Deterministic revealed bits incur no martingale fluctuation.

For a remaining forbidden pattern requiring ones on $S$ and zeros on $T$, put $`U=S\cup T`$. Its probability under kernel $H$ is $`(-1)^{|T|}\det(H_U-I_T)`$ by inclusion-exclusion. Here $`I_T`$ is the diagonal projector on $T$ in those coordinates. Along the segment from $`K_1`$ to $`K_0`$, $`H_U-I_T`$ is Hermitian with spectrum in $`[-1,1]`$. Its adjugate therefore has operator norm at most one, including at singular matrices. Differentiating the determinant along this segment bounds the absolute probability change by $`\mathop{\mathrm{tr}}\nolimits B_U`$. This remains true after any earlier pins and physical bit flips since they just select the remaining forbidden pattern or make the event impossible. Among clauses missing the exposed bit the sum of weighted changes is at most $`D\mathop{\mathrm{tr}}\nolimits B\le D`$. Clauses containing it cost at most another $D$. Each Doob increment thus has conditional range at most $2D$, and the stated bound follows by the conditional Hoeffding inequality.

On an even Latin table with $`q\ge8`$, $n=3q$, $D=q$ and $`\mathbb EV-q^2/16\ge q^2/32`$. Hence
```math
                \Pr[V\le q^2/16]\le e^{-q/6144}.
```
On the carry image this is the precise raw mean available from the angular construction. All uniform bounds survive mixtures whose individual components meet the stated assumptions, including optional global complement symmetrization. Merely requiring the mixture's one-site marginals to be fair is weaker: a mixture of deterministic kernels can represent any word law.

The [finite checker](../experiments/determinantal_ternary_clauses.py) enumerates occupations in the six-mode projection, its flipped symmetric ternary laws, and the conditional rank-one update. It checks 10,240 signed ternary atom comparisons, 414 conditional cylinder inequalities, three complex Hermitian cycles and 2,288 actual Latin cells across the two calibrations through order 22. Reproduce with `python3 experiments/determinantal_ternary_clauses.py`.
