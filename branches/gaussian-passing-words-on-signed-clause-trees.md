# Passing words from local correlations in a signed ordinary source

Let $`s>0`$ proper ordinary three-literal clauses have at most 108 occurrences per site. If the incidence graph has girth greater than 262, a bounded-time classical randomized algorithm returns a word losing strictly fewer than $3s/32$ clauses with probability greater than $2/3$. The signs are arbitrary. The algorithm takes the signed clauses or either shuffled, arbitrarily site-switched five-row print. On a print it produces all physical bits and verifies the same loss, measured against the **number of source clauses**. It requires no satisfying assignment. The conclusion still holds if at most $s/32768$ clause-centered incidence balls of radius 129 contain a cycle. At occurrence at most 25, incidence girth at least eight already suffices.

Thus the large-girth class through degree 108 has no $3s/32$-far signing. This extends the constructive coverage beyond the three-occurrence perfect-word result. The original gap problem still includes larger bounded occurrences and short cycles. A centered radius-bounded Gaussian filter with a common transported edge correlation has an exponential passing obstruction already at degree 109 on large-girth regular inputs. The obstruction has a perfect-word control on the same inputs. [Original verifier and cold reduction](sat-loss-at-five-row-private-junctions.md) · [Three-occurrence perfect words](unconditioned-native-sampling-at-three-ordinary-occurrences.md) · [Growing bounded-occurrence far signings](linear-degree-zero-loss-on-the-printed-five-row-gap.md)

The independent finite-radius calculation sharpens the sufficient incidence girth to 188 and the optimal primal radius for its equivariant Gaussian mean to 46 at degree 108. It supplies a deterministic witness constructor. The bounded-time random draw below additionally prices exceptional cyclic balls and the degree-109 obstruction for arbitrary locally supported columns with common transported pair correlation. [Finite-radius theorem and deterministic implementation](the-minimum-gaussian-radius-for-the-ordinary-clause-cutoff.md)

## An actual row in either orientation

Write $`X_v=(-1)^{x_v}`$, and let $`f_{Cv}`$ be $+1$ for a positive literal and $-1$ for a negative one. The failure indicator is $`\prod_{v\in C}(1+f_{Cv}X_v)/8`$. Global symmetry $`X\sim-X`$ cancels the odd monomials. For unit coefficient vectors $`w_v`$, round $`X_v=\mathop{\mathrm{sign}}\nolimits\langle w_v,G\rangle`$ with independent standard normal coordinates. The bivariate sign formula follows by measuring the angle between the two vectors in their plane. Put $`\rho_{uv}=f_{Cu}f_{Cv}\langle w_u,w_v\rangle`$. Then
```math
       p_C=\frac18+\frac1{4\pi}\sum_{\{u,v\}\subset C}\arcsin \rho_{uv}.
```
A common $`\rho`$ suffices exactly when $`\rho<-\sin(\pi/24)`$ for the mean to beat the cutoff. For any word and its complement at most one fails a specified clause. Their better literal score is available to the algorithm.

Thompson, Parekh and Marwaha give explicit radial vectors and hyperplane rounding on regular graphs of high girth. Their August 2021 v1 appeared in SOSA 2022. Csóka, Gerencsér, Harangi and Virág developed the approximating local Gaussian construction on regular trees. Every source clause here inserts a triangle into the variable graph, including a same-shell edge. We calculate its signed contribution and the absolute source verifier below. The earlier source-energy bound uses a promise about a satisfying assignment's parity errors. [SOSA paper](https://arxiv.org/abs/2108.12477v1) · [Regular-tree Gaussian processes](https://arxiv.org/abs/1305.3977v1) · [Source-energy rounding](rounding-low-order-clause-energy.md)

## The signed finite filter

Temporarily fill each unused occurrence up to degree $D$ with a private clause and two fresh sites. Grow that branch far enough to supply the desired radius. These sites supply randomness only. A variable step crosses one clause. In the regular incidence tree the shell sizes about a site are $`N_0=1`$ and $`N_j=2D b^{j-1}`$ for $`j\ge1`$, where $b=2(D-1)$. At distance $j$ attach the coefficient $`a_j`$ times the product of the two literal signs at each step on the path. Branch signs can all be positive. Site switches conjugate the real path signs by the signs at their two ends. On a tree, site and clause switches gauge all incidence signs to positive. Thus the signed pair covariance is the unsigned calculation on the regular local tree.

For $`R\ge2`$, take $`a_0=0`$, $`a_j=(-1)^j g_j/\sqrt{N_j}`$ for $`1\le j\le R`$, and zero elsewhere, with $`g_j=j(R+1-j)`$. Write $`V=\sum g_j^2`$ and $`h_R=\sum_{j=1}^{R-1} g_jg_{j+1}/V`$. Seen from the three sites of a distinguished clause, each has $b^h$ sites at depth $h$ in its own outside branch, including itself at zero. For two endpoints the covariance and variance are
```math
      \sum_{h\ge0}b^h(2a_ha_{h+1}+a_{h+1}^2),\qquad
      \sum_{h\ge0}b^h(a_h^2+2a_{h+1}^2).
```
The last summand of the covariance counts the third branch of the same clause. Equivalently each nonzero shell has one parent, one sibling and $b$ children per vertex. Dividing gives
```math
                \rho_R(D)=\frac{1-2\sqrt b\,h_R}{2D}.
```
Every coefficient used for a clause lies in its incidence ball of radius $2R+1$. Acyclicity of that ball suffices, even if branches meet beyond it. At other clauses choose a shortest path per reachable site with fixed ties. The good clauses still have the calculated law. The bad clauses have failure probability at most $1/2$ by global symmetry.

At $R=64,D=108$ the exact rational $`h_R`$ gives mean loss in $`[.093717443,.093717444)`$. For smaller $`D\ge26`$ the same upper bound holds, verifiable by the finite radical comparisons in the checker. For $`D\le25`$ instead take $`a_0=8,a_1=-1`$. An edge has variance $64+2D$ at either end and signed covariance $-15$ when no other common neighbor is present. A repeated site pair or a further common neighbor creates an incidence cycle of length four or six. At $D=25$ the resulting loss is in $`[.093496486,.093496487)`$. For maximum occurrence below three use $D=3$. Girth greater than 262 gives acyclic clause balls of radius 129 by the breadth-first tree criterion. These are sufficient radii and girths.

## Compressing the missing sites

All artificial seeds at depth $`h\ge1`$ below real site $u$ share their coefficient at every real root $v$, including the common sign from $v$ to $u$. Their count is $`m_{u,h}=2(D-d_u)b^{h-1}`$. Replace their sum with one independent normal multiplied by $`\sqrt{m_{u,h}}`$. Their distance from $v$ is $`\mathop{\mathrm{dist}}\nolimits(v,u)+h`$. This preserves their joint contribution at all real roots. Giving each root independent private corrections would destroy the neighboring covariance. On cyclic inputs consistently extend the chosen real shortest path to $u$ down each of its private branches.

Rescale all radius-$`R\ge2`$ coefficients by $`\sqrt{2D b^{R-1}}`$. The magnitude at distance $`j\ge1`$ becomes $`g_j\sqrt{b^{R-j}}`$. Include multiplicity inside the radical and replace each positive square root of an integer $k$ by $`2^{-40}\lfloor 2^{40}\sqrt k\rfloor`$, computed by integer square root. Common powers of two can be suppressed. This is relative error at most $`2^{-40}`$ in each nonzero coefficient, hence in the norm of the error row relative to the original row. The angle of the two rows is at most $`\arcsin(2^{-40})`$, by the distance from one unit vector to the ray of the other. Under the same exact Gaussian the sign disagreement is at most $`2^{-40}`$. Zero coefficients remain zero. In the radius-one formula only the branch multiplicities need square roots.

The implementation uses at most $n+Rn$ seeds for $n$ real sites. Breadth-first searches determine the signed paths to radius $R$. For each seed owner $u$ and needed distance $d$, first sum its private-depth contributions and reuse this value at all roots at distance $d$. This takes $O(nR^2+n(n+s))$ arithmetic operations plus seed generation at fixed $D,R$. Path signs, weights and final fields use polynomially many bits. Sparse physical names are compressed before packing the literal completion.

## Bounded random bits and original verification

Set $`B=48+2\,\mathrm{bitlength}(N)`$, with $N$ the actual seed count. Let $T$ be the first power of two strictly above $`\lfloor\sqrt{2(B+3)}\rfloor`$. Each trial chooses the midpoint $z$ of a uniform mesh cell of width $`2^{-B}`$ in $`[-T,T]`$. Accept with a dyadic probability $q(z)$ obtained by rounding down an approximation to $`e^{-z^2/2}`$. Use at most $8T(B+2)$ trials per seed and return zero on exhaustion.

The acceptance calculation is all integer. Put $u=z^2/2$ and $`M=2^{B+2}T^4`$. Start from $1-u/M$ rounded down to $`F=B+\log_2 M+4`$ binary places and repeatedly square with downward rounding until exponent $M$. Round the answer down to $B$ places. Since $`u/M<1/2`$,
```math
   0\le e^{-u}-(1-u/M)^M\le u^2/M .
```
This follows from $`-a-a^2\le\log(1-a)\le-a`$ for $`0\le a\le1/2`$. Squaring on $`[0,1]`$ is 2-Lipschitz, so all fixed-point errors before the final rounding add to at most $`2M\,2^{-F}`$. Consequently $`0\le e^{-u}-q(z)<2\,2^{-B}`$. The fast rejection when a ticket exceeds $`2^{-\lfloor u\rfloor}`$ gives the identical decision.

Couple one trial to a continuous uniform point in its mesh cell. The Gaussian kernel $`e^{-x^2/2}`$ has derivative of magnitude at most one, so the two acceptance kernels differ by at most $`3\,2^{-B}`$. The continuous acceptance rate on the interval exceeds $1/(2T)$, as seen on $`[-1,1]`$. Hence the normalized accepted cell laws differ in total variation by at most $`12T\,2^{-B}`$, dividing the unnormalized error and the normalizer error by the continuous acceptance rate. The discrete acceptance probability is at least $1/(4T)$. Bounded-trial failure and Gaussian tails outside the interval each cost at most $`2^{-B}`$. We can couple an implemented seed to a true normal within $`2^{-B}`$, except with probability at most $`(16T+3)2^{-B}`$.

Couple all seeds. On success the error in any field is at most $`\sqrt N2^{-B}`$ times the norm of its rounded coefficient row. For a Gaussian normalized by that norm the mass in this interval around zero is at most $`\sqrt N2^{-B}`$. Thus each clause's loss expectation increases by at most
```math
  N(16T+3)2^{-B}+3\sqrt N2^{-B}+3\,2^{-40}<2^{-31}.
```
Indeed $`T\le 2\sqrt{2(B+3)}`$ and $`N\le2^{(B-48)/2}`$ give the strict bound already at $B=50$, decreasing thereafter apart from the fixed last term. Ties on the finite grid may have positive probability and are included.

With good-clause loss $p$ and bad fraction $`\beta`$, the expected loss fraction of the better global orientation is at most
```math
             p+(1/2-p)\beta+2^{-31}.
```
In particular $`\beta\le2^{-15}`$ gives mean strictly below $(3/32)(1-1/6000)$ throughout the stated degree range. Markov's inequality gives strict passage with probability at least $1/6000$ in one trial. Up to 8,192 independent trials give success greater than $2/3$. The algorithm verifies every returned word and has a polynomial cap even outside the stated coverage. More generally any fixed positive margin in the displayed estimate suffices, with precision and repetitions adjusted to it. The exact per-edge arcsine formula also applies on a cyclic input using its computed normalized Gram matrices.

The physical decoder certifies its signed coordinate map by reprinting every row. For old bit values on a clause with literal truths $u,v,w$, set the four consecutive path values to $`0,u,u\lor v,1`$ and use the native helper section. This loses precisely one row if all three literals are false, and zero otherwise. The original row score is evaluated again on the returned physical names. If an externally named once-used source and its right helper exchange roles under reconstruction, the original source loss is still bounded above by this physical score by the pointwise completion inequality. The output certifies the upstream strict test even when the old formula is unsatisfiable. A general verified constructor for all YES inputs at this gap would decide the source promise after amplification. The degree and geometry restrictions here leave that premise open. [Verified native word identity](local-degree-transfer-for-five-row-source-loss.md) · [Code](../experiments/gaussian_witnesses_on_signed_ordinary_triples.py)

## The boundary for common correlations

The limit $`h_R\to1`$ follows from $`2(1-h_R)=\sum_{j=0}^R(g_{j+1}-g_j)^2/\sum g_j^2=O(R^{-2})`$, taking zero endpoints. The best limiting signed correlation in this class is
```math
             -a_D=\frac{1-2\sqrt{2(D-1)}}{2D}.
```
For the lower bound point the infinite incidence tree toward an end. Every clause has one parent site and two child sites. For a finitely supported real vector $f$ on sites let $`P_C`$ be its value at the parent and $`L_C`$ the sum at the children. Each site parents $D-1$ clauses and occurs once as a child. Therefore $`\|P\|=\sqrt{D-1}\|f\|`$, $`\|L\|\le\sqrt 2\|f\|`$. For $`D\ge3`$ the reverse triangle inequality gives
```math
 \sum_C\Big(\sum_{v\in C}f_v\Big)^2
             \ge(\sqrt{D-1}-\sqrt2)^2\|f\|^2.
```
Subtract the $D$ diagonal terms per site to obtain the variable adjacency quadratic form. Its bottom is at least $`1-2\sqrt b`$. Apply this to each column of coefficients for an independent seed supported in a ball, including all incident clauses of that support in the tree embedding. A signed tree gauge gives the same inequality per column. Summing columns on a regular finite graph with sufficiently large girth, and normalizing all site variances to one, gives $`2D\rho\ge1-2\sqrt b`$ whenever the transported pair correlation is the same at every clause edge. Nonradial coefficients are allowed. The increasing-radius profiles attain the bound in the limit.

At degree 109 every such filter has mean loss at least $`.093817191>3/32`$, and $`a_D`$ decreases thereafter by differentiation. On a connected sufficiently large-girth regular graph take **all literals positive**, so the all-one word is a perfect input-only control. Group independent local seed coordinates by their host site or clause. Changing one group affects at most a constant number of loss indicators, bounded using the fixed degree and radius. There are $O(s)$ groups. Bounded differences about the calculated mean show that a raw centered Gaussian write passes with probability $`e^{-\Omega(s)}`$. Scoring both complements or polynomially many such filters of uniformly bounded radius preserves the exponential upper bound. The same proof applies to each fixed signing under the same locality and common-correlation hypotheses. A nonzero mean, an input-dependent repair, or general nonuniform pair correlations require a different calculation.

Connected regular controls of arbitrarily large size and any fixed girth exist via finite covers of $`K_{3,D}`$. To see the required girth, take a ball of reduced words in the free generators off a spanning tree. Left multiplication by each generator on the ball is a partial bijection and extends to a permutation. Each nonidentity reduced word up to the length bound moves the identity. The regular cover by the resulting finite permutation group has no cycle below the bound. Connected cyclic covers then give unbounded size.

The [checker](../experiments/check_gaussian_witnesses_on_signed_ordinary_triples.py) encloses all 106 covered degree prices with rational arithmetic, compares 49 independent edge-rooted recurrences, tests 1,632 integer Gaussian thresholds and 16,384 bounded draws, and compares explicit padding against compressed Gram entries and switched sign transports. On connected tripartite sources use the scopes $`(A_i,B_{i+d},C_{i+2d})`$ for distinct positive powers of two $d$, modulo odd $`q>4\max d`$. Two shared sites would give equal steps. A six-cycle would give a three-term arithmetic progression of steps, which forces equality. Steps 1 and 2 connect all sites. Actual passing tests include 4,168 signed clauses and an irregular tree with a real 108-occurrence hub. The latter uses 14,041 shared seeds. The checker counts 401,368 physical row evaluations across native lifts, shuffled prints and the eight-corner obstruction. Both actual physical printers are decoded at the degree-108 hub. A separate connected example has nine cyclic radius-three balls among 1,032 rows and passes the literal verifier. The large regular degree-108 and degree-109 claims come from the tree and concentration proofs.
