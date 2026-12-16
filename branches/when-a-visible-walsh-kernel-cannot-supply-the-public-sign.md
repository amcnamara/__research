# When a visible Walsh kernel cannot supply the public sign

December 16, 2026. QBIAS on the [public four-site switches](when-four-site-switches-carry-the-entire-forced-sign-problem.md). Start from the [actual recovered checks](paying-for-an-orientation-by-relations-on-the-recovered-tables.md#the-graph-can-be-read-in-both-directions), including any active old affine equations. Here a single system on the primary bits replaces the subset tables. All the estimates below use the state prepared from the empty mask. In particular an exponentially poor condition number alone would not prove the readout estimate.

* A sparse change of basis makes the exact endpoint readable with constant probability. The polynomial bound needed by the differential equation algorithm fails, even if the clauses can turn on independently with arbitrary complex phases.
* For a singular filter on the same sum of penalties, a signed integral on disjoint triples rules out even inverse-polynomial probability of the true Hadamard outcome. This allows **any** polynomial-size correction vector in the specified column space. The exact kernel has large overlap with the starting ket and the desired readout simultaneously.
* The examples have a cheap positive sign reader by literal counts. Both obstructions concern the indicated preparations.

## The proposed coherent call

Take a singleton old bucket on $n$ primary bits with unique word $T$. Count failed checks by $`H(x)`$. Include every recovered clause and original affine equation separately in this count. We will specify where the arity matters. Write $`d=2^n`$, $`\chi_s(x)=(-1)^{s\cdot x}`$ and use the following two Walsh conventions.
```math
 \widehat f(s)=d^{-1}\sum_x \chi_s(x) f(x),
 \qquad U_{s,x}=d^{-1/2}\chi_s(x).
```
The matrix $`B=U\mathop{\rm diag}(H)U`$ convolves by $`\widehat H`$. Use a positive diagonal $D$ with $`\sum_s D_s^2=1`$. Require $`D_0`$ and $`\sqrt d\min_s D_s`$ at least inverse polynomial and efficient ratios bounded by a polynomial across each supported shift of $B$, in both directions. The operation is
```math
 G=D^{-1}BD,\quad e=|0\rangle,\quad
 x(t)=\exp(-tG)e=D_0 D^{-1}\widehat{\exp(-tH)}.
 \qquad (1)
```
There are at most eight shifts per clause and two per affine equation. Computing each shift, coefficient and public ratio on demand gives sparse access and a polynomial norm bound. For example a sum of individually scaled shifts uses one reversible address and a success rotation, with normalization the number of terms times a common entry bound. Erase the address by projecting back onto its initial uniform superposition. This also works for the adjoint. All diagonal choices used for a circuit must be given with effective precision costs.

The limiting vector $`x(\infty)`$ has entries $`D_0\chi_s(T)/(d D_s)`$. Its norm is polynomially bounded. The amplitude of $T$ after $U$ is at least $`D_0`$ by convexity of the inverse square root applied to $`D_s^2`$. At $`t=2n`$ the error in vector norm is at most $`e^{-2n}D_0/\min_s D_s`$. Alternatively, the unit left null vector $`v_s=D_s\chi_s(T)`$ has $`\langle v,e\rangle=D_0`$ and $`(Uv)_T\ge\sqrt d\min_s D_s`$. The orthogonal projection onto this mode would work too.

[Hari Krovi, v5, Theorem 7 and (6.3)](https://arxiv.org/pdf/2202.01054v5#page=22) charges both the maximum propagator norm on the interval and the largest trajectory norm relative to the final norm. A uniform polynomial upper bound on the former for (1) would suffice on these singleton inputs. Use the polynomial terminal lower bound, a large enough polynomial accuracy and the supplied upper bounds to fix every clock, including on inputs violating the estimate. In fact one may always use finite unitary circuits with outcome registers and inverse gates, with rejected histories left in orthogonal work. [An, Liu, Wang and Zhao, v3, Propositions 6–7](https://arxiv.org/pdf/2211.05246v3#page=16) already price nonnormal systems in the worst case. Here the controls are the actual sparse sign inputs. Neither that oracle lower bound nor the cost of the particular algorithm bounds arbitrary implementations of the normalized endpoint for these inputs.

For either trial apply $U$, verify the recovered word by taking the corresponding full independent transversal, and require success including all requested erasures. Solve the **new** active affine rows on its printed product by binary elimination, verify the resulting word on every actual row and compute the requested masked power sum with the supplied polarity. Use a fair sign on every failure, including no chart solution. Keep the checked candidate and every history needed for the inverse. Use the [original activation cost](one-witness-from-the-average-over-forced-histories.md#construction-cost) for the full two draws, all dormant rows, mask and polarity positions, field arithmetic, and controlled reversal. No resampling of promising histories or knowledge of a chart enters the preparation.

If the preparation succeeds with probability at least $b$ on the singleton images independently of the new history, the conditional mean is at least $`b/144-o(b)`$ for inverse-polynomial $b$. Use width one above the top product dimension, its sole survivor there with no outside survivor and the [same forced-mass bound](paying-for-an-orientation-by-relations-on-the-recovered-tables.md). On any other forced history a verified word has the right answer. A uniform upper bound on the trial's verification probability also bounds the signed mean in magnitude when all other signs are fair. The sufficient result would need all singleton images, including active long rows. The hostile examples already have old width zero. They have polynomial print and question lengths in $n$, so an exponential loss in $n$ is decisive for this prescription.

## A proper singleton

Take a simple bipartite four-regular graph oriented with two edges in and two out at every vertex. Include for each vertex $u$ with out-neighbors $`v,w`$ the clause
```math
 (\neg x_u\lor x_v\lor x_w).
```
Include also the all-negative clause on the vertices of each directed two-step path. All triples are proper. A single nonzero bit would require a successor and then a second successor in the support, contradicting the path clause. Thus $`T=0`$. Any fixed complementation or relabeling of the primary bits is allowed. Complementation conjugates the Walsh operations by a diagonal character, fixing $e$. Relabeling permutes the masks. Work in zero coordinates in the proof.

This control requires no expensive search. Each vertex occurs negatively once at its own outgoing clause and twelve times on paths, positively just twice. Edge orientation forbids two-cycles. Each directed path has a unique center and direction on its three vertices. The sign imbalance after any gauge change gives the solution from the recovered clauses. Check it and use the rest of the coherent call with $`b=1`$. Its actual agreement and inverse costs are the ones just described. The switch conflict graph contains the seven-entry cliques, so a bipartite reader for the conflict graph would not cover the test.

Choose centers pairwise at graph distance at least five. A greedy choice gives $`m=\Omega(n)`$ since the degree is bounded. Retain each center and its two out-neighbors, pinning all other variables to zero. No check can join different triples and there is no directed two-step path inside one triple. Each neighbor's own outgoing clause now tests its bit. On one triple, written in bit order $`u,v,w`$, the energy is
```math
 H_*(x)=x_v+x_w+\mathbf1_{\{x=(1,0,0)\}}. \qquad (2)
```

## The direct path must amplify

First use any positive $D$ as above. Allow the multiplier
```math
 f(x)=\exp\left(-\sum_j z_j\,\mathbf1_{\{\text{check }j\text{ fails}\}}(x)\right)
```
to move continuously from all $`z_j=0`$ to values with $`|f|\le 1/2`$ at every singleton flip. The $`z_j`$ are complex. At some time on the family below,
```math
 \|D_0 D^{-1}\widehat f\|_2\ \ge\ D_0\|\widehat f\|_1
 \ \ge\ D_0\sqrt{\|\widehat{|f|^2}\|_1}
 \ \ge\ \exp(\Omega(n)). \qquad (3)
```
The first two steps are Cauchy–Schwarz and convolution. Restricting bits cannot increase the Walsh one-norm since it adds signed coefficients in groups. On a product the norm multiplies.

Here choose graphs on which all sets of size up to $`\gamma n`$ span at most $`5/4`$ times their size in edges, for some fixed $`\gamma\gt0`$. For existence, superpose four independent uniform perfect matchings on equal sides, orienting two each way. A fixed $s$-set, with $`s\le\gamma n`$, spans more than $`5s/4`$ edges with probability at most
```math
 2^{4s}(2s/n)^{5s/4}.
```
Mark the required left slots and use sampling without replacement in each matching. After multiplying by $`(en/s)^s`$, the bound sums to $`o(1)`$ by choosing $`\gamma`$ sufficiently small and splitting at $`\sqrt n`$. Simplicity has probability bounded away from zero. Indeed after $j$ disjoint matchings, the forbidden positions for the next permutation number $`jn/2`$, with $j$ per row and column. For each fixed $r$ and $`j\ge1`$, the ordered choices of $r$ such positions in distinct rows and columns number $`(jn/2)^r(1+O_r(1/n))`$. The factorial moments of the number hit therefore tend to $`j^r`$ uniformly. Truncated inclusion-exclusion at fixed even and odd orders, then letting the orders grow, gives avoidance probability tending to $`e^{-j}`$.

Let $`a_u=1-\exp(-2\Re z_u)`$ for the outgoing clause of $u$. Take the first time that at least $`s=\lfloor\gamma n\rfloor`$ vertices have $`a_u\ge1/8`$. At ties take any $s$ of these, so the exterior still has $`a_u\le1/8`$. Write $`b_u=\max(a_u,0)`$. Mark a selected vertex bad if
```math
 a_u\gt2b_v b_w+1/32.
```
A good vertex has at least one selected successor. If it has only one, that successor has value at least $`3/8`$, hence if good has both successors selected since $`1/4+1/32\lt3/8`$. Write $`B_0,L_1,L_2`$ for the counts of bad vertices and good vertices with one and two selected successors. In-degree two gives $`L_1\le2(L_2+B_0)`$. The edge count gives $`L_1+2L_2\le5s/4`$, forcing $`B_0\ge s/24`$. Greedily keep linearly many bad centers at mutual distance at least five.

On a retained triple $`|f|^2`$ restricts to
```math
 (1-a_v x_v)(1-a_w x_w)-a_u\mathbf1_{\{x=(1,0,0)\}} .
```
The coefficient at the pair $`v,w`$ is $`a_va_w/4-a_u/8`$. If a neighbor has value below $`-1/16`$, the restricted function already exceeds $`1+1/16`$ somewhere. Otherwise $`a_va_w\le b_v b_w+1/256`$, so the coefficient is below $`-3/1024`$. Its negative contribution costs twice its magnitude in one-norm since the coefficients sum to one. This proves (3) by the product rule.

In particular the actual trajectory and the operator norm in (1) both grow exponentially at an intermediate time. The terminal propagator has polynomial norm by its explicit spectral projection and the exponentially small remainder. A contraction with a specified block equal to the intermediate propagator divided by a scale must use at least the corresponding norm as scale. A history with comparable raw weights on that intermediate vector and the endpoint gives exponentially small final probability after normalization. No such history requirement follows from the original sign task.

## Bypassing the path with an orthogonal projection

Use the unweighted energy and any of the directed graphs above, without the small-set condition. Fix
```math
 D_s=\frac{n^{-2|s|}+d^{-1/2}}{Z},\qquad \sum_s D_s^2=1.
 \qquad (4)
```
Here $`|s|`$ is Hamming weight. The normalizer is bounded by $`(1+n^{-4})^{n/2}+1`$. Ratios on three-bit shifts are at most $`n^6`$. Thus (4) meets the preparation requirements here. A long affine shift could break the ratio bound.

**Readout bound.** For all complex $`c,z`$ bounded in modulus and Euclidean norm respectively by any fixed polynomial in $n$,
```math
 |\langle T|U(c e+Gz)\rangle|\le \exp(-\Omega(n)). \qquad (5)
```
In contrast the exact projection $`v\langle v,e\rangle`$ gives constant amplitude. First prove (5) for $`T=0`$. The term $`c e`$ contributes at most $`|c|/\sqrt d`$.

Put $`w=Gz`$, with polynomial norm, and write the inverse Fourier series of $`Z D w`$ in two ways.
```math
 \begin{aligned}
 p(x)&=\sum_s ZD_s w_s\chi_s(x)=H(x)g(x),
 &g(x)&=\sum_s ZD_s z_s\chi_s(x),\\[0pt]
 p(x)&=p_0(x)+p_1(x),
 &p_0(x)&=\sum_s n^{-2|s|}w_s\chi_s(x),\qquad p_1(x)=(Uw)_x .
 \end{aligned}
```
In particular $`\|\widehat g\|_1\le Z\|z\|_2`$, $`\|p_1\|_2=\|w\|_2`$ and $`p_0(0)+p_1(0)=0`$. It suffices to bound $`p_0(0)`$. Restrict to the $m$ triples of (2), with all other variables zero. This preserves the displayed identity, the value at zero and both norm upper bounds.

### A signed test on the restriction

For $`1/4\le a\le 7/16`$, write $`t_0=3/4`$ and put signed weights $`q_a`$ on the eight words of one triple. At zero give weight $`1-9a/16`$. At the isolated center and the two words with both neighbors one give weight $`-a/2`$. At the other four words give $`a/2`$. The generating polynomial is
```math
 Q_a(t)=\sum_x q_a(x)t^{H_*(x)}
     =1-a(t-t_0)^2 .
```
Inserting any nontrivial triple character changes this polynomial by one of $`-4at,2at(t-1),at(t-1)`$, by direct summation. Write $`t_\pm=t_0\pm1/(8\sqrt a)`$. For $`t_-\le t\le t_+`$, the variable $t$ lies in $`[1/2,1]`$. All shifted and unshifted sums have modulus at most one. Indeed the changes are nonpositive with magnitude at most $`7/4`$, and $`Q_a(t)\ge63/64`$. At both ends every modulus is at most $`\rho=63/64`$. Also the ordinary Euclidean norm of the weight vector $`q_a(x)t^{H_*(x)}`$ is at most $`\rho`$, by bounding its square by $`(1-9a/16)^2+7a^2/4`$ and checking both endpoints of the interval for $a$.

For a function on the restricted cube take the linear functional
```math
 R_a(f)=\sqrt a\int_{t_-}^{t_+}
     \sum_x q_a^{\otimes m}(x)t^{H(x)} f(x)\,\frac{dt}{t}.
```
This is an analysis of an attempted preparation. No sampler for a signed law is assumed.

* On $`Hg`$ the integral is the endpoint difference since $`H t^{H-1}`$ is the derivative of $`t^H`$. Each character of $g$ contributes at most $`2\rho^m`$ in absolute value by the product estimate.
* On $`p_1`$, Cauchy–Schwarz gives at most $`\rho^m\|w\|_2`$, since $`\sqrt a\int dt/t\le1`$.
* On every character the bound in the interior gives at most one, even for a shift covering every star.

Consequently $`|R_a(p_0)|\le\rho^m(2Z\|z\|_2+\|w\|_2)`$ on the whole interval for $a$.

### Cancel all the low shifts at once

Set $`k=\lfloor m/512\rfloor`$, taking $m$ large enough for $`k\ge1`$. Choose $`k+1`$ equally spaced nodes $`a_i`$ including both ends of the interval. Use the Lagrange weights $`l_i=\prod_{j\ne i} a_j/(a_j-a_i)`$ for evaluation at zero. The absolute sum is at most
```math
 \sum_i |l_i|\le (7k/3)^k\,2^k/k!\le 13^k.
```
Write $`R=\sum_i l_i R_{a_i}`$. A character touching at most $k$ triples has exactly the value $`R(1)`$ under this functional.

To see this, put $`y=\sqrt a(t-t_0)`$. The integration interval becomes $`[-1/8,1/8]`$, the measure $`dy/t`$, and the unshifted factor $`1-y^2`$. Expand each shifted factor as the unshifted factor plus its change. A term with $`j\ge1`$ changes, including the denominator $t$, has form
```math
 (1-y^2)^{m-j}a^j t^{j-1} P_j(t),\qquad \deg P_j\le j.
```
After pairing $y$ with $`-y`$, every power of $a$ in this term is an integer between $`1`$ and $j$, since the degree in $t$ is at most $`2j-1`$. Extrapolation kills the term exactly.

For the unchanged product the symmetric average of $`1/t`$ is $`a/(t_0(a-u))`$, where $`u=y^2/t_0^2\le1/36`$. The rational identity
```math
 \sum_i l_i\frac{a_i}{a_i-u}=\prod_i\frac{a_i}{a_i-u}\ge1
```
follows on dividing each summand by the product, leaving the Lagrange basis evaluated at $u$. Thus $`R(1)\ge t_0^{-1}\int_{-1/8}^{1/8}(1-y^2)^m\,dy=\Omega(m^{-1/2})`$, for instance by restricting to $`|y|\le1/(8\sqrt m)`$.

In the original expansion of $`p_0`$, the absolute sum of coefficients of weight above $k$ is at most
```math
 \|w\|_2\left(\sum_{j\gt k}\binom nj n^{-4j}\right)^{1/2}
 \le 2\|w\|_2 n^{-3(k+1)/2}.
```
Every lower weight touches at most $k$ triples. Therefore
```math
 |R(1)p_0(0)|
 \le 13^k\left(\rho^m(2Z\|z\|_2+\|w\|_2)+
            4\|w\|_2 n^{-3(k+1)/2}\right).
```
Since $`13\rho^{512}\lt1`$, this proves (5). Conjugating back by the character of $T$ preserves all the bounds on vectors and gives the true word in any recovered gauge.

### Which physical operation is ruled out

Let a polynomially normalized unitary block encode $`G^*/\Lambda`$, so $`\Lambda\ge\|G\|`$. Use the [clean detection circuit](paying-for-an-orientation-by-relations-on-the-recovered-tables.md#which-filter-is-paid-for) with clock length $P$ and $J$ independent clock registers. Its clean passing vector is $`F(GG^*)e`$ with
```math
 F(\sigma^2)=\left|\frac1P\sum_{j=0}^{P-1}e^{2ij\theta}\right|^{2J},
 \qquad \sin\theta=\sigma/\Lambda,\qquad 0\le\theta\le\pi/2.
```
The other clean flag gives $`e-F(GG^*)e`$. Both are in (5). Indeed $`F(0)=1`$ and $`1-F(\sigma^2)\le 2JP\sigma/\Lambda`$ by telescoping unit phases, since $`|1-e^{2i\theta}|=2\sin\theta`$. In a singular value decomposition put the correction on each right direction equal to the corresponding left coefficient of $e$ times $`(F(\sigma^2)-1)/\sigma`$, zero on the kernel. Thus $`\|z\|_2\le 2JP/\Lambda`$. The same argument applies to any scalar response with polynomial divided differences in $`\sigma`$ at zero.

Polynomial clocks therefore give exponentially small verification probability on the clean branch. One may use both clean flags. With fresh fair signs on dirty or failed outcomes the forced mean remains exponentially small, including polynomially many independent trials. Coherent amplification using these trials and their inverses only for ordinary amplitude amplification of the verified branch also retains an exponential loss by the sine formula. Bound total synthesis error in norm by $`2^{-n}`$, using polynomial bit precision even for the ratios of (4). A signed expectation changes by at most twice this error. This argument grants access to the original sign task on its own input and says nothing adverse about using the failure work to compute a different predicate.

## Checks and boundary

The [Python replay](../experiments/pricing_the_walsh_path_to_the_public_switch_word.py) at `00da041f4` and [Lean check](../lean/SignedWalshStars.lean) at `e79f71c32` ran from a clean archive. Lean 4.19 with `--trust=0 -DwarningAsError=true` reported only `propext`, `Classical.choice` and `Quot.sound` for the interpolation steps, omitting choice for the density step. It checks the rational identity, survival of a polynomial perturbation vanishing at zero and the counting inequality. The spectral, path, grouping and integration arguments are on paper.

* On $`254960`$ discrete colorings satisfying the density test, $`56832`$ had equality in that test. The script checked $`762`$ arithmetic cancellations, including direct polynomial expansions and rational powers through extrapolation degree twelve. On the layered controls of $`8,12,16,20`$ bits, endpoint norms went from $`1.05396`$ to $`1.00097`$ and the trajectory norms at $`t=\log(4/3)`$ from $`3.31815`$ to $`57.59904`$. These small layered graphs check the stars. The growing small-set argument in (3) uses the stated random graph existence proof.
* The physical replay used four cyclic layers of two bits each with all arrows to the next layer. Keeping negative paths starting in the first layer suffices because following successors must visit it. Degree counts of $`7`$ use the majority forbidden sign and counts of $`3`$ use its minority, always taking the complement of the indicated forbidden bit. The scrambled print had $`221304`$ sites, $`583248`$ clauses and $`24`$ table parity rows. The recovered primary word was $`212`$. Both polarities passed for all $`256`$ selected shifts on first-power positions, and an added constant row made the history dead. These are selected histories. The full random law enters the argument above.
* On that same recovered energy, the exact projection followed by a Hadamard read has success probability $`0.28171203`$. At $`P=1024,J=1`$ the numerical clean hit was $`0.22074069`$ and dirty probability $`0.10602375`$. At $`P=262144`$ the hit was $`0.28171136`$. Finite approach to the exact answer is expected.

The obstruction in (5) concerns a single **sum** of penalties. Tracking the separate failed-clause spaces instead changes the form of the correction. The simultaneous crossing in (3) applies to products of scalar penalties and gives no claim for this different operation. The initial bias on the full promise remains open, as do both class objectives.
