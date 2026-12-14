# The whole-row query threshold for the complete native importance moment

Consider $n$ disjoint proper OR triples joined at the single anchor of either original five-row printer. Each triple has an unknown three-bit corner $`w_i`$. A coherent indexed query adds the complete corner at the requested index. Charge every sign query through the report of the entire microscopic word. Let $`\pi_w`$ be the native law at $`t=2^{-256}`$, $`Q_w`$ the reported law, and $`C_w=\sum_x\pi_w(x)^2/Q_w(x)`$.

There is a separate critical fraction $`\Theta`$ for each printer. For every fixed $`\delta<\Theta`$, every $`T\le\delta n`$ query algorithm has $`C_w\ge e^{cn}`$ on a $`1-e^{-cn}`$ fraction of switches. For every fixed $`\delta>\Theta`$, a uniform polynomial-size construction with $`T\ge\delta n`$ gives $`C_w=1+O(e^{-c'n})`$ on every switch. The number of queries is a hard cap on a single full draw. Constants depend on the fixed margin. The value at $`T=\lfloor n\Theta\rfloor`$ is a separate question.

| Printer | Interval for $`\Theta`$ |
| --- | --- |
| Bare | $`0.576986754966<\Theta<0.576986754967`$ |
| Decorated | $`0.598926380368<\Theta<0.598926380369`$ |

The complete total-variation threshold $`\kappa`$ lies strictly below $`\Theta`$ on both printers. At the registered temperature the difference lies between $`2^{-2322}`$ and $`7\cdot2^{-128}`$. The distinction persists with all private fields accessible to the preparation. These bounds concern signed oracle access on this connected family. [Complete total-variation threshold and native printer](whole-row-queries-for-the-complete-five-row-output.md) · [Failure-bit degree comparison](the-critical-degree-for-full-failure-law-importance-sampling.md)

## A one-row variational formula

At anchor zero write $`y=x_i\oplus w_i`$ for the relative raw triple, $h$ for its complete private name, and $`z\in\{0,1,2\}^3`$ for its field. In site order, $`z_j`$ is the change of path bit plus the indicator that gate and helper are both zero. Writing $L(y,h)$ for the number of failed printed clauses gives
```math
 L(y,h)=L(111,h)+\sum_{j:y_j=0}z_j .
```
The two anchors are equiprobable by a known flip of private names. The joint field/raw law at either restored anchor is $`p^{\otimes n}`$, with $`p_{zy}>0`$ proportional to $`\sum_{h:z(h)=z}t^{L(y,h)}`$. Conditional private filling within a field has weights $`t^{L(111,h)}`$, independent of the raw bit and switch. Sampling the anchor and every private name by this conditional preserves the complete reverse moment exactly. Any other completion has at least its field/raw marginal cost. [Physical table and restoration](../experiments/microscopic_output_from_signed_row_queries.py)

Put $`J=I-\mathbf1\mathbf1^\top/8`$, the projector onto nonconstant raw Walsh characters. For $`s>0`$, $`B_s=e^{-sJ}=aI+b\mathbf1\mathbf1^\top`$, where $`a=e^{-s}`$ and $b=(1-a)/8$. Give each field its own positive diagonal $`D_z=\mathop{\mathrm{diag}}\nolimits(d_{zy})`$ and put $`M(d,s)=\max_z\lambda_{\max}(D_zB_sD_z)`$. Then
```math
 \boxed{\displaystyle \Theta=\sup_{s>0,\ d>0}
  \frac{2\log\sum_{zy}p_{zy}d_{zy}-\log M(d,s)}{s}.} \qquad (1)
```
All logarithms are natural. Common rescaling of the diagonals leaves (1) invariant. At $`M\le1`$ the local constraints are $`a d_{zy}^2<1`$ and $`b\sum_y d_{zy}^2/(1-a d_{zy}^2)\le1`$, by factoring out the positive diagonal of $`I-aD_z^2`$. Thus (1) uses fixed-dimensional one-row data.

To prove necessity, average the output in coordinates $`y=x\oplus w`$ over a uniform switch. Each amplitude for a fixed recorded output and environment is a linear combination of switch characters supported on at most $T$ rows. Each query can introduce at most one additional nonzero row mask. Substituting $`w=x\oplus y`$ preserves those supports. Summing squared amplitudes over $x$, the environment, and any hidden classical randomness leaves, at each ordered field word, a positive mixture of vectors supported on $`J_n=\sum_iJ_i\le T`$. The total trace over field words equals one. This also covers an arbitrary sign-dependent private readout made within the cap. [Switch-averaged query characterization](quantum-row-queries-for-switched-source-words.md)

Test the output on $`g_w=\prod_i d_{z_i,x_i\oplus w_i}`$. On each vector insert $`e^{-sJ_n/2}e^{sJ_n/2}`$ before the product diagonal. Tensorization bounds its squared norm after the first factor by $M^n$, and the degree cap bounds the remaining squared norm by $`e^{sT}`$. Hence
```math
 \mathbb E_w\mathbb E_{Q_w} g_w^2\le e^{sT}M^n,\qquad
 \mathbb E_{\pi_w}g_w=\left(\sum p_{zy}d_{zy}\right)^n .
```
For $`\delta<\Theta`$ one pair $s,d$ gives a strict exponential separation. Markov's inequality on the switches and $`C_w\mathbb E_{Q_w}g_w^2\ge(\mathbb E_{\pi_w}g_w)^2`$ prove the claim. Reading all $n$ signs implements the target, so $`\Theta\le1`$.

## Positive-temperature comparison with total variation

Let $`u_z(y)=\sqrt{p(y\mid z)}`$, $`v_{zy}=(Ju_z)_y/u_z(y)`$, and $`V_z=\mathop{\mathrm{diag}}\nolimits v_z`$. Then $`J-V_z\succeq0`$ since its quadratic form at $g$ is $`\sum_{i\lt j} u_z(i)u_z(j)|g_i/u_z(i)-g_j/u_z(j)|^2/8`$. The known occupied-row fraction is $`\kappa=\sum_zp_z\langle u_z,Ju_z\rangle`$. Because $J^2=J$, $`\mathbb E_pv=\mathbb E_pv^2=\kappa`$, and $`\sigma^2=\mathop{\mathrm{Var}}\nolimits_p v=\kappa(1-\kappa)`$.

Use $`D_z=e^{sV_z/2}`$ and $`m=\max_{zy}|v_{zy}|`$. For $`s(m+1)\le1`$, the symmetric product $`D_zB_sD_z`$ agrees with $`e^{s(V_z-J)}`$ through quadratic order. The sum of the higher-order norm bounds for each series is at most $`\sum_{j\ge3}[s(m+1)]^j/j!\le[s(m+1)]^3`$. The comparison exponential has norm one. Thus $`\log M\le2s^3(m+1)^3`$. The third derivative of $`\log\mathbb E_p e^{uv}`$ is bounded in absolute value by $8m^3$, giving $`2\log\mathbb E_pe^{sv/2}\ge s\kappa+s^2\sigma^2/4-s^3m^3`$. Taking $`s=\sigma^2/[24(m+1)^3]`$ gives
```math
 \Theta-\kappa\ \ge\ \frac{\sigma^4}{192(m+1)^3}.
```
Every conditional raw entry is at least $t^6/8$, so $`m+1\le3t^{-3}`$. Both literal rates have $`\sigma^2>1/5`$. The gap exceeds $`t^9/129600>2^{-2322}`$.

For the upper bound normalize $`M\le1`$. At a fixed field the maximum mean of $d$ under a row law is a convex, permutation-invariant function of that law. The feasible set is convex by the equivalent norm bound $`\|D_z B_s^{1/2}\|\le1`$. Let $`c_z=2^{-\#\{j:z_j>0\}}`$, $`\eta_z=1-c_z`$. A conditional raw law is a mixture of translates of the uniform law on the face of relative volume $`c_z`$, since each of the unforced bits is fair. For the uniform face, setting $d=0$ off the face and averaging $d$ over the face gives the optimal value $`(1-\eta_z+\eta_z e^{-s})^{-1/2}`$. Zero entries are limits of admissible tests. Thus the numerator in (1) is at most
```math
 F(s)=2\log\sum_z p_z(1-\eta_z+\eta_z e^{-s})^{-1/2}.
```
This function is concave for both printed field distributions. To check this, write $`u=e^{-s}`$, $`h=\eta u/(1-\eta+\eta u)`$, and use primes for expectations tilted by the inverse square root in $F$. Differentiation gives $`F'=\mathbb E'h`$ and $`F''=-\mathbb E'[h(1-h)]+\mathop{\mathrm{Var}}\nolimits'(h)/2`$. If $`u\le2/7`$ then $`h\le2/3`$, which makes $`F''\le0`$. Otherwise the positive values lie between $`x=u/(1+u)\ge2/9`$ and $`y=7u/(1+7u)\le7/8`$, with $`y-x\le(\sqrt7-1)/(\sqrt7+1)<23/50`$. The mass at zero under the tilt is at most its original mass $`\epsilon\le2^{16}t<1/1000`$. Every all-zero field pays the closing row and the one-row partition at anchor zero contains a zero-loss term. Consequently $`\mathbb E'[h(1-h)]\ge(1-\epsilon)/36`$, while $`\mathop{\mathrm{Var}}\nolimits'(h)\le(23/50)^2/4+\epsilon`$ by conditioning on $`h>0`$. These rational bounds give $`F''<0`$.

Since $F(0)=0$, (1) is at most $`F'(0)=\sum p_z\eta_z`$. The conditional three Bernoulli factors with false-to-true odds $`t^{z_j}`$ give
```math
 F'(0)-\kappa
 =\sum_zp_z c_z\left[\prod_{j:z_j>0}
       \left(1+\frac{2t^{z_j/2}}{1+t^{z_j}}\right)-1\right]
 <7\sqrt t .
```
The reported decimal intervals use exact rational comparisons with $`\kappa`$ and $F'(0)$ on the printed tables.

## Return to a joint empirical type

Fix a joint count vector $`k=(k_{zy})`$ of total size $n$, a field word with these field totals $`n_z`$, and $r=k/n$. Within its field blocks let $`|k\rangle`$ be the unit vector uniform on the given raw counts. Let $`\nu_{n,k}(j)=\|\mathbf1_{J_n=j}|k\rangle\|^2`$, $`P_{n,T}(k)=\sum_{j\le T}\nu_{n,k}(j)`$, and
```math
 F_{n,k}(s)=\sum_j e^{-sj}\nu_{n,k}(j),\qquad
 H(r,s)=\inf_{d>0}\left[\log M(d,s)-2\sum_{zy}r_{zy}\log d_{zy}\right].
```
There are uniform type bounds
```math
 (n+1)^{-216} e^{nH(r,s)}\le F_{n,k}(s)\le e^{nH(r,s)}. \qquad (2)
```
The upper follows by evaluating the product of $`D_zB_sD_z`$ on $`|k\rangle`$, which has a fixed value of the product diagonal. For the lower, separately normalize each nonempty field block to have Perron eigenvalue one and eigenvector $`\sqrt{\rho}`$, where $`\rho_y=k_{zy}/n_z`$. Set $`x_i=d_i\sqrt{\rho_i}`$, $`v=\sum_i x_i`$. The equations $`a x_i^2+b v x_i=\rho_i`$ have the explicit positive-branch solution
```math
 x_i=\frac{2\rho_i}{bv+\sqrt{b^2v^2+4a\rho_i}} .
```
The sum on the right is decreasing in $v$, positive at zero and tending to zero at infinity. This determines a unique positive $v$. Work on the support of $`\rho`$ and extend $d$ by zero off it, taking positive limits when required. Positivity of the restricted matrix identifies the Perron root. For any competing diagonal $`\tilde d`$, the joint table $`\sqrt{\rho_i}(DB_sD)_{ij}\sqrt{\rho_j}`$ is a probability with both marginals $`\rho`$. Rayleigh's inequality at $`\sqrt\rho`$ followed by Jensen gives $`\log\lambda_{\max}(\tilde D B_s\tilde D)\ge2\sum_i\rho_i\log(\tilde d_i/d_i)`$. Thus the constructed diagonals attain the joint infimum, allowing each field its own normalization. In particular $`H=-2\sum_{zy}r_{zy}\log d_{zy}`$.

The tensor product of the Perron vectors now contributes at least its squared overlap to the diagonal expectation, since the remaining spectrum is nonnegative. That overlap is the product of the multinomial probabilities of the $`k_{z\cdot}`$ at their own integral means. Each such count vector is a mode, by moving one excess count to one deficient coordinate. There are at most $(n+1)^8$ vectors per field. This proves (2), including fields of zero total.

For $`s>0`$, $H$ is continuous in $r$, and for fixed $r$ it is differentiable in $`s>0`$. The scalar fixed-point equation has a nonzero derivative after moving $v$ to the same side. Near a vanishing positive $`\rho_i`$, its $`\rho_i\log d_i`$ tends to zero by the explicit solution. The block contributions with $`r_z\to0`$ tend to zero since the normalized return exponent is bounded. In detail, the degree-zero contribution to $`F_{n,k}`$ is at least $`8^{-n}`$ and $`e^{-ns}\le F_{n,k}\le1`$. Applying (2) to scaled integral types gives $`-\min(\log8,s)\le H\le0`$, also directly on a block by approximating its support from within. Thus $H(r,0)=0$ by continuity. Along any sequence $`k_n/n\to r`$, the normalized log return tends to $H(r,s)$ and shows it is convex and decreasing in $s$.

For $`0\lt x<\delta`$ and $`T/n\ge\delta`$, let
```math
 I(r,x)=\sup_{s\ge0}[-H(r,s)-sx] .
```
Then
```math
 \liminf_{k_n/n\to r}\frac1n\log P_{n,T}(k_n)\ \ge\ -I(r,x). \qquad (3)
```
The liminf is over growing sizes. Tilt $`\nu`$ by $`e^{-sj}`$ for any fixed $`s>0`$. Under the tilted law $j/n$ concentrates exponentially in every fixed neighborhood of $`m_s=-\partial_sH(r,s)`$. Indeed the two Chernoff bounds use $`F_{n,k}(s\pm u)/F_{n,k}(s)`$, with $`u>0`$ sufficiently small, (2), and the derivative at $s$. Whenever $`m_s<\delta`$, restrict to this neighborhood and undo the tilt to get the lower exponent $`H(r,s)+s m_s`$ upon shrinking its width. The supremum for $I$ has a finite maximizer because $`x>0`$ and $H$ is bounded below. An interior maximizer has $`m_s=x`$. At a maximizing endpoint zero, convexity gives $`m_s\le x`$ for every positive $s$, so $`s\downarrow0`$ gives (3).

Fix $`\Theta\lt x<\delta`$. The entropy inequality $`\sum r\log d-D(r\|p)\le\log\sum p d`$ and (1) imply
```math
 -H(r,s)-sx\le2D(r\|p)-s(x-\Theta).
```
For $`r\ne p`$, evaluating at a finite maximizer, including zero, gives $`I(r,x)<2D(r\|p)`$. Let $`b_p(k)`$ be the probability of the joint count vector under $`p^{\otimes n}`$. Outside any fixed open neighborhood of $p$, there is $`\gamma>0`$ such that
```math
 b_p(k)^2/P_{n,T}(k)\le e^{-\gamma n}. \qquad (4)
```
If this failed at arbitrarily large sizes, choose violating types with exponents approaching a nonnegative limit and pass to a convergent subsequence on the closed complement. The multinomial upper bound $`b_p(k)\le e^{-nD(r\|p)}`$ and (3) give a strictly negative upper limit. In particular (4) prices types where the target field word itself is exponentially rare.

## Preparing and pricing the full upper construction

The primary branch is the normalized projection of $`(\sqrt p)^{\otimes n}`$ onto $`J_n\le T`$, with the field register retained. Its discarded squared norm is the upper tail of $`\mathop{\mathrm{Bin}}\nolimits(n,\kappa)`$, so its Euclidean error is at most $`e^{-cn}`$ at a fixed positive margin above $`\Theta`$. It can equivalently use the already compiled microscopic projection. The sign-free isometry $`|z\rangle\mapsto\sum_{h:z(h)=z}\sqrt{p(h\mid z)}|h\rangle`$ commutes with the raw projection. Choose a neighborhood of $p$ with $`D(r\|p)\lt c/2`$. Every such joint type has $`b_p(k)\ge(n+1)^{-216}e^{-nD(r\|p)}`$. Therefore on every central type the primary probability is at least $`(1-e^{-\Omega(n)})b_p(k)`$, by the reverse triangle inequality on the projected amplitudes of that type.

The reserve chooses uniformly among the $`\binom{n+215}{215}`$ joint types, then chooses a uniform named field word for its totals. It prepares the normalized projection of $`|k\rangle`$ onto $`J_n\le T`$. Within a fixed field word, symmetry under permutations preserving its fields forces the projected amplitude to be constant on the specified raw type. Its probability of returning to the type is exactly $`P_{n,T}(k)`$, the squared overlap with $`|k\rangle`$. The zero-mask component gives $`P_{n,T}\ge8^{-n}`$.

All the laws are invariant under simultaneous permutations of the ordered joint letters. Their full reverse moment on each switch is consequently the sum of the ratios of squared target to proposal type masses. Mix the reserve with a weight $`2^{-\lceil h n\rceil}`$ for sufficiently small $`0\lt h<1`$ with $`h\log2<\gamma`$. The central contribution is at most $`1+e^{-\Omega(n)}`$. Outside, (4) and the uniform type choice bound the total by $`(n+1)^{432}2^{\lceil hn\rceil}e^{-\gamma n}`$. The strict upper half of the threshold follows. Taking a reserve of weight $`2^{-\lceil\sqrt n\rceil}`$ also gives $`1+O(e^{-\Omega(\sqrt n)})`$ without estimating a margin.

For a polynomial implementation, in a field block let $`\ell`$ be the type of the Walsh masks, and $N(k)$ the multinomial coefficient. Compute
```math
 R_k(\ell)=[v^\ell]\prod_y\left(\sum_m(-1)^{m\cdot y}v_m\right)^{k_y},
 \qquad K_k(\ell)=\frac{N(k)}{N(\ell)}R_k(\ell).
```
Double counting pairs of words shows $`K_k(\ell)`$ is the integer signed sum over raw words of type $k$ for one named mask word of type $`\ell`$. The coefficient table is computed by successive multiplication of linear forms on eight variables. Choose the ordered field blocks' mask types coherently with squared branching weights $`N(\ell)K_k(\ell)^2`$ times the suffix sum for the remaining query budget. Within each block prepare a uniform named mask arrangement by sampling counts without replacement coherently, and apply the sign of $`K_k(\ell)`$. Recompute count registers from the named masks to clear the preparation workspace. There are polynomially many counts, and their integer weights have polynomial bit length. A reversible scan lists the nonzero masks in order, padded to exactly $T$ with zero masks at a legal index. One phase query per listed pair applies $`(-1)^{m\cdot w_i}`$. Uncompute the list and invert the raw Walsh transform. Both branches use this query accounting. The private completion uses solely the reported field and the fair anchor.

The preparation of a rare type takes this same polynomial work even if $`P_{n,T}(k)`$ is exponentially small. For deterministic pricing, on a possible joint output $l$ with the selected field totals, the signed amplitude numerator is the sum over admissible $`(\ell_z)`$ of $`\prod_z K_{k_z}(\ell_z)R_{l_z}(\ell_z)`$. Its squared denominator, for the probability on a named raw word given its field word, is $8^n$ times the sum of $`\prod_z N(\ell_z)K_{k_z}(\ell_z)^2`$ over admissible mask types. Thus all reserve probabilities are rational. The primary branch likewise has rational squared scores because the microscopic square-root weights have common-scale integer entries at $`t=2^{-256}`$. The grouped score follows by summing its sign-free filling, or by scaling from one representative microscopic name per field. Enumerate the polynomially many joint types and choose the exact minimum-cost reserve weight from $`2^{-j}`$, $`0\le j\le n`$. This includes a successful fixed-rate choice for all sufficiently large $n$. Only the known reference one-row table is needed for this selection.

Each named joint atom has ideal mass at least $`2^{-n}8^{-n}/[216^n(n+1)^{216}]`$ under this menu, from the chart for its own type. Approximating the polynomially many rotation gates to total error $`2^{-\Omega(n^2)}`$ therefore changes all masses by a multiplicative $`1+e^{-\Omega(n)}`$ for large $n$. The required angles and standard gate approximations use polynomial work at this precision. Classical integer sampling implements the sign-free private filling exactly in expected polynomial bit time, or it can be compiled at the same precision since the smallest local filling probability is a fixed positive constant. This supplies a uniform physical sampler with the stated worst-switch guarantee. Its polynomial exponent reflects the fixed 216-letter joint alphabet. [Dawson and Nielsen, gate compilation algorithm](https://arxiv.org/abs/quant-ph/0505030)

## Finite controls

The checker compares the projection scores and signed query phases against two direct full Walsh transforms on 14,080 named atoms. It verifies 368 rotation totals, 77 degree returns and 2,304 complete-mixture atoms using an independent enumeration. A strictly positive eight-letter control with opposed preferred halves of odds $`16:1`$ has $`\kappa=9/34<11/40`$. At $a=7/10$, the diagonals $(7653,10692)/10000$ on the low and high halves satisfy the scalar constraints with $`M\le10017/10000`$, and $`(\mathbb E_p d)^{80}a^{11}>M^{40}`$. This puts $11/40$ strictly below its full-moment fraction.

On each literal printer, two fields with six occurrences apiece give a one-query return of exactly $`85/8^{12}`$ on the specified all-true raw word. At fields $(1,1,1)$ and $(2,2,2)$, that word has conditional target probability $`(1+t)^{-18}(1+t^2)^{-18}`$. The test exercises a rare positive field event. The unconditional bound uses (4) and includes its field mass. The native tests check all 8,192 and 65,536 microscopic raw/private cells, the exact one-row mixture cost, and sign-free completions on both anchors. A separate finite-cap optimization gives semidefinite and zero-temperature controls. [Circuit, type scores and mixing weights](../experiments/full_moment_from_private_field_row_queries.py) · [Exact checker](../experiments/check_full_moment_from_private_field_row_queries.py) · [Finite native face costs](query-caps-on-the-native-private-faces.md)
