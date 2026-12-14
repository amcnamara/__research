# How many edits can a Fano cutoff sampler save?

Let $`P_m`$ be the full positive law on either connected, 1,024-repeat stitched Fano printer at $`t=2^{-256}`$. There are $m$ blocks of seven source bits. An informed candidate can choose successive block orders and decreasing binary-score profiles using its history. The sampler can select one of $R$ complete candidates, edit $B$ source bits and complete all the named private variables. Write $`C=\sum_zP_m(z)^2/Q(z)`$. The exact threshold is $`b_*=\mu-\bar f`$, where $`\mu=21/16`$, $`D=\{29,39,58,78,83,105,116\}`$, $`f(y)=\min(d_H(y,D),|y|-2/3)`$, and the bar is the stationary mean of the unrestricted two-state transfer. Set $`B=\lfloor mb_*-u\rfloor`$. All logarithms in the asymptotics are natural. [Exact endpoint and sampler](the-exact-edit-threshold-for-local-fano-cutoffs.md) · [Thermal shift](the-signed-distance-budget-on-the-stitched-fano-source.md)

For $`\sqrt m\ll u\ll m`$, every admissible law satisfies
```math
 \liminf \frac{m}{u^2}\log(RC)\ \ge\ \frac1{2(135/256)-v_P}\ \ge\ \frac{128}{135},
```
where $`v_P`$ is the asymptotic variance per block of the physical sum of $f$. The existing single-candidate sampler has the following actual full cost, including its output when the attempted edits exceed the cap.
```math
 \lim \frac m{u^2}\log C = c_{\rm sampler},\qquad c_{\rm sampler}\in
 \begin{cases}
 (0.98039156,\ 0.98039157) & \text{bare printer},\\[0pt]
 (0.96335678,\ 0.96335679) & \text{decorated printer}.
 \end{cases}
```
The exact expression is $`1/[2(v-v_H)]`$, defined below. Thus a deficit $`O(\sqrt m)`$ keeps one-candidate cost bounded, and $`O(\sqrt{m\log m})`$ keeps it polynomial. A deficit $`\omega(\sqrt{m\log m})`$ costs superpolynomially even with polynomial $R$. At $`u\sim\alpha\sqrt{m\log m}`$ the displayed one-candidate coefficient times $`\alpha^2`$ gives the exponent of $m$. The constants leave a small gap for the best admissible proposal.

## A test for every complete candidate

Let $A(y,b)$ be the owned mass of word $y$ at next seam $b$, $a(y)$ its own seam, and $`M_{ab}=\sum_{a(y)=a}A(y,b)`$. For a block function $w(y,b)$ define
```math
 M_w(s)_{ab}=\sum_{a(y)=a} A(y,b)e^{s w(y,b)},\qquad
 \psi_w(s)=\log\lambda(M_w(s))-\log\lambda(M).
```
The trace of the $`m`$th power divided by $`\mathop{\mathrm{tr}}\nolimits(M^m)`$ gives the finite exponential moment. On a fixed neighborhood of zero the leading root is a positive, simple analytic function. The other root divided by it has absolute value at most some $`r<1`$. The logarithm of the trace ratio equals $`m\psi_w(s)+O(r^m)`$ there, with first and second derivative errors $`O(m^2r^{m-2})`$ after enlarging $r$ if needed. This follows from the two roots of the quadratic characteristic polynomial. In particular $`\psi_w'(0)=\bar w`$ and $`\psi_w''(0)`$ is the limiting variance per block.

Let $L(t)$ be the largest elementary cutoff mean of $`e^{-tf(X)}`$. The Lipschitz bound, conditioning on each candidate's block history, and Cauchy–Schwarz give
```math
 RC\ \ge\space
 \frac{[\mathop{\mathrm{tr}}\nolimits M_f(-s)^m/\mathop{\mathrm{tr}}\nolimits M^m]^2}
 {e^{2sB} L(2s)^m},\qquad s\ge0 .
```
Indeed the reported exponential weight is at most $`e^{2sB}`$ times the sum of the $R$ candidate weights with tilt $2s$. Of the 2,835 prefixes, 84 have mean $`f=\mu`$ and variance $135/256$, and 357 uniform-cube prefixes have the same mean and variance $325/768$. The other prefixes have a strictly larger mean. Within each of the two tight classes the entire histogram agrees. Finiteness and Taylor expansion give $`\log L(t)=-\mu t+(135/256)t^2/2+O(t^3)`$ for small positive $t$.

Write $`\xi=2^{-20000}`$. In either limiting seam state the probability of $`Y\notin D`$ is at most $`\xi`$. The reverse transition $`K(b,a)=l_aM_{ab}/(\lambda l_b)`$ uses the left Perron vector $l$. Its off-diagonal probabilities sum to at least $1/3$. For $`h_f(b)=\mathbb E[f(Y)\mid b]`$, solve $`g_f-Kg_f=h_f-\bar f`$. Its oscillation is at most $`24\xi`$, since $`|h_f|\le4\xi`$. The stationary reverse increments $`f(Y)-\bar f+g_f(a)-g_f(b)`$ have mean zero given the past. Telescoping leaves a bounded endpoint correction. The stationary chain has the same log Perron generating function per block as the ring, by conjugating the tilted transition with $l$. Thus $`0\le v_P=\psi_f''(0)\le40\xi`$ by squaring the increments and splitting on $`Y\in D`$. Taking $`s=u/[m(2(135/256)-v_P)]`$ proves the converse. A larger deficit can always be bounded using a smaller one, so the superpolynomial conclusion also holds beyond $u=o(m)$, wherever the cap is feasible.

## Cost conditional on the desired word

The reverse sampler draws its desired source $Y$ from the exact physical transfer. Given $Y$, its edit distances are independent. The first four positions have independent uniform seven-bit candidates. Each other position uses the published joint distribution at its ending seam $b$ and prefix ratio $`\rho_i=(M^i)_{a_0,1}/(M^i)_{a_0,0}`$. Imperfect desired words have zero cost, and the zero word has a separate posterior on the uniform-cube arrival. Let $`H_m(Y),V_m(Y)`$ be the conditional mean and variance of total edit cost, and $`F_Y`$ the conditional probability of meeting the cap. The returned source obeys $`Q(y)=P(y)F_y+q_{\rm fail}(y)`$, with $`q_{\rm fail}`$ the subprobability of a returned failed candidate. Exact completion conditional on the returned source makes the full and source reverse moments equal. [All 128 posterior distributions](../experiments/reverse_cutoff_transport_on_fano_blocks.py)

In the stationary posterior at $`\rho=l_1/l_0`$, denote the conditional distance mean by $H(y,b)$, the variance by $V(y,b)$, and set $`v=\bar V`$, $`v_H=\psi_H''(0)`$. Uniformly over every desired word and either anchor,
```math
 H_m(Y)=\sum_i H(Y_i,a(Y_{i+1}))+O(1),\qquad
 V_m(Y)=\sum_i V(Y_i,a(Y_{i+1}))+O(1).
```
Indeed $`\rho_i-\rho`$ decays geometrically. The posterior probabilities are locally Lipschitz in $`\rho`$. They use affine unnormalized weights, a minimum, fixed interpolations and division by positive label weights. Even the smallest physical weight is a fixed positive constant here. The four boundary substitutions have bounded total cost. Pointwise equality in the transport and the candidate mean $`\mu`$ give $`\bar H=b_*`$.

For completeness the variance calculation uses $`g-Kg=\mathbb E[H(Y,b)\mid b]-b_*`$. Then
```math
 v_H=\mathbb E_{\rm stat}\!\left[(H(Y,b)-b_*+g(a(Y))-g(b))^2\right] .
```
The same two-state Poisson equation gives $`\mathop{\mathrm{osc}}\nolimits(g)\le24\xi`$. The stationary joint mass at $y,b$ is $`l_{a(y)} A(y,b)r_b/(\lambda\, l r)`$ for the right vector $r$. For preferred labels the local posterior differs by at most $`2^{-60}`$ per distance probability from the interpolation on $D$ alone at the **same** ratio. At either seam its nominal normalized probabilities are fractional-linear in $`\rho`$ and have endpoint extrema. For the remaining labels the checker includes their full mass in intervals using $`0\le H,V\le3`$, $`|b_*-\mu|\le4\xi`$. Scaling the full two-state transfer before rounding yields the following outward enclosures.

| Printer | $v$ | $`v_H`$ |
|---|---:|---:|
| Bare | $(.51867202,.51867204)$ | $(.00867171,.00867173)$ |
| Decorated | $(.52318112,.52318114)$ | $(.00416261,.00416264)$ |

## Moderate fluctuations of the conditional cost

Put $`a_m=u^2/m`$ and $`Z_m=(H_m-mb_*)/u`$. For fixed $`\theta`$, the normalized log moment of $`\exp(\theta a_m Z_m)`$ tends to $`\theta^2 v_H/2`$, by the transfer expansion. At every fixed $x$, the local rate for $`Z_m`$ is $`x^2/(2v_H)`$. The exponential Markov inequality gives the upper bound on closed intervals. For the lower bound on a neighborhood of $x$, tilt the cyclic sum by $`s=xu/(m v_H)`$. Its mean is $`mb_*+xu+o(u)`$ and its variance is $O(m)$, by differentiating the trace. Chebyshev places tilted mass $1-o(1)$ in the neighborhood. Undoing the tilt and shrinking the neighborhood gives the stated rate. The bounded difference between sums does not affect it. Applying the transfer expansion to $V$ with a small fixed tilt of either sign gives $`\Pr(|V_m/m-v|>\delta)\le e^{-c_\delta m}`$ for every fixed $`\delta>0`$.

Uniformly on $`|Z_m|\le L`$ and $`V_m/m`$ in a compact subinterval of $`(0,\infty)`$,
```math
 \frac{-\log F_Y}{a_m}=
 \frac{(1+Z_m)_+^2}{2(V_m/m)}+o(1).
```
To see this, put $`D_m`$ for the conditional sum and $`d=(H_m-B)_+`$. Independence and bounded increments give $`\log\mathbb E[e^{-t(D_m-H_m)}\mid Y]=t^2 V_m/2+O(m|t|^3)`$, with the corresponding differentiated bounds near zero. The Chernoff test takes $`t=d/V_m`$. For the reverse bound tilt to mean $`\min(B,H_m)-8\sqrt m`$, which is positive on the stated window for large $m$. The required $t$ equals $`d/V_m+O(m^{-1/2}+d^2/m^2)`$, by the derivative expansion and $`V_m=\Theta(m)`$. Under this tilt the sum lies within $`8\sqrt m`$ of the tilted mean with probability at least $3/4$, since its variance is at most $49m/4$. On that event undoing the tilt contributes a logarithmic error $`O(1+d/\sqrt m+d^3/m^2)=o(a_m)`$. The floor in $B$ costs $O(1)$ in $d$.

The conditional estimates can be integrated over all physical words. Let $`r_0`$ count nonpreferred labels outside the four boundary positions. The exact endpoint proof gives $`\Pr(r_0>m/1000)\le2^{-19m}`$, while $`F_Y\ge128^{-m}`$ always. For $`r_0\le m/1000`$ the preferred distances have variance $`V_{\rm pref}>(19/50)m`$. With $`w=(H_m-mb_*-c_0)_+`$, increasing the bounded constant $`c_0`$ to cover the four boundary blocks, one has $`w\lt m/4`$ there and $`\Pr(w>t)\le e^{-16t^2/m}`$ for $`0\le t\le m/4`$. The endpoint proof's linear tilt of the preferred distances gives, uniformly for $`0\le u\le m/1024`$ and sufficiently large $m$,
```math
 F_Y^{-1}\le4\exp\big[(w+u+c+3\sqrt m)^2/((19/50)m)\big].
```
Its nonnegative tilt parameter stays below $5/9$ since $`(97/64+3/1000-21/16+1/1024)/(19/50)<5/9`$. The constants also cover the cap floor and 28 boundary edits. Using $`(w+s)^2\le2w^2+2s^2`$ gives a coefficient below 6 on $w^2/m$, so integration gives $`\log C=O(1+u^2/m)`$. Integrating over $`w>Lu-O(1)`$ costs $`\exp(-c'L^2 a_m)`$ for sufficiently large fixed $L$. On $`Z_m<-L`$, $`L>1`$, bounded independent distances give $`F_Y=1-o(1)`$ uniformly. On the fixed central window, the exponentially unlikely variance exceptions cost $`e^{-\Omega(m)+O_L(a_m)}`$, after the large-$`r_0`$ estimate.

Partitioning the remaining compact window into intervals, using the two local estimates above, and then letting the interval mesh and $`\delta`$ decrease to zero gives
```math
 \lim a_m^{-1}\log\mathbb E_P[1/F_Y]
 =\sup_x\left[\frac{(1+x)_+^2}{2v}-\frac{x^2}{2v_H}\right]
 =\frac1{2(v-v_H)} .
```
For the lower bound take a neighborhood of the maximizing $`x=v_H/(v-v_H)`$. Its mass is $`e^{-O(a_m)}`$, so excluding the variance and defect exceptions preserves the local rate.

The fallback can add mass to a desired source atom. On the central window with $`r_0\le m/1000`$, the possible correction to $`\sum_y P(y)/F_y`$ is at most $`\sum_y q_{\rm fail}(y)/F_y^2`$. Each forward candidate block, conditional on the construction history before that block, has probability at most $1/8$ of lying in $D$. Every 32-word cutoff used has four preferred words, and the full uniform cube has seven. Successive conditioning therefore makes a candidate with all but $m/1000+4$ blocks in $D$ exponentially unlikely. On the window $`F_y^{-2}\le e^{O_L(a_m)}`$, so the correction is exponentially small in $m$. The neighborhood attaining the supremum contributes the same exponent to the actual moment. This also covers imperfect microscopic outputs through exact completion.

## Finite caps on the printed rings

The checker computes two independent finite lower bounds. One uses the rational signed tilt $`z=e^{-s/3}`$, with every cell multiplied by $`z^{3f(y)}`$. The other squares $`\mathop{\mathrm{tr}}\nolimits(M_D^m)/\mathop{\mathrm{tr}}\nolimits(M^m)`$ and divides by the maximum adaptive probability of reaching $D^m$ in the edit budget. An integer recursion on the two undominated cutoff histograms computes that probability. Both bound $RC$. The second test is useful at these sizes because the physical probability of all preferred labels is still near one. [Two-action recursion](optimal-adaptive-distance-tails-for-the-fano-cutoffs.md)

For a finite upper bound, at each preferred label and ending seam round its conditional distance CDF down on a $`2^{-16}`$ grid at levels 0 through 2, using the worst stationary-prefix interval endpoints and a $`2^{-56}`$ thermal allowance. Set its level-3 CDF to one. These integer laws stochastically dominate the actual costs at every normal position. A first bound uses the pointwise smallest CDF of all types. Exact convolution with the $`7\min(4,m)`$ uniform boundary bits prices its cap event. At a nonpreferred normal site require zero edits at cost at most 36 in inverse delivery. Successive conditioning bounds the average extra factor by $`(1+35\xi)^m`$.

The second upper bound retains the preferred label and seam. The checker verifies log concavity of every rounded PMF. Their convolution with the boundary binomial has no internal zeros and is log concave. For example, the Toeplitz matrices of the individual laws have nonnegative two-by-two minors by monotonicity of consecutive probability ratios. Matrix multiplication convolves their entries and preserves the minor inequalities by the two-by-two determinant expansion. Write $`G_y(z)`$ for the product PGF after forcing all rare sites to cost zero. If $B$ is below the unweighted mode, the ratio of the probabilities at $B-1,B$ gives a tilt $`0\lt z\le1`$ making $B$ a mode. At $B=0$ take $z=0$. Above the mode use $z=1$. The reciprocal cap probability is at most
```math
 L_m \max_{0\le z\le1} z^B/G_y(z).
```
One may take $`L_m`$ equal to the support width plus one, or to $`4(2\lceil\sqrt{9n+7k}\rceil+1)/3`$, where $`k=\min(4,m)`$, $n=m-k$. A tilted variable has variance at most its squared range over four, so a mode has at least the reciprocal of this last factor by Chebyshev. For $`B>0`$ set $S=9n+7k$, $`d=\lceil\sqrt S/4\rceil`$, and take the rational mesh $`z_j=(d/(d+1))^j`$. In $`t=\log z`$, the second derivative of $`Bt-\log G_y(e^t)`$ is minus the tilted variance, and thus lies in $`[-S/4,0]`$. At an interior maximum the derivative vanishes, so the closest mesh point loses at most $S/(32d^2)$ in log weight. Stop when even the largest possible tilted mean is at most $B$, beyond which moving toward zero cannot improve the maximum. Consequently a factor $`1/[1-S/(32d^2)]`$ times a sum on the mesh bounds it from above. For $B=0$ use $`G_y(0)`$ directly. At each mesh point the physical expectation of $`36^{r_0}z^B/G_y(z)`$ uses the trace of $k$ original boundary matrices times $n$ modified matrices. Divide every preferred cell in a modified matrix by its local rounded PGF and multiply every remaining cell by 36. Multiply the trace by $z^B$ and divide by the original partition and the boundary binomial PGF. Directed positive arithmetic encloses every true atom.

The table gives outward bounds in bits. The lower endpoint applies to all one-candidate laws, and the upper endpoint to the constructed full law. For polynomial retries the lower endpoint decreases by $`\log_2 R`$. At these sizes the integer cap uses the same floor as $`m\mu-u`$.

| Blocks | Edits | Bare $`\log_2 C`$ | Decorated $`\log_2 C`$ |
|---:|---:|---:|---:|
| 16 | 17 | [3.125, 15.125] | [3.125, 14.3125] |
| 64 | 76 | [3.3125, 13.875] | [3.3125, 13.8125] |
| 256 | 320 | [3.4375, 12.8125] | [3.4375, 12.8125] |
| 64 | 68 | [8, 20.3125] | [8, 20.1875] |
| 256 | 288 | [15.4375, 26.8125] | [15.4375, 26.6875] |
| 1,024 | 1,248 | [15.5625, 25.9375] | [15.5625, 25.9375] |

The replay also compares with direct two-block weighted sums and one-block full moments at every cap, and checks the lattice-mode estimate on independent small distributions. The Fano source already admits a direct exact physical sampler. These estimates quantify the restriction to local score cutoffs and hard source edits. [Finite computations](../experiments/finite_edit_costs_on_the_thermal_fano_cycle.py) · [Reproducer](../experiments/check_finite_edit_costs_on_the_thermal_fano_cycle.py)

    python3 -Bu experiments/check_finite_edit_costs_on_the_thermal_fano_cycle.py
