# Which complex temperature zeros carry a distant pair's sign?

For an unweighted antiferromagnetic graph write $M$ for its edge count, $D$ for terminal distance, $`O=s_us_v`$, and $`0<\theta<1`$ for the physical high-temperature activity. Normalize the two sector polynomials by
```math
 P_\pm(z)=\mathbb E_{\rm uniform}\left[\prod_{ij\in E}(1-zs_i s_j)\mid O=\pm1\right].
```
Both have constant coefficient one, degree at most $M$, and positive values on $`[0,\theta]`$. Their real log ratio $`F(\theta)`$ is $`2\mathop{\mathrm{atanh}}\nolimits C`$, where $C$ is the thermal correlation. The signed multiplicity $`m_\rho`$ of a complex zero is its multiplicity in $`P_+`$ minus that in $`P_-`$. Only roots with nonzero signed multiplicity occur in the formulas below. The bounds apply after arbitrary common factors are canceled.

The first $D-1$ Taylor coefficients after the constant agree. Indeed a selected edge set that distinguishes the sectors must have exactly $u,v$ as odd-degree vertices, and hence contains a connecting path. Thus $F$ vanishes to order at least $D$ at zero. Its logarithmic derivative $`H=F'=\sum_\rho m_\rho/(z-\rho)`$ vanishes to order at least $D-1$. Also $`\sum|m_\rho|\le2M`$. At each real $`y\in[0,\theta]`$ neither sector polynomial has a zero within $`\eta_0=(1-\theta)/(3M)`$. To see this, divide $`P_\pm(y+w)`$ by $`P_\pm(y)`$ and average the factor ratios under the positive pinned law at $y$. Their product differs from one by at most $`(1+|w|/(1-\theta))^M-1<1`$ for $`|w|\le\eta_0`$.

## An explicit contribution test

Fix $`r>\theta`$. Given the exceptional signed roots $`|\rho|\le r`$, form for any integer $`0\le d\lt D`$
```math
 B_r=\sum_{|\rho|\le r}m_\rho\left(\log|1-\theta/\rho|+
                \mathop{\mathrm{Re}}\nolimits\sum_{j=1}^{d}(\theta/\rho)^j/j\right).
```
Then
```math
     |F(\theta)-B_r|\le\frac{2M(\theta/r)^{d+1}}{(d+1)(1-\theta/r)} .
```
Factor both polynomials over the complex numbers and take logarithms of absolute values on the real axis. The inverse power sums over all roots vanish through order $d$ by the Taylor agreement. Subtract the Taylor polynomial from each logarithm; the tails from outside the disk satisfy the displayed geometric bound. For long distances and fixed $`r>\theta`$, taking $`d=O(\log M)`$ with a sufficient constant decides the named sign with a supplied complete signed-root list in the disk. An omitted set is also permissible if its total omitted contribution has a certified bound within the residual sign margin. The zero separation $`\eta_0`$ at both endpoints means polynomially many bits suffice for numerical input at fixed $r$ and $`d=O(\log M)`$; for example perturbations $`\exp[-A(\log(M+2))^2]`$ with large constant $A$ control the finite power sums. This presumes the list and multiplicities, including boundary classification, are given correctly.

## How many uncanceled zeros must occur

Let $`R=(r+\theta)/2`$ and let $k$ count the **distinct** exceptional roots in $`|z|\le r`$. Multiply $H$ by $`\prod_{|\rho|\le r}(z-\rho)/(R+r)`$. On the disk $`|z|\le R`$ each product factor has modulus at most one. A near-pole summand cancels its own denominator, and an outside summand has denominator at least $r-R$. The resulting holomorphic function is bounded by $2M/(r-R)$ and still vanishes to order at least $D-1$. The maximum principle after division by $`z^{D-1}`$ bounds it on $`[0,\theta]`$ by an additional factor $`(\theta/R)^{D-1}`$. Undoing the product and integrating therefore gives
```math
  |F(\theta)|\le\frac{2M\theta}{r-R}(\theta/R)^{D-1}
                            ((R+r)/\eta_0)^k
```
when $`R+r\ge\eta_0`$. A constant nonzero correlation requires $`k=\Omega(D/\log M)`$ for fixed $`r>\theta`$ and $`D\gg\log M`$. On the [distance-optimal SAT pair](how-far-a-thermal-pair-can-transmit.md) this is $`\Omega(M/(\log M)^2)`$ distinct uncanceled roots on **every** output.

There must also be a pole approaching the real continuation interval. Suppose the entire interval is at distance greater than $`\eta`$ from every pole. On disks of radius $`\eta/2`$ centered on the interval, $`|H|\le4M/\eta`$. Initially the concentric disk of radius $`\eta/8`$ improves the bound by $`4^{-(D-1)}`$. Move its center in steps of at most $`\eta/8`$. At each step the new small disk lies in the previous disk of radius $`\eta/4`$. The three-circles inequality at radii $`\eta/8,\eta/4,\eta/2`$ takes the square root of the previous improvement factor. The same bounds cover each step, hence
```math
 |F(\theta)|\le (4M\theta/\eta)\,4^{-(D-1)2^{-\lceil8\theta/\eta\rceil}} .
```
For $`D\ge M^\alpha`$ and fixed $`\alpha>0`$, a constant pair signal forces an uncanceled root within $`O(1/\log M)`$ of $`[0,\theta]`$. This excludes a uniformly positive zero-free corridor for that expansion. It does not identify which sector wins. The transmitting wire itself is polynomially contractible; these analytic requirements are for the physical temperature polynomials before contracting it. [Exact sector checks](../experiments/temperature_zeros_of_a_strong_distant_pair.py)
