# When a public question forces traffic across the entire line

With a hard transmission cap, the [late parity test](what-average-quantum-information-buys-before-a-late-cubic-parity.md) needs order $`\beta h`$ bits of advance information for silence at bias $`\beta`$ and affine input rank $h$. If the advance information is smaller, almost a $`\beta`$ fraction or more of the public questions must pay linear traffic at **all balanced cuts simultaneously**. A central reader using dense coding comes within a factor two of the resulting lower bound on mean traffic.

The proof uses a measurement on the averaged signed response. It measures that operator in the analysis only. There is no assumption that the sites can implement it. In particular, its control can depend on both raw input halves.

## Actual advice and operator comparison

Use $m$ ordered binary flags with original product uniform law $`\pi`$. Write $`x=x_0+\sum_i v_iW_i\in\mathbb F_{2^b}`$ with public binary column rank $h$. Keep the input with probability $`f(w)`$ of mean $`p\gt0`$. The retained distribution is $`\mu=f\pi/p`$. All inherited quantum memory $E$ has density $`\rho_w`$ conditional on the word. Let

```math
 \rho=\sum_w\mu(w)|w\rangle\langle w|\otimes\rho_w,\qquad
 \sigma=\mathbb E_\mu\rho_w,\qquad
 \tau=\rho_W\otimes\sigma,\qquad
 \chi=I(W:E)_\rho=D(\rho\Vert\tau).
```

These quantities are measured in bits. Include any independent prior entanglement in a common initial register. This leaves $`\chi`$ unchanged. Keep the **same** Hilbert space of initial memory across all masks and cuts. If the protocol uses fresh independent ancillary states, allocate a product of the resources for every public schedule, using only the relevant factors.

A fresh uniform public linear functional $a$ asks for $`a(x^3)`$. All answer bits count. Use the [public schedule model](information-received-after-a-late-cubic-parity-challenge.md#which-information-is-charged) with local access to the flags, finite dimensions and a fixed schedule for each mask. At each cut count all crossing qubits in either direction by log dimension, including the wires needed to encode any private timing or routing choices. Choose $h$ independent columns in site order. At the cut after chosen column $j$, for $`1\le j\lt h`$, put $`l_j=\min(j,h-j)`$ and write $`q_j(a)`$ for the scheduled traffic. A long send pays at every crossed cut.

For fixed word and mask pull the product of the sites' sign observables back through the protocol to the initial memory. Denote the resulting Hermitian contraction by $`P_a(w)`$. Put $`S_a(w)=(-1)^{a(x^3)}`$. For any public set $D$ of masks form the block diagonal operator $`Y_D`$ with blocks

```math
 Y_D(w)=\mathbb E_a 1_D(a) S_a(w)P_a(w).
```

The expectation always uses the original uniform law. Missing masks receive zero score, without renormalizing. Write $Y$ for the full set and $`\mathrm{Tr}(\rho Y)=\beta\gt0`$. The support of $`\rho`$ lies in that of $`\tau`$.

If $`q_j(a)\le q`$ throughout $D$, the [ordered question calculation](pricing-the-joint-quantum-memory-of-a-selective-cubic-filter.md#ordered-pairs-of-questions) at `169c8b13d`, **before its Cauchy–Schwarz step is used to price advice**, yields

```math
 \mathrm{Tr}(\tau Y_D^2)
 \le \Pr(D)\,2^{2q-(l_j-1)/2}/p.
 \qquad (1)
```

Indeed $`Y_D(w)^2`$ is positive. Pass from $`\mu`$ to $`\pi`$ at cost $`1/p`$, then expand the square with two independent masks. Each ordered pair of masks in $D$ gives a term bounded in absolute value by $`2^{2q-r(a+a')/2}`$, where $r$ is the binary rank of the cross phase. This is the two-sided crossing-index factorization against the fixed common state $`\sigma`$, valid without commutation. In the resulting nonnegative bound drop membership of the **second** mask only. With the first fixed, the sum is uniform and $`\mathbb E2^{-r/2}\le 2^{(1-l_j)/2}`$. This preserves the first mask's probability. One cannot generally multiply by the square of that probability.

## A sharp scalar inference

Let $Z$ be any of these averaged responses. Suppose its actual mean is at least $`\gamma\gt0`$ and $`\mathrm{Tr}(\tau Z^2)\le\epsilon`$. Measure $`X=|Z|`$ on both inputs. Write $`P,Q`$ for its spectral laws under $`\rho,\tau`$. Then $`0\le X\le1`$, $`\mathbb E_P X\ge\gamma`$, $`\mathbb E_Q X^2\le\epsilon`$. By [Müller-Hermes and Reeb v3, Theorem 1](https://arxiv.org/pdf/1512.06117v3#page=2), $`\chi\ge D(P\Vert Q)`$.

A first test uses the spectral projector $`X\ge u`$ with $`0\lt u\lt\gamma`$. Its true mass is at least $`(\gamma-u)/(1-u)`$ and its independent mass at most $`\epsilon/u^2`$. Binary relative entropy separates them when the bounds do. A stronger comparison below needs no choice of a threshold.

For $`0\lt\epsilon\lt\gamma^2`$, write $`d_2`$ for Bernoulli divergence in bits. Then

```math
 \chi\ge
 \inf_{0\le z\lt\sqrt\epsilon}
 d_2\left(\frac{\gamma-z}{1-z}\ \middle\Vert
         \frac{\epsilon-z^2}{1-z^2}\right).
 \qquad (2)
```

This is optimal for the two scalar constraints above. It does not assert that the rank bound (1) is tight. When $`\epsilon\ge\gamma^2`$ a constant variable gives zero scalar cost. When $`\epsilon=0`$, positive bias is impossible under the support condition.

To prove (2), let $`u=\mathbb E_Q X`$ and $`s=\mathbb E_Q X^2`$. Zero variance is impossible since $P$ is supported on the support of $Q$ and $`u\lt\gamma`$. Thus $`u^2\lt s\le u\lt1`$. Define

```math
 z=\frac{u-s}{1-u},\quad r=\frac{s-z^2}{1-z^2},
 \quad d=\frac{\gamma-z}{1-z}.
```

The variable on $`\{z,1\}`$ with mass $r$ at one has the same mean and variance under the comparison law. Here $`0\le z\lt u`$ and $`0\lt r\lt d\le1`$. [Seneta and Weber, Theorem 1(i)(a), page 414, equation (1)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F2D9D5BB90840A4C10A044C66D48877F/S144678870001884Xa.pdf/attainable-bounds-for-expectations.pdf#page=4) on $`X-u`$, upper endpoint $`1-u`$, gives for $`t\gt0`$

```math
 \mathbb E_Q e^{t X}\le (1-r)e^{t z}+r e^t .
```

Their lower support point before undoing the centering is $`-(s-u^2)/(1-u)`$. Use the exponential tilt $`t(1-z)=\ln(d/r)-\ln((1-d)/(1-r))`$. For $`d\lt1`$, $`L=t(X-1)+\ln(d/r)`$ has $`\mathbb E_Q e^L\le1`$. The variational bound $`D(P\Vert Q)\ln2\ge\mathbb E_P L`$ gives $`D(P\Vert Q)\ge d_2(d\Vert r)`$. For $`d=1`$ use continuity from smaller required means. The [Lean file](../lean/SpectralAdviceTilt.lean) checks `SpectralAdviceTilt.entropyTilt` and `twoPoint` for finite spectral laws, including zero true masses. It takes the supplied exponential comparison and slope as hypotheses.

At fixed $z$, increase $s$ to $`\epsilon`$ in the formula for $r$. The resulting upper mass still has mean at most $`\sqrt\epsilon\lt\gamma`$, hence lies below $d$. Increasing the second argument up to $d$ decreases binary divergence. This proves (2). Conversely every trial point in (2) gives actual scalar laws on $`\{z,1\}`$ with the two displayed masses. They have actual mean $`\gamma`$, comparison second moment $`\epsilon`$ and precisely the stated divergence.

In particular let $`y=\gamma-\sqrt\epsilon\gt0`$. Since the true trial mass is at least $y$ and the comparison mass at most $`\epsilon`$, (2) implies, when the bracket is positive,

```math
 \chi\ge y\left(\log_2(1/\epsilon)-\log_2(e/y)\right).
 \qquad (3)
```

Use $`H_2(t)\le t\log_2(e/t)`$ and the monotonicity of the positive bracket. At a hard cap $q$ for a cut take $`\epsilon=2^{2q-(l_j-1)/2}/p`$. At the middle cut with $`q=o(h)`$ and $`\log_2(1/(p\beta))=o(h)`$ this gives $`\chi\ge(1/4-o(1))\beta h`$. [Rare advance revelation](what-a-correlated-success-flag-costs-at-the-late-cubic-question.md) suffices at order $`\beta h`$. This settles the scale even at vanishing bias.

## A common set of expensive public questions

Suppose $`h\ge2`$. Fix $`L\gt0`$ and put

```math
 t_j=\frac{l_j-1}{4}-\frac12\left(\log_2(1/p)+L\right).
```

Assign each mask with $`q_j(a)\le t_j`$ somewhere to the first such cut. Let $`D_j`$ be these disjoint groups and $D$ their union. The operators for different cuts need not commute. The Hilbert–Schmidt triangle inequality applied to their **common** input gives

```math
 \sqrt{\mathrm{Tr}(\tau Y_D^2)}
 \le\sum_j\|Y_{D_j}\sqrt\tau\|_2
 \le2^{-L/2}\sum_j\sqrt{\Pr(D_j)}
 \le\sqrt{(h-1)2^{-L}}.
 \qquad (4)
```

No measurement or advice penalty is paid separately at each cut. Feed $`\epsilon=(h-1)2^{-L}`$ and a desired $`\gamma\lt\beta`$ into (2) or (3). If the resulting lower bound exceeds the available $`\chi`$, then $`\mathrm{Tr}(\rho Y_D)\lt\gamma`$. Since a single mask's score is at most one,

```math
 \Pr_a[\text{for every }j,\ q_j(a)\gt t_j]\gt\beta-\gamma .
 \qquad (5)
```

If $`\log_2(1/(p\beta))=o(h)`$ and $`\chi=o(\beta h)`$, choose $`L=o(h)`$ growing faster than $`1+\log_2(h/\beta)+\chi/\beta`$. For any fixed positive fraction $`\gamma/\beta\lt1`$, (3) then exceeds $`\chi`$ eventually. Thus at least $`(1-o(1))\beta`$ of all masks pay $`q_j(a)\gt l_j/4-o(h)`$ simultaneously. Since $`\sum_{j=1}^{h-1}l_j=\lfloor h^2/4\rfloor`$, mean total traffic is at least $`(1/16-o(1))\beta h^2`$ qubits.

For a comparison take $`h=b=m`$ basis sites. On a prescribed fraction $`\beta`$ of masks, gather all flags at the middle site. For an unrepresentable fraction round it up to the next multiple of $`2^{-b}`$ and use a final local coin to achieve the required bias. On all other masks emit an independent fair sign at one site. On a gathering mask use [Bennett and Wiesner dense coding](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.69.2881) with independent adjacent pairs. Every site receives the growing string from the outside, appends its own bit and transmits in pairs, padding a last odd bit. This costs $`\lceil l_j/2\rceil`$ per cut. The center computes the answer and all other sites reply with the unit sign. The mean bill is at most $`(1/8+o(1))\beta h^2`$ under the same logarithmic hypothesis. This uses the original input law, even after selection.

## Controls and limits

The [finite checker](../experiments/averaged_quantum_responses_under_a_hard_cap.py) reuses the [two-way crossing expansion](../experiments/checking_joint_advice_against_a_fresh_pair_of_masks.py) and the actual small-field cubes. It tests $`1440`$ scalar tilts, the two-point attainment identities and the four orthogonal dense-coding transmissions. The grid search of (2) is a numerical upper approximation to the infimum. All stated universal inequalities use the proof above.

**Coherent rare advice.** On odd width $`h=b`$, use the [joint phase label](pricing-the-joint-quantum-memory-of-a-selective-cubic-filter.md#what-the-extra-hypothesis-buys)

```math
 |\phi_y\rangle=2^{-h/2}\sum_i(-1)^{i\cdot y}|i,i\rangle,\qquad y=x^3 .
```

Take a coherent superposition of a two-site vacuum with this state with squared weights $`1-r,r`$. Also test the dephased mixture. On the active block measure translation by the mask at both sites. One side gives a fair answer on vacuum, and the local observables have no cross terms to vacuum. The average signed response on the occupied correlated plane is exactly the projector onto the correct label by Fourier orthogonality. For $N$ equally likely distinct retained labels the threshold measurement has masses $`r,r/N`$. The mixture costs $`r\log_2 N`$ bits of Holevo information. The pure state costs $`H_2(s)+s\log_2(N-1)`$ where $`s=r(1-1/N)`$. At $`h=7`$, $`r=1/7`$ with all flags retained the measured binary charge is about $`0.810759`$ bits, against $`1`$ mixed and $`1.579364`$ coherent bits. At three bits with the two outside flags required equal, all four labels still give the stated masses. These tests achieve order $`\beta h`$ for the mixed state and, at subexponentially small bias, also the coherent one.

**Two actual transmissions.** At three bits retain the five words numbered $`3`$ to $`7`$. Send the left qubit, apply the right two-qubit unitary, return the first qubit and measure both signs. Fix the public family of operations before choosing the advice. For each word the prior pure state is a top eigenvector of its response averaged over all masks. The operations for different questions do not commute. Signed bias is $`0.453028`$ and the measured reference second moment is $`0.116238`$. At the measured first and second reference moments the tilt gives $`0.341670`$ bits, compared with measured divergence $`1.631633`$ and joint Holevo information $`1.788586`$. At this small width (1) by itself gives no positive price.

**Different cuts on different masks.** At nine bits gather all flags on $`64`$ masks. On the other $`448`$, break exactly one of cuts $`3,4,5,6`$ and gather the two banks separately. Each bank returns a deterministic sign chosen from its own local table. Sum of the four individual second moments is about $`0.008680`$. The second moment of their sum is $`0.026233`$. A proof using disjointness of masks to drop the cross terms would fail.

**Large-width arithmetic.** At $`h=4097`$, $`p=\beta=2^{-12}`$ and $`\chi\lt6\cdot10^{-8}`$ as allowed by the [rare pure input](what-average-quantum-information-buys-before-a-late-cubic-parity.md#a-rare-pure-component), choose $`L=52`$ and $`\gamma=\beta/32`$. Equation (4) gives $`\epsilon=2^{-40}`$. In (3) use $`y\ge\beta/64=2^{-18}`$. The lower bound $`2^{-18}(40-20)`$ exceeds the budget. More than $`31\beta/32`$ of masks therefore cost over $`479.75`$ qubits at each middle cut and over $`921120`$ in total. Mean traffic exceeds $`217.8552`$ qubits. Central dense coding averages $`512.5`$. These are schedule counts, with no enumeration of the large masks.

The bounds concern scheduled physical dimensions conditional on the initial success flag. Late traffic per initial draw is multiplied by $p$ if rejected draws have none. The [amortized receiver cost](what-average-quantum-information-buys-before-a-late-cubic-parity.md) instead charges conditional information, which can be very small on a coherent vacuum branch even with a large physical wire. Equation (5) uses a public mask partition. An adaptive partition by private transcripts or a proof for unrestricted decision algorithms needs another argument.
