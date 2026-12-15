# The sharp error of returning a shared entangled pair

December 15, 2026. Family 885. Working proof for `the-sharp-entropic-cost-of-a-universal-returned-pair`. Use natural logarithms and **root fidelity**, the absolute inner product of unit vectors.

## Result

Let $p,q$ be the Schmidt **probabilities** of two bipartite pure states. The players transform the first state to the second by local unitaries with clean padding, no communication and one shared pure pair of Schmidt rank at most $D$. The comparison vector includes the **same** pair at the end and all other work clean. Let $`e_D(p,q)`$ be the infimum Euclidean vector error, optimizing the pair as well. Then $`e_D^2=2(1-F_D)`$ at optimal root fidelity. Write

```math
 H=\ln D,\qquad M_j(p)=\sum_{i:p_i\gt0}p_i\ln^j(1/p_i).
```

For fixed different nonzero spectra let $r$ be the first positive index where these moments differ. Such an index exists by polynomial interpolation on the union of the two finite supports in log probability. The mass at a log probability determines its multiplicity. Identical spectra always cost zero.

**Sharp law.** There is a positive finite constant $`C_r`$ depending only on $r$ such that

```math
 \lim_{D\to\infty} H^r e_D(p,q)
 =\frac{C_r}{2r!}|M_r(p)-M_r(q)|,
 \qquad C_1=2\pi.\qquad (1)
```

For each $r$ a single sequence of pairs attains this coefficient simultaneously for all fixed $p,q$ agreeing through order $r-1$. The higher constants below are variational, with no closed form asserted. At equal entropy but unequal variance of log probability the fidelity loss is of order $`H^{-4}`$.

More generally prescribe a rank bound $`m=m(D)\ge2`$ with $`L=1+\ln m=o(H)`$. Among all pairs of laws of rank at most $m$ agreeing through order $r-1$, the same expression divided by $`H^r`$ gives the answer up to **additive** $`o((L/H)^r)`$, uniformly. One sequence of shared pairs for that rank bound and order suffices. There is no minimum Schmidt probability assumption.

In particular let $p$ be a product, and let a single pair serve every target of rank at most $m$, allowing different local operations. The optimal worst root fidelity satisfies

```math
 1-F_{\mathrm{worst}}
 =\left(\frac{\pi^2}{2}+o(1)\right)
   \left(\frac{\ln m}{\ln D}\right)^2.\qquad (2)
```

The maximally entangled target forces the leading term. This gives the inverse squared logarithmic rate asked about for **general** families by [Leung and Wang, v2, July 13, 2014, Sections 1 and 6](https://arxiv.org/pdf/1311.6842v2#page=12). It does not impose their regularity condition. A universal sequence for all fixed targets follows already by taking $L$ constant in the smoothing prescription below and fixing each target as $D$ tends to infinity.

## The constant

For probabilities $\mu$ on $[0,1]$ take the smallest $`N_r(\mu)`$, possibly infinite, for which

```math
 \left|\int \phi^{(r)}\,d\mu\right|
 \le N_r(\mu)\left(\int\phi^2\,d\mu\right)^{1/2}
 \qquad(\phi\in C^\infty_c(\mathbb R),\ \phi\ \mathrm{real}).
```

Then

```math
 C_r=\inf_\mu N_r(\mu)
 =\inf_g\left(\int_{\mathbb R}\frac{|g^{(r)}|^2}{g}\right)^{1/2}.
 \qquad (3)
```

The second infimum runs over smooth probability densities compactly supported inside $(0,1)$, extended by zero, with zero over zero interpreted as zero. This is the square root of the higher Fisher information studied by [Bobkov, December 13, 2024, Section 1 and Proposition 7.1](https://arxiv.org/pdf/2412.10200#page=14). We give the needed approximation argument.

Integration by parts, Cauchy–Schwarz and density of smooth test functions give equality of the two functionals for such $g$. Indeed a finite dual bound represents the distributional derivative by an $`L^2(g)`$ density relative to $g$, with that norm. To approximate a general $\mu$ of finite bound, convolve with a smooth probability kernel supported in $[-a,a]$. Apply the test inequality to the translated functions and average, using Cauchy–Schwarz. This preserves the bound. Compress the enlarged interval affinely inside $(0,1)$ with slope tending to one as $a$ goes to zero. The cost is the inverse $r$th power of that slope. This proves (3). A test equal to $`x^r`$ near the interval shows $`C_r\ge r!`$. An exponential bump proportional to $`\exp(-1/(x(1-x)))`$ on $(0,1)$, rescaled to a smaller interval, gives finiteness for each $r$.

For $r=1$ the integral is four times the squared derivative norm of $\sqrt g$. For example approximate the square root by $`\sqrt{g+a}-\sqrt a`$ and use the Dirichlet interval inequality, then send $a$ to zero. This gives $`C_1\ge 2\pi`$. The density $`2\sin^2(\pi x)`$ on $[0,1]$ with zero extension has dual bound $2\pi$ by one integration by parts, proving equality.

## Lower bound for every returned pair

Sort the two lists of Schmidt amplitudes of the product states in the same order, padding by zeros. Their Euclidean distance is the optimal error for this pair, by the singular value trace inequality. Write $a,b$ for the resulting unit lists and $s$ for the probability law of the pair. Pass to any sequence with $D$ tending to infinity. The law of $`\ln(1/s_i)/H`$ under $s$ is tight, and any subsequential weak limit $\mu$ is supported on $[0,1]$, since its tail above $1+c$ is at most $`D^{-c}`$. Likewise the normalized log probabilities under $`a^2`$ and $`b^2`$ have that same weak limit. Indeed tensoring adds an independent log probability, and for $X$ the log probability sampled from either question law,

```math
 \Pr\{X\gt \ln m+t\}\le e^{-t}\quad(t\ge0).
 \qquad (4)
```

In particular every fixed moment of order $j$ is $`O_j(L^j)`$.

Put $`\lambda=L/H`$. Pass further so $`(M_r(p)-M_r(q))/L^r\to d`$ and $`\|a-b\|_2/\lambda^r\to c`$. We need only finite $c$. For any fixed test $\phi$ in (3), write $`G(z)=z^2\phi(-2\ln z/H)`$ for positive $z$ and $G(0)=0$. By independence, expanding in $X/H$ about the **same** catalyst log probability on both sides gives

```math
 \lambda^{-r}\sum_i\big(G(a_i)-G(b_i)\big)
 \longrightarrow \frac{d}{r!}\int\phi^{(r)}\,d\mu .
```

All lower terms cancel. The unscaled remainder is $`O_\phi(\lambda^{r+1})`$ by (4). On the other hand $G''$ is bounded uniformly for $`H\ge1`$, even at zero, and

```math
 G'(z)=2z\left(\phi(-2\ln z/H)-H^{-1}\phi'(-2\ln z/H)\right).
```

Taylor expansion about the matched amplitudes $`a_i`$ bounds the absolute sum before rescaling by
$`\|a-b\|_2\|G'(a)\|_2+O_\phi(\|a-b\|_2^2)`$.
The derivative norm tends to $`2\|\phi\|_{L^2(\mu)}`$. For nonzero $d$, (3) now gives $`2c\ge |d|C_r/r!`$. The claim is automatic at $d=0$. Taking subsequences of a putative violating sequence proves the uniform lower bound, allowing the shared state to depend on both laws.

## A universal construction in log probability

Fix a density $g$ in (3) with finite functional $J$. Set

```math
 \tau=\sqrt{HL},\qquad B=(4r+8)\tau\ln(1/\lambda),\qquad A=H-2B,
 \qquad g_A(t)=A^{-1}g((t-B)/A).
```

For large $H$, $`A/H\to1`$ and $`\tau\gt1`$. Smooth $`g_A`$ with the Laplace probability kernel $`K(t)=e^{-|t|/\tau}/(2\tau)`$ to obtain $f$. The following relations involve only the catalyst.

```math
 e^{-|u|/\tau}\le \frac{f(t-u)}{f(t)}\le e^{|u|/\tau},
 \qquad
 \|f^{(r)}\|_f\le J A^{-r},\qquad
 \|f^{(r+1)}\|_f\le \frac{J}{\tau A^r},
 \qquad
 \|h\|_f^2=\int h^2/f .
 \qquad (5)
```

The first inequality follows pointwise from the kernel. For the second, convolve $`g_A^{(r)}`$ against $K$, square by Cauchy–Schwarz with weight $`g_A`$, divide by $f$ and integrate. For the third put the extra derivative on the kernel and use $`|K'|\le K/\tau`$ almost everywhere. Translation by $u$ on this weighted norm costs at most $`e^{|u|/(2\tau)}`$.

The continuous count of Schmidt amplitudes down to $`e^{-t/2}`$ is

```math
 N_f(t)=\int_{-\infty}^t e^u f(u)\,du.
```

It increases strictly from zero to infinity because of the tails and $\tau\gt1$. On the count half-line $x\gt0$ use the decreasing amplitude function $`a_f(N_f(t))=e^{-t/2}`$. Its squared integral is one. Tensoring this function with the finite list $\sqrt p$ and sorting by amplitude replaces $f$ by

```math
 f_p(t)=\sum_{i:p_i\gt0}p_i f(t-\ln(1/p_i)).
```

Indeed each component contributes $`N_f(t-\ln(1/p_i))`$ to the count. The distinction between the probability density and the **count** density $`e^t f(t)`$ matters in this calculation.

### Velocity of the sorted amplitudes

Let $`h_s=(1-s)f_p+s f_q`$ for $`0\le s\le1`$, and $`J_0(t)=e^{-t}\mathbf1_{t\ge0}`$. At fixed $`x=N_{h_s}(t)`$, differentiating with respect to $s$ gives

```math
 \frac{dt}{ds}=\frac{(J_0*(f_p-f_q))(t)}{h_s(t)} .
```

Using $`dx=e^t h_s(t)\,dt`$ in the squared derivative of the amplitude gives the exact speed

```math
 \left(\int_0^\infty |\partial_s a_{h_s}(x)|^2\,dx\right)^{1/2}
 =\frac12\|J_0*(f_p-f_q)\|_{h_s}.
 \qquad (6)
```

All inverses are classical on the open half-line. The pointwise fundamental theorem of calculus and the integral triangle inequality bound the endpoint distance by the integral of (6). The following estimates give finiteness on the full interval.

By (5) and Jensen, $`h_s/f\ge \exp(-\ln(m)/\tau)`$ uniformly. Convolution with $`J_0`$ costs at most $`(1-1/(2\tau))^{-1}`$ in the $f$ norm. Taylor expansion through order $r$ of the translations defining $`f_p,f_q`$, with cancellation through order $r-1$, gives

```math
 \left\| f_p-f_q-
 \frac{(-1)^r(M_r(p)-M_r(q))}{r!}f^{(r)}\right\|_f
 \le O_r\left(\frac{J L^{r+1}}{\tau A^r}\right)
 =o(\lambda^r).\qquad(7)
```

In fact the integral remainder for displacement $X$ has norm at most
$`X^{r+1} e^{X/(2\tau)}J/((r+1)!\tau A^r)`$. By (4) the expectation of the numerator before $J$ is $`O_r(L^{r+1})`$, since $`L/\tau=\sqrt\lambda`$ and the overshoot above $\ln m$ is dominated by a mean-one exponential. Substituting (7) and (5) into (6) gives

```math
 \|a_{f_p}-a_{f_q}\|_2
 \le \frac{J}{2r!H^r}|M_r(p)-M_r(q)|+o(\lambda^r).
 \qquad (8)
```

The leading term involves a difference of moments. Estimating separate transports for each Schmidt component before sorting can lose even the leading term.

### Return to $D$ entries

For $t\le B/2$ the total probability is at most $`e^{-B/(2\tau)}/2`$. Likewise the mass above $H$ is at most $`e^{-B/\tau}/2`$. As $`N_f(H)\le e^H=D`$, discarding count above $D$ loses only the latter bound in squared norm. Clip the amplitude from above at $`e^{-B/4}`$, losing at most the former bound in squared norm. For a decreasing function bounded by that cap, projecting on constants on the $D$ successive unit intervals costs at most $`e^{-B/4}`$ in norm. The sum of the oscillations is bounded by the cap. Normalizing at most doubles the total norm error. Thus the resulting unit step vector $v$ differs from $`a_f`$ by $`o(\lambda^r)`$, since $`e^{-B/(4\tau)}=\lambda^{r+2}`$ and $`\tau\gt1`$.

Sorting nonnegative amplitude functions is nonexpansive in $`L^2`$. For indicator superlevel sets, the overlap is at most the smaller measure, attained by sorting both to initial intervals. Integrate this inequality over both levels to see that sorting increases their inner product. Consequently tensoring with either normalized Schmidt list and sorting changes the approximation error by at most the error already paid. Sorted products with the step vector have unit-interval steps, so the comparison is an actual finite Schmidt matching, implemented by local permutations. This proves (8) with $v$ on both sides.

Let $J$ tend to $`C_r`$ via (3). All bounds for the construction depend on $g$ only through its unit-interval support, normalization and $J$, so the profiles can be selected before the two input laws. For simultaneous fixed laws of arbitrary fixed ranks, choose the smoothing prescription with $L$ fixed, for example $L=2$. Every fixed rank still has the stated tail estimates, with constants depending on that rank, and $`\tau\to\infty`$. This proves (1) and the uniform statement. Equation (2) follows because the maximum entropy is $\ln m$ and $L/\ln m$ is bounded.

## Signed exchanges exhibiting every order

Give the states $P,Q$ of Schmidt laws $p,q$ orthogonal flags on **both** sides. Take the trace-norm-one Hermitian quantum XOR game

```math
 M=\frac{|P\rangle\langle Q|+|Q\rangle\langle P|}{2}.
```

Its optimal bias at prior Schmidt rank $D$ or less is exactly $`F_D(p,q)`$. Indeed the score is the real part of the cross matrix element between the two flagged states with the same prior. Local contractions cannot exceed the matched Schmidt overlap by isometric dilation. Conversely a Schmidt matching between the two flagged local sectors can be used in one direction and its adjoint in the other as the two blocks of each Hermitian sign. Pad local dimensions with zeros when needed. A mixed strategy cannot improve the fixed-dimension optimum by linearity in its prior. Thus the same error law applies to a physical signed test. The product against a target flat on $m$ coefficients is the exchange of [Regev and Vidick, Example 4.13 and Section 5](https://arxiv.org/pdf/1207.4939#page=19).

For any positive integer $r$, at length $`r-1+j`$ put $`2^j\binom rj`$ entries of probability $`2^{-(r-1+j)}`$, for $`0\le j\le r`$. Give the even $j$ entries to $p$ and the odd ones to $q$. Both laws are normalized. The moment differences are alternating finite differences, zero through order $r-1$ and $`(-1)^r r!(\ln2)^r/2^{r-1}`$ at the next order. These games have limiting bias one, no perfect finite strategy and bias loss of exact order $`(\ln D)^{-2r}`$. For example the rank-five law consisting of one half and four eighths against four quarters has equal entropy but different second moment.

For [the perfect rank-one test](deciding-perfect-quantum-play-and-finite-attainment.md#the-two-directed-problems), the common decomposition there supplies a finite set of labelled pure exchanges. The construction at $r=1$ uses the same pair for every label, with errors combined in squared norm. Its upper bound applies directly. In an arbitrary rank-one game the auxiliary state can change and the referee need not reveal the labels. The matching lower bound above only charges a **returned** pair or the stated signed exchange.

## Comparisons and controls

The searches included universal embezzling families, optimal fidelity under local unitaries, Schmidt spectra, catalytic conversion, capacity of entanglement, information variance and higher Fisher information. Use the following distinctions.

* Grant the matched Schmidt coefficients of [Leung and Wang, Section 1](https://arxiv.org/pdf/1311.6842v2#page=2), the harmonic family of [van Dam and Hayden](https://arxiv.org/pdf/quant-ph/0201041#page=2) and [Shor's sine coefficients reported by Leung, Toner and Watrous](https://cs.uwaterloo.ca/~watrous/Papers/CoherentStateExchange.pdf#page=6) for a fixed coherent exchange. The earlier [one profile for several dilations](a-finite-entanglement-bound-for-rounding-two-quantum-xor-lists.md#weighted-conversion-with-a-single-profile) already gives quadratic displacement loss on a logarithmic scale. Here one must recover the **signed difference** of the first unequal moments after tensoring two arbitrary laws. Bounding each rescaling separately loses this cancellation.
* [Zanoni, Theurer and Gour, v3, April 10, 2024, Definition 5 and Theorem 6](https://arxiv.org/pdf/2303.17749v3#page=6) characterize universality under local operations and classical communication. [Zhang, Liu and Chen, September 22, 2026, preprint, pp. 3 and 10](https://arxiv.org/pdf/2609.26362#page=10) compare translated Gaussian profiles under majorization for their many-body resource. The optimization here uses local isometries and compares the entire returned vector. No optimality over protocols with classical messages is inferred.
* The [exact dyadic and numerical controls](../experiments/returning_a_shared_pair_after_matching_log_moments.py) check moments to order 32 and a tiny optimal rearrangement by all 720 permutations. With target probabilities $(0.1,0.9)$, the elementary log-sine finite test at $`D=2^{20}`$ gives $`H e/\pi=0.320953`$ versus entropy $0.325083$ and root mean square log probability $0.734970$. This diagnostic uses a trial profile. A separate implementation rounds a smoothed count quantile at $`D=16384`$, explicitly exchanges the signed sectors, and obtains biases $0.980483482$, $0.993735670$ and $0.994686190$ for the first three dyadic cases. The two finest meshes agree in the resource vector to within $`2\cdot10^{-5}`$.
* Quadrature for the continuous speed, using trial densities proportional to $`\sin^{2r}(\pi x)`$ on the interval and a convex upper estimate on the reciprocal in (6), gives ratios to the leading **trial** term of $0.992754$, $0.971654$ and $0.937602$ for $r=1,2,3$ at $`A=262144\ln2`$. Refining the mesh agrees to the displayed precision. The interval length is an integration parameter. No state of that many qubits was simulated. An initial shorter interval missed a numerical convergence check for the higher orders. Extending the interval and evaluating the interior finite differences by Fourier multipliers avoids subtracting almost identical probabilities.
* [Lean](../lean/ReturningSchmidtMoments.lean) checks the fidelity identity, the dimension-free sum of matched Taylor remainders, the scalar change of variables in (6), and the finite moment cancellation step. The compactness and interpolation arguments above are mathematical proofs. No priority claim, efficient preparation result or class implication.
