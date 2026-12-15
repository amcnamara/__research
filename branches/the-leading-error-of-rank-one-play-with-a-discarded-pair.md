# The leading error of rank-one play with a discarded pair

December 15, 2026. Family 885. Working proof for `the-leading-cost-of-discarding-entanglement-in-a-rank-one-game`.

## Result

Fix finite pure states $P$ on $ABR$ and $Q$ on $A'B'R$. Alice and Bob receive $A,B$ and share an arbitrary independent pure pair of Schmidt rank at most $D$. They act separately, sending back $A',B'$ to be tested against $Q$ together with the untouched referee register $R$. They can discard **any** final work. Write $`w_D`$ for the supremal win probability. This is the game in [Cooney, Junge, Palazuelos and Pérez-García, v2, Theorem 3.2](https://arxiv.org/pdf/1112.3563v2#page=17) with a rank bound on the prior alone.

Assume $`\sup_D w_D=1`$. The [exact limit test](deciding-perfect-quantum-play-and-finite-attainment.md#an-exact-rational-test-for-the-limit) gives a particular common decomposition of the Alice and referee marginals,

```math
 P_{AR}=\bigoplus_i p_i S^i_{L_iR}\otimes\alpha_i,\qquad
 Q_{A'R}=\bigoplus_i p_i S^i_{L_iR}\otimes\beta_i.                 \qquad (1)
```

The summands must be those of the **minimal sufficient algebra**, specified below. A refinement that appends arbitrary auxiliary labels can give a false lower bound. All factors are normalized, all $`p_i`$ are positive and null directions are suppressed. Purify each common factor identically. On the purifying side Bob receives an orthogonal copy of the index, up to a local isometry. The referee may be unable to distinguish the indices.

For a density $\alpha$ let $`\kappa_j(\alpha)`$ be the cumulant of order $j$ of $\ln(1/a)$ when each positive eigenvalue $a$ is drawn with its probability, including multiplicities. Thus its generating function is

```math
 \ln \mathrm{Tr}\,\alpha^{1-t}
   = \sum_{j\ge1}\kappa_j(\alpha)t^j/j!
```

near zero, using natural logs. The first two cumulants are entropy and variance of log probability. Let $r$ be the first positive order at which the numbers

```math
 d_i=\kappa_r(\alpha_i)-\kappa_r(\beta_i)
```

are **not all equal**. Write $`\bar d=\sum_i p_i d_i`$ and $`\sigma^2=\sum_i p_i(d_i-\bar d)^2`$.

* If no such order exists, finite perfect play is possible.
* Otherwise there is no finite perfect strategy, and with $H=\ln D$,

```math
 \lim_{D\to\infty} H^r \sqrt{2-2\sqrt{w_D}}
   =\frac{C_r}{2r!}\,\sigma,\qquad
 \lim_{D\to\infty} H^{2r}(1-w_D)
   =\frac{C_r^2}{4(r!)^2}\,\sigma^2.                             \qquad (2)
```

Here $`C_r`$ is the [universal derivative constant](the-sharp-error-of-returning-a-shared-entangled-pair.md#the-constant), with $`C_1=2\pi`$. The [second constant](the-sharp-second-coefficient-for-returning-an-entangled-pair.md) has a separate calculation. In particular for nonconstant entropy changes the leading loss in **winning probability** is $`\pi^2`$ times their variance divided by $`H^2`$. A common entropy change can disappear entirely, even if it is nonzero.

The theorem concerns each fixed game. Constants in the proof may deteriorate as two summands become indistinguishable. The exact endpoint tests for explicit rational games do not require evaluating cumulants. No polynomial cost for the local operations or for deciding equalities of these real constants is used here.

## Attaining the coefficient

Dilate local operations to isometries. The optimal Euclidean vector error for comparison with $Q$ tensored with an arbitrary common final pure pair equals $`\sqrt{2-2\sqrt{w_D}}`$, interpreting optimal by infimum. Indeed the partial inner product against $Q$ has norm equal to the square root of the winning probability. Normalize it to get the best final pair, or take any unit vector if it vanishes.

Form two ordinary probability laws from the spectra,

```math
 A_0=\bigoplus_i p_i\alpha_i,\qquad B_0=\bigoplus_i p_i\beta_i.
```

Use the purification of $`B_0`$ as part of the prior and compare with the purification of $`A_0`$ in the final work. In summand $i$ the remaining exchange is

```math
 \alpha_i\otimes B_0\longrightarrow\beta_i\otimes A_0.          \qquad (3)
```

Products here describe Schmidt probabilities. Put $`m_\alpha(t)=\mathrm{Tr}\,\alpha^{1-t}`$. The difference in generating functions for **moments** of the two sides is

```math
 \sum_j p_j^{1-t}
  \left(m_{\alpha_i}(t)m_{\beta_j}(t)-m_{\beta_i}(t)m_{\alpha_j}(t)\right).
```

The terms in parentheses vanish through order $r-1$, with derivative of order $r$ equal to $`d_i-d_j`$. This follows by taking the log of the ratio of the two products, then exponentiating at constant term one. Thus the moment difference at order $r$ in (3) is $`d_i-\bar d`$. When $r$ does not exist, the functions agree near zero. The finite spectra then agree including multiplicity, by interpolation on the log eigenvalues, so (3) is exact with a finite prior.

For finite $r$ spend the remaining rank $`\lfloor D/\mathrm{rank}(B_0)\rfloor`$ on the [same returned pair for all the exchanges](the-sharp-error-of-returning-a-shared-entangled-pair.md#result) at order $r$. Its log rank is $H-O(1)$. Control the local Schmidt permutations by the orthogonal labels, retaining the same common final work in the comparison. The squared errors average with weights $`p_i`$, which gives the upper bound on vector error in (2).

The converse must handle strategies that mix the summands and return a final pair unrelated to the prior. We first recover the summands stably, then compare their log probabilities to second order in the vector perturbation.

## Recovering the central projections

Flatten the actually transformed input into a matrix $X$ with Alice's outputs (including work) as rows and Bob's outputs and the referee as columns. Flatten the desired product $Q$ times the chosen final pair as $Y$ in the same spaces. Use $`\|\cdot\|_2`$ for the Hilbert–Schmidt norm, so that $`e=\|X-Y\|_2`$ is vector error. Write $`a=XX^*`$, $`b=YY^*`$. For a fixed strictly positive matrix $c$ on the referee's column index define

```math
 A_c=X(I\otimes c)X^*,\qquad B_c=Y(I\otimes c)Y^*,
 \qquad U_X(c,t)=A_c^{it}a^{-it},\quad t\in\mathbb R .
```

Use zero on every kernel, including for $t=0$. The column convention can transpose a referee effect, which leaves the set of positive definite effects unchanged. These are the finite-dimensional Connes cocycles, allowing an inessential scalar normalization. Grant the identification of the minimal sufficient algebra by [Guţă and Jenčová, v2, May 24, 2007, after Theorem 3.3](https://arxiv.org/pdf/quant-ph/0606213v2#page=14). Here is the precise connection to (1) and the stability needed for a rank bound.

For the original input alone, call its Alice marginal $\rho$, its reference matrix blocks $`C_{jk}`$, and their positive definite combinations on support $`\rho_c`$. The algebra of the limit test is generated on support by the letters $`\rho^{-1/2} C_{jk}\rho^{-1/2}`$ and their integer conjugations by $\rho$. The paired algebra uses both original states at once, with the common generators matched by the limit test. In its factorization (1) it acts as all matrices on the left factors and identity on the auxiliary factors.

The paired cocycles generate exactly this algebra. Inclusion in it follows from (1), since each auxiliary positive power cancels its inverse. For the reverse inclusion, the cocycle law

```math
 U(c,s+t)=U(c,s)\rho^{is} U(c,t)\rho^{-is}
```

in each representation gives invariance of the generated star algebra under simultaneous imaginary conjugations. All the functions here are finite sums of exponentials on support. If a linear functional annihilates a curve for all real times, its entire continuation vanishes. Hence the same algebra contains the values at complex times and is invariant under conjugation by arbitrary powers. At $t=-i$ the generators give $`\rho_c\rho^{-1}`$. Positive definite $c$ span the reference matrices over the complex numbers. Conjugation by $`\rho^{-1/2}`$ now gives the normalized letters, and then all their integer translates. This argument works simultaneously in the two finite representations. In particular the minimal central idempotents are fixed star polynomials in finitely many paired cocycles. Use $U(I,0)$ as unit on support.

Tensoring with a prior or a final pair simply tensors the original reference blocks by the respective auxiliary density before the local isometries. Thus the same polynomials recover projections $`P_i^X,P_i^Y`$ onto the input and target summands in the common output space, including only occupied directions. They commute with $a,b$ respectively. No measurement or access to the referee is being granted.

**Stability.** Uniformly over both auxiliary pairs, their dimensions and all local isometries,

```math
 \|(P_i^X-P_i^Y)\sqrt a\|_2+\|(P_i^X-P_i^Y)\sqrt b\|_2=O(e).       \qquad (4)
```

First, $`\|\sqrt{A_c}-\sqrt{B_c}\|_2\le\sqrt{2\|c\|}\,e`$, where $`\|\cdot\|`$ is operator norm. Indeed apply absolute value to the Hermitian matrices with the weighted rectangular arrays $X(I\otimes\sqrt c)$ and $Y(I\otimes\sqrt c)$ in the upper right, their adjoints below and zeros on the diagonal. Absolute value contracts Hilbert–Schmidt distance by expanding in the two eigenbases and using the scalar inequality. Keep only the upper left block. The same argument with $c=I$ compares the unweighted square roots.

For $x,y\ge0$,

```math
 x\left|x^{2it}-y^{2it}\right|\le(2+2|t|)|x-y|.
```

For positive radii the chord is bounded by two and by $`2|t||\ln x-\ln y|`$. Multiply the second bound by the smaller radius and use the first on the difference. Zero radii follow directly. Expanding again in the two eigenbases proves

```math
 \|(A_c^{it}-B_c^{it})\sqrt{A_c}\|_2
 \le (2+2|t|)\|\sqrt{A_c}-\sqrt{B_c}\|_2.
```

The same bound holds with $`\sqrt{B_c}`$ on the right. Since $`A_c\ge\lambda_{\min}(c)a`$, one can weight the difference by $\sqrt a$ at constant cost. This gives the corresponding cocycle estimate by subtracting the two factors in turn, using that $`a^{-it}`$ commutes with $a$. The adjoint estimate follows as well, for instance by writing the adjoint difference as two terms and using $`A_c^{-it}a A_c^{it}\le A_c/\lambda_{\min}(c)\le K a`$.

For a fixed polynomial word telescope from the left, leaving a suffix $V$ of old factors on the right. Each old factor satisfies $`VaV^*\le K a`$, and bounds multiply along the word. Prefixes have norm at most one. This gives the first estimate in (4) for the full polynomial by the triangle inequality. Interchange old and new for the other. All constants may depend on the two original states and the chosen polynomials.

## Charging each projected error once

Let $\phi$ be a real smooth test function of compact support on the line. For a fixed shift $u$ set $f(x)=x\phi((u-\ln x)/H)$ on $x\gt0$, with $f(0)=f'(0)=0$ and $H\ge1$. The following estimates are uniform in $u,H$. Both $f'$ and $x f''(x)$ are bounded by constants depending only on the test. In particular

```math
 |f(y)-f(x)-f'(x)(y-x)|\le K_\phi(\sqrt y-\sqrt x)^2
 \qquad(x,y\ge0).                                             \qquad (5)
```

For $x/2\le y\le2x$ and positive $x$, use the second derivative bound on that interval. Outside it, bound by a constant times $x+y$, which suffices.

Fix $i$ and write $`P=P_i^X`$, $`Q=P_i^Y`$ temporarily. Compare $`\mathrm{Tr}\,P f(a)`$ to $`\mathrm{Tr}\,Q f(b)`$. Replacing $Q$ by $P$ in the second expression costs at most $`\|\phi\|_\infty\|(P-Q)\sqrt b\|_2^2`$. Indeed in a simultaneous eigenbasis for $b,Q$ the diagonal entries of $Q$ are bits. The absolute diagonal entries of $P-Q$ are the diagonal entries of $`(P-Q)^2`$. By (4) this costs only $`O(e^2)`$.

Apply (5) from an eigenbasis of $a$ diagonalizing $P$ to an eigenbasis of $b$, multiplying by the squared overlaps and the bits of $P$. The sum of absolute remainders is at most $`K_\phi\|\sqrt a-\sqrt b\|_2^2`$. Thus

```math
\begin{aligned}
 \mathrm{Tr}\,Q f(b)-\mathrm{Tr}\,P f(a)
 &=\mathrm{Tr}\,P f'(a)(b-a)+O(e^2)\\[0pt]
 &=2\Re\langle P f'(a) X,Y-X\rangle+O(e^2).
\end{aligned}                                                  \qquad (6)
```

Use the Hilbert–Schmidt inner product and expand $b-a$ around $X$ for the second line. In particular only $P(Y-X)$ enters at first order. This preserves the leading constant when summing over the labels.

## Canceling an arbitrary final distribution

Return to (1). Let $`R_i`$ denote the spectrum of the $`L_i`$ marginal of $`S^i`$, and treat all products of spectra below as independent product laws. Let $s$ and $t$ be the prior and final Schmidt probabilities. The positive eigenvalues in summand $i$ of $a,b$, divided by $`p_i`$, are

```math
 R_i\otimes\alpha_i\otimes s,\qquad R_i\otimes\beta_i\otimes t .
```

For the test in just this summand append the fixed law

```math
 T_i=\bigotimes_{j\ne i}(R_j\otimes\beta_j).
```

This is an average of scalar tests, with no physical register added. For a probability law $v$ write $`Z_v`$ for the random log inverse probability under $v$. In (6) take $`u=\ln p_i+Z_{T_i}`$ and average. The traces on the input and target sides, respectively, become

```math
 \begin{aligned}
 L_i&=p_i\,\mathbb E\phi((Z_s+Z_{K_i})/H),\qquad
      K_i=R_i\otimes\alpha_i\otimes T_i,\\[0pt]
 L'_i&=p_i\,\mathbb E\phi((Z_t+Z_K)/H),\qquad
      K=\bigotimes_j (R_j\otimes\beta_j).
 \end{aligned}
```

Every output has exactly the same law after division by $`p_i`$. In particular with $`c_i=d_i-\bar d`$ we have $`\sum_i c_i L'_i=0`$, independently of the dimension and spectrum of the final work.

Take a subsequence on which $`H^r e`$ approaches the lower limit, which may be assumed finite. The prior law of $`Z_s/H`$ has a further weak limit $\mu$ supported on $[0,1]$, since the tail above $1+\delta$ is at most $`D^{-\delta}`$ for $\delta\gt0$. The cumulant generating function of $`Z_{K_i}`$ is that of $`Z_K`$ plus the log ratio of the two auxiliary moment generating functions for label $i$. All its cumulants below $r$ are independent of $i$. Thus all moments below $r$ agree, and the moments of order $r$ equal a common number plus $`d_i`$. Taylor expansion around $`Z_s/H`$ gives

```math
 \lim H^r\sum_i c_i L_i=\frac{\sigma^2}{r!}\int\phi^{(r)}\,d\mu .
```

The remainder before rescaling is $`O(H^{-r-1})`$ since all $`K_i`$ are fixed.

Meanwhile the coefficient of $Y-X$ in (6), before the factor two and with the indicated shift averaged, has squared norm tending to $`p_i\int\phi^2\,d\mu`$. This follows by substituting $`f'(x)=\phi((u-\ln x)/H)-H^{-1}\phi'((u-\ln x)/H)`$ on support. The finitely many fixed shifts divided by $H$ vanish uniformly and the normalized input log eigenvalues converge in law to $\mu$. Coefficients for different summands are orthogonal in their row spaces. Apply Cauchy–Schwarz once to the whole signed sum in (6). Since $`H^r e^2\to0`$,

```math
 \frac{\sigma^2}{r!}\left|\int\phi^{(r)}\,d\mu\right|
 \le 2\sigma\,(\lim H^r e)
          \left(\int\phi^2\,d\mu\right)^{1/2}.
```

The definition of $`C_r`$ gives the matching lower bound in (2), including if the test norm on the right vanishes. Finally $`1-w_D=(1-\sqrt{w_D})(1+\sqrt{w_D})`$. This proves both limits and excludes every finite perfect strategy when $\sigma\gt0$, since one could reuse such a strategy at all larger rank budgets.

## Hermitian quantum XOR games

For any fixed Hermitian question matrix $M$ of trace norm one with limiting bias one, take a purification $P$ of $`|M|`$ and $Q=\mathrm{sign}(M)P$ as in the [signed comparison](deciding-perfect-quantum-play-and-finite-attainment.md#from-a-signed-question-to-the-two-states). Apply (1) to that pair. If $r$ exists, the largest bias $`b_D`$ with prior Schmidt rank at most $D$ satisfies

```math
 \lim_{D\to\infty}(\ln D)^{2r}(1-b_D)
   =\frac{C_r^2}{8(r!)^2}\,\sigma^2 .
```

Indeed the two Alice marginals agree. At the first order where any cumulant change is nonzero, its weighted mean is zero. To see this, subtract the marginal moment generating functions, obtaining the identically zero sum of $`p_i^{1-t}m_{R_i}(t)(m_{\alpha_i}(t)-m_{\beta_i}(t))`$. Take the derivative at that order. Consequently the first nonzero change already varies, all lower changes vanish and $\bar d=0$.

Dilating local Hermitian contractions to observables gives vector error $`\sqrt{2-2b_D}`$ with the shared pair returned in the comparison. Thus (2) gives the lower bound on this error. Conversely use the returned pair on all $`\alpha_i\to\beta_i`$ directly. The moment differences are $`d_i`$ and their weighted mean square is $`\sigma^2`$. Extend the local maps to unitaries $U,V$ by clean padding. Off-diagonal observables with blocks $`U,U^*`$ and $`V,V^*`$ on an additional shared Bell pair achieve the real part of the overlap, since the question matrix is Hermitian. The factor two in prior rank leaves the limit unchanged. If $r$ never occurs the exact signed test gives an unentangled perfect strategy.

## Checks and scope

[Python and NumPy](../experiments/mixing_invisible_labels_with_a_common_discarded_pair.py) exercise the estimates and [Lean](../lean/DiscardingEntanglement.lean) checks four scalar steps, namely the centered variance identity, weighted Cauchy–Schwarz, squared leakage on a single eigenvector and the two-radius phase estimate from the chord bounds.

* Take two distinct, possibly nonorthogonal referee rays, weights $1/5,4/5$, and input auxiliary ranks $2,8$ with flat spectra. Both targets are products. The minimal algebra has two labels, since one referee effect distinguishes the two expectation values. The clean and free leading vector coefficients divided by $\pi$ are $\sqrt{7.4}\ln 2$ and $0.8\ln 2$. The clean comparison follows by applying (6) with the same prior and output and weighting individual changes without centering, as detailed below. At prior rank $262144$ a trial sine vector with the factor $`B_0`$ gives $H e/\pi$ of $1.665526$ and $0.535107$ against the two specified final pairs. The actual projection in the free game wins with probability $0.9841549077$.
* For clarity, when a return is required, use the first order with any nonzero change, without subtracting the mean. In the tests $`L_i,L'_i`$ now $t=s$ as probability laws. Their moment differences vanish below that order and equal $`d_i`$ at it. The signed sum of their differences with coefficients $`d_i`$ gives the weighted mean square in place of the variance. The direct returned-pair upper bound matches it. This argument uses the same minimal algebra.
* With three labels of weights $1/2,1/4,1/4$, independent dyadic calculations through order 24 give exact agreement of (3) and the separate completions $`K_i`$ after centering. Each example consumes a common bit as well as changing the varying factor.
* The rotation control uses two noncommuting full-support referee densities on the same qubit. It recovers the central projections from one cocycle by polynomial interpolation, then mixes occupied and unused directions on both players. Across 60 rotations including Schmidt probabilities as small as $`2^{-80}`$ in the prior, the leakage and Taylor remainders divided by $`e^2`$ were at most $0.047$ and $0.385$ respectively. The powers use the known eigenbases for the tiny factors.
* A separate control swaps flat ranks 1 and 4 at equal weights. If the referee rays subtend angle $\gamma$, matching the physical labels by rank alone has vector error $2\sin(\gamma/2)$. At coincident rays the single merged summand gives exact success. This prevents treating the fixed-game asymptotic as uniform in the original input.

The comparisons assume independent prior entanglement and no communication. They concern explicitly specified games and impose no bound on the time to prepare a resource or perform the isometries. The [independent perfect-play checks](one-algebra-for-three-perfect-play-tests.md) distinguish exact, limiting and clean perfect play without evaluating the leading asymptotic. No priority or complexity class conclusion.
