# Full raw-degree cost on the sliding-triple cycle

Take the connected printing of the \(n\) positive cyclic triples at \(t=2^{-256}\), either plain or decorated. There is an explicit mixture of squares of real raw Walsh polynomials of degree at most \(d\), with exact expected-polynomial-time draws and deterministic polynomial-time scores for complete native configurations. Write \(C=\sum_\omega\pi(\omega)^2/Q(\omega)\) for the full reverse second moment. The critical degree fraction of this mixture is \(\delta=1/2-p\), where \(p\) is the limiting density of zero source bits under the actual target.

| Printer | Rigorous enclosure for \(\delta\) | Degree giving \(C=1+\exp[-\Omega(n)]\) | Threshold for uniform one-sided atom domination |
| --- | --- | --- | --- |
| Plain | \(0.41815608<\delta<0.41815612\) | \(\lfloor0.419n\rfloor\) | \(0.45084205735\ldots\) |
| Decorated | \(0.45024179240<\delta<0.45024179241\) | \(\lfloor0.451n\rfloor\) | \(0.47363281250\ldots\) |

Any fixed positive margin above \(\delta\) gives \(C-1\le\exp[-\Omega(n)]\). At any fixed margin below it, \(C\ge\exp[\Omega(n)]\). One has bounded \(C\) even at \(d=\lfloor\delta n-L\sqrt n\rfloor\) for fixed \(L\), and polynomial \(C\) at a deficit \(O(\sqrt{n\log n})\). In particular the common cap \(\lfloor0.451n\rfloor\) answers the below-half question on both printers. The lower threshold here applies to the proposal constructed below. For arbitrary mixtures, the existing exponential obstruction through \(n/5\) still applies. The much smaller threshold for passing the strict source verifier uses a different success event. [Arbitrary-mixture lower bound](unate-source-bits-in-the-full-five-row-law.md) · [Verifier threshold](the-critical-raw-degree-on-the-sliding-triple-cycle.md)

## Exact subcubes before projection

Let \(H_j\) be the full weight of a clause with \(j\) true literals in the common native normalization. The raw weight is \(W(x)=\prod_i H_{x_i+x_{i+1}+x_{i+2}}\), with \(Z(1)=\sum_x W(x)\). In each of the two literal rational tables the four numbers
\[
 c_j=\sum_{k=0}^j(-1)^{j-k}{j\choose k}H_k
\]
are strictly positive. Thus \(H_j=\sum_{k\le j}{j\choose k}c_k\). Expand each clause by marking a subset of its three positions and giving it weight \(c_k\) for a subset of size \(k\). Every marked site must equal one. If \(P\) is the union of all marks, \(m=|P|\) and \(w\) is the product of the clause coefficients, this expansion contributes a subcube of \(2^{n-m}\) words. Draw the labels with probability \(2^{n-m}w/Z(1)\). Putting fair independent bits off \(P\) then gives the exact raw target. Given a target word \(x\), the clause labels are independent, supported on subsets of the true positions with probabilities \(c_k/H_j\). [Literal fibers and native normalization](sat-loss-at-five-row-private-junctions.md)

For the proposal, project the indicator of this subcube onto raw Fourier degree \(d\), normalize it and square. Off \(P\) the bits are still independent and fair. On the \(m\) pins the amplitude is the sum of all Walsh characters of degree at most \(d\), with signs chosen for the all-one center. Write \(B(m,d)=\sum_{j\le\min(m,d)}{m\choose j}\) and \(b(m,d)=2^{-m}B(m,d)\). Parseval gives probability exactly \(b(m,d)\) of keeping every pin. For comparison a projected single raw word sampled from the target retains its center with \(b(n,d)\), independently of that word.

Let \(M\) be the random pin count before projection. Each compatible subcube contributes exactly \(b(M,d)\) times its original target contribution at \(x\). Contributions from all other subcubes are nonnegative. Taking a reciprocal, then applying Jensen under the conditional label law and averaging over the target gives
\[
  \frac{Q(x)}{\pi(x)}\ge {\mathbb E}[b(M,d)\mid x],\qquad
  C\le {\mathbb E}\frac1{b(M,d)}.                                      \tag{1}
\]
Completing from the exact native conditional makes the full moment equal to the raw one. The positive empty marking gives full support at every finite size.

## A fugacity bound at the mean pin degree

Let \(K(x)\) count the zero bits and \(Z(z)=\sum_x W(x)z^{K(x)}\). Each unpinned site contributes \(1+z\). In particular
\[
 {\mathbb E}\,y^M=y^n Z(2/y-1)/Z(1),\qquad
 \tfrac12{\mathbb E}M=n/2-{\mathbb E}_{\pi}K=:n\delta_n.              \tag{2}
\]
The identity applies for \(0<y<2\), with an endpoint by continuity. The ordinary four-state pair transfer \(ab\to bc\) has weight \(H_{a+b+c}z^{1-c}\). Its \(n\)-th power has trace \(Z(z)\). At positive \(z\) the matrix is primitive since two steps connect every pair of states. Its simple positive Perron root \(\lambda(z)\) gives \(p=\lambda'(1)/\lambda(1)\) and \(\delta_n=\delta+O(e^{-cn})\). Indeed the other eigenvalues have strictly smaller modulus uniformly on a small complex disk about 1. Applying the trace formula there and differentiating the exponentially small relative remainder proves the derivative estimate. The same transfer and (2) give exponential concentration of \(K/n\) about \(p\) and \(M/n\) about \(2\delta\) under their respective laws. For either count the limiting normalized log moment-generating function is differentiable near zero. An exponential Markov bound at a sufficiently small parameter of either sign proves each fixed-margin tail.

Here is a variance estimate valid at all \(0<z\le1\) and every \(n\ge3\). Both exact tables have \(b_0=(\max_{1\le j\le3}H_{j-1}/H_j)^3<1/10\). Conditional zero odds at any site are at most \(b_0z\). Its conditional zero probability changes by at most \(b_0z\) when one of its at most four neighbors changes. Pin a site \(i\) to opposite values in two copies. Couple uniform single-site heat-bath updates on the other sites using common uniforms and take a stationary coupling of this finite chain. Its marginals are the unique pinned Gibbs laws. At a free site \(j\), stationarity of its disagreement probability \(\rho_j\) and telescoping over differing neighbors give \(\rho_j\le b_0z\sum_{k\sim j}\rho_k\). Since \(\rho_i=1\), summing yields \(\sum_j\rho_j\le 1/(1-4b_0z)\). This also bounds the absolute change in mean \(K\) between the two pin values. Summing the covariances of \(K\) with each zero indicator now gives
\[
 {\rm Var}_{z}(K)/n\le b_0z/(1-4b_0z)<z/6 .
\]

Set \(z=e^{-s}\) and \(A_n(s)=\log(2/(1+z))+n^{-1}\log(Z(z)/Z(1))\). Then \(A_n(0)=0,\ A'_n(0)=\delta_n\) and
\[
 A''_n(s)=-z/(1+z)^2+{\rm Var}_{z}(K)/n\le -z/12 \quad(s\ge0).       \tag{3}
\]
This negative second derivative bounds the price of rare pin counts under the actual native weights.

For details at the critical degree, suppose \(d\ge c n\) for a fixed \(0<c<1/2\), as holds in the claimed windows. For \(m\le2d\), \(b(m,d)\ge1/2\). Otherwise put
\[
 G_m(s)=m\log(2/(1+e^{-s}))-ds,\qquad s_m=\log((m-d)/d).
\]
Its maximum occurs at \(s_m\). Tilting the fair binomial to parameter \(q=d/m\) gives
\[
 b(m,d)^{-1}\le C_c(1+\sqrt n\,s_m)\exp G_m(s_m).                    \tag{4}
\]
To see the prefactor, the tilted probability of \(d\) is at least \(c_1/\sqrt n\) because \(d\) is a mode and Chebyshev puts constant mass within \(2\sqrt n\) of it. For \(0\le j\le\sqrt n\), successive binomial ratios down from \(d\) are \(1-O_c((j+1)/n)\). Their product stays bounded below for large \(n\), since \(d,m-d\ge cn\). Thus every atom \(d-j\) in that range has tilted mass at least \(c_2/\sqrt n\). Undoing the tilt multiplies it by \(\exp[-G_m(s_m)-s_mj]\). Sum through \(\lfloor\sqrt n/(1+\sqrt n\,s_m)\rfloor\) to obtain (4).

Since \(G_m''\ge-n/4\), on \([s_m,s_m+1/\sqrt n]\) its value is within \(1/8\) of its maximum. All these intervals lie in \([0,S]\) for \(S=1+\log((1-c)/c)\). Integrating the right-hand envelope in (4), then using (2), gives
\[
 {\mathbb E}\,b(M,d)^{-1}
 \le 2+C'_c\sqrt n\int_0^S (1+\sqrt n\,s)
     \exp[n A_n(s)-ds]\,ds .                                          \tag{5}
\]
By (3) the exponent is at most \((n\delta_n-d)s-e^{-S}ns^2/24\). After the substitution \(u=\sqrt n\,s\), the Gaussian integral is bounded if \(n\delta_n-d\le L\sqrt n\) and polynomial if that deficit is \(O(\sqrt{n\log n})\).

For \(d\) a fixed fraction above \(n\delta\), take \(d'=\lceil n\delta_n\rceil\). If \(m\le d+d'\), the fair binomial upper tail above \(d\) is exponentially small. For \(m>d+d'\), take \(j=\lfloor(d-d')/4\rfloor\). Every step from \({m\choose d'}\) to \({m\choose d'+j}\) increases by a factor bounded above one by a fixed margin, as \(d'+j\le m/2-(d-d')/4\). Consequently \(b(m,d')/b(m,d)\le e^{-\Omega(n)}\) there. Equation (5) at \(d'\) controls the expectation on this entire rare range. This proves the exponentially small excess above one in (1).

## Exponential cost below the fraction

For \(d/n\le\delta-\epsilon\), typical mark counts satisfy \(m=2\delta n+O(\eta n)\) with failure probability exponentially small, for arbitrarily small fixed \(\eta>0\). On this range \(d\) lies a fixed fraction below \(m/2\). Every normalized degree-\(d\) amplitude on the pins has mass at most \(2^{-m}B(m,d)\le e^{-c_\epsilon n}\) at each atom by Cauchy–Schwarz on its Walsh coefficients. A ball of radius \(3\eta n\) about the pinned center has \(\exp[o_\eta(1)n]\) words, where \(o_\eta(1)\to0\) with \(\eta\). Choose \(\eta\) small enough using, for instance, the uniform gap \(m/2-d\ge\epsilon n/2\). The probability of at most \(3\eta n\) erroneous pins is then exponentially small.

Off the pins the proposal still supplies independent fair bits. With exponential confidence their zero count is at least \((p-\eta)n\), by taking the typical pin-count tolerance at most \(\eta n\). Hence the proposal gives exponentially small mass to \(K\le(p+\eta)n\), while the target gives it probability tending exponentially to one. Cauchy–Schwarz on this event gives the claimed full lower bound. The argument also covers a different conditionally chosen degree-\(d\) law on these same pins with fair independent free bits.

## Rare atoms and the numerical certificates

Put \(a=(H_2/H_3)^3<1/5\). At the all-one target word a site is free with posterior probability exactly \(a\), by the independent choices at its three incident rows. At a word with \(k\) zeros, every zero is free and at least \((n-5k)_+\) other sites have an all-one radius-two neighborhood. The conditional expected number free is at least \(k+a(n-5k)_+\ge an\). Changing one independently marked clause affects at most three free indicators. Bounded differences gives exponential concentration on the scale \(n\), uniformly over the conditioning word. For \(d/n>(1-a)/2\) by a fixed amount, (1) therefore gives \(Q(x)\ge(1-e^{-\Omega(n)})\pi(x)\) simultaneously at all words. At the all-one word (1)'s first inequality is an equality since every component pins only ones. The same concentration and the binomial lower tail give \(Q(1^n)/\pi(1^n)\le e^{-\Omega(n)}\) at any fixed amount below \((1-a)/2\). Thus the degrees in the third column of the table can have exponential worst-atom cost even as the full moment tends to one.

To enclose \(\delta\), condition a 17-site interval on the two external bits at each end and transfer the central zero and one masses separately. The 16 boundary cases on each printer enclose \(1/2-\Pr(x_{\rm center}=0)\) strictly within the tabulated endpoints by integer comparison. This also encloses \(\delta_n\) for every \(n\ge21\). An independent five-site certificate gives \(\Pr_z(x_{\rm center}=0)>\ell z\) for all \(0<z\le1\), where \(\ell=0.0816,0.0497\) respectively. For each boundary, group the center-zero numerator divided by \(z\) and the unrestricted denominator by the number of zeros. Every coefficient prefix sum of their difference after multiplying the denominator by \(\ell\) is strictly positive. Summation by parts proves the inequality throughout the interval.

## Exact draws and scores

Two pending mark bits describe the four states before clause \(i\). Union these pending marks with the three newly marked positions, finalize site \(i\), then shift to the next two bits. For each cyclic label sequence the closing state is unique since two transitions erase the initial pending marks. Giving a factor two to each finalized free site yields the marked partition by tracing the transfer. Backward completion weights sample a trace and its pin set exactly. For each pin count \(m\), let \(K_{m,d}(h)\) be the Walsh sum at distance \(h\). Draw that distance with weights \({m\choose h}K_{m,d}(h)^2\), choose a uniform subset of that size and draw the free bits fairly. For a reported source word the same four-state trace sums label weights by \((m,h)\), where \(h\) is the number of pinned zeros. Multiply each resulting total by \(2^{-m}K_{m,d}(h)^2/B(m,d)\), then divide by the marked partition. This scores the entire mixture without exposing its sampled marks. Clearing the fixed clause denominators gives \(O(n^3)\) integer transfer operations, and all the integer and rational bit lengths are polynomial. The native score multiplies the raw score by \(t^{V(\omega)}/[2^{n+1}W(x)]\), using actual printed row loss. [Scored sampler](../experiments/projected_subcubes_on_the_sliding_cycle.py)

The checker reproduces both height tables from 147,456 literal packet words. It compares closed traces to Boolean inversion, tests the fugacity identity, verifies 385 Walsh kernels and 240 raw atom scores, and compares 24 full draws against the conditional fiber kernels on 3,300 printed rows. The gap between the best arbitrary-mixture obstruction and this proposal remains open. [Rational threshold enclosures and native replay](../experiments/check_projected_subcubes_on_the_sliding_cycle.py)
