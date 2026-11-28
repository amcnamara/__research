# Flattening every Hamming-weight shell still leaves an exponential hitting time

On the balanced bipartite equality expander, let \(W(x)\) be the full physical raw weight and grant every shell normalizer \(Z_j=\sum_{|x|=j}W(x)\). The flattened stationary law is
\[
              \nu(x)=\frac{W(x)}{(n+1)Z_{|x|}} .
\]
Start at zero. For all sufficiently large \(n\), at the original compiler strengths and on every legal wiring of this source, any sequence of \(\nu\)-invariant single-bit kernels satisfies
\[
 \Pr_0\{\text{visit a passing word or reach weight }\lceil23n/50\rceil
                  \text{ by time }T\}\le T e^{-10^{-6} n}.             \tag{1}
\]
In particular (1) holds for single-bit Metropolis with the exact flattening weights. At equilibrium the full relative second moment with exact conditional completion is at most \(n+1\), since it equals \((n+1)\sum_j\pi_X(|X|=j)^2\). In polynomial time from zero, even selecting any visited word and granting arbitrary physical completion gives exponential full moment. The flattened chain itself has exponential worst-start mixing time, since its stationary probability of weight at least \(\lceil23n/50\rceil\) tends to \(27/50\).

The graph has \(n=2s^2\) sites in two equal layers and degree nine, with the nine cross-layer matchings from the doubled square Margulis graph and its identity shift. Every source edge requests unequal endpoints. Its two padded implications cause exactly one ordinary failure when the endpoints are equal. Write \(f(x)\) for their number and \(m=9n\) for the number of clauses. The layer word \(h\) and its complement satisfy all clauses. Passing means \(f(x)<\xi m/2\) with \(0<\xi\le1/2\). The argument thus covers the largest separation threshold allowed by the previous fixed-strength theorem. [Expander, matching construction and radial minimum](passive-escape-on-a-signed-expander.md) · [Physical YES event](completing-raw-words-on-the-full-spin-reduction.md)

## Resolving the variation inside a passive shell

Let \(\rho=b_+/b_-\) be the original maximum-to-minimum spacer ratio. At a body pair the two normalized isolated endpoint laws have total variation \(1109/1637760\). At the probe it is \(1/1536\). Both are less than \(1/1400\). These values follow by normalizing \(l(u)(341+\mathbf1[u=cv])\) on the nine \((u,v)\), with \(l=(1,2,2)\) for a body and \(l=(1,1,1)\) for a probe, and taking half the sum of absolute differences between \(c=0,1\).

Hold all other endpoints fixed. The product of the two adjacent spacer factors is between \(b_-^2\) and \(b_+^2\). The difference of its expectations under the two pair laws is at most their total variation times \(b_+^2-b_-^2\). Thus changing a single normalized private pair changes the integrated bridge weight in either direction by a ratio at most
\[
                           \sigma=1+(\rho^2-1)/1400.                   \tag{2}
\]
Integrating the positive exterior preserves this bound. It allows a twist on either neighbor. Let \(U_*\) be the integrated bridge weight of all-true body controls and a fixed probe control. A Boolean configuration with \(V\) failed body clauses changes \(aV\) private pairs and at most the probe. In reduced units its physical weight is consequently between \(U_*\sigma^{-1}v^V\) and \(U_*\sigma u^V\), where \(u=\lambda\sigma^a\), \(v=\lambda\sigma^{-a}\).

Set \(N=\lceil\sqrt{10n}\rceil^2\le11n\), \(e=9n/2\), \(A(z)=(1+z)(1+z^2)\), and \(t(z)=2z/(1+z^2)\). The homogeneous passive and active weights at a fixed word are
\[
    P_z(j)=(1+z)^N A(z)^e z^j,\qquad
    H_z(f)=2^N A(z)^e t(z)^f .
\]
The two complementary trailing literals give the constant passive gate-pair factor \(A(z)\) on every edge. The active factor is \(A(z)\) on a correct edge and \(A(z)t(z)\) on a failed one. Rewards and raw pins supply the remaining factors. Each minority selector component of size \(l\) costs at least \(l\) extra body failures at a fixed nonselector word. A singleton costs at least two by the minimum selector degree and the original \(J\). Rooted size-\(l\) records number at most \(64^{l-1}\). Summing records separately at each root bounds the entire minority multiplier by \(\exp(66Nu^2)\). Hence
\[
 \sigma^{-1}[P_v(j)+H_v(f)]\le W(x)/U_*
        \le\sigma e^{66Nu^2}[P_u(j)+H_u(f)].                           \tag{3}
\]
The lower bound retains the two homogeneous charts. [Minority enumeration and the original bound \(D_0\ge12a\)](sign-queries-on-the-fixed-physical-path.md#summing-the-two-charts-with-a-quadratic-minority-correction)

The original \(\rho^{D_0}\le1.01\) gives \(a\log\rho\le0.01/12\) and \(\rho^2-1\le3\log\rho\). Thus \(\log(u/v)\le6(0.01)/(1400\cdot12)<3.58\cdot10^{-6}\). In particular \(\lambda/2\le v\le u\le2\lambda\le2^{-95}\). For \(j\le n/2\),
\[
             \sigma^2 e^{66Nu^2} P_u(j)/P_v(j)
                    \le 2e^{2\cdot10^{-6}n}.                         \tag{4}
\]
Indeed the pin contribution is at most \(1.79\cdot10^{-6}n\) in log units and \((N+2e)u+66Nu^2\) bounds the other extensive terms. The factor 2 covers \(\sigma^2\). Thus a rare event in the uniform weight-\(j\) shell bounds the passive numerator divided by the full shell weight at this explicit small exponential cost. Keeping the variation of the literal endpoint laws in (2) makes (4) adequate even at \(\xi=1/2\).

## The two crossing events

Use \(j_*=\lceil23n/50\rceil\) and \(f_*=9n/4\). Consider
\[
 S_1=\{|x|\le j_*,\ |f(x)-f_*|\le9\},\qquad
 S_2=\{|x|=j_*,\ f(x)\ge f_*-9\}.
\]
A single flip changes \(f\) by at most nine. Initially \(f=9n/2\). Before reaching \(j_*\), the first downward crossing of \(f_*\) visits \(S_1\). If weight \(j_*\) is reached first without such a crossing, the path visits \(S_2\). Every passing word has \(f<f_*\). This proves the pathwise crossing assertion in (1).

To bound \(S_1\)'s passive contribution, fix \(j\le j_*\). Under independent Bernoulli-\(j/n\) sites, each one of the nine perfect matchings has independent equal-edge indicators of mean \(q=(j/n)^2+(1-j/n)^2\). If \(f\le f_*+9\), some matching has equal-edge fraction at most \(1/2+2/n\). Uniformly at these weights, \(q-(1/2+2/n)\ge3/1000\) for sufficiently large \(n\). Hoeffding's bound on a matching of size \(n/2\) gives probability at most \(e^{-9\cdot10^{-6}n}\). Conditioning on the exact weight costs at most \(n+1\), since \(j\) is a binomial mode, including at \(j=0\). A union over the nine matchings and (4) bound the passive probability contribution in this shell by \(18(n+1)e^{-7\cdot10^{-6}n}\).

For either event's active numerator use \(f\ge f_*-9\) and divide by the entire homogeneous passive denominator \(\binom njP_v(j)\). For \(j\le j_*\le n/2\) this contribution is at most
\[
           2e^{n/1000}\,2^{11n}(4\lambda)^{9n/4-9}(2/\lambda)^j
                 \le 2^{-100n}
\]
for all sufficiently large \(n\). The first bound absorbs \(A(u)^e e^{66Nu^2}\) and \(\sigma^2\), and uses \(t(u)\le4\lambda\). The loss band is thus exponentially rare from the active side as well.

For \(S_2\)'s passive numerator the denominator has a different large contribution. Put all \(j_*\) ones in one layer. The resulting word has \(f_{\min}=9(n/2-j_*)\), the minimum at that weight, since each one can touch at most nine differing edges. Its homogeneous active contribution in (3) is at least \(\sigma^{-1}2^N(\lambda/2)^{f_{\min}}\). The full passive numerator divided by this is bounded by
\[
      2e^{n/1000}\,2^{n+j_*+f_{\min}}\lambda^{j_*-f_{\min}}
              \le 2^{-6n}.
\]
Indeed \(j_*-f_{\min}=10j_*-9n/2\ge n/10\) and \(\lambda\le2^{-96}\). The flattened law gives equal probability to all shells, so their conditional bounds imply \(\nu(S_1\cup S_2)\le 20(n+1)e^{-7\cdot10^{-6}n}+2^{-5n}\) for large \(n\). Since \(\nu(0)=1/(n+1)\), the initial point mass is dominated by \((n+1)\nu\), a bound preserved by each invariant step. Union over the first \(T\) steps and absorption of the polynomial factors prove (1). The original physical passing event has mass at least \(1-0.55^N\); Cauchy–Schwarz gives full moment at least \((1-0.55^N)^2 e^{10^{-6}n}/T\).

## What changes at fixed weight and fixed gauge distance

Write \(A_L,A_R\) for the two numbers of ones in the layers. The distance to the nearer satisfying gauge is \(d_h=n/2-|A_L-A_R|\). At weight \(j=\lfloor n/3\rfloor\), the flattened shell has \(d_h\ge7n/16\) except with exponentially small probability. Indeed independent Bernoulli-\(j/n\) spins give \(\Pr\{|A_L-A_R|>n/16\}\le2e^{-n/128}\). Exact-weight conditioning and (4) preserve exponential decay. All active terms in this shell are negligible versus \(P_v(j)\) since \(f_{\min}\ge3n/2\), by (3) and \(\lambda\le2^{-96}\).

At weight \(n/2\), the flattened shell instead has \(d_h<n/8\) except with exponentially small probability. Both perfect words lie in this shell, giving an active denominator of at least \(\sigma^{-1}2^N\) in the units of (3). For \(n/8\le d_h\le n/2\), the centered-indicator spectral bound on \(x\oplus h\) gives \(f(x)\ge(8-5\sqrt2)n(1/8)(7/8)>n/10\). The summed active numerator divided by that denominator is at most \(2e^{n/1000}2^n(4\lambda)^{n/10}\). The passive numerator with \(j=n/2\) is exponentially smaller as well. Thus the two uniformly probable raw-weight levels have very different within-level gauge structure. The proof of (1) uses the actual clause loss to detect the crossing between regimes, including at the maximal allowed passing threshold.

The shell normalizers are granted throughout. Exact scoring of one proposed raw word or sampling its conditional physical auxiliaries does not compute these sums over Hamming spheres. The exponential bound already holds with the exact sums and arbitrarily expensive invariant transition decisions.

The exact checker tests 486 literal pair perturbations with fixed surrounding endpoints, verifies the nine matchings at five square sizes, and enumerates all 262,400 words on the side-two and side-three fixtures. It checks distances to both gauges, shell means and the reachable set after deleting the crossing events. On a literal two-raw-bit physical ring it sums 4,096 Boolean configurations and verifies flattened Metropolis detailed balance and the equilibrium moment identity using rational arithmetic. [Exact controls](../experiments/flat_weights_physical_expander.py)

    python3 -B experiments/flat_weights_physical_expander.py
