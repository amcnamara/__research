# A sharp pointwise sign-read threshold on the active path

On the \(n\)-edge signed equality path, the homogeneous active target \(\mu_h\) has a fair root and independent edge errors of probability \(0<p<1/2\) relative to the hidden signing \(h\). A randomized sampler can inspect at most \(n-k\) individual signs on any run. Let \(D^*(n,k,p)\) be the infimum over these rules of \(\max_{h,x}\mu_h(x)/Q_h(x)\). For all \(n\ge1\), \(0\le k\le n\),
\[
       L=\max\{1,\,2^k(1-p)^n\}\ \le\ D^*(n,k,p)\ \le\ 2048 L.         \tag{1}
\]
The constant is independent of \(p\), including when \(p\) varies with \(n\). For fixed \(p\), bounded maximum ratio is equivalent to \(k\le -n\log_2(1-p)+O(1)\), and polynomial maximum ratio is equivalent to \(k\le -n\log_2(1-p)+O(\log n)\). The optimum second-moment threshold is \(2pn+O(\sqrt{n\log n})\) for polynomial moment. At small \(p\), the leading pointwise threshold is \((p/\ln2+O(p^2))n\). [Thermal path and second-moment threshold](thermal-query-threshold-on-a-signed-equality-path.md)

## A sampler and its finite layer prices

With \(r=n-k\), query a uniform \(r\)-subset. Independently choose a count \(H\in\{0,\ldots,r\}\). Deliberately reverse a uniform \(H\)-subset of the queried signs, fill the unqueried differences with independent fair bits and reconstruct the spin word from a fair root. For every signing the error count then has law \(B+H\), with \(B\sim{\rm Bin}(k,1/2)\) independent of \(H\), and its locations are uniform given the count. Conversely a uniform random signing leaves these \(k\) fair unread errors under each padded adaptive transcript. Masking and permuting the input signs and undoing both transformations gives a signing-independent error layer law without increasing the worst pointwise factor. An original guarantee \(Q_h(x)\ge\mu_h(x)/D\) survives the averaging. [Adaptive transcript and mask construction](thermal-query-threshold-on-a-signed-equality-path.md#the-exact-attainable-error-count-laws)

Put \(P_j=\Pr({\rm Bin}(n,p)=j)\), \(B_i=2^{-k}\binom{k}{i}\), taking \(B_i=0\) outside its range, and \(m=\lfloor k/2\rfloor\). Use the following fixed count rule:

* With probabilities \(1/4\) each take \(H=0\) or \(H=r\).
* With the remaining probability draw \(J\sim{\rm Bin}(n,p)\) and take \(H=\min(r,\max(0,J-m))\).

Its exact error layer probabilities are
\[
       q_j=\tfrac14(B_j+B_{j-r})
              +\tfrac12\sum_{a=0}^n P_a B_{j-\min(r,\max(0,a-m))}.     \tag{2}
\]
The spin density of a word with \(j\) errors is \(q_j/[2\binom nj]\), so its price is exactly \(P_j/q_j\). At rational \(p\) sampling and scoring take polynomial bit time, with all signs available for scoring after the draw. For the lower bound in (1), each fair-sign transcript matches all unread signs with probability \(2^{-k}\). Thus on some signing \(Q_h\) gives the all-correct event probability at most \(2^{-k}\), while \(\mu_h\) gives it \((1-p)^n\). Normalization supplies the bound one.

## The two tails reduce to their endpoints

Write \(v=np(1-p)\) and \(S=\max\{1,\sqrt{(k+1)/(v+1)}\}\). The target mode mass is at most \(2/\sqrt{v+1}\). Indeed Fourier coefficient inversion bounds every atom by the integral average of \(|1-p+pe^{it}|^n\), at most the average of \(e^{-2v\sin^2(t/2)}\). On \([-\pi,\pi]\), \(|\sin(t/2)|\ge |t|/\pi\), so the Gaussian integral gives \(\sqrt{\pi/(8v)}\). Use the bound one for \(v<1\). The fair-binomial mode mass is at least \(1/(4\sqrt{k+1})\), since the interval of radius \(\sqrt{k+1}\) about \(k/2\) has mass at least \(3/4\) by Chebyshev and contains at most \(3\sqrt{k+1}\) integers.

For \(0\le j\le m\) compare with \(B_j\). The consecutive ratio of \(P_j/B_j\) is
\[
            \frac{p}{1-p}\,\frac{n-j}{k-j}.
\]
It is nondecreasing, so the maximum on this interval is at zero or \(m\). The first ratio is \(2^k(1-p)^n\), and the second is at most \(8S\) by the mode bounds. For \(j\ge r+m\) reflect the two counts, comparing \(P_j\) to \(B_{j-r}=B_{n-j}\). The corresponding interval ends at the other fair mode \(k-m\), and the extreme ratio \(2^kp^n\) is at most the all-correct one. With the endpoint weights in (2), both tails have price at most \(4\max(L,8S)\). Single-point intervals, including \(k=0\), satisfy the same conclusion directly.

## The central interval retains a fixed fraction of the target

For \(m\le j\le r+m\), clipping the shift \(a-m\) to \([0,r]\) can only increase \(B_{j-(a-m)}\). Below the lower clip the resulting index moves down toward \(m\) on the nonincreasing side, and above the upper clip it moves up toward \(m\) on the nondecreasing side. It suffices to show
\[
            \sum_a P_a B_{m+j-a}\ \ge\ \frac{P_j}{32 e^2 S}.            \tag{3}
\]
The following elementary local comparison gives explicit constants. For a binomial with mean \(\mu\), variance \(v\ge16\) and mode \(u\), every mass at distance at most \(\sqrt v/2\) from \(u\) is at least \(e^{-1}\) times the mode mass. Along such a path the consecutive ratio is
\[
         \frac{v-p(i-\mu)}{v+(1-p)(i+1-\mu)}.
\]
Here \(|i-\mu|\le1+\sqrt v/2\), and \(|\ln(1+z)|\le2|z|\) for \(|z|\le1/2\) bounds the absolute log ratio by \((4+\sqrt v)/v\). Over at most \(\sqrt v/2\) steps this costs at most one in log probability. Both endpoints of the binomial range are at distance at least \(v-1\) from the mode.

When \(k\ge64,\ v\ge16\), put \(w=\lfloor\min(\sqrt v,\sqrt k)/4\rfloor\). If \(j\) is at least \(w\) from the target mode, take the \(w+1\) consecutive indices \(a\) starting at \(j\) and running toward that mode. Each has \(P_a\ge P_j\). Otherwise take \(j,\ldots,j+w\). These lie within \(\sqrt v/2\) of the target mode and have \(P_a\ge e^{-1}P_j\). In both cases their fair-binomial factors are within \(\sqrt k/4\) of \(m\), so each is at least \(e^{-1}/(4\sqrt{k+1})\). Since \(w+1\ge\min(\sqrt v,\sqrt k)/4\), these contributions prove (3). For \(k<64\) or \(v<16\) the single term \(a=j\) already gives (3) by the fair mode bound.

The middle prices in (2) are consequently at most \(64e^2 S\). Finally \(-n\log_2(1-p)\le2np\le4v\) by convexity on \(0\le p\le1/2\). If \(k\le8v+2\), then \(S\le3\). Otherwise \(2^k(1-p)^n\ge2^{k/2}\ge\sqrt{k+1}\). Thus \(S\le3L\) and \(192e^2<2048\) proves (1).

## Exact finite optimum with one unread sign

At any \(k\) the minimax problem is the finite covering LP
\[
       \min_{z_h\ge0}\sum_{h=0}^{r}z_h,\qquad
       \sum_h B_{j-h}z_h\ge P_j \quad(0\le j\le n).
\]
Normalize a feasible vector by its sum to obtain the queried-error count law. Conversely any rule with maximum ratio \(D\) gives a feasible vector by scaling its symmetrized count law by \(D\). With \(k=1\) its dual optimizes twice the maximum weight of an independent set on the path \(0,\ldots,n\) with weights \(P_j\). Indeed the scaled dual constraints are \(y_j+y_{j+1}\le1,\ y_j\ge0\). To round without loss in expectation, choose a uniform \(u\in[0,1]\), include even \(j\) when \(u\le y_j\) and odd \(j\) when \(u>1-y_j\).

For unimodal positive weights a full parity class is optimal. A maximum-weight independent set has no interior gap larger than three. At a gap from \(i\) to \(i+3\), if the mode is at or beyond \(i+1\), shift the entire left part one position right. Otherwise shift the right part one position left. The shift preserves independence, keeps or increases weight and eliminates this gap of three. Repeating and extending the resulting parity set to the endpoints proves the claim. The even class has weight \([1+(1-2p)^n]/2\), giving \(D^*(n,1,p)=1+(1-2p)^n\). Thus finite endpoint bounds can be strict. At \(k=n\) the fair error word attains \(D^*=2^k(1-p)^n\).

## Which bounds apply to the physical path?

The all-correct transcript test applies directly to the physical source. At every original fixed strength the physical bound is \(D_{\rm full}\ge2^k e^{-n\xi}(1-p_v)^n/8\) on some signing, with the bridge and selector constants \(\xi,p_v\) in the cited calculation. In particular an unread fraction \(1.46p\) forces exponential pointwise cost there. The evaluable physical construction at its specified fixed strengths leaves \(\lceil pn\rceil\) unread with bounded pointwise cost. Equation (2) uses uniformity within error layers of the active law. Physical selectors and the layout can distinguish two words in the same layer, so the exact physical pointwise threshold between those bounds remains open. [Physical all-correct lower bound](sign-queries-on-the-fixed-physical-path.md#a-stricter-cap-for-a-pointwise-likelihood-guarantee) · [Scorable capped physical construction](scoring-a-capped-physical-path-sampler.md)

The checker matches 60 exact primal/dual optima, verifies 240 one-unread optima and prices 101,820 individual layers, including a rational error probability \(2^{-96}\). It reconstructs 192 full mask-sampler atom probabilities and checks 1,024 adaptive sign runs. At \(n=512,\ p=1/4\), the integral threshold is 212 unread signs and (2) gives maximum ratio \(2.758998\) there. [Exact counts and certificates](../experiments/pointwise_sign_reads_on_a_path.py)

    python3 -B experiments/pointwise_sign_reads_on_a_path.py
