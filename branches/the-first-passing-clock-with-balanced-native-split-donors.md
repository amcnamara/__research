# The first native pass from balanced donors and alternating dummies

On the literal equal-rate re-split paired expander, there are balanced starts from which the first strict pass occurs near a computable clock time, with a positive density of full donors surviving on each shore throughout the crossing. At cutoff \(k/2\), the clock is \(7.88884585\ldots\) and the corresponding number of registered steps per pinned site is \(7.93876\ldots\). At any prescribed fixed accuracy one can use a fixed positive initial donor density, with exponentially small failure probability. For \(o(\sqrt{k})\) donor pairs the actual first-passing clock and index also have an explicit joint Gaussian limit. The construction starts with all dummy fibers alternating, all guards zero and a chosen sparse set of live cores. Entrance from the specified dense passive initialization through arbitrary polynomial horizons remains open. [Native clock, score and passive coordinates](active-core-sets-in-the-resplit-paired-expander.md)

## Balanced initial words and an independent comparison

Fix the registered cutoff \(b=\beta k\), \(0<\beta\le1/2\). Use any \(j\) distinct sites in each shore, for example adjacent donor pairs chosen along one matching lane. Fill the first core fiber at every donor. In the second core set three consecutive positive inlet occurrences to one, slots \(3,4,5\) at a pinned site and \(0,1,2\) at an unpinned site. Leave other cores and every guard zero. Set each of the \(k\) six-occurrence dummies to the alternating word \(010101\). Original padding values can be arbitrary.

Give each of the three marks of every effective row its original rate \(1/3\). On each dummy run an independent shadow that updates only at its neutral marks, using the same clocks as the native walk. At every false implication exactly one padded representative fails, and its pad choice registers a hold. Let \(C_i(t)\) be the number of descents on shadow \(i\) and \(J_i(t)\) its number of registered marks, including those holds. Write \(D(t)=\sum_i C_i(t)\) and \(J^0(t)=\sum_i J_i(t)\).

Mark the \(2j\) original donor sites and every further site that ever acquires a live core. Let \(K(t)\) count marked sites. Only a head choice from an already marked tail can mark a new site. There are at most eight such clocks per marked site, so \(K\) is dominated by a Yule process with per-particle rate \(8/3\) and \(2j\) initial particles. At an unmarked pinned site all guards stay zero, every local work clause passes for either dummy value, and its true dummy agrees exactly with its shadow. Unmarked tails cannot fail an outgoing work row. The failures chargeable to a marked site number at most 29, consisting of at most 17 local descents, eight local work rows and four outgoing work rows. Thus
\[
      |f(t)-D(t)|\le29K(t).
\]
A mark registering in exactly one process must belong to a marked site using this same ownership. Its total conditional intensity is at most \(32K(t)\), including the shadow's at most three descents per marked site. Consequently, for the honest cumulative registered count \(J\), the expected maximum of \(|J-J^0|\) on \([0,T]\) is at most \(32\int_0^T 2j e^{8s/3}\,ds\). No conditioning on future activation is used. [Earlier sparse-core comparison](clearing-and-reseeding-matched-sites-in-the-native-split-walk.md)

## The six-copy clock

For one shadow put \(h(t)=\mathbb E C_i(t)\) and \(I(t)=\int_0^t h(s)\,ds=\mathbb E J_i(t)\). At each cyclic \(10\), deleting the left one or adding the right one has rate \(1/3\) each. The remaining rate \(1/3\) registers a pad hold. Descents never increase. While the initial alternating word survives unchanged every operative mark removes one descent, so \(h'(t)\le-2e^{-2t}<0\). Every mixed word can reach a constant by deleting ones at its descents, and finite-state absorption gives \(h(t)\to0\). There is a unique \(t_\beta\) such that \(h(t_\beta)=\beta\).

If \(s\) counts the ones, the exact neutral generator satisfies \(3L[s(6-s)]=-2C\). In particular
\[
                I(t)=\tfrac32(9-\mathbb E[s(t)(6-s(t))]),\qquad I(\infty)=27/2.
\]
One rational specification of the whole curve is its Laplace transform \(3N(3z)/Q(3z)\), where coefficients are listed in increasing degree:
\[
\begin{split}
 N &= (1512,3876,3804,1848,471,60,3),\\
 Q &= (336,1928,3060,2258,894,195,22,1).
\end{split}
\]
Indeed \(Q(3L)C=0\) on all 64 literal words by integer multiplication of the two marked exits per descent. At the alternating word the first seven values of \((3L)^r C\) are \(3,-6,18,-60,204,-636,1296\), which give the displayed numerator by expansion at infinity. For numerical enclosures the implementation instead uniformizes at rate three with nine equally weighted outcomes. It propagates masses and the first two registered-count moments by integer recursion. A geometric tail beyond the Poisson cutoff bounds the approximation in both directions. At \(\beta=1/2\) this certifies \(7.88884584<t_\beta<7.88884587\) and \(7.93875<I(t_\beta)<7.93877\).

## An honest macroscopic first crossing

Fix \(T>t_\beta\), a sufficiently small \(\epsilon>0\) and any desired fixed accuracy on registered steps per site. There is a fixed \(\alpha>0\) such that, for \(j=\lfloor\alpha k\rfloor\), the genuine first pass lies in \((t_\beta-\epsilon,t_\beta+\epsilon)\) and its registered index divided by \(k\) is within the desired accuracy of \(I(t_\beta)\), except with probability \(e^{-\Omega(k)}\). The clock accuracy may be made smaller first to meet the registered-index accuracy.

For any \(\eta>0\), choose \(\alpha\) with \(2\alpha e^{8T/3}<\eta/2\). The Yule population at \(T\) is a sum of \(2j\) independent geometric family sizes with a fixed positive exponential moment, so \(K(T)\le\eta k\) with exponential confidence. The bounded independent curves \(C_i(t)\) are decreasing. Concentration on a fixed fine time grid, monotonicity and continuity of \(h\) give \(\sup_{t\le T}|D(t)/k-h(t)|\) below any fixed tolerance with the same confidence. Hence \(f(t)/k\) uniformly approximates \(h(t)\) to that tolerance plus \(29\eta\). The strict decrease of \(h\) prices the *first* crossing, including every earlier time. The true registered count has intensity \(f(t)\le64k\), so its bounded-jump compensated martingale is within any fixed multiple of \(k\) of zero uniformly up to \(T\), with exponential confidence. This gives the index claim by integration. The same argument keeps \(f(t)<\beta k\) from \(t_\beta+\epsilon\) through \(T\).

Each original full pinned-shore fiber remains full through \(T\) if none of its three negative work choices rings; an unpinned fiber has only two. These certificates use disjoint clocks and each has probability at least \(e^{-T}\). With exponential confidence each shore has at least \(\alpha e^{-T}k/3\) *original* full donors at every time through \(T\). Both shore populations are therefore macroscopic at the actual first passage. At every calibrated \(\beta\le1/2\) the first clock can be localized beyond time seven. The earlier two-shore empty-receiver traffic theorem applies to the genuine preceding window, with linear activity. The initial mixed-fiber charges are nonnegative on these controls: \(B\le4j\), \(G=j\), there are \(2j\) depth-three mixed core fibers and \(k\) depth-three dummies. The restoring-drift proof accordingly applies to these paths as well. The random native states during a crossing also accommodate the positive-time exclusion of any polynomial list of prescribed dense words. [Actual clock histories](empty-receiver-traffic-before-a-native-split-walk-pass.md) · [Mixed-fiber and depth inequalities](mixed-copy-fibers-on-the-active-split-expander-cut.md) · [Prescribed fiber counts](prescribed-fiber-counts-on-the-native-split-walk.md)

## Fluctuations of the physical clock and the registered steps

For any \(j=o(\sqrt{k})\), write \(\tau\) for the continuous first-passage time, including time zero in the test. Let \((Z_C,Z_J)\) be a centered Gaussian with the covariance of the one-shadow pair \((C_i(t_\beta),J_i(t_\beta))\). Then
\[
 \left(\sqrt{k}(\tau-t_\beta),\ \frac{J(\tau)-kI(t_\beta)}{\sqrt{k}}\right)
 \ \Longrightarrow\
 \left(-\frac{Z_C}{h'(t_\beta)},\quad Z_J-\frac{\beta Z_C}{h'(t_\beta)}\right).
\]
The comparison bounds make both actual-versus-shadow discrepancies \(o_P(\sqrt{k})\) on each fixed window, by Markov's inequality. The shadow pairs are independent and have finite second moments. For a time increment \(v=O(k^{-1/2})\) around \(t_\beta\), the centered increment of each shadow sum divided by \(\sqrt{k}\) vanishes in probability. The variance per site is \(O(|v|)\), since an individual count increment is bounded by a Poisson increment and the score changes by at most its number of operative marks. On any compact range of \(\sqrt{k}v\), a finite mesh and monotonicity of the two shadow observables make this approximation uniform. Their deterministic first derivatives are \(h'(t_\beta)<0\) and \(\beta\), respectively. Monotonicity of \(D\) bounds the possibly nonmonotone native first passage between the two shadow crossings with an \(o_P(\sqrt{k})\) score allowance. Applying the independent-pair central limit theorem and substituting this clock in the count gives the limit, with integer and strict-threshold rounding negligible on this scale.

At \(\beta=1/2\) the limiting clock variance lies in \((114,115)\), the registered-index variance in \((54,55)\), and the covariance in \((73,74)\). The certificate encloses \(-h'\), \(\mathbb E C_i^2\), \(\mathbb E J_i^2\) and \(\mathbb E(C_iJ_i)\) on the dyadic root bracket. The six-site law includes the pad holds in \(J_i\). The finite checker exhausts 6,561 four-tick marked paths and compares 54,000 coupled native/shadow proposal ticks on three actual printed sizes. The dilute comparison does not bound entrance to its starting conditions from physical zero, where all \(2k\) sites start active before the rare passive defects. [Exact six-copy transform and enclosures](../experiments/first_native_pass_with_balanced_split_donors.py) · [Literal coupled paths and clock checks](../experiments/check_first_native_pass_with_balanced_split_donors.py)

    python3 -B experiments/check_first_native_pass_with_balanced_split_donors.py
