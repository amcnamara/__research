# The sharp private-corner read rate on cold mixed sheets

In the complete native law of the mixed sheets, the signs on two private leaf bits can disappear from the entire core marginal. The actual corner forbidden by their private clause still matters for a full draw. Suppose a sampler knows every other sign and even has an exact core sampler, and one indexed row read reveals both missing signs of one clause. Write
\[
       t=2^{-256},\qquad p=\frac{t}{3+t},\qquad \delta=4p .
\]
The optimal worst-signing **mean** number of reads for exact full draws is \((1-\delta)\mathbb E d\), where \(d\) is the number of ordinary private clauses whose host literal is false. A hard rule requiring at least \(\lfloor\beta d\rfloor\) of those clauses to remain unread on every output has polynomial full relative second moment at every \(0\le\beta\le\delta\). Every fixed \(\beta>\delta\) gives exponential worst-signing moment. This holds on the unconditioned native family with positive star density, including connected satisfiable signings. At a supplied core with \(d\) exposed clauses there is also an exact finite minimax characterization. [Native core weights and exact full sampler](cold-native-sampling-on-the-preparable-mixed-sheets.md)

## The part of the law that carries a missing sign

There are \(h=3s\) ordinary private pairs. Let \(u_j\in\{0,1\}^2\) be the unreported forbidden end corner in pair \(j\). Write \(X\) for the full core word and \(D(X)\) for the exposed indices, with \(d=|D(X)|\). Changing any \(u_j\) translates the two private end bits in the target. It leaves the true core mass \(P_X(x)\) exactly unchanged. Given \(X=x\), the private pairs are independent. Unexposed pairs are uniform. An exposed pair has probability \(p\) at \(u_j\) and \((1-p)/3\) at each other word. The true conditional of the intact XOR leaves is common. These facts follow by summing the four actual literal outcomes of each pair. The read count charges a previously unread clause once. The sampler may choose queries and its reported core jointly and adaptively.

First hide every \(u_j\). Averaging any common proposal over the independent endpoint translations cannot increase its worst-signing reverse moment, by convexity in the proposal mass. The averaged law has independent uniform private end pairs conditional on its other outputs. Completing the intact XORs by their true conditional attains the lower bound from projecting those leaves away. At a given core each exposed pair costs
\[
             B=4\left(p^2+(1-p)^2/3\right)
               =4(3+t^2)/(3+t)^2>1 .
\]
For a common core proposal \(q(x)\), the resulting moment is \(\sum_x P_X(x)^2 B^{d(x)}/q(x)\). Thus the exact unrestricted minimax with zero reads is
\[
            C_0^*=\left(\mathbb E_{P_X} B^{d(X)/2}\right)^2 .
\]
Equality uses \(q(x)\) proportional to \(P_X(x)B^{d(x)/2}\). This formula permits arbitrary joint proposals and arbitrary changes to the core marginal. On the original regular sheets any core bit flip affects at most 24 core rows and at most one ordinary leaf prefactor of ratio at most \(4/3\). Conditional on all other core bits, either value has probability at least \(a=(1+(4/3)t^{-24})^{-1}>0\). Hence \(\mathbb E d\ge ah\), and Jensen's inequality gives \(C_0^*\ge B^{ah}\). This exponent is small at the stated activity but independent of growing input size.

A separate lower bound applies with the entire signing known. Put the first end of every ordinary pair in register \(A\) and the second end in \(B'\). Suppose that, conditional on the reported core and a shared label with at most \(M\) values, the proposal factors across \(A,B'\). Within each register it may use any joint law. The target's conditional mutual information is \(I(A;B'\mid X)=I_t\mathbb E d\), where \(I_t>0\) is the mutual information of the exposed two-bit law. Its probability matrix has determinant of absolute value \((1-t)/(3+t)^2\). To price a mixture, append the proposal label to the target according to the proposal's posterior at the observed outputs. Relative entropy is preserved by this lift. The conditional product form then lower-bounds that entropy by \(I(A;B'\mid X,\mathrm{label})\ge I(A;B'\mid X)-\log M\). Projection can only reduce the entropy, and the log reverse moment is at least the forward relative entropy. Thus the full proposal costs at least \(\exp(I_t\mathbb E d)/M\). Sampling the two ends together from the signed four-entry table has moment one on the very same sheets.

## Exact mean reads and the difference made by a hard cap

Choose the unknown \(u_j\) independently and uniformly for the lower bound. Conditional on the algorithm's query transcript, random choices and output, every unqueried corner is still independent uniform. Write \(K\) for the number of exposed pairs ending at their forbidden corner. The joint target has \(\mathbb E K=p\mathbb E d\). Every unqueried exposed pair contributes \(1/4\) in conditional expectation under any algorithm. An exact algorithm therefore needs at least \((1-4p)\mathbb E d\) exposed reads on average over signings, and at least that many total reads on some signing. To attain equality, sample the common core, then independently use the uniform law without a read on an exposed pair with probability \(4p\). Otherwise read its corner and draw uniformly from the other three. All unexposed pairs use the uniform law. Every signing has exactly the claimed native law and expected cost.

Exactness can still require reading all \(h\) corners on some draws. The event \(d=h\) has positive target probability because the hosts are distinct and all native masses are positive. On this event the target has conditional mean \(\mathbb E[(-3)^K\mid d=h]=(1-4p)^h>0\). If at least one exposed corner is always unread there, that independent uniform comparison contributes the zero factor \(3/4-3/4\). After averaging the input signs, the algorithm's mean of \({\bf1}_{d=h}(-3)^K\) would vanish. The same argument applies to exact sampling at a fixed core whenever \(d>0\).

For a hard cap at one core, put \(u\) for the required number of unread exposed pairs and \(j=d-u\) for the maximum number read. Denote binomial masses by \(b_{m,v}(k)\), zero when \(k\notin[0,m]\). Pad the transcript with unused exposed reads after output until exactly \(u\) are unread. Under the uniform signing the conditional count from these unread pairs is \(\mathrm{Bin}(u,1/4)\), independent of the count from the observed pairs. Every attainable sign-averaged count law is therefore a mixture of shifts by \(0,\ldots,j\). Conversely, for any shift distribution \(\lambda\) on that set, choose \(j\) exposed positions uniformly, read them, and output the forbidden corner on a uniform subset of size drawn from \(\lambda\). Use independent uniform good values on the remaining read positions and independent uniform values on all unread ones. For each fixed signing, given \(K=k\) this law is uniform over the same \(\binom dk 3^{d-k}\) outcomes as the target. Consequently the exact minimax conditional moment equals
\[
  \min_{\lambda}\sum_{k=0}^{d}
       \frac{b_{d,p}(k)^2}
            {\sum_{i=0}^{j}\lambda_i b_{u,1/4}(k-i)}.                 \tag{1}
\]
The lower bound uses data processing to \(K\) on the joint signing-output law. Its joint moment is the average of the individual moments, bounded above by their maximum. The construction attains the displayed infimum on every signing. Taking shifts uniformly costs at most \(j+1\) times the lower bound obtained by replacing each denominator by its largest summand before multiplication by \(\lambda_i\). [Executable full-word proposal and rational shell masses](../experiments/reading_private_corners_on_mixed_sheets.py)

## The critical fraction for polynomial full moment

At \(u=\lfloor\beta d\rfloor\) with \(0\le\beta\le4p\), the uniform shifts in (1) give the finite upper bound \((d+1)(u+1)(j+1)\). Here is the endpoint calculation, using natural logarithms. Write \(b=u/d\), \(z=k/d\) for \(d,u>0\), and \(D(\cdot\|\cdot)\) for binary relative entropy. The best residual binomial mass among the shifts is at least
\[
 (u+1)^{-1}\exp\{-u D(w\|1/4)\},
\]
where \(w\) is \(1/4\) restricted to the interval of feasible unread fractions
\([\max(0,k-j)/u,\min(k,u)/u]\). If the mean lies inside, a binomial mode lies among the integer options. At either endpoint use the lower binomial type bound there. The target numerator is at most \(\exp[-2dD(z\|p)]\).

At \(z\le b/4\), set \(f(z)=2D(z\|p)-bD(z/b\|1/4)\). At \(b/4\), \(f\ge0\) and \(f'\le0\), since \(b/4\le p\). Throughout the lower interval its second derivative is
\[
        f''(z)=\frac{2}{z(1-z)}-\frac{1}{z(1-z/b)}>0 .
\]
This proves the desired exponent comparison down to zero. In the middle interval \(w=1/4\). In the upper interval \(z\ge1-3b/4\ge1-3p\ge13/16\) since the original \(p<1/16\). Here \(2D(z\|p)\ge 2[z\log(1/p)-\log2]\ge(9/2)\log2>b\log4\ge bD(w\|1/4)\). The cases \(d=0\) or \(u=0\) follow directly from (1). Summing the \(d+1\) comparisons proves the finite bound, including at the critical fraction. Drawing the common core exactly and applying this proposal at its actual \(d\) therefore has polynomial full moment. The implementation reads the indexed private rows through a callback. All other bits are sampled at their true conditional probabilities.

If \(\beta>4p\), fix \(p<z<\beta/4\). Given a core with large \(d\), the target event \(K\le zd\) has probability \(1-\exp[-\Omega(d)]\). Under a uniform signing any permitted algorithm with that output and transcript has at least \(\lfloor\beta d\rfloor\) independent unread comparisons. Their count already exceeds \(zd\) except with probability \(\exp[-\Omega_\beta(d)]\), by the binomial lower tail. This applies even when the algorithm chooses the core using the private signs it has observed. In the true joint law \(\Pr(d\ge ah/2)\ge a/2\) by the earlier mean bound and \(d\le h\). Restrict the count event to these cores. Its true mass is bounded below by a positive constant for sufficiently large \(h\), and its algorithmic mass is exponentially small in \(h\). Cauchy–Schwarz gives exponential full moment on some signing. A menu of \(M\) proposals costs at least this bound divided by \(M\) on some signing, since its uniform mixture can simulate any member's law with weight \(1/M\). The lower bound even allows all unexposed signs for free, so long as the required exposed signs stay unread. The result concerns a constant *fraction* above \(4p\). For an absolute count at any one core the finite optimization (1) specifies the transition. At the original activity the first nonzero critical unread count occurs only at a very large number of pairs.

The checks enumerate 32,768 native conditional atoms in the zero-read minimax formula at a rational activity where the optimal core tilt is rational. They verify 1,592 wordwise shifted probabilities, 7,129 type inequalities and 113 finite cap comparisons, with a binary-indexed original-activity check at \(d=3\cdot2^{256}+1\). Forty-five complete draws from the expanding core fixture exercised the query interface under five rules. [Exact tests](../experiments/check_reading_private_corners_on_mixed_sheets.py)

    python3 -Bu experiments/check_reading_private_corners_on_mixed_sheets.py
