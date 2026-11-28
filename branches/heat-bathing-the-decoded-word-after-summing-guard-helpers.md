# Heat-bathing the decoded word after summing its guard helpers

On a connected degree-eight YES family the one-site heat bath of the exactly collapsed homogeneous reference has exponentially small probability of ever passing the original \(V<m/16\) verifier through polynomial time. Here the switch starts at zero, the old variables start independently fair, and at each step a uniformly chosen old variable or the switch is resampled from its full conditional. For \(n=m/4\) independent head variables the exponential rate of the **mean time to first pass** is exactly \(D(1/4\Vert1/2)\) per head. Both path references obey the result at every original strength. The ordered guard construction matters. Permuting literals within enough of the same old clauses makes the same update reach a passing word in polynomial time. [Fixed-edge SAT readout and guard construction](sat-from-affine-observations-on-the-physical-xor-path.md#one-fixed-edge-reads-the-sat-answer)

## The exact one-site law on arbitrary inputs

Fix one of the two product references. Write \(r_b\) for its odd-syndrome odds, \(\epsilon=r_b^4\le2^{-356}\), \(a=(1+\epsilon)/2\), and \(r=m/32\). Each failed guarded triple adds four odd coordinates, so a decoded assignment before helper elimination has relative weight \(\epsilon^{\text{guarded loss}}\). The seven syndromes per guarded row and the occurrence equations give one compatible syndrome for each assignment.

For ordered original row \((u,v,w)\), its helper-zero weight is \(\epsilon^{[y=1,\ u=0]}\), and its helper-one weight is \(\epsilon^{[v=w=0]}\), with the letters denoting literal truth values. Call their sum \(L_e(y,x)\). Let \(H\) count false first literals, \(C\) count false suffix pairs and \(V\) count original failures. The exact helper-summed weights at fixed \(x\), after removing the common \(2^m\), are
\[
        W_0(x)=\epsilon^r a^{C(x)},\qquad
        W_1(x)=\epsilon^{V(x)}a^{H(x)+C(x)-2V(x)}.                       \tag{1}
\]
An old site resamples one with probability \(P_1/(P_0+P_1)\), where \(P_j=\prod_{e\ni i}L_e(y,x_{i\gets j})\). The switch-one odds are \(\epsilon^{V-r}a^{H-2V}\). On any input before a pass, \(V\ge2r\) and \(H\ge V\), so these odds are at most \(2^V\epsilon^{V/2}\le2^{-177V}\). Thus the switch-off conditional is a positive soft binary-clause model on the printed suffix pairs. A calculation of the preferred switch at equilibrium alone would leave the trajectory question open.

## A soft binary law that is exactly uniform

For \(8\mid n,\ n\ge8\), use distinct heads \(h_i\) and a cycle of shared bits \(z_i\), \(1\le i\le n\). On each triple of sites print the four ordered original clauses
\[
                     (h_i,\ \sigma z_i,\ \rho z_{i+1}),
          \qquad \sigma,\rho\in\{+,-\},\qquad z_{n+1}=z_1.
\]
All rows are proper and distinct. Heads occur four times, shared variables eight times and the incidence graph is connected. Every word with the heads true is perfect. Exactly one suffix pair per quartet is false, regardless of the shared bits. Writing \(d\) for the number of false heads, we have \(m=4n,\ V=d,\ C=n,\ H=4d\). The actual verifier is \(d<n/4\). The templates use the normal guarded encoder, including \(r=n/8\) switch calibrators. They can be retained by a complete frontend by recognizing this satisfiable syntactic class and using the ordinary perfect-completeness gap reduction elsewhere. That choice leaves every NO gap unchanged.

After dividing both weights by \(a^n\), (1) becomes \(W_0=\epsilon^{n/8}\), \(W_1=\theta^d\), with \(\theta=a^2\epsilon\). All shared bits are independent and fair in both sectors. Conditional on switch zero every old bit is fair. Conditional on switch one each head is false independently with odds \(\theta\). The collapsed law and the whole compatible reference syndrome admit exact direct sampling: choose the switch with masses \(\epsilon^{n/8}2^n,(1+\theta)^n\), then draw the old bits. Given these bits, draw each helper with its two local weights above and encode the full syndrome. This uses polynomial bit time at each fixed strength.

Keep a comparison heat bath at switch zero and couple it to the proposed chain through its first successful switch attempt. The comparison leaves independent fair old bits stationary at every time, including at a switch attempt that holds. Write \(p_n=2^{-n}\sum_{j<n/4}{n\choose j}\). At \(d\ge n/4\) the true switch-one odds are \(\epsilon^{-n/8}\theta^d\le\epsilon^{n/8}\). For \(\tau\) the first verified pass and any integer cap \(T\),
\[
              p_n\ \le\ \Pr(\tau\le T)
                     \le (T+1)p_n+T\epsilon^{n/8}.                        \tag{2}
\]
The lower bound is the initial check. For the upper bound take the union of passes in the stationary comparison and actual switch entrances before a pass. An independent restart counts as another initial check. Since \(\log p_n=-nD(1/4\Vert1/2)+O(\log n)\) by the binomial tail and Stirling's formula, polynomial horizons and polynomially many fresh starts retain this exponential rate. All logarithms in the rate are natural.

The waiting-time exponent also has a matching upper bound. Couple every true head refresh to a fair error bit so that a true error is at most the fair bit. This works at either switch value since \(\theta/(1+\theta)<1/2\). In \(\ell=\lceil(2n+1)\log(2n)\rceil\) uniform choices every head has been refreshed with probability at least \(1/2\), by a union bound. Conditional on that site schedule the fair comparison heads at the end are independent. Hence from any word and switch a pass occurs within an epoch with probability at least \(p_n/2\), giving \(\mathbb E\tau\le2\ell/p_n\). Taking \(T\) a sufficiently small constant times \(1/(p_n+\epsilon^{n/8})\) in (2) gives the matching lower bound up to polynomial factors. In particular
\[
                  \lim_{n\to\infty,\ 8\mid n}\frac1n\log\mathbb E\tau
                            =D(1/4\Vert1/2)>0 .
\]
On the actual physical YES law, any decoded word with \(V\ge m/16\) costs at least \(r\) guarded failures at either switch value, compared with a zero-cost configuration. The original physical comparison therefore bounds its probability by \(2^{-6m}\). Cauchy–Schwarz on the passing event gives exponential relative second moment for any completion of a word selected from polynomially many of these heat-bath steps or restarts. The transition law analyzed in (2) is the heat bath in one chosen homogeneous reference. [Physical correction and switch estimate](sat-from-affine-observations-on-the-physical-xor-path.md#one-fixed-edge-reads-the-sat-answer)

## The fraction of reordered quartets that changes the outcome

In \(t\) of the \(n\) quartets exchange the first and second literal positions in all four clauses. This preserves every original truth table and every native loss. It changes which two literals appear together in the guarded second row and therefore changes the observations on the path. Put \(d_A,d_B\) for failures on the unaltered and reordered heads. Within a reordered quartet there are exactly two false first literals. Exactly two suffixes fail when its head \(h_i\) is false, and none otherwise. After removing the common \(a^{n-t}\), the collapsed masses are
\[
          W_0=\epsilon^{n/8}a^{2d_B},\qquad
          W_1=a^{2t}\theta^{d_A}\epsilon^{d_B}.                            \tag{3}
\]
The switch-zero head error probabilities are \(1/2\) and \(p=a^2/(1+a^2)\) respectively. The switch-one error probabilities on both types are smaller. Suppose \(t/n\to\beta\) and put
\[
                \beta_*=\frac{1+a^2}{2(1-a^2)}.
\]
The switch-zero stationary error fraction is \((1-\beta)/2+\beta p\), which crosses \(1/4\) at \(\beta_*\). For \(\epsilon\) tending to zero the critical fraction tends to \(5/6\).

If \(\beta<\beta_*\), the chain held at switch zero starts with at least the stationary number of errors in a coordinatewise coupling. Every refresh preserves that comparison. Hoeffding's inequality for its stationary independent heads bounds passing by \(e^{-c_\beta n}\) at each time. Equation (1) bounds a switch before passing by \(2^{-177n/4}\) per attempt. Polynomial-time or restarted passing remains exponentially unlikely.

If \(\beta>\beta_*\), couple true refreshed head errors below the corresponding switch-zero probabilities at every visit. After \(3(2n+1)\lceil\log n\rceil\) updates the chance of an untouched head is at most \(n^{-2}\). In the fair-coordinate construction the final dominating heads on the coverage event are independent Bernoulli variables with their assigned probabilities. Their sum is below \(n/4\) except with probability \(e^{-c_\beta n}\). For \(t=\beta_*n+O(1)\) the same bound on coverage and the central limit theorem for the two independent binomial sums give passing probability at least \(1/2-o(1)\). The four rows on a common scope identify their shared-sign head directly, so the reordering can be performed without a supplied satisfying assignment.

The exact checker enumerates 1,024 literal guarded syndrome atoms, 768 old-site conditionals and 1,536 quartet weights, and draws 36 complete compatible reference syndromes. In a seeded 64-quartet run the original order ended at 33 failures after 1,000 updates. The fully reordered run reached 15 failures against threshold 16 in 137 updates. Equations (2) and (3) establish the asymptotic conclusions. [Literal heat bath, encoder and direct sampler](../experiments/helper_summed_affine_switch_walk.py)

    python3 -B experiments/helper_summed_affine_switch_walk.py
