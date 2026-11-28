# Tempering over port masks and reading the passive one-bit odds

On the complete doubled occurrence image, start from the exact physical law with the first port array pinned to zero. Any prescribed sequence of kernels preserving a common simulated-tempering law has exponentially small probability of reaching active selector majority in polynomial time if one step changes at most \((1-1/4096)N\) selectors. Masks, raw variables and every other physical coordinate can move together. The levels may have exact normalizers and arbitrary nonnegative raw-only biases. The cold level must have inverse-polynomial stationary mass and carry the specified initial law.

There is also an obstruction at the **actual one-port marginal**. On every YES and in every order of the monotone zero-to-one port path, at least \(1/47\) of its indices have full base-two log odds exceeding passive-majority log odds by at least \(\log_2(1/\lambda)/16\). For proper three-literal inputs at least \(1/6\) have discrepancy at least \(\log_2(1/\lambda)/4\). Substituting the exact passive probabilities at all queries makes the published full-path decision threshold report NO on every YES. The statements hold at all originally admissible fixed strengths and legal layouts. The elementary packet ordering supplies the exact expected-polynomial cold initialization. [Cold-anchor algorithm](exact-completion-at-a-cold-port-anchor.md) · [Full-path decision statistic](reading-sat-through-one-port-log-odds.md) · [Local sector odds and a shorter decision window](a-short-window-of-native-port-queries.md)

## A shell uniform under raw bias

Let \(x\) denote the complete raw word, \(u\) the other nonselector Boolean variables, and \(s\) the \(N\) selectors. Let \(W(s,x,u)\) be the positive physical weight after summing ternary spins, and \(h(s)=\min(|s|,N-|s|)\). Assign ties by the selector word alone, for example to passive, defining the active and passive majority sectors \(A,P\). For \(s\) assigned to majority \(b\), the compiler's pointwise estimate gives
\[
                  W(s,x,u)\le\zeta^{h(s)} W(b^N,x,u),
 \qquad \zeta=\rho^{2D_1}\lambda^{Jh_{\rm sel}-5}\le 2\lambda .
\]
Here \(h_{\rm sel}\) is the edge expansion, \(D_1=a(5+16J)+1\), \(Jh_{\rm sel}-5\ge1\), and \(\rho^{2D_1}\le2\). Flipping the minority set incurs its selector cut while changing at most five work clauses per flipped selector. Local bridge deletion accounts for the ternary ring and the probe. [Pointwise physical comparison](interior-selector-marginal.md)

For any raw bias \(B_\ell(x)\ge0\) with positive normalization, multiply this inequality by \(B_\ell\) and sum over \(x,u,s\) in the specified sector with \(h(s)\ge r\). There are at most \(\binom Nj\) minority sets of size \(j\). The homogeneous reference mass is at most the total mass of its own sector at this bias. Thus both within each sector and without conditioning on the sector the shell probability is at most
\[
                   H_N(r)=\sum_{j=r}^{\lfloor N/2\rfloor}\binom Nj\zeta^j .
                                                                    \tag{1}
\]
Hard pins, zero bias on part of the raw cube, and arbitrary dependence among the raw bits are allowed. The same estimate holds at each fixed raw word. A mixture over any finite collection of levels inherits (1). If the levels also use different eligible physical layouts or strengths on the same selector register, take a common upper bound on their \(\zeta\)'s.

Let \(d\) bound the Hamming change in selectors in one transition and \(r=\lceil(N-d)/2\rceil\). For a passive-to-active jump from \(s\) to \(s'\), its endpoint minorities add to \(|s|+N-|s'|\ge N-d\), including ties. At least one endpoint is in the shell in (1). Write \(\Pi\) for the joint stationary law and \(w_0\) for its cold-level weight. Initialization from \(\Pi\) conditional on that level gives \(\mu_0\le\Pi/w_0\) as measures on the full space. Each invariant kernel preserves this domination. Since the original cold conditional starts active with probability at most \(2^{-3N}\), a union bound over the \(T+1\) time marginals gives
\[
    \Pr_{\rm cold}\{\text{ever active by }T\}
           \le 2^{-3N}+(T+1)H_N(r)/w_0.                             \tag{2}
\]
This applies to nonreversible kernels and time-dependent schedules when each full transition preserves the specified joint law. A state-dependent controller qualifies if its resulting transition has this property. It also applies with a stationary auxiliary register and the same initial domination bound.

For the original doubled gap, \(\nu=\log_2(1/\lambda)\ge21504\), whence \(\zeta\le2^{-21503}\). For \(d\le(1-1/4096)N\), \(r\ge N/8192\) and \(H_N(r)\le2^N\zeta^r\le2^{-3N/2}\). More generally for \(r\ge\alpha N>0\) and \(e\zeta/\alpha<1\), (1) is at most \((e\zeta/\alpha)^r/(1-e\zeta/\alpha)\). The entropy condition specifies which near-total jumps this estimate covers. At fixed nonzero \(\zeta\) it gives no exponential estimate for general \(d=N-o(N)\).

At the unbiased all-one level on YES, active probability is at least \(1-0.51^N\). If that level has weight \(w_L\), total variation from joint equilibrium is at least \(w_L(1-0.51^N)\) minus the right side of (2). For a homogeneous reversible kernel the stationary crossing flow from passive to active is at most \(H_N(r)\): count outgoing mass from the passive shell and incoming mass at the active shell, which are disjoint. The Rayleigh quotient of the sector indicator bounds the spectral gap by \(H_N(r)/[\Pi(P)\Pi(A)]\). Thus inverse-polynomial weights at both endpoints also give an exponential gap upper bound. Equation (2) itself only requires appreciable cold weight. [All-one endpoint](anchoring-one-port-array-on-the-complete-reduction.md#exact-likelihood-comparisons)

A move that draws all selectors and the raw residual together from the exact hot conditional crosses this shell in a single step when it selects the hot level. Implementing that conditional is the hard search primitive. A proposal that complements all selectors exceeds the jump budget, and its physical acceptance must be analyzed separately. The finite control below has an actual invariant complement that transfers cold to hot in one step. Observing failure to mix on the full law alone would not bound an algorithm that computes the port marginal some other way.

## What passive substitution does to the SAT statistic

Fix one original physical image, strengths and layout across the following odds comparisons. There are \(L\) first-copy occurrence ports for \(m\) nonempty old clauses. Let \(p_j\) be the mask after \(j\) distinct zero-to-one flips in any order. Write \(Z_j,P_j\) for its full and passive-majority masses and \(\theta_j=P_j/Z_j\). At the one-free-port query between \(p_{j-1}\) and \(p_j\), let \(\ell_j,\ell^P_j\) be the full and passive base-two log odds of emitting one. The two adjacent masks partition the released-port query inside either law. Consequently
\[
 \Delta_j=\ell_j-\ell^P_j=\log_2(\theta_{j-1}/\theta_j),\qquad
 D=\sum_{j=1}^L\Delta_j=\log_2(\theta_0/\theta_L).                    \tag{3}
\]

Use the common physical normalization \(B=b_-^M\), and put \(U=1.01(1+\zeta)(1+\lambda)^2<2^{1/32}\). At mask \(p\) write \(w=|p|\) and \(v(p)\) for the minimum first-copy loss over its central variables. The passive mass is between \(B\lambda^w\) and \(BU^N\lambda^w\). On YES the full mass is at least \(B2^N\lambda^{v(p)}\). At the all-one mask \(v=v(p_L)\) is just the number of false old clauses. The cold probability obeys \(\theta_0\ge1-2^{-3N}\). Thus on YES,
\[
     D\ge \nu(L-v)+(31/32)N+\log_2(1-2^{-3N})
          \ge \nu(L-v)+L/2 .                                         \tag{4}
\]
Here \(N\ge L\) and \(N\ge2\). The prescribed zero gauge fails at least \(m/8\) old clauses. No nonempty OR clause fails on both a word and its complement. Hence \(v\le7m/8\), \(L-v\ge L/8\), and for proper length-three inputs \(L-v\ge17L/24\). [Pinned endpoint likelihoods](anchoring-one-port-array-on-the-complete-reduction.md#exact-likelihood-comparisons)

A direct uniform bound on the size of each increment follows by coupling the local gate choices. When the port flips, pair each incident gate word with the word that flips \(g\) exactly when its demand \(t\land\neg\ell_1\) changes. This is an involutive bijection at fixed selectors. Correct or incorrect status is preserved, so the four guards have the same combined failure count. Only the tail can gain or lose one failure per incident OR, including repeated padded literals. The port meets at most three raw clauses and its own pin. Thus the isolated failure difference is at most four. At most \(16a\) private letters change and their physical bridge correction costs at most \(\rho^{32a}\le2\). Summing this bijection at fixed majority or across both majorities gives \(|\ell_j|,|\ell^P_j|\le4\nu+1\). Together with (4) this already gives at least \(L/128\) indices with \(\Delta_j\ge\nu/16\).

For the stated sharper counts use the local sector comparison: at every fixed prescription of the other ports, the passive odds are between \(\lambda/3\) and \(3\lambda\) and \(|\ell_j|\le2\nu\). It follows by holding the four role selectors at majority, deleting the bridges around the three affected gates and pin, summing the actual gate tables, and restoring the bounded probability of those four selectors. In the active chart the two consistency implications at one port cannot both fail. This argument holds for shorter padded clauses as well, since there is still one old clause and two implications per port. Thus \(\Delta_j\le3\nu+\log_2 3\) for every index. [Uniform local odds](a-short-window-of-native-port-queries.md#one-port-likelihood-at-original-strengths-on-every-layout)

For any threshold \(\alpha\nu<3\nu+\log_2 3\), the fraction of indices with \(\Delta_j\ge\alpha\nu\) is at least
\[
     \frac{[(1-v/L-\alpha)\nu+1/2]_+}{(3-\alpha)\nu+\log_2 3}.        \tag{5}
\]
This is the upper envelope on the mean given the maximum increment and the number above threshold. Using \(1-v/L\ge1/8\) and \(\alpha=1/16\) gives at least \(1/47\), since \(47/2>\log_2 3\). With proper length-three rows, \(1-v/L\ge17/24\) and \(\alpha=1/4\) give at least \(1/6\). At these latter indices the **actual full bit odds** are at least \(\lambda^{3/4}/3\) while passive odds are at most \(3\lambda\). At general widths the analogous lower bound is \(\lambda^{15/16}/3\). These are statements about the free raw bit itself.

The shifted full-path statistic using the passive odds instead of the true ones equals
\[
 S_P=N^{-1}\log_2(P_L/P_0)-1+(v/N)\nu
        \le \log_2 U-1-(L-v)\nu/N < -31/32 .
\]
This holds on both promises. The true statistic on YES is at least \(-1/16\) and on NO at most \(-1/2\), with decision threshold \(-1/4\). Exact passive-sector sampling at each requested mask therefore does not implement this decision reduction. The separately proved short window selects its own indices with a NO upper bound and a YES lower bound on the averaged bit. Equation (5) concerns every full monotone ordering, and supplies no analogous NO bound on all of its indices. [Published decision threshold](reading-sat-through-one-port-log-odds.md#accuracy-and-number-of-queries) · [Selected-window test](a-short-window-of-native-port-queries.md#a-test-on-a-single-uniformly-selected-bit)

It is also possible to locate a region where the **full query law** is active on YES. In one port flip \(v(p)\) changes by at most two, since it is the old-test count plus the sum of center minority counts. Thus \(e(p)=|p|-v(p)\) changes by at most three. At the all-one endpoint \(e\ge L/8\). Every mask within \(L/48\) steps of that endpoint has \(e\ge L/16\), hence \(\theta_j\le(U/2)^N2^{-\nu L/16}\). A released port with both adjacent masks in this tail has passive fraction a convex combination of their two \(\theta\)'s. The odds-error count (5) does not require all errors to occur in this tail.

The checker tracks the selector-count polynomial on two small doubled physical fixtures with a selector cycle, one with a satisfiable parent and one with a contradictory parent. At short repetitions it integrates all gates, rewards and the shifted ternary ring. For each of 128 complete raw words the sum of sector coefficients agrees with an independent reverse contraction. It checks eight one-port discrepancy identities in two orders. It also checks 256 literal gate bijections. In a separately enumerated eight-selector cube with a pin field, arbitrary intermediate raw bias and known level weights, it checks 24 sector-conditioned shell bounds, all 1,260 allowed crossing pairs, eight invariant Metropolis maps on 1,280 positive states, and a full-selector complement involution. The asymptotic constants use the original compiler inequalities. [Exact reproducer](../experiments/tempering_port_masks_and_passive_odds.py)

    python3 -B experiments/tempering_port_masks_and_passive_odds.py
