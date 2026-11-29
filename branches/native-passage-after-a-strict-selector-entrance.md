# Native passage after a single late observation of the selectors

Consider the actual microscopic cold scan on the connected positive consecutive-triple cycle, with all sites initially zero. At sufficiently strong **fixed** original couplings, a single observation of its selectors gives a sufficient condition for passage in a bounded number of further sweeps. No observation or initialization of its raw bits, gates, rewards or colors is required. The test applies to a strict-majority pattern with one ninth passive selectors. Its spatial transpose gives predominantly failing outputs under the same scan and with the same observation rule. The chance that the cold path ever meets the sufficient condition on a polynomial horizon remains open. [Two isomorphic patterns](transposing-a-strict-selector-majority-changes-native-passage.md) · [Native occupation estimates](native-passage-from-spatial-selector-occupation.md)

Use \(12\mid L,\ N=L^2,\ n=N/2,\ \gamma=1/3500\), the trailing-cover order and consecutive private runs. Set the repetition \(a\) to any fixed benchmark-admissible value. For all sufficiently large fixed integers \(J=K\), there exist constants \(\delta>0,\ b,T>0\) independent of \(n\) with the following property. At a stopping time \(\sigma\ge16\) observe the selectors. A template \(h\) may be selected using the stopped past. Its label must have a strict majority of its eight neighbors at every regular nonprobe site except at most \(\delta N\) chosen sites. Require \(d_H(\tau_\sigma,h)\le\delta N\). Use the local tests \(U,H\) of the linked occupation estimate.

* If \(U(h)\le\gamma n/4\), the native verifier passes during at least \(99/100\) of the elapsed time in \([\sigma+b,\sigma+b+T]\).
* If \(H(h)\ge3\gamma n\), the native verifier fails during at least \(99/100\) of that same window.

Over any polynomially many such observations in a polynomial horizon, the joint probability of an eligible observation and a violation of either conclusion is \(e^{-\Omega(n)}\). In particular \(\sigma\) may be the first entrance. This is an unconditional exceptional-event bound on the original trajectory. Conditioning on a particular exponentially rare entrance need not preserve its exponent. Both conclusions apply to the \(8N/9\)-active examples, in their respective orientations. The positive conclusion also applies near the all-active state. In a discrete uniform scan take a late stopping index at least \(17S\), with \(S\) microscopic sites. Its time is at least 16 and its next \(\lceil2(b+T)S\rceil\) updates include the window, except with exponentially small probability. This transfers the positive hit to actual discrete updates.

## A clamped reference with a short color relaxation time

At the observed state overwrite the selectors with \(h\) and suppress their subsequent writes in a reference copy. Leave every other initial value and update rule as printed. Conditional on the stopped word, the reference is a Markov chain with invariant law \(\Pi_h\), the full conditional law given these selectors. Let \(D(t)\) be its relative entropy from \(\Pi_h\). The same argument works for any fixed initial work and colors.

Write \(d=342/341\). At fixed colors and \(h\), changing the entire nonselector Boolean word can change at most \(8an\) private work factors. There are \(2^{4n}\) such words. Hence every atom of the Boolean marginal of \(\Pi_h\) has mass at least \(\exp[-A n]\) for \(A=4\log2+8a\log d\). Given all Booleans the remaining spins form a nearest-neighbor trit ring with arbitrary single-site fields and pair log interactions in \([0,\log d]\) after subtracting constants. Corollary 2.3 of Caputo, Menz and Tetali gives entropy tensorization with constant at most two, since its parameter satisfies \(q\le 2d^4(d^8-1)<1/20\). This is uniform in ring length, fields, demands and controls. [Caputo, Menz and Tetali, *Approximate tensorization of entropy at high temperature*](https://www.numdam.org/item/AFST_2015_6_24_4_691_0.pdf)

The chain rule bounds \(D(t)-An\) by the averaged color relative entropy conditional on all Booleans. Conditional color tensorization bounds the latter by twice the sum of the one-site conditional entropy errors on trits. Single-site dissipation in the reference thus gives
\[
             D'(t)\le-(D(t)-An)/2.
\]
Initially \(D(0)\le C a(1+J)(1+K)n\) for a numerical constant \(C\), by counting the positive sites and factors on the ring. Thus at
\[
             b=2\log(1+C a(1+J)(1+K))
\]
we have \(D(b)\le(A+1)n\), independently of \(J,K\).

One further uniformity matters. In each test block of the occupation proof take the private endpoints and include on each adjoining spacer just its first \(k\) edges up to an exterior endpoint, where \(1024^k-1\ge 456000a\). For \(K>2k+2\) the two collars on any spacer are disjoint. After summing their free colors each boundary is compared with an isolated pair by a ratio bounded by \(\rho_k\). Even the largest block has \(\rho_k^{152a}\le\exp(152a\cdot3/(1024^k-1))<1.01\). Thus the earlier conditional failure bounds still hold. All free sites and incident factors in a block now have counts bounded in terms of \(a\) alone. The only free Booleans are local raw bits and their gates. The bounded block tensorization and overlap constants in the entropy proof are consequently independent of \(J,K\).

Starting the entropy integral at \(b\), choose a fixed length \(T=T(a,\gamma)\) at \(\epsilon=\gamma/16,\ \alpha=1/100\). Except with probability \(e^{-\Omega(n)}\), the reference loss satisfies (1) of the occupation proof on at least \(99T/100\) of \([b,b+T]\), with \(U,H\) evaluated at \(h\). For concentration in this assertion one starts the port martingale from the *given initial word* at time zero. The upper time \(B=b+T\) is fixed once \(J,K\) are chosen. Suppressing selector updates removes paths of dependence. In particular \(B=O_a(1+\log J)\) along \(K=J\).

## Coupling to the actual cold trajectory

Use the same clocks and marks for the actual process and the reference. Mark the initially different selectors, the exceptional template sites, the \(O(L)\) irregular vertices and the probe. Every other first discrepancy at a port either has a previously marked adjacent port or is a new selector seed. In the latter case all of its selector neighbors agree with \(h\), so the actual site just wrote against a strict majority. The room interiors agree as long as their port histories agree, even when the underlying room contains arbitrarily many private copies. These facts permit marking every new port rung next to a previously marked port, regardless of whether that ring changes its value. [Port adjacency and comparison](local-clock-histories-on-the-cold-positive-cycle.md)

Uniformly through the original polynomial horizon, every late unit grid interval has at most \(10^{-30}p_JN\) exceptional strict rings except with probability \(e^{-\Omega(n)}\), where \(p_J=\tfrac12 d^{-\lceil13aJ/100\rceil}\). This estimate holds on the cold trajectory before the stopping rule or template is selected. Any interval of length \(B\) begun after time 16 meets at most \(B+3\) relevant grid intervals. [Cold strict-vote exceptions at \(J\ge40\)](tied-selector-updates-and-the-active-three-core.md)

Let \(M\) be the total weight of marked ports, with weights eleven on Boolean ports and two on boundary trits. At a predictable set of previously unmarked neighboring ports the rate of added weight is at most \(19M\), by the weighted adjacency bound. Each jump is at most eleven and the predictable squared variation of its compensated process is at most \(121\cdot76nB\). The Poisson martingale bound, also conditional on the stopped past, bounds the probability of its positive maximum exceeding \(\eta n\) by \(e^{-c_{\eta,B}n}\) for every fixed \(\eta>0\). Count new nonadjacent seeds separately using the strict-vote count on the original path. Grönwall's inequality then gives, simultaneously over the window,
\[
  M\le e^{19B}
       [\,11(2\delta N+O(L))+11(B+3)10^{-30}p_JN+\eta n\,].
\]
Choose \(\delta=\eta=(\gamma/10^5)e^{-20B}\) and take a sufficiently large fixed \(J=K\) with \((B+3)e^{19B}p_J<\gamma/10^5\). Such \(J\) exist since \(B=O_a(1+\log J)\). For large \(n\), \(M<\gamma n/100\). Each differing raw costs eleven units of \(M\) and changes at most three native clauses. The two loss fractions accordingly differ by less than \(\gamma/100\) throughout the window. With \(2^{25}\lambda<\gamma/16\) both sides leave a strict margin at the verifier cutoff \(\gamma/2\). This proves the claims, including observations that select their templates adaptively.

The control replays 108,888 actual and clamped microscopic updates with common clock marks on the original guarded rows at miniature strengths. It checks 1,523 differing port values and 116 spontaneous selector seeds. A separate calculation checks 24 conditional color entropy comparisons encompassing 7,776 physical atoms and four fixed-strength separation budgets. The strong-coupling theorem uses the analytic rate estimates above. [Reproducer](../experiments/native_passage_after_a_strict_selector_entrance.py)

    python3 -Bu experiments/native_passage_after_a_strict_selector_entrance.py
