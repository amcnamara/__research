# Editing both occurrence-port arrays on the doubled incidence image

Use the original doubled incidence reduction, with its single physical selector square and any fixed legal order of private edges. Let \(m\) be the old clause count per copy, \(n\) the corresponding old variable count, \(L\) the occurrence count, \(M_s=2(m+2L)\) the doubled incidence clause count, and \(N\) the compiler's selector count. The computable zero gauge leaves \(F\ge m/8\) old clauses per copy false at zero. Write \(P_1,P_2\) for the two length-\(L\) port words. At every originally permitted fixed strength and all sufficiently large sizes, a sequence of stationary transitions from zero that seeks a passing word in polynomial time must overcome the following bound.

Allow an arbitrary change to the centers, auxiliaries and one entire port array. The other port array can also change, in at most \(b\) positions. The choice of this latter array can depend on the two endpoints of each transition. If \(b\le F-\lceil m/512\rceil\), the probability of ever passing through step \(T\) is at most \((T+1)2^{1-2m}\). In particular \(\lfloor63m/512\rfloor\) edits are allowed on every input. At \(b=\lfloor m/9\rfloor\) a simpler bound is \((T+1)2^{1-92m}\). Here a word passes if its total incidence loss is strictly below the NO budget \(gM_s\le m/16\). These bounds also cover the stricter half-gap test.

For the raw marginal the initial state can be the zero word. For either the raw law or the full microscopic law it can be the true conditional given both port arrays zero, or given the entire raw word zero. Each prescribed transition must preserve the same target. Randomized schedules independent of the starting draw are covered by conditioning on the schedule; a state-based policy is covered when its induced kernel preserves the target. A transition may be nonreversible. [Incidence construction and gap](two-conditional-updates-on-the-full-spin-reduction.md) · [Original-strength comparison when a port array is held fixed](port-array-escape-on-the-complete-incidence-image.md)

## The first visit to a port-weight layer

Choose an integer \(k\ge1\) such that every passing word has \(\max_i|P_i|\ge k\). In particular this holds for \(k\le\lceil F/2\rceil\), since each flip of an occurrence can repair at most one old clause in its copy. On the first visit to \(\max_i|P_i|\ge k\), the array changed in at most \(b\) places has final weight at most \(k-1+b\). Hence the arrival lies in
\[
 D=\{\max_i|P_i|\ge k,\quad \min_i|P_i|\le k-1+b\}.
\]
Writing \(j=F-b-k+1\), every state of \(D\) has at least \(k\) raw ones and at least \(j\) failures on the old tests applied to the ports, before adding any failed consistency implications. We use \(j\ge0\).

Work in the compiler's reduced units. Let \(B\) be the common lower bridge scale. The all-zero raw word has unnormalized weight at least \(B\) from its passive completion. If \(W(D)\) denotes the total unnormalized weight of \(D\), stationarity gives
\[
   \Pr\{\text{pass by }T\}\le (T+1) W(D)/B.
\]
Indeed the initial law on an event \(E\) is dominated by \(\pi/\pi(E)\), and each invariant transition preserves this domination. Every indicated conditioning event has mass at least \(B/Z\). Raw and microscopic trajectories use the same event masses. The same hitting bound applies to an output selected at a stopping time through \(T\). On YES, equilibrium passes the stricter half-gap test with probability at least \(1-0.55^N\). Squaring this probability and dividing by the hitting bound is therefore a lower bound on the relative second moment of any such output proposal, even after exact conditional completion. [Raw equilibrium pass test](completing-raw-words-on-the-full-spin-reduction.md#a-low-loss-word-from-a-sampler-on-the-complete-image)

The original uniform bound gives \(W(D)/B\le4.1^N(\lambda^k+\lambda^j)\), where \(\kappa=\log_2(1/\lambda)\ge21504\) and \(N\le28m\). Each passive pin at a raw one and each active false test costs at least one body violation. The bound already sums the possible selector minorities and all private configurations. For \(b=\lfloor m/9\rfloor\), take \(k=\lceil m/144\rceil\). Both \(k,j\ge m/144\). Since \(4.1^{28}<2^{57}\) and \(21504/144>149\), this proves the exponent \(92m\). [Uniform comparison at the original strengths](port-array-escape-on-the-complete-incidence-image.md#a-uniform-conditional-bound)

## Different entropy costs in the two physical phases

Write \(v=1.01(1+\zeta)\), where \(\zeta\le1/6400\) is the original minority-selector factor. The bridge and minority sums increase each homogeneous bound by at most \(v^N\), pointwise in the raw word. In the passive phase each nonzero raw bit pays \(\lambda\), and summing each work gate or reward costs at most \(1+\lambda\). Reserve half the raw penalty on the event \(D\) and sum the remaining \(r=2(n+L)\) bits:
\[
 W_P(D)/B\le v^N(1+\lambda)^{M_s+N}
           (1+\sqrt\lambda)^r\lambda^{k/2}
       \le 2^{N/64-\kappa k/2}.                                      \tag{1}
\]
In the active phase each false clause has private gate sum \(2\lambda\) and every other private gate sum is at most \(1+\lambda\). Every port disagreeing with its center incurs exactly one false implication, on rows disjoint from the \(j\) old failures. After reserving the latter, sum over both center strings. For fixed centers each port independently contributes at most \(1+2\lambda\) when summing the remaining disagreement penalties over all port words. Consequently
\[
 W_A(D)/B\le v^N 2^N(1+\lambda)^{M_s}
       (2\lambda)^j\,2^{2n}(1+2\lambda)^{2L}
     \le 2^{65N/64+2n-(\kappa-1)j}.                                 \tag{2}
\]
Here \(r,M_s,2L\le N\) by selector allocation. In both estimates the small factors per selector are bounded by \(v(1+\sqrt\lambda)^3<2^{1/64}\). [Pointwise two-phase gate sums](passive-start-raw-word-chains.md#two-bounds-after-fixing-a-raw-word)

For \(b\le F-\lceil m/512\rceil\) take \(k=\lceil m/4096\rceil\), so \(j\ge7m/4096\). In (1), \(\kappa k/2-N/64\ge(21504/8192-28/64)m>2m\). In (2), \((\kappa-1)j-65N/64-2n\ge(7\cdot21503/4096-65\cdot28/64-6)m>2m\). Adding both contributions proves the stated bound.

The phase estimates also give a computable instance-dependent radius. To obtain hitting probability at most \((T+1)2^{1-h}\), choose \(k=\lceil 2(h+N/64)/\kappa\rceil\). It suffices that \(1\le k\le\lceil F/2\rceil\) and
\[
 F-b\ \ge\ \frac{2(h+N/64)}{\kappa}
                + \frac{h+65N/64+2n}{\kappa-1}.
\]
The ceiling costs at most the extra unit in \(j\). Thus an additional deficit of \(O(\log m)/\kappa\) beyond the displayed entropy costs pays for any fixed polynomial tail. The inequality gives a sufficient edit obstruction; the minimum effective jump radius is open.

The separate endpoint-window construction measures changes within a newly coupled subset of first-copy ports and padding. Its stationary law and initial conditioning event contain extra native contacts. Here the original unaugmented ring supplies the physical law throughout, and the obstruction counts original occurrence edits in whichever of the two copies changes less. [Endpoint-window result](escaping-the-cold-augmented-port-window.md) · [Exact-arithmetic controls](../experiments/edits_to_both_incidence_ports.py)

    python3 -B experiments/edits_to_both_incidence_ports.py
