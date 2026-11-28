# Native passage after core activity drops in the split expander

On the actual equal-rate, mandatorily split paired expander, a sufficiently sparse set of active core sites suffices for native passage. This holds uniformly over every guard, dummy and padding word. Write \(k\) for the number of sites per shore and \(b=\beta k\) for the registered strict cutoff, at any fixed \(0<\beta\le1/2\). Put
\[
       T=\lceil2717/\beta\rceil,\qquad
       \delta=\frac{\beta}{1832}\,2^{-4T}.
\]
From any word with at most \(\delta k\) active core sites across both shores, the true walk passes by clock time \(T\) and within its first \(2716k\) printed updates with probability \(1-e^{-\Omega_\beta(k)}\). A site is active when any occurrence on either of its two core cycles is one in the planted coordinates. The explicit constant \(\delta\) is small. At \(\beta=1/2\) it is \(2^{-21736}/3664\).

The starting word can have linearly many failures. For example, alternating auxiliary guards give many cycle descents even with all core bits zero. When all core bits are zero, the expected number of further printed updates to **complete satisfaction** is at most \(2715k/2\). From a general starting law, including the actual passive law, reaching the sparse set with inverse-polynomial probability by \(n\) steps suffices for inverse-polynomial passage by \(n+2716k\). The probability of reaching that set from the passive law at unrestricted polynomial horizons remains open. The established passive obstruction extends through \(33.5k\) steps. [Printed roles and loss](active-core-sets-in-the-resplit-paired-expander.md) · [Passive trajectory through time 33](both-incoming-sources-in-the-unit-rate-split-walk.md)

## A potential for the actual guard and dummy copies

At each pinned \(P\)-site let \(H\) count ones on its two eight-occurrence guard cycles, and let \(D\) count ones on its six-occurrence dummy cycle. Use
\[
  V=\sum_{i\in P}\left\{\frac{21}{4}H_i(32-H_i)
                  +\frac32 D_i(6-D_i)\right\},\qquad
          0\le V\le Mk,\quad M=2715/2 .
\]
The actual row clock has rate one while its row is false. At a failed work row all three literal choices have rate \(1/3\). At a cycle descent its two operative choices have the same rates and its padding choice counts as a printed update with zero change to the clone word. Thus the continuous generator \(\mathcal L V\) divided by the current native loss \(f\) is the mean change in one printed step whenever \(f>0\). [Exact projected clock including holds](uniform-repair-after-mandatory-occurrence-splitting.md#the-projected-transition-and-the-score-on-all-printed-rows)

Separate the two rows \((\neg x,a,b),(\neg y,a,b)\) at each \(P\)-site from its other six work rows on signed guard and dummy copies. Let \(p\) count actual failures of those first two rows across the sites. Let \(w\) count failed inter-site arc rows and \(c\) count descents on core cycles. All remaining failures are auxiliary guard/dummy work rows or descents. Then
\[
 \boxed{\quad\mathcal L V\le -f+c+w+\frac{219}{2}p
                   \le -f+229 A_P+10 A_Q \quad}                    \tag{1}
\]
where \(A_P,A_Q\) are the active site counts on the two shores.

To verify the first inequality, put \(A=21/4,\ B=3/2\). The two operative choices at a guard descent contribute \(-2A/3\le-1\) to the drift, by the constant second difference of \(H(32-H)\). A dummy descent contributes \(-2B/3=-1\). Every failed one of the six auxiliary work rows has two guard choices. Their signed increments \(\Delta H\) sum to zero or \(-2\), since the guard signs are mixed or both negative. The sum of their changes to \(H(32-H)\) is \((32-2H)\sum\Delta H-2\le-2\). The remaining dummy choice raises \(D(6-D)\) by at most five. The total drift per such failed row is at most \((-2A+5B)/3=-1\). In either of the first two pin rows the core choice has zero effect on \(V\), and a guard birth increases \(H(32-H)\) by at most 31. Each such failure therefore contributes at most \(62A/3=217/2\). Subtracting all \(f\) rows and adding back the core terms and the extra pin allowance proves the first bound.

For the second inequality, each active site has at most six core descents on its two cycles. At most four failed arc rows have that site as their tail. A failed first pin row needs an active \(P\)-site, giving \(p\le2A_P\). These counts hold for every printed word and all four matching lanes.

The constants \(A,B\) are componentwise minimal within this two-coefficient potential if every clamped-core word must have \(\mathcal L V\le-f\). Set both guards coherently to zero and put one dummy descent on the cycle. This forces \(2B/3\ge1\). Set the coherent guards to \((0,1)\) and the dummy to zero. The only failed work row has one guard increment in each direction and one dummy birth. It forces \(2A-5B\ge3\). Both inequalities attain equality with the displayed coefficients.

## What a nonpassing trajectory must do

When all cores are zero, no native update can create a core one. The core cycles have no descent, every arc has an inactive tail, and both first pin rows are true. Thus the first bound in (1) gives at most \(-1\) mean change per printed update until full satisfaction. Stopping and using nonnegativity of \(V\) gives the claimed mean absorption bound for arbitrary auxiliary words.

More generally, until either \(f<b\) or \(229 A_P+10 A_Q>b/2\), the mean change per printed step is at most \(-1/2\). From an eligible state the expected number of steps to one of those events is at most \(2V\le2715k\). Every jump changes \(V\) by at most \(651/4\). The martingale of centered increments, stopped at either event, has bounded differences. If neither event occurs in \(2716k\) steps, the martingale exceeds \(k/2\), because the starting potential is at most \(1357.5k\). The bounded-difference tail gives probability \(e^{-\Omega(k)}\), uniformly over the word at any native stopping time.

The observed positions of the failures give a finer criterion. At each nonpassing step \(j\) put \(u_j=(c_j+w_j+219p_j/2)/f_j\). For a length \(L\) interval and fixed \(\epsilon>0\), the probability of avoiding the cutoff while
\[
               \sum_{j=0}^{L-1} u_j\le (1-\epsilon)L-Mk
\]
is at most \(e^{-\Omega(\epsilon^2 L)}\). Indeed the same centered martingale must exceed \(\epsilon L\) by (1). One can union bound over polynomially many starting steps. This criterion allows intermittent active cores and uses the actual failures of the two first pin rows.

## A sparse set stays small long enough

Mark every initially active site and every site that becomes active before the first pass. While a site is inactive, its two core cycles cannot create their own seed. At a \(P\)-site the initial pin rows can only delete a core one. A first activation therefore uses a head choice of an arc from a previously active tail. Each marked site supplies at most four outgoing work rows with two such choices each. The marked population is dominated up to time \(T\) by a pure birth process of rate \(8/3\) per individual, started from the same count \(h\). This comparison uses neither disjoint descendant sets nor independence between actual sites.

From one individual the comparison population at time \(T\) is geometric on the positive integers with parameter \(s=e^{-8T/3}\). This follows by substitution in the pure birth equations. Independent initial lineages add, so its probability of reaching level \(m_0\) is the probability that \({\rm Bin}(m_0-1,s)\) is smaller than \(h\). The case \(h=0\) has population zero identically. Set \(a=\beta/458\) and \(m_0=\lceil ak\rceil\). Since \(s\ge2^{-4T}\) and \(h\le\delta k=ak\,2^{-4T}/4\), for large \(k\) the binomial mean is at least \(2h\) and is \(\Omega_\beta(k)\). Thus with probability \(1-e^{-\Omega_\beta(k)}\), until the first pass or time \(T\) the total active count stays below \(ak\). In that region \(229 A_P+10 A_Q\le b/2\).

Before a pass the registered step rate \(f\) is at least \(b\), including genuine padding choices. Until that stopping time one can thin the native clock to rate \(b\). Since \(bT\ge2717k\), the probability of seeing fewer than \(2716k\) updates by \(T\) without a pass is exponentially small by the Poisson lower tail. If \(2716k\) updates occur first with no pass, the bounded-difference estimate applies up to that update, except on the exponentially unlikely marked-population event. This proves simultaneous passage by the claimed clock and update deadlines. The strong Markov property applies the result at the first sparse word on the actual passive-start history.

## Reproduction

Run `python3 -B experiments/check_split_guard_drift.py`. Finite aggregation verifies the drift on all 4,194,304 guard/dummy words with clamped zero cores, including 116 positive-loss words attaining equality. On three actual printed graphs a separate comparison sums 30,183 marked literal exits across 96 states and verifies every term of (1), including the holds. The checker also runs the original padded walk to full satisfaction on 24 random auxiliary initializations with zero cores. These finite examples took between 268 and 13,277 registered updates. The positive-density bound is proved analytically and its small density constant is checked with exact rational arithmetic. [Native potential and density bound](../experiments/guard_drift_in_the_split_expander.py) · [Exhaustive and printed controls](../experiments/check_split_guard_drift.py)
