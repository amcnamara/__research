# Active selector components before a late cold pass

Run the microscopic single-site heat bath from all zeros on the positive consecutive-triple cycle, with \(n\) native clauses, \(N=\lceil\sqrt{2n}\rceil^2\) Margulis selectors, and the original fixed \(a,J,K\). Use independent rate-one site clocks. Write \(f(t)\) for the number of false native clauses, \(A(t)\) for the number of active selectors and \(G_s(t)\) for the number of selectors in **instantaneous** active connected components with more than \(s\) sites. Connectivity uses the printed selector graph. The result holds on the trailing-cover layout and also uses only estimates valid on every legal layout. [Native passing test](native-loss-after-the-private-pin-reversal.md) · [Earlier occupation bounds](selector-occupation-in-the-joint-scan.md)

Set \(\delta=10^{-5}\), \(t_0=\log 1000\), choose an integer \(1\le s\le10^7\), and put \(W=400000s\). For any fixed polynomial horizon, except with probability \(e^{-\Omega(n)}\), **each** native pass \(f(t)<\gamma n/2\) at \(t\ge t_0+W+14\) satisfies both
\[
 \min_{t-W-11\le u\le t-11} A(u)>N/20000,\qquad
 \int_{t-W-13}^{t-11}G_s(u)\,du>\delta WN.                      \tag{1}
\]
In particular the probability of passing without the displayed earlier occupation in large groups is exponentially small. The first assertion also bounds the joint event of visiting a sparse selector state and then passing in the indicated window. These are statements about the actual path from microscopic zero, including its unobserved colors. The probability that the cold trajectory enters the requisite large active regions remains open. Constants in the failure probabilities and the required \(n\) may depend on the fixed strengths and \(s\).

## The total microscopic vote at a selector

Away from the probe, use the existing independent upper and lower endpoint envelopes for a private pair. With \(q=1-e^{-u}\ge999/1000\), the independent-field mean \(h(q)\) of the false-over-true exponent is at most \(-33/250\). Either envelope differs from that mean by at most \(7/500\). These are exogenous bounds from the cold start, valid at a selector clock independently of the candidate local Boolean configuration. The row preference is measured in log base \(342/341\). [Field coupling and the exact quadratic bounds](selector-votes-through-the-cold-pin-reversal.md)

Fix the neighboring selectors and local work bits. Compare the strict majority label with the other label. Let \(P,Q\) count, before multiplication by \(a\), false-to-true and true-to-false changes. Each nonloop incidence changes exactly one of its two equality implications, with multiplicity \(J\). A strict vote has margin at least two since dropping loops preserves even degree. The center has one reward and at most one pin or one gate role. At most one of a clause's four guard rows fails at either center value. A switch therefore changes at most three work-row statuses, and its work gain is at least minus two. Consequently \(P-Q\ge2J-2\) and \(P+Q\le8J+3\). The compiler has \(J\ge3\) for all sufficiently large sides and \(a>338000\) at \(0<\gamma\le1/2\). [Compiler and strict-vote parameter floor](selector-votes-through-the-cold-pin-reversal.md)

Sum the lower envelopes for preference toward the majority over *all* changed copies, sign by sign. The private endpoint randomness is independent across copies at the fixed clock time, including on parallel edges. Its mean lower bound is
\[
 a\{(33/250)(2J-2)-(7/500)(8J+3)\}\ \ge\ Ja/20.
\]
At \(J=3\) there is equality in this last inequality. The slope in \(J\) exceeds \(1/20\). The summands lie in \([-1,1]\) and number at most \(9Ja\). Hoeffding bounds the probability that their sum is below \(Ja/64\) by \(\exp[-(1/20-1/64)^2Ja/18]\le e^{-a/5100}\). Enumerate at most \(2^{15}\) local Boolean settings, including all neighbor labels. Outside their envelope failures the probability of an update against any strict majority is bounded by an exogenous uniform-mark test of mass \(2(341/342)^{Ja/64}\). Thus the exogenous exceptional probability at each nonprobe clock is at most
\[
                   2^{15}e^{-a/5100}+2e^{-a/7296}<10^{-19}.       \tag{2}
\]
This calculation permits cancellations in the *total* signed preference and retains all the work and equality contributions.

In each unit interval on the grid beginning at \(t_0\), there are at most \(\varepsilon N\), \(\varepsilon=10^{-18}\), exceptional rings, simultaneously through any polynomial horizon except with probability \(e^{-\Omega(n)}\). Include every probe ring in this count. To see concentration, the indicator uses only the exogenous marks in the selector's private bundles, its own clock and its update mark. These tests have uniformly bounded spatial dependence. The count for a site in one grid interval is bounded by its Poisson(1) count, so its log moment generating function at small \(z>0\) is at most \(10^{-19}z+O(z^2)\) uniformly. Apply exponential Markov in finitely many dependency colors, or Hölder across colors. The single probe adds a Poisson(1) count with vanishing per-site mean. Take a union bound in time. The same high-probability event works at state-dependent times on this trajectory.

## Expansion limits growth after a sparse time

The degree-eight looped Margulis graph has nonconstant adjacency eigenvalues bounded above by \(5\sqrt2\). The centered indicator bounds the edge boundary of a set \(U\) of size at most \(N/2\) below by \((8-5\sqrt2)|U|/2>(2/5)|U|\). Deleting loops preserves all cuts. Let \(H\) contain all selectors of nonloop degree below eight and the probe. There are \(O(\sqrt N)\) such vertices, since a dropped loop requires one of \(2i,2i+1,2j,2j+1\) to vanish modulo the side length. [Formal Margulis graph bound](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html) · [Centered-indicator calculation](full-physical-sampling-at-a-consistent-xor-expander-cut.md)

From a time \(\tau\), take the distinct sites ever active through a later time and list them in order of first activation, with the initially active sites first. Charge initially active sites, members of \(H\), and sites of exceptional first activations as seeds. Every other first activation has at least four *earlier* active neighbors, counting multiplicity, even when ties can always favor one. For every first-visit prefix \(U\) with \(|U|\le N/2\), if at most \(b\) seeds have been charged, the internal edge count satisfies
\[
             4(|U|-b)\ \le\ |E(U)|\
              \le (4-1/5)|U|,\qquad |U|\le20b.                    \tag{3}
\]
The first inequality charges each edge only to its later endpoint. When \(20b<\lfloor N/2\rfloor\), the same bound holds throughout, by the first time that size could be crossed. Vertices already active at \(\tau\) can be treated as one initial set; all prefix extensions thereafter add one vertex.

Every window contained in \(W+13\) grid units has at most \(\varepsilon(W+13)N<\delta N\) exceptions for the range of \(s\) above. Eventually \(|H|\le\delta N\). If \(A(\tau)\le N/20000\), then the entire later union in this window has size at most \(20(1/20000+2\delta)N<N/512\). The previously proved necessity of an active peak above \(N/512\) in the eleven sweeps preceding every pass after time 13 now gives the first part of (1). For an arbitrary passing time, put \(b_0=t_0+\lfloor t-t_0\rfloor\) and use the grid interval \([b_0-W-12,b_0+1]\). [Actual native probability underlying the peak test](native-loss-after-the-private-pin-reversal.md#a-recent-selector-excursion-is-necessary-for-late-passing)

## Small components carry unstable active sites

For each fixed \(s\) there is an exceptional set \(D_s\) of \(O_s(\sqrt N)\) roots. At a root outside \(D_s\), every connected set of at most \(s\) vertices containing the root has a vertex with at most two incident edges to that set and eight nonloop incidences. This statement counts parallel edges. To prove it, write \(L=\sqrt N\). The four positive affine generators have just two linear parts
\[
           A=\begin{pmatrix}1&2\\0&1\end{pmatrix},\qquad
           B=\begin{pmatrix}1&0\\2&1\end{pmatrix}.
\]
Together with inverses there are two affine lifts of each linear direction. For any two words of length at most \(s+1\) with different integer linear parts, coincidence at a root implies a nontrivial integer linear congruence in its two coordinates. For large enough \(L\), one nonzero coefficient bounds its gcd with \(L\) by a constant depending only on the two words. The congruence thus has \(O_s(L)\) solutions, also for composite \(L\). Take the union over the finitely many word pairs. At all other roots there is a well-defined projection of the radius-\((s+1)\) ball to the integer linear part.

The matrices \(A,B\) freely generate their subgroup. Every nonzero power of \(A\) sends \(|y|>|x|\) into \(|x|>|y|\), and every nonzero power of \(B\) sends the second region into the first. Any reduced word either starts and ends in powers of the same generator, or can be conjugated to such a reduced word by a power chosen to avoid cancellation. It then sends one region strictly into the other and cannot be the identity. The linear-part Cayley graph is therefore a four-regular tree. The connected set projects to a finite subtree. Above a leaf, only the two lifts of the inward direction can stay in the set. Above a singleton no generator stays over it. A loop at any of these vertices would identify words with different linear parts inside the root ball. This proves the assertion.

Write \(U(u)\) for the number of active sites facing a strict zero majority. Every active component of size at most \(s\) that meets the complement of \(D_s\) contributes at least one such site. Therefore, pathwise,
\[
                         A(u)\le |D_s|+sU(u)+G_s(u).                \tag{4}
\]

## Disagreement energy and the native event

On the grid window \(I=[b_0-W-12,b_0-12]\) of length \(W\), a correct strict flip decreases the number of disagreeing selector edges by at least two. A contrary flip can add at most eight, and a tie flip leaves the count unchanged. There are at most \(4N\) edges. If \(B_I\) counts exceptional rings, the number \(M_I\) of rings at active sites facing a strict zero majority is at most \(2N+5B_I\). Each such ring either produces a correct strict flip or uses an exception.

The predictable intensity of \(M_I\) is \(U(u-)\). The nonnegative exponential martingale with exponent \(-M_I+(1-e^{-1})\int_I U(u)\,du\) has expectation one. On the simultaneous bound (2), \(M_I\le2.1N\), so \(\int_I U(u)\,du\le4N\) except with probability at most \(e^{-2N/5}\) plus the exception-count error. Apply this argument on all grid windows through the polynomial horizon. It bounds the realized occupation, with no independence assumption on selector labels.

Suppose now that \(\int_I G_s(u)\,du\le\delta WN\). For all sufficiently large \(n\), \(|D_s|\le\delta N\). Averaging (4) on \(I\) gives a time \(\tau\in I\) with \(A(\tau)\le(2\delta+4s/W)N=3\delta N\). From (3) the subsequent active union through \(b_0+1\) then contains at most \(20(3\delta+2\delta)N<N/512\) sites. That contradicts the peak necessary for a native pass at \(t\). Since \(I\subset[t-W-13,t-11]\), this proves the second part of (1). For a larger fixed \(s\), the same proof works whenever the compiled strength makes the concentration rate in (2) small enough that \((W+13)\varepsilon<\delta\).

For the ordinary discrete scan let \(S\) be the number of microscopic sites. At every passing index beyond \((t_0+W+16)S\), up to any polynomial horizon, the preceding \((W+16)S\) updates contain a configuration with more than \(\delta N\) sites in active components larger than \(s\), except with probability \(e^{-\Omega(n)}\). Indeed the proof gives an integral exceeding \(\delta WN\) on the grid subinterval of length \(W\). Every grid interval of length \(W+14\) contains at most \((W+16)S\) rings with the stated confidence by Poisson tails and a union bound. The same upper-tail bound at the fixed initial deadline, and a lower-tail bound at twice the final horizon, transfer the ordering of states. The unconditional cold first-pass probability remains open.

This gives a full-law cost for a restricted proposal. Inspect polynomially many honest cold scans and return a late visited raw word only if every instantaneous component test in its preceding window has \(G_s\le\delta N\). Use the all-zero word when no visit is eligible, and allow any conditional completion. The probability that the returned word passes is at most \(e^{-\Omega(n)}\) by (1) and a union bound. The full physical target on this YES cycle passes with probability at least \(1-0.55^N\). Cauchy–Schwarz on the native pass event gives reverse second moment \(C=\sum_z\pi(z)^2/Q(z)\ge e^{\Omega(n)}\). The same conclusion holds for the sparse-time eligibility test from (1). [Physical target mass](completing-raw-words-on-the-full-spin-reduction.md)

The checker enumerates 17,424 signed vote comparisons, checks the original-strength inequalities with rational bounds, peels all 1,869 vertices of an affine generator ball, and verifies the projection or its collision on 364 modular samples. Across 199,500 selector rings in 500 synthetic traces it checks the pathwise energy and first-visit inequalities. The native probability estimate follows from the clock and concentration arguments above. [Reproducer](../experiments/active_components_before_a_cold_pass.py)
