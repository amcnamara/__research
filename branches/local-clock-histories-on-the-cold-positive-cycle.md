# Local clock histories determine the native loss on growing windows

Consider the positive consecutive-triple cycle with one rate-one clock per microscopic site. Use the consecutive-run layout. The repetitions of each printed work row form one run, and all repetitions of each direction of one selector-edge implication form one run. The runs may appear in any cyclic order. Let \(\xi\) be any starting microscopic word, \(f_t\) the native loss, and \(m_\xi(t)=\mathbb E_\xi f_t/n\). Uniformly in the original strengths \(a,J,K\), at all sufficiently large \(n\) and \(0<\epsilon\le1\),
\[
 \Pr_\xi\{|f_t/n-m_\xi(t)|\ge\epsilon\}
       \le4\exp[-\epsilon^2 n e^{-38t}/8300].                         \tag{1}
\]
In particular, for fixed \(\epsilon,\beta>0\) with \(\beta<1\), the actual loss fraction follows this deterministic curve to within \(\epsilon\) throughout \(0\le t\le(1-\beta)\log n/38\), except with probability \(\exp[-\Omega_{\epsilon,\beta}(n^\beta)]\). This includes the actual zero start, arbitrary choices of a time after seeing the whole path, and polynomially many windows begun at stopping times. The curve in a restarted window uses its observed starting word.

Each \(m_\xi(t)\) is an average of locally computable triple probabilities. At any fixed time, accuracy and original strengths, there is a deterministic additive approximation from bounded neighborhoods on the printed layout. A backwards clock calculation also gives the exact three-bit output from a sampled record. These statements retain the updates on the private ternary sites. Equation (1) gives a two-sided native passing test with a fixed threshold margin. The refreshed-vote bound supplies explicit negative outcomes for the zero-start curve. Its value at general late times remains to be determined. [Microscopic model](interior-selector-marginal.md) · [Evaluated cold deadlines](native-loss-from-early-selector-votes.md)

## Where one update can be felt

Group each run of private edges with the following \(K\)-edge spacers through the last trit before the next run's left endpoint. Call the resulting interval a room. Its two boundary trits and its at most three distinct controlling Boolean sites are its ports. All Boolean sites are ports. Conditional on their entire time histories and the two boundary-trit histories, the room interior can be replayed from its own initial colors, clock times and marks. A connector between two rooms uses only their adjacent boundary trits and has constant Boolean control. A syntactic tautology on such a connector has the same conditional kernel.

Make every room's ports a clique and join adjacent boundary trits of neighboring rooms. In this graph a Boolean port has at most eleven distinct Boolean neighbors. A selector sees at most eight other selectors, one reward, and at most two other bits in its work clause. A raw site sees its pin and at most two other bits per source occurrence. A gate sees at most four Boolean neighbors and a reward sees only its selector. A Boolean belongs to at most 22 rooms, allowing sixteen implication directions, five work rows and the one probe. Thus it sees at most 44 boundary trits. A boundary trit sees at most three Booleans and two other boundary trits. On \(N=\lceil\sqrt{2n}\rceil^2\le3n\) selectors there are at most \(6n+9N+1\le34n\) rooms, and at most \(2n+2N+68n\le76n\) ports.

Give Boolean ports weight 11 and boundary ports weight 2. For the port adjacency matrix \(D\) and this vector \(w\),
\[
             Dw\le19w,
\]
since \(11\cdot11+44\cdot2=209\) and \(3\cdot11+2\cdot2=37\). In particular the number of length-\(h\) walks from \(u\) ending at a raw port is at most \(19^h w_u/11\).

Couple two replays using the same interior clock tapes and port clocks and marks after time \(s\). If one port history at \(u\) is perturbed at \(s\), any other port's first differing value needs a clock ring there and a previously differing neighboring port history. Indeed, before that ring every incident room having identical port histories has identical internal colors. A difference can persist inside a room even if its port values later agree, which is why this argument follows the entire histories. Tracing first differences gives a chronological walk from \(u\). A specified sequence of \(h\) rings at given port names has expected number of strictly time-ordered realizations \((t-s)^h/h!\). This follows by integration on the time simplex, also for repeated names using distinct rings of their Poisson processes. Therefore the expected number of affected raw values is at most \(e^{19(t-s)}w_u/11\). Each changed raw value changes at most three native clauses. This bound holds with every room's internal clock tape fixed in advance.

## Concentration with all original private copies

First reveal the independent tapes of all room interiors, keeping every port clock and mark random. Replacing one room's tape can introduce discrepancies via its at most five ports. Declare all of them sources at time zero and apply the chronological walk bound with both replays using the same port marks. The conditional expected terminal \(f_t\) changes by at most \(3(3+4/11)e^{19t}<11e^{19t}\). Bounded differences for these independent tapes gives a two-sided tail at \(\epsilon n/2\) at most
\[
       2\exp[-\epsilon^2 n/(8228 e^{38t})].
\]

With the tapes fixed, reveal the marked port clocks chronologically. At time \(s\) let the martingale be the conditional expected terminal \(f_t\). Adding one port ring with a specified mark to the past changes the conditional expectation by at most \(3e^{19(t-s)}\), using the same future clocks on both histories. This bounds a martingale jump relative to its value just before the ring. More explicitly, the marked Poisson martingale has integrand equal to the difference between the two conditional values with and without the added ring. Between rings the conditional value has compensating drift, obtained by averaging the possible next rings at their unit rates. Hence each jump has absolute bound \(c=3e^{19t}\) and its predictable squared variation is at most
\[
       V=76n\int_0^t 9e^{38(t-s)}\,ds\le18n e^{38t}.
\]
The two-sided tail at height \(x\) is at most \(2\exp[-x^2/(2(V+cx/3))]\). Compensating the exponential of the marked jumps uses \(e^y-1-y\le y^2/[2(1-|y|/3)]\) for \(|y|<3\). Apply exponential Markov with parameter \(x/(V+cx/3)\) to each sign. At \(x=\epsilon n/2\), this gives \(2\exp[-\epsilon^2 n/(148e^{38t})]\). Combining the two conditional estimates proves (1).

For a uniform-in-time estimate use a grid of mesh \(\epsilon/24\). The mean curve is 3-Lipschitz because only \(n\) rate-one raw clocks can change the score, by at most three each. With exponentially high probability every full grid interval sees at most twice its mean number of raw rings, bounding the score change by \(6(\epsilon/24)n\). Apply (1) on the grid with slack \(\epsilon/2\) and include the final endpoint. The same estimates hold after a stopping time conditional on the whole past by independent fresh increments. A union bound covers polynomially many such windows. In the discrete scan at index \(k\), conditioning the count at \(t=k/S\) to equal \(k\) costs at most \(O(\sqrt{k+1})\), by the Poisson mode bound. Taking all the indices of polynomially many discrete windows preserves the stated stretched-exponential confidence at the original fixed strengths.

## Evaluating the curve from the starting state

For a native triple fix all ports at graph distance \(r\) from its three raw sites to their starting values. Keep the full interiors of every room incident to an unfrozen port inside this boundary. The true and finite replays disagree on the triple only if a chronological path reaches a frozen history, requiring at least \(r\) rings on the path toward the roots. The probability is at most
\[
                   \frac{33}{2}\frac{(19t)^r}{r!}.                   \tag{2}
\]
Here the count of all walks uses \(w_v\ge2\) at the far endpoint. The estimate permits arbitrary actual histories beyond the boundary and bounds the unconditional error over the port clocks. For example \(r\ge 38e\,t+\log_2(17/\eta)\) makes it at most \(\eta\).

In this finite region let \(b\) count the unfrozen sites and \(P\) be their uniform single-site transition matrix with the prescribed boundary values. Its entries are rational. The local probability is the corresponding coordinate of
\[
           e^{-bt}\sum_{\ell\ge0}\frac{(bt)^\ell}{\ell!}\,P^\ell
             {\bf1}_{\{\text{all three raw sites zero}\}}.
\]
Truncating with the Poisson tail gives certified upper and lower bounds at computable times. Averaging over triples and adding (2) encloses \(m_\xi(t)\). For fixed \(t,\eta,a,J,K\) the finite problem size per root is bounded independently of \(n\). A full census takes linear many such evaluations, or uniformly sampled roots estimate the average to a fixed accuracy with a sample size independent of \(n\). The deterministic finite matrix can itself be very large.

There is also exact sampling without a chosen radius. Request the earlier port-clock histories of the three roots. For a required port ring request all strictly earlier rings of that port and its neighbors. Request its incident room interiors through the time of the ring. Replay the selected events in time order. Every input to each requested conditional is now present. In a sampled clock record, length-\(\ell\) chains of required port rings have expected total at most \((33/2)20^{\ell-1}t^\ell/\ell!\), since adding the self-loop raises the weighted degree to 20. Thus only \(O(e^{20t})\) port events are requested in expectation, independently of the private repetitions and spacers. Replaying a requested room uses its actual internal clocks and has a cost depending on its size. [Port-history implementation and literal trajectory checks](../experiments/cold_native_port_histories.py)

For any of the indicated windows, if the minimum predicted loss fraction exceeds \(\gamma/2+\epsilon\), the probability of a native hit in that window has the preceding upper tail. If the minimum is below \(\gamma/2-\epsilon\), the same tail bounds the probability of missing the pass. Both comparisons are conditional on the actual starting configuration of the window. Rounded approximations to the curve can be used with their certified error added to the margin. The chance that a later cold trajectory enters a state meeting the second comparison is a further dynamical question.
