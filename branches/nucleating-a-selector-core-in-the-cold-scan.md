# Nucleating a selector core in the cold scan

Use the original positive-triple-cycle microscopic scan from zero and the nonloop Margulis multigraph from the three-core theorem. At fixed \(J\ge40\) keep its \(t_0,p,W\), and put \(r=\lfloor\log N/(8\log192)\rfloor\). For an active set \(A\), mark a root \(v\) if there is a connected \(C\subseteq B_r(v)\) containing \(v\) with \(|C|\ge\lfloor r/2\rfloor\) and \(|A\cap C|\ge |C|/4\). Write \(D_r(A)\) for these marked roots. This condition is observable from one selector word.

On every grid window \(I=[t_0+i,t_0+i+W+15]\) up to a polynomial horizon, simultaneously for all \(\tau\le s\) in \(I\), the actual process obeys
\[
 \left|\operatorname{Core}_3(A(s))\setminus D_r(A(\tau))\right|=o(N)
 \tag{1}
\]
except with probability \(\exp[-\Omega(N^{4/5})]\). Thus an extensive three-core cannot nucleate in this time from a state with spatially dispersed activity in the quantified sense of (1), even when a rule inspects the entire trajectory to choose the times. This is a joint statement on the cold law. The prior microscopic estimates use its initial ternary colors. [Vote rates and growing core diameter](tied-selector-updates-and-the-active-three-core.md)

## A local test on the actual activation history

Exclude the \(O(N^{5/8})\) roots where the radius-\((r+1)\) ball can identify two different integral linear parts, and the \(O(8^{r+1})\) roots this close to the probe. At each remaining root every subset of the radius-\(r\) ball is two-degenerate, counting parallel incidences. Project each nonempty connected component to its finite subtree of linear parts. A vertex above a leaf has at most two incidences inward. Iteration gives the edge bound \(2|C|\) on each induced \(C\). No site in this ball has a selector loop.

For a site \(x\) in the ball let \(E_x\) be the occurrence of its exogenous strict-vote exception anywhere in \(I\). Its probability is at most \(q=2\cdot10^{-18}\), by the per-ring bound \(10^{-32}p\) and the length of \(I\). Moreover for any specified \(S\) in the ball,
\[
                      \Pr\bigl(\bigcap_{x\in S}E_x\bigr)\le q^{|S|/2}. \tag{2}
\]
Each selector's clock and binary uniform marks appear only in its own test. Each private pair's clocks, field draws and residual flags appear in the tests of at most two selectors, the endpoints of its equality edge. A work pair belongs to one selector test. Enumerating the possible Boolean settings in the exception test avoids reading the actual values of neighboring selectors. All these input streams are independent from time zero; any stream enters at most two events. Integrate the streams one at a time and apply Cauchy–Schwarz to the one or two functions using that stream. The resulting bound is the product of the square roots of the second moments of the event indicators, proving (2).

In \(B_r(v)\) start a monotone closure with \(A(\tau)\cap B_r(v)\) and every site of \(E\) there. Repeatedly add sites with at least four incidences to the current closure. The activity at every site of \(B_{\lfloor r/2\rfloor}(v)\) through \(s\) is contained in this closure unless there is a time-ordered selector clock path of length at least \(\lfloor r/2\rfloor\) through the ball during \(I\). Indeed the first activation of a site outside the closure after \(\tau\) requires a previously active neighbor outside the closure. A strict-majority exception at that site would have put it in the seed set. Following first activations strictly backward either reaches the geometrical exterior or traces the asserted sequence. With \(\ell=\lfloor r/2\rfloor\), a union bound over starts and walks bounds the path probability by \(O(8^{r/2})[8e(W+15)/\ell]^\ell\). The ordered Poisson points on a prescribed sequence contribute at most \(|I|^\ell/\ell!\). The bound is \(\exp[-\Omega(r\log r)]\) for fixed parameters. This event uses only clocks in the ball and covers all choices of the two times in the window.

If \(v\) is in a three-core at \(s\), its core component must leave \(B_r(v)\), by two-degeneracy. Its path through the inner half-ball then gives a closure component \(C\) containing \(v\) of size at least \(\ell\). Each added nonseed required four earlier incidences in that same component, so its internal edges charge at least \(4(|C|-\#\text{seeds in }C)\). Since \(C\) has at most \(2|C|\) edges, at least half its sites are seeds. If \(v\notin D_r(A(\tau))\), at least \(|C|/4\) of its sites are in \(E\).

There are at most \(32^h\) connected \(h\)-site sets containing a supplied root in a graph of maximum degree eight, by a rooted ordered spanning tree and its edge choices. Summing (2) over at most \(2^h\) subsets per set shows that this exceptional alternative has probability at most
\[
              \sum_{h\ge\ell}(64q^{1/8})^h < (2/5)^\ell/(1-2/5).
\]
Here \(64^8q<(2/5)^8\). The two bad-root tests are local functions of the exogenous inputs from the ball and its incident private bundles. Their expected count including the excluded roots is \(o(N^{999/1000})\). Changing one site's independent clock stream, or one private-pair input stream, changes at most \(O(8^{r+1})\) root indicators. There are \(O(N)\) streams at the fixed strengths. Bounded differences therefore gives at most \(2N^{999/1000}\) such roots except with probability \(\exp[-\Omega(N^{4/5})]\), since \(8^{2r}\le N^{\log8/(4\log192)}\). Union over the polynomially many windows proves (1).

For a late pass set \(b=t_0+\lfloor t-t_0\rfloor\), \(\sigma=b-W-12\). The core occupation theorem supplies an \(s\in[\sigma,b-13]\) with more than \(10^{-6}N\) actual core sites. Thus
\[
 \Pr_0\{\text{some late native pass with }|D_r(A(\sigma))|\le10^{-6}N/2\}
 \le \exp[-\Omega(N^{4/5})].
\]
A proposal restricted only by this one earlier selector-word test, using zero as fallback, has full physical reverse second moment \(\exp[\Omega(N^{4/5})]\) even with polynomial restarts and arbitrary completion. This follows by comparing pass probabilities to the physical target's \(1-0.55^N\) lower bound.

## Cores that actually occur from zero

There is also an unconditional lower bound on core occupation. On the subsequence of selector side lengths \(L=\sqrt N\) divisible by four, use row \(j=L/4\) and write \(h=L/2\). Its two forward horizontal increments are \(h\) and \(h+1\). The two sites \(P_i=\{(i,j),(i+h,j)\}\), \(0\le i<h\), share two parallel nonloop incidences. Between successive \(P_i\) and \(P_{i+1}\) the other horizontal generator gives each site a neighbor in the other pair. Every string of at least two consecutive such pairs has minimum internal degree at least three. In particular there are \(\lfloor L/4\rfloor\) disjoint four-site cores. At most one uses the probe. Infinitely many cycle lengths divisible by three have the required selector sides, since each range \((L-1)^2<2n\le L^2\) eventually contains a multiple of six.

At any nonprobe selector clock, for every microscopic state, a mark in a fixed upper interval of length
\[
                 b_*=[1+(342/341)^{(8J+3)a}]^{-1}
\]
forces one. This follows directly from the maximum number of changed private factors. In each interval \([j-1,j]\), \(j\ge1\) integer, require at least one clock ring at a designated site and that its last binary mark be in that interval of length \(b_*\). Requiring also silence on \([j,j+D]\), for any fixed positive integer \(D\), gives independent certificates across sites of probability \(\theta_D=(1-e^{-1})b_*e^{-D}>0\). Thus on every \([j,j+D]\) through a polynomial horizon the actual three-core contains at least \(c_D\sqrt N\) vertices throughout, except with probability \(\exp[-\Omega_D(\sqrt N)]\). Apply a binomial lower tail to the disjoint four-site groups. This holds at every original strength and permits \(D=W\) when \(J\ge40\).

Larger cores occur as well. Partition the row pairs into disjoint strings of length \(u=\lfloor\log L/(8\log(1/\theta_D))\rfloor\). For large \(L\), \(u\ge2\). Each string is simultaneously certified throughout the hold with probability \(\theta_D^{2u}\ge L^{-1/4}\). Removing the string meeting the probe still leaves order \(L/\log L\) independent chances. With failure at most \(\exp[-\Omega(L^{3/4}/\log L)]\) on each window there is an actual core component with at least \(2u=\Omega_D(\log N)\) sites throughout. A whole row can likewise be forced with probability at least \(\theta_D^L\) on a probe-free such row, using \(j=3L/4\) as the alternate row. These results quantify nucleation without a premise about the prior selector state. The required extensive occupation in (1) and its unconditional probability from zero remain separate questions.
