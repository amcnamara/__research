# Tied selector updates and the active three-core

Take the fully microscopic random scan from zero on the positive consecutive-triple cycle, with \(n\) original clauses, \(N=\lceil\sqrt{2n}\rceil^2\) selectors, and fixed original compiler parameters with \(J\ge40\). Use rate-one independent clocks, \(0<\gamma\le1/2\), and \(t_0=\log 1000\). The active three-core is the maximal induced subgraph of the current active selectors of minimum internal degree at least three. Count parallel incidences and discard loops. Let \(K_3(u)\) denote its number of vertices. Define the fixed constants
\[
 d=342/341,\quad p=\tfrac12 d^{-\lceil 13aJ/100\rceil},
 \qquad W=\lceil10^{14}/p\rceil .
\]
At every original native pass \(f(X_t)<\gamma n/2\) with \(t\ge t_0+W+14\) inside any fixed polynomial horizon, set \(b=t_0+\lfloor t-t_0\rfloor\). Except on an event of probability \(e^{-\Omega(n)}\), all such passes satisfy
\[
 \sum_{j=b-W-12}^{b-13}K_3(j)>10^{-6}WN . \tag{1}
\]
The sum has \(W\) terms at unit spacing. All but \(o(N)\) vertices of every instantaneous three-core belong to core components of ambient selector-graph diameter greater than \(\lfloor\log N/(8\log192)\rfloor\). Thus (1) tests sustained occupation of a subgraph that supports three internal incidences at *every* retained vertex. The earlier bound tested active connected components larger than a fixed constant. The new window is large and independent of \(n\) at the stated fixed strengths. [Earlier component and native-pass bounds](active-components-before-a-late-cold-pass.md) · [Cold microscopic model](cold-joint-scan-on-the-positive-triple-cycle.md)

## Two rates for the actual microscopic update

At a regular nonprobe selector, compare the two labels at one of its clock times \(u\ge t_0\). Use the independent upper and lower envelopes on the changed private pair exponents. These are functions of the exogenous endpoint clocks, field marks and draws, and enclose the actual energy for every local Boolean word. In odds base \(d\), the signed independent-field mean for one row has magnitude in \([33/250,2/15]\), with truth favored. Either one-sided envelope costs at most \(7/500\) per changed copy in mean. There are at most \(a(8J+3)\) changed controls. At a strict vote the difference in the numbers favoring and opposing the majority is at least \(a(2J-2)\). At a tied vote the absolute difference is at most \(2a\). These counts include the reward and the source pin or clausal gate at the center. [Envelope construction and printed vote counts](active-components-before-a-late-cold-pass.md#the-total-microscopic-vote-at-a-selector)

Write \(c=\log d\). For the lower envelope \(Y\) toward a strict majority the Hoeffding exponential-moment inequality gives
\[
 \mathbb E e^{-cY}\le
 \exp\!\left[-caJ\left\{\tfrac{33}{250}(2-2/J)
       -\tfrac7{500}(8+3/J)-\tfrac c2(8+3/J)\right\}\right].
\]
The bracket exceeds \(331/2500\) at \(J\ge40\), using \(1/342<c<1/341\). The wrong-update probability is at most \(e^{-cY}\) even when \(Y<0\). Take the union of the one-sided uniform-mark intervals for all possible local settings, at most \(2^{16}\) including directions. This is an exogenous sufficient exception test for **any** actual update against a strict majority.

For a tie consider the upper envelope on the log odds toward one, in base \(d\). Its mean is at most \(aJ[4/(15J)+(7/500)(8+3/J)]\). Its probability of exceeding \(13aJ/100\) is at most \(e^{-aJ/155000}\), since the squared margin divided by \(2(8+3/J)\) exceeds \(1/155000\) already at \(J=40\). Give zero the lower interval in every heat-bath uniform mark. Outside this envelope failure the event that the independent mark lies below \(p\) forces the actual tied label to zero. For a failed tie certificate count **both** the envelope exception and the mark below \(p\). Their independence before taking the union over all local words saves a factor of \(p\).

Per clock, the strict exception and the failed tie certificate each have probability below \(10^{-32}p\). Indeed their ratios to \(p\) are at most \(2^{17}d\,e^{-c(331/2500-13/100)aJ}\) and \(2^{16}e^{-aJ/155000}\). Use \(a>338000\) and \(J\ge40\). This comparison permits a tied flip to be very unlikely. A held microscopic tie can strongly favor its incumbent, as occurs on the actual scan. [Held-tie control](held-selector-ties-after-the-cold-reversal.md)

Except with probability \(e^{-\Omega(n)}\), simultaneously on every unit grid interval through the polynomial horizon there are at most \(10^{-30}pN\) strict exceptions and at most \(10^{-30}pN\) failed tie certificates. For either count include every ring at the probe and at the \(O(\sqrt N)\) vertices of nonloop degree below eight. At each remaining center the counting variable is bounded by its unit Poisson clock count. Its mean is bounded by integrating the fixed-time exogenous tests against that independent clock. Tests have bounded spatial dependence at fixed compiler parameters. Color their dependency graph and apply the exponential moment bound near zero to the independent counts in each color, or use Hölder across colors. The anomalous vertices have a total Poisson count of mean \(O(\sqrt N)\). A time union bound gives the stated probability uniformly for large \(n\). Every constant in this probability may depend on the strengths.

## Paying for adjacent tied sites

At the start of a unit grid interval write \(U_j\) for the number of active regular nonprobe sites facing a strict zero majority and \(E_j\) for the number of edges between two active regular nonprobe tied sites. Select a disjoint collection of candidate moves from those \(U_j+E_j\) objects. A vertex candidate uses its closed neighborhood. An edge candidate uses the closed neighborhoods of its endpoints, at most sixteen sites. Any selector belongs to at most nine vertex and \(9\cdot8\) edge candidates. Greedy packing therefore retains at least \((U_j+E_j)/2048\) candidates with disjoint sets of selector clocks.

For a vertex candidate, keep its neighbors silent during the first \(1/8\) unit and prescribe exactly one center ring in its second half. For an edge candidate, prescribe one ring at its smaller endpoint in the first half, one ring at the other endpoint in the second half and no other rings in its two closed neighborhoods during that \(1/8\) unit. Require the first endpoint's uniform mark below \(p\). Conditional on the starting state, these clock and mark schedules are independent over the packing. Each has probability at least \(p\,e^{-2}/256>p/2048\). The private colors and work bits remain free to evolve.

Each scheduled vertex supplies a strict cut-decreasing flip unless there is a strict exception. Each scheduled edge first changes its active tied endpoint to zero unless there is a failed tie certificate. The other endpoint, still active, now faces a strict zero majority. Its update decreases the cut unless there is a strict exception. The candidates selected at a given time use disjoint charged rings. Conditional Hoeffding concentration gives at least
\[
 p(U_j+E_j)/2^{22} -10^{-15}pN
\]
scheduled candidates at every grid time, except with probability \(e^{-\Omega(n)}\) over the polynomial horizon. The bound also covers small packing sizes where its right side is negative.

Each correct strict flip reduces the disagreement cut by at least two, each contrary flip can add at most eight and each tied flip leaves the cut fixed. The cut starts any window at most \(4N\). If \(B\) counts strict exceptions there, it can pay for at most \(2N+4B\) strict cut-decreasing flips. Charging failed schedules to the two exception counts gives, on any \(W\) consecutive late grid times,
\[
 \frac1{WN}\sum_j(U_j+E_j)
 \le 2^{22}\left[\frac{2}{Wp}+2\cdot10^{-15}\right]<10^{-7}. \tag{2}
\]
The exceptional count is taken over the full window so that the energy argument includes every intervening update. This reasoning compares transition probabilities of the actual microscopic process at ties.

## Core size and the native event

For any active set \(A\), iteratively peel sites of internal nonloop degree at most two. Each removed site charges at most two edges; the remaining core charges at most four edges per remaining vertex. Thus \(2|E(A)|\le4|A|+4K_3\). Among active sites let \(U',T',F'\) count internal degrees at most three, exactly four and at least five. The degree sum gives \(F'\le4U'+4K_3\). Charging the four incidences at every \(T'\) site gives \(4T'\le8(U'+F')+2E_{44}\), where \(E_{44}\) counts edges between degree-four active sites. The exceptional degree and probe set has size \(O(\sqrt N)\). Therefore at every grid state
\[
 |A|\le15U_j+12K_3(j)+E_j/2+O(\sqrt N). \tag{3}
\]

If (1) fails in a given window, (2) and (3) give a grid time \(j\) there with \(|A(j)|<N/40000\) for all sufficiently large \(n\). Up to \(b+1\) at most \(10^{-30}p(W+13)N<10^{-14}N\) strict exceptions occur after \(j\). Charge the initial active set, all exceptional vertices, and exceptional first activations as seeds. Every other first activation has at least four earlier neighbors in the ever-active set, including a flip at a tie. The Margulis cut bound implies that every prefix of size at most \(N/2\) has at most \(20\) times the total seeds, by the internal edge count. Thus the whole ever-active set through \(b+1\) has size less than \(N/512\). A late native pass requires a selector peak above \(N/512\) in its preceding eleven time units except with probability \(e^{-\Omega(n)}\). This proves (1), also for a passing time selected after inspecting the trajectory. In addition, at least \((10^{-6}/2)W\) of the grid times have \(K_3(j)>(10^{-6}/2)N\), since the core size is at most \(N\). [First-activation and peak bounds](active-components-before-a-late-cold-pass.md#expansion-limits-growth-after-a-sparse-time)

For the spatial claim put \(L=\sqrt N\) and \(r=\lfloor\log N/(8\log192)\rfloor\). The linear parts of the eight affine selector steps have row-sum norm at most three. Two words of length at most \(r+1\) with different integral linear parts can coincide at a torus root only on a linear congruence with some nonzero coefficient of absolute value at most \(2\cdot3^{r+1}\). For large \(N\) this is below \(L\). The congruence has at most \(2\cdot3^{r+1}L\) roots, by fixing the other coordinate and bounding the gcd. There are \(O(8^{2r})\) pairs of words. Outside a deterministic set of \(O(192^r L)=O(N^{5/8})\) roots, the radius-\((r+1)\) ball therefore projects consistently to the free Cayley tree of the two linear shears. Each direction there has at most two incident lifts. A finite component contained inside the root's radius-\(r\) ball has a projected leaf, at which some actual vertex has at most two internal incidences. A three-core component of ambient diameter at most \(r\) cannot contain such a good root. This proves the claimed \(o(N)\) bound simultaneously at every time. [Integral projection and free-shear argument](active-components-before-a-late-cold-pass.md#small-components-carry-unstable-active-sites)

In the discrete uniform site scan, let \(S\) count all microscopic sites. At every passing index after \((t_0+W+16)S\) through a polynomial horizon, its preceding \((W+16)S\) updates include a state with more than \(10^{-6}N/2\) core sites in components of the stated growing diameter, except with probability \(e^{-\Omega(n)}\). The total clock process has rate \(S\). Poisson concentration at the initial deadline and in all grid intervals of length \(W+14\) transfers the ordered-state statement with the indicated slack. For any proposal that returns only late inspected words for which no such core state occurred during that lookback, with zero as fallback and arbitrary microscopic completion, the pass probability is \(e^{-\Omega(n)}\). A polynomial number of honest runs preserves the bound. The full physical target passes with probability at least \(1-0.55^N\), so its reverse importance moment is \(e^{\Omega(n)}\) by Cauchy–Schwarz. Equation (1) gives a necessary history for a pass. The unconditional probability that the trajectory from zero reaches and maintains these cores through the sign reversal remains open.

A one-word spatial test traces nucleation to the selector labels present before the large cores form. Quarter-rows also supply an unconditional subextensive occupation bound on the actual cold process. [Nucleation proof and original-graph controls](nucleating-a-selector-core-in-the-cold-scan.md)
