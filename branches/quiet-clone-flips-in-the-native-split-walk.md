# Quiet clone flips in the native split walk

The native failed-clause walk on the connected re-split paired expander has an exact reversible completion. Keep every original flip rate and supply the missing reverse of each one-way flip at rate \(1/6\). The resulting clone law has Gibbs weights \(2^{-f}\), where \(f\) counts failed printed rows. From the specified passive starting law this completion misses the registered cutoff \(f<\beta k\), \(0<\beta\le1/2\), throughout every polynomial horizon with probability \(1-e^{-\Omega(k)}\). Even adding just the missing reverses that create a descent on a *dummy* cycle gives such an obstruction. These latter moves alone can destroy the native sparse-core passage guarantee. For example, keep all cores zero and start the dummy cycles alternating. [Printed family and passive initialization](active-core-sets-in-the-resplit-paired-expander.md) · [Sparse-core passage under the original rates](passage-after-core-activity-drops-in-the-split-expander.md)

For the original walk, any late pass needs a recent interval on which almost every clone is quiet with both of its cycle neighbors equal to it. At the largest registered threshold and window length three, the necessary weighted average exceeds \(44.93k\) out of \(48k\) clones. A simultaneous bound requires the weighted number of failed work rows to average below \(1.023k\). Both bounds hold over polynomial horizons and apply at times chosen from the observed trajectory. Three late native finite trajectories illustrate the separation from the threshold. The probability of attaining these windows from the passive law on an arbitrary polynomial horizon remains open.

## The mandatory reverse rate

There are \(k\) sites on each shore, \(16k\) proper ternary work rows, and \(n=48k\) clones. Each clone occurs in one work row and the two directed implications on its occurrence cycle. Every failed implication has one failed printed representative for every padding word. In continuous time the three marked literal choices at every failed row have rate \(1/3\) each. A pad choice counts as a printed update and holds the clone word fixed. Write \(a_i(x)\) for the number of failed effective rows incident to clone \(i\) and \(b_i(x)=a_i(x^i)\) after flipping it. Only one incident implication at a time can be false. An incident row false before the flip is true afterward. Consequently
\[
 0\le a_i,b_i\le2,\qquad a_i+b_i\le3,\qquad
 f(x^i)-f(x)=b_i-a_i,\qquad q(x,x^i)=a_i/3 .
\]
On a two-way edge the native rate ratio is \(a_i/b_i=2^{a_i-b_i}\). On a one-way edge with \(a_i>0\) and \(b_i=0\), the unique reverse rate compatible with the unchanged forward rate and the proposed Gibbs weights is \(a_i2^{-a_i}/3=1/6\). This gives a minimal reversible completion on the undirected support of the native graph. This support connects every word to the all-zero satisfying word. At a false work row or implication one can always flip a currently incorrect clone toward that word. An alternative completion adds rate \(1/6\) to *every* quiet clone, defined by \(a_i=0\). Its flip rate is \(2^{a_i}/6\) on every edge and it has the same Gibbs law. The only extra edges in this alternative have \(a_i=b_i=0\).

## An obstruction from just the dummy cycles

Let \(U\) be a union of complete occurrence cycles with \(m\) clones, let \(C\) count its directed \(10\) edges, and let \(I\) count its clones with *both* neighbors opposite. There are \(2C\) unequal edges. Counting their incidences shows that the number of clones with *both* neighbors equal to themselves is \(H=m-4C+I\). A flip of such a clone creates one descent. A flip at an isolated clone removes one. A flip at a clone with one opposite neighbor preserves \(C\).

Suppose that on \(U\) a quiet clone with both neighbors equal to it may flip at rate \(\alpha\), for fixed \(0<\alpha\le1/3\). All original rates remain in force. Each such new flip creates a failed implication and therefore has a native reverse. On \(U\) allow rates between this floor and \(2/3\) at a constant triple, and up to \(2/3\) at an isolated clone. Moves preserving \(C\) do not affect the bound. These conditions hold for the minimal reversible completion with \(\alpha=1/6\). They also hold if one adds only the specified quiet births on \(U\) and leaves the rest of the native generator intact. Since \(I\le2C\),
\[
 {\cal L}C\ \ge\ \alpha H-\tfrac23 I\
 \ge\ \alpha m-(2\alpha+\tfrac43)C .                       \tag{1}
\]
Write \(m=sk\) and \(d_*=\alpha s/(2\alpha+4/3)\). Suppose \(C(0)\ge r k\) except with exponentially small probability, for fixed \(r>h\) with \(h<d_*\). Then the probability of ever going below \(hk\) within any polynomial number of individual moves or any polynomial clock time is \(e^{-\Omega(k)}\). Here and below an exponential upper bound allows probability zero.

Indeed choose \(h<r_0<\min(r,d_*)\). In the band \(hk\le C\le r_0k\), (1) gives upward drift at least \(\eta k\) for fixed \(\eta>0\). The rate of nonzero unit jumps is at most \(32k\) for these proposals. For fixed sufficiently small \(\lambda>0\), the generator of \(e^{-\lambda C}\), divided by its current value, is at most \(-\lambda\eta k+32k(e^\lambda-1-\lambda)<0\). On each excursion from \(\lfloor r_0 k\rfloor\), stopping the positive supermartingale gives probability at most \(e^{-\lambda((r_0-h)k-O(1))}\) of reaching \(hk\) before returning above the band. Union bound over the number of entries. The native row clocks, pad holds and added clocks have a total potential rate \(O(k)\), so a polynomial clock time supplies at most polynomially many opportunities except with exponentially small probability. The same excursion bound counts entries directly over any polynomial update budget.

At the canonical starting word the full cycles have \(17k\) descents, and the six-clone dummy cycles alone have \(3k\). At most \(k/100\) Hamming departures from that word occur under the passive law except with probability at most \(2^{1-9k}\). Each departure changes the descent count on any \(U\) by at most one. For all cycles \(s=48\) and the guaranteed level at \(\alpha=1/6\) is \(d_*=24/5\). For the dummy cycles alone \(s=6\) and \(d_*=3/5\). Thus the full reverse completion tolerates \(4k\) arbitrary post-edits at an adaptively selected iterate, and adding missing quiet births only on dummy cycles tolerates \(\lfloor k/20\rfloor\) such edits. For example take \(h=4.6\) and \(h=0.56\), respectively. At a general floor (1) protects the original cutoff whenever \(\alpha>(4\beta/3)/(s-2\beta)\) and the initial descent density exceeds \(\beta\). At \(\beta=1/2\) this requires only \(\alpha>2/141\) for all cycles or \(\alpha>2/15\) for the dummies.

The score of every extension of the returned clone word is at least its surviving descent count, irrespective of the physical pads or any private conditional draws. Let \(P\) denote the full YES target, and \(Q\) a proposal selecting an iterate from polynomially many of these runs with the indicated edit budget and arbitrary completion. The original target gives the registered raw-pass event \(E\) probability \(1-e^{-\Omega(k)}\), whereas \(Q(E)\le e^{-\Omega(k)}\). Cauchy–Schwarz gives \(\sum P^2/Q\ge P(E)^2/Q(E)\), including the usual infinite value if support is missing. [Native raw-pass mass and physical lift](failed-clause-repair-on-a-paired-bipartite-expander.md#the-actual-passive-start)

## What must precede a pass of the original walk

Return to the unmodified native rates and take all \(n=48k\) clones. Let \(Z\) count quiet clones whose two neighbors equal them, \(D\) the isolated clones in currently failed work rows, and \(w\) the number of failed work rows. For each clone \(i\) let \(u_i\) count its opposite cycle neighbors. The native generator obeys the two exact identities
\[
 \begin{split}
  3{\cal L}C
   &=n-4C-Z-D\\
   &=3w-\sum_{i\text{ in failed work rows}}u_i-I .             \tag{2}
 \end{split}
\]
Among the \(H\) constant triples, exactly \(H-Z\) centers have a failed work row, each giving one birth choice. Each isolated clone has one failed implication, with a second death choice when its work row fails. This gives the first line. For the second, a failed work choice at \(i\) contributes \(1-u_i\), while the native cycle choices remove a descent exactly once per isolated clone. In particular \(D,I\le2C\) and \(\sum_i u_i=4C\), whence
\[
 {\cal L}C\ \ge\ (n-Z)/3-2C,\qquad {\cal L}C\ \ge\ w-2C .    \tag{3}
\]

For a window of length \(W\), write \(\overline{y}=\frac{2}{1-e^{-2W}}\int_{t-W}^t e^{-2(t-s)}y(s)\,ds\). For any fixed \(W,\epsilon>0\), with probability \(1-e^{-\Omega_{W,\epsilon}(k)}\), every native pass at \(t\ge W\) within a polynomial clock horizon satisfies
\[
 \overline Z\ \ge\ n-\frac{6(\beta+\epsilon)k}{1-e^{-2W}},
 \qquad
 \overline w\ \le\frac{2(\beta+\epsilon)k}{1-e^{-2W}} .         \tag{4}
\]
The compensated descent count has unit jumps and predictable quadratic variation at most \(64k\) per clock unit. On each interval of length \(W+2\) starting at an integer, its maximum displacement is smaller than \(\epsilon k/4\) except with exponentially small probability, by the exponential martingale bound for bounded jumps. Union over polynomially many intervals. Integration by parts then bounds the exponentially weighted martingale on every contained window by \(\epsilon k\). Integrating (3) and using \(C(t-W)\ge0,\ C(t)<\beta k\) gives (4), simultaneously even at trajectory-selected times. For a polynomial budget of native updates the time to its last update or an earlier pass is polynomial except with exponentially small probability, since the rate before passing is at least \(\beta k\). At \(W=3,\epsilon=1/100,\beta=1/2\) the bounds are respectively above \(44.93k\) and below \(1.023k\). At the native all-zero word, \(Z=n\) forever. Each missing reverse there would create a descent. The existing passive obstruction through clock time 33 and the sparse-core sufficient condition concern the original trajectory. [Two-shore inlet estimates](both-incoming-sources-in-the-unit-rate-split-walk.md) · [Native sufficient condition](passage-after-core-activity-drops-in-the-split-expander.md)

## Reproduction

Run `python3 -B experiments/check_quiet_clone_flips.py`. Exact enumeration checks 4,608 directed clone edges, all eight possible pairs of forward and reverse multiplicities, and both completions. On three original printed graphs a second calculation sums 72,174 marked choices over 180 words. It verifies (2), the quiet-triple count and the contribution of each forced reverse to the descent drift. Another 1,792 extremal rate checks cover every six-, seven- and eight-cycle word at four noise floors. Native and completed trajectories use the same printed families and canonical initial patterns, with exponentially distributed proposal times. The window integrals use floating point. On the native runs with \(k=8,16,24\) at time 256 the respective pairs \((f,\overline Z/k)\) were \((13,42.383),(23,42.782),(37,42.635)\). The all-quiet completion gave \((91,15.301),(181,15.982),(260,15.578)\). These are finite observations at five specified clock times per trajectory. [Clone generator and window integrator](../experiments/quiet_clone_flips_on_split_cycles.py) · [Exhaustive and printed controls](../experiments/check_quiet_clone_flips.py)
