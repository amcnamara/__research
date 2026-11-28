# Clearing and reseeding matched sites in the native equal-rate split walk

Choose one of the printed \(Q\)-to-\(P\) matchings on the re-split paired expander. From **any** starting word, every matched pair clears all its core bits in every sufficiently long \(O(\log k)\) rolling clock window through a polynomial horizon, with probability tending to one. On a trajectory still missing the fixed native cutoff, a positive density of genuine external head flips must repeatedly restart cells whose cores on **both** shores were empty. The observation permits the exact equal-rate shielding of tails by already occupied heads.

There is a second quantitative requirement. On every sufficiently long interval of \(l\gg k\) registered steps before passing, at least \((4/2193-o(1))l\) steps must be successful \(P\)-to-\(Q\) head flips, with twice as many \(Q\)-to-\(P\) head flips and one and a half times as many \(P\) pin deletions, up to \(o(l)\). These statements hold with high probability through polynomial horizons. The resulting conditions include trajectories from the true passive initial law. They leave open whether passive trajectories maintain sufficient new activity to miss the cutoff throughout every polynomial horizon. [Native walk, sites and loss](active-core-sets-in-the-resplit-paired-expander.md) · [Exact terminal probabilities from the core transcript](native-split-passage-from-the-observed-core-transcript.md)

## Independent attempts to clear a whole matched pair

Use the planted coordinates, the prescribed four matching lanes and the rate-\(1/3\) clock for each of the three choices of an effective row. A failed cycle's pad mark is a registered hold on the clones. Match each \(Q\) site with its receiver in the third printed lane. A matched cell contains 48 clones, including 26 in its four core fibers. Take its 48 directed consistency rows, eight \(P\) pin/guard work rows, and the two work rows of this chosen arc. These 58 rows each have a negative literal. Their only satisfying words set both sites' cores and both guards to zero, with the dummy fiber constant. Indeed the consistency rows force constant fibers, the six guard rows force the two guards to zero, and the two pin rows then force both \(P\) cores to zero. The two chosen outgoing rows force both \(Q\) cores to zero.

There are exactly 75 positive-literal marks on clones in each cell, one per clone on its incoming consistency row and 27 from work. Suppress those marks in a two-unit interval. Every actual change of one of the cell's bits must now be a deletion of a one, including any updates driven by neighboring cells. For the 58 internal rows designate one negative mark per row. Give their clocks a fresh predictable permutation whenever the state changes, assigning a fixed rank-one clock to a currently false internal row if one exists. At every state this is a permutation of equally rated choices, so it has the exact native transition intensities. The rank-one streams have rate \(1/3\) and are independent across cells and independent of every positive-literal stream. Other cells' bits do not occur in the chosen internal rows.

Each such ring deletes a one unless the internal formula already passes perfectly. Once the cell reaches that state, the suppression preserves it. The only ones that can then remain are a coherent dummy fiber, and its rows have no external variables. Forty-eight rank-one rings suffice from every word. Thus each cell gets an independent state-uniform reset certificate in every disjoint two-unit block, with probability at least
\[
      p=e^{-50}\Pr\{\mathrm{Pois}(2/3)\ge48\}
       \ge e^{-152/3}(2/3)^{48}/48!>2^{-307}.                                \tag{1}
\]
The last rational check uses \(e^{152/3}<(11/4)^{51}<2^{75}\). Although two cells may share a work row, distinct marked literal choices are independent clocks. Each suppressed clock is owned by the cell containing its flipped clone. This gives independence of the certificate events on the driving streams even while the native states of adjacent cells interact.

For any given cell, the probability of no certificate in \(m\) consecutive blocks is at most \((1-p)^m\). Union over the \(k\) cells and all starting blocks up to \(k^d\). For any fixed \(d\) and \(D\) one can take \(m\ge(d+D+2)\log(k)/p\) to bound the failure probability by \(k^{-D}\). Rounding the endpoints outward by at most two blocks gives the rolling-window conclusion. The constant in (1) is a uniform lower bound and can be much smaller than a typical clearing probability.

## A polynomial-in-tolerance sparse passage condition

We first improve the time scale for the \(P\) guards from arbitrary hidden words while the cores at that site stay zero. Run one such zero-core block using its native local clocks. Let \(h\) be the number of ones on its two guard fibers, with \(0\le h\le16\). At guard-changing steps \(h\) moves by one. Its upward conditional probability is at most \(1/2\). The two choices of a guard descent move in opposite directions. A false auxiliary work row has either one positive and one negative guard literal, or two negative guard literals. Between changes of \(h\) the dummy can move, which preserves this bias at the time of the next guard choice.

When either guard is mixed, one guard descent alone gives rate \(2/3\) for a guard change until it happens. If both guards are coherent and \(h>0\), the two work rows for their unique forbidden guard corner have opposite dummy literals in consecutive positions, first positive and then negative. Both can be satisfied only when these two dummy bits read \(10\). Its own descent then takes them out of \(10\) at rate \(2/3\). Outside \(10\) the guard-changing rate is at least \(2/3\) and the rate of entering \(10\) is at most \(2/3\). For the latter, \(01\) needs two flips. At either \(00\) or \(11\), only one particular endpoint can give \(10\), by at most one cycle choice and one dummy work choice. The expected wait for a guard change is consequently at most \(9/2\) from \(10\) and at most 3 from its complement. These are the two holding-time inequalities for exit rate \(2/3\) from \(10\), and equal worst-case return and kill rates \(2/3\) outside it. They also follow from the generator applied to the two respective upper bounds.

The potential \(h(32-h)\) loses at least one in conditional expectation at every guard-changing step until zero, by the unbiased second difference and the downward bias. The expected number of changes is at most 256. Additional delay beyond the general \(3/2\) bound for a mixed guard can occur only at levels 8 and 16. The expected number of visits to either level before zero is at most 16. From a visit to 8 the probability of a downward step and then hitting zero before returning to 8 is at least \((1/2)(1/8)\), by the stopped supermartingale \(h\) between zero and 8. From 16 the downward step is forced and the analogous probability is at least \(1/16\). A geometric bound applies at every return. Once \(h=0\), only the dummy can be mixed. Its one-count is an unbiased nearest-neighbor walk to \(0\) or 6 at total operative rate at least \(2/3\). The extra expected time is at most \((3/2)\max_d d(6-d)=27/2\). Thus the mean continuous time to clear the local loss is bounded from every word by
\[
                      (3/2)256+3(16+16)+27/2=987/2.
\]
The strong Markov property gives probability at most \(2^{-m}\) of remaining uncleared after \(987m\) time units.

Now take the full native walk from any stopping state and write
\[
   T_\beta=987\lceil\log_2(200/\beta)\rceil,\qquad
   \delta_\beta=(\beta/400)\exp(-8T_\beta/3).
\]
If the total number of initially active **sites**, counting the two shores separately, is at most \(\delta_\beta k\), then \(f(T_\beta)<\beta k\) with probability \(1-e^{-\Omega_\beta(k)}\). The site process may reactivate and interact normally throughout. In particular \(\delta_\beta\) is bounded below by a fixed power of \(\beta\) times an absolute constant, and \(T_\beta=O(\log(1/\beta))\). This strengthens the previous sufficient initial density of order \(\beta\,2^{-O(1/\beta)}\). [Earlier sparse-core passage and native potential](passage-after-core-activity-drops-in-the-split-expander.md)

To prove the assertion, mark every initially active site and every site that first becomes active by \(T_\beta\). Each new site needs an arc head choice from a marked tail, whose four outgoing work rows offer at most eight such clocks. The count is dominated by a Yule process of per-capita rate \(8/3\). From \(h\) initial lineages, its probability of reaching \(m\) by \(T\) equals \(\Pr\{\mathrm{Bin}(m-1,e^{-8T/3})<h\}\) for \(m>h>0\), by summing independent geometric family sizes. With \(m=\lceil\beta k/100\rceil\), the binomial lower tail is \(e^{-\Omega_\beta(k)}\) under the displayed density condition. Zero initial lineages never give a core activation.

Independently across \(P\) sites, run shadow guard blocks with both cores set to zero, sharing each site's own original marked clocks. Conditional on the complete initial word their uncleared probabilities at the deadline are at most \(\beta/200\). More than \(\beta k/100\) uncleared shadows therefore has exponentially small probability. On every never-marked \(P\) site the shadow and the true hidden state agree. Charge core descents and failed outgoing arcs to their active tail sites, at most six descents and four arcs per marked site. Local \(P\) work and auxiliary descents cost at most \(8+11=19\) there. An unmarked site costs at most 17 if its shadow has yet to clear and costs zero otherwise. With \(M\) marked sites and \(B\) uncleared shadows this gives \(f\le29M+17B\). Both counts are below \(\beta k/100\) up to integer rounding with the indicated probability. Their mutual independence is unnecessary. This actual clock window uses \(O_\beta(k)\) registered steps with exponentially high probability, since all proposal clocks together have rate \(64k\).

## How much true traffic a surviving trajectory needs

Let \(H_j\) be the number of matched cells with any active core at the start of the \(j\)th two-unit block. At every block with \(H_j\ge\alpha k\), at least \(p\alpha k/2\) of those cells complete a transition back to zero cores before the block ends, except with probability at most \(\exp(-p\alpha k/8)\). This is the conditional binomial lower tail from (1). A union bound makes it simultaneous for every block through any polynomial horizon.

Write \(B\) and \(D\) for the numbers of full-cell activations and extinctions on a sequence of \(m\) blocks. The identity \(B-D=H_{\rm end}-H_{\rm start}\) is pathwise. A transition from a completely core-empty matched cell to a nonempty one needs a successful work head from **outside** the pair. Internal arcs, pins and all consistency moves cannot create its first one. If every \(H_j\ge\alpha k\) and \(m\ge4/(p\alpha)\), it follows that
\[
                         B\ge(p\alpha/4)km .
\]
Take \(\alpha=\delta_\beta/2\). If any \(H_j<\alpha k\), its at most \(2H_j\) active sites satisfy the sparse criterion, which gives native passage within the next \(T_\beta\) time units with exponential confidence. Applying this conditionally at every block start shows that every such long window with no pass through its end plus \(T_\beta\) requires the stated linear number of actual external reactivations. This concerns newly occupied cells and permits arbitrary correlations between the receiving heads and their tail.

The step-indexed traffic constraint has larger constants and counts all successful head choices. Let \(A,U,C\) denote, on a window of \(l\) registered steps, the respective numbers of \(P\)-to-\(Q\) head flips, \(Q\)-to-\(P\) head flips and first-pin core deletions. Use the published occurrence charge \(H\) with its parameter \(\epsilon=1\). It lies in \([0,14525k]\). At every failed row except \(P\)-to-\(Q\) work its conditional mean increment is at most \(-1\). At such work it is at most \(729/2\), and a head is chosen with probability \(2/3\). These are per-literal calculations and hold for the actual equal-rate selection. [Original charge and literal bounds](site-dependent-failed-row-rates-on-the-split-expander.md#an-explicit-charge-on-occurrence-counts)

Consequently \(H_l-H_0+l-(2193/4)A\) is a supermartingale up to passing, with bounded increments independent of \(k\). If the window remains nonpassing, then except with probability \(e^{-\Omega(\epsilon^2 l)}\),
\[
                  (2193/4)A\ge (1-\epsilon)l-14525k.                          \tag{2}
\]
There are two further native martingales. If \(\Delta S_P,\Delta S_Q\) are the net changes in core one-counts on each shore, they are
\[
                   \Delta S_Q-A+U/2,\qquad
                   \Delta S_P-U+A/2+C .
\]
A \(Q\)-to-\(P\) tail deletion contributes \(-1\) to the first expression and either head contributes \(1/2\). A \(P\)-to-\(Q\) row gives zero there on every mark. The second expression exchanges these roles and exactly cancels a \(P\) pin core deletion. Cycle choices have mean zero and each increment has absolute value at most one. Since the two shores contain \(12k\) and \(14k\) core bits, respectively, this yields
\[
              |U-2A|\le24k+2\epsilon l,\qquad
              |C-3A/2|\le38k+3\epsilon l
\]
with the same form of exponential tails. Union over all integer start and end indices through a polynomial budget gives the long-window fractions in the introduction for \(l/k\to\infty\), taking \(\epsilon=o(1)\) slowly. No alternate row weighting is used. These necessary flows and the empty-cell count price different events.

## Finite tests

The cell checker verifies the two local satisfying words over 3,456 coherent configurations and executes 41,485 literal deletions from 1,728 mixed words to local satisfaction. The 75 positive and 58 internal marks are reconstructed at every printed cell. The guard filter exhausts the 192 coherent-corner and dummy-clock cases, and the feedback charge passes 252 count cases and six native mark types.

Ten unmodified native simulations started at the canonical physical-zero clone word through clock time 1,800. At \(k=128\) the two seeds reached minimum native losses 196 and 194 and minimum active matched-cell counts 125 and 124. They recorded respectively 165 and 143 reactivations of a wholly empty cell. Their triples \((A,U,C)\) were \((2667,4883,3469)\) and \((2679,5474,3342)\). One of the two \(k=8\) paths had no matched-cell extinction in that finite window. These are finite canonical-start observations. Bound (1), the sparse criterion and the flow identities apply uniformly to all starting words. Neither the observations nor the necessary traffic rates settle the growing passive-start first-passage probability. [Native renewal simulation and exact controls](../experiments/check_matched_cell_renewals_in_the_split_walk.py) · [Guard and literal block tests](../experiments/check_split_core_passage_transcript.py)

    python3 -B experiments/check_matched_cell_renewals_in_the_split_walk.py
    python3 -B experiments/check_split_core_passage_transcript.py
