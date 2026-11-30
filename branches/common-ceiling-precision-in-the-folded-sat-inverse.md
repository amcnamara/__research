# Common-ceiling precision in the folded SAT inverse

The complete numbered SAT printer can use the original nominal relative precision when it rounds each proper inner weight by a common upward ceiling. At noise scale \(\delta=2^{-25}\) and every fixed repetition \(u\ge4\), any subsequent legal balancing trim satisfies the Fourier recovery criterion. The conclusion applies to the connected proper five-occurrence, pair-linear sources with one old clause per unsigned triple in the signed inverse. On an accepted numbered layout the inverse recovers the old local labels. A satisfying recovered old word lifts to perfect words on both native printers. The original algorithm for finding an old word applies on its stated classes. [Signed inverse and literal word construction](reading-signed-sat-domains-after-entire-folded-tokens-are-erased.md)

## Atom counts before balancing

Use the published prescription \(m_i=\lceil M p_i\rceil\) for each positive proper inner mass in its common units, with \(M\ge1/(\rho p_{\min})\) and \(0<\rho\le1\). Here \(p_{\min}\) is the smallest positive atom in the table being rounded, or a lower bound on that minimum. The original construction permits a single multiplier for all the finitely many inner table types. It also permits choosing rational weights in relative intervals. The following count uses the absolute error of one ceiling unit on the original probabilities. A rational perturbation followed by a ceiling on the perturbed probabilities would require charging that perturbation separately. Outer choices are enumerated with their uniform multiplicities. [Positive integer weights and the common multiplier](almost-odd-honest-words-and-interpolation-on-the-balanced-shore.md) · [Literal folding and outer choices](independent-soundness-audit-of-the-balanced-pivot-reduction.md)

Fix the right scope \(W\), its designated variables \(U\) and one signed nonconstant left table \(f\). Write \(w\) for the pre-deletion mass of this event in the units of the table. The satisfying chart on \(W\) has \(d=7^u\) labels. At a noise rate \(0<e\le\delta\), the first right mask is uniform. The second flips every forced entry and flips independently at the \(o\) optional entries with probability \(e\). Each designated value has at least \(3^u\) extensions on the chart. Both forced and optional sets contain a complete fiber, so \(o\ge3^u\). [Håstad, Test 3S and Test F3S, §6](https://johanhastad.se/optimalinap.pdf)

There are at most \(2^d2^o\) ordered pairs of signed right masks in this event. Fix the first mask and flip all but one optional entry. This particular positive atom is proper. It differs on a forced label and agrees on the optional label that was spared. Its mass is at most \(w2^{-d}\delta^{o-1}\), since at a fixed rate the optional pattern has probability \(e^{o-1}(1-e)\). Mixing the noise levels preserves the bound.

Folding stores a representative and its literal sign, which together specify the whole restricted mask. For fixed \(W,U,f\), sorting the two endpoints and identifying simultaneous exterior negation can merge at most four ordered pairs. These operations preserve their difference mask, so every origin of the selected rare atom has the same optional pattern and mass. The actual signed literal row retains at least this much information. Under the one-clause-per-scope hypothesis \(W\) specifies its clause tuple in copy order, and the signed pivot name identifies \(U,f\). The uniform outer permutations that describe the same tuple contribute to \(w\) with the same conditional law. Thus if weights are combined on the literal rows before rounding, the combined rare atom is still bounded by \(4w2^{-d}\delta^{o-1}\). If ordered occurrences are rounded first and then added, use their own smaller atoms and sum their bounds.

In either convention the rounding excess on the entire specified event, divided by \(w\), satisfies

\[
  0\le \frac{1}{w}\sum_i\left(\frac{\lceil M p_i\rceil}{M}-p_i\right)
  \le \frac{2^d2^o}{Mw}
  \le 4\rho\,2^o\delta^{o-1}
  \le \kappa:=4\rho\,\delta^{-1}(2\delta)^{3^u}.
\]

The middle inequality uses one positive atom of this same event to upper-bound the global \(p_{\min}\). Thus it applies on a rare outer question with its own value of \(w\). If the noise tag is retained for rounding, apply the argument separately with its share of \(w\) and add. If the full two right tables are rounded before restriction to satisfying labels, count the full first mask and its full optional set instead. Spare one optional label inside the satisfying chart to keep the test proper. The additional optional entries can only decrease the last bound. Integrating away all values outside the chart gives the restricted-mask calculation above. The proof covers these orders of restriction, literal folding, endpoint exchange, noise averaging and addition of equivalent outer descriptions. Coarser pooling that drops relative literal parity or identifies different clause charts would require another atom count.

## Signed surplus and recovery

Normalize the pre-deletion mass of each signed arm at its folded pivot to one. Its right-name collision probability is at most \(c=\delta^{3^u}\), since a collision requires every optional entry to flip. A partial complement already differs from the starting mask somewhere on its forced set. Averaging the ceiling estimate over the incident scopes puts each rounded proper mass in \([1-c,1+\kappa]\). Balancing can delete at most \(c+\kappa\) from either sign. Upward rounding makes the original mass of any set of fully erased proper tokens no larger than the removed rounded mass. Before deletion each incident scope has conditional probability \(5^{-u}\) given the signed question. Within any specified scope the erased proper mass is consequently at most \(\xi=5^u(c+\kappa)\) on its original conditional scale. Partly retained tokens still impose their opposition equations.

For \(\rho\le1\), the resulting bound is

\[
   d\xi=35^u(c+\kappa)<2^{6u+28-24\cdot3^u}\le 2^{-1892}
   \qquad (u\ge4).
\]

Indeed \(35^u<2^{6u}\), and the exponent on the right decreases by \(48\cdot3^u-6\) on incrementing \(u\). The first noise level is \(\delta\) with probability \(1/\lceil1/\delta\rceil\), giving mean \(\bar e\ge2^{-50}\). The signed inverse uses \(d\xi<\bar e/2\) to exclude spurious partial local label choices for any solution of the retained equations. It also bounds the uniform-mask disagreement of any saved word with its oriented dictator by \(3u\xi/(2\bar e)\). Both statements therefore hold with the ceiling bound above. These are properties of the nonconstant arms. The global promise estimates and estimates of cost from an imperfect old word retain their separate assumptions on repetition, whole-law variation and pivot packing. The later ceiling \(\lceil A/k^{29}\rceil\) replicates complete retained tuples, so it preserves the local support used here. [Fourier criterion](reading-signed-sat-domains-after-entire-folded-tokens-are-erased.md) · [Packed tuple weights](gap-hardness-at-thirty-occurrences-on-the-repair-shore.md)

The arithmetic checker enumerates both pivot signs on a full three-bit cube and its seven-label satisfying chart. It compares literal masses under ordering, folding, and exchanging the two endpoints, before and after mixing noise levels. It tracks actual integer ceiling errors and improper mass, and includes a two-sided perturbation that meets the same nominal relative tolerance while producing a larger signed surplus. [Independent checker](../experiments/check_common_ceiling_precision_in_the_folded_sat_inverse.py)
