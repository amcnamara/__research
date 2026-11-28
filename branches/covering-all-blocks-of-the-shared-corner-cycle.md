# A donor dictionary that preserves a supplied late law exactly

On the interleaved shared-corner instance, one can certify that every local terminal and bridge pattern occurs in a bank of exact early particles. A certified bank can realize **any subsequently requested full microscopic draw** by inheritance on a fixed interval partition. The donor labels are auxiliary certificates. Discarding them gives back the supplied law exactly, including its original relative second moment. This construction separates the feasibility of taking values from earlier draws from the computation of the desired late law. [Source, verifier and passing-word construction](recombining-contiguous-particles-on-the-shared-corner-cycle.md)

There is a substantial temperature dependence. With \(N=g^{A+o(1)}\) fresh particles, write the normalized interval price as \(s\log_2N/g\). For a bank covering all old words, the leading low-odds price is \(50\log_2(1/q_+)\) if every early donor has switch one. It is \(2\log_2(1/q_+)\) if switch-zero conditional draws are granted. Both conclusions first take the size limit at fixed original strengths. For native passage alone the leading price was \(\frac18\log_2(1/q_+)\).

## Certifying a complete dictionary

Use the same old coordinates \(t_i,v_i\), indicating a preferred terminal and a true bridge. Fix the early switch at \(y\in\{0,1\}\). Over any interval \(I\) of \(n\) positions a prescribed word on these \(2n\) bits has physical conditional probability at least
\[
     A_y 2^{-c_y n},\qquad
     A_y=2^{-6} e^{-288/500}q_-^{144y},\qquad
     c_y=4+\frac{98}{500\log 2}+(2+48y)\log_2(1/q_-).
\]
Here \(\log\) without a base is natural. The estimate permits any fixed old coordinates outside \(I\). To see it, overwrite the old values in \(I\) in every feasible complete early parity word. A matched old bridge clause can touch the interval only if its terminal is in \(I\) or one of its three predecessors. There are two matched old clauses per terminal, hence at most \(b\le 2n+6\) touched clauses. For each of them set the private helper to one exactly when \(y=1\) and the first old literal is false. At \(y=0\) both guards now pass. At \(y=1\) each touched old clause costs at most one failed guard. Other matched clauses keep their old losses. Flipping the forced tail endpoints of the changed old coordinates retains all tail constraints, while the touched helpers occur only in the matched part.

The odd-count increase is at most \(2n+24yb\). At most \(2n+48b\le98n+288\) parity sites change. An image has at most \(2^{2n+b}\) preimages, determined by the erased old values and helpers. The physical log correction varies by at most the number of changed sites divided by 500. Multiplying the resulting weight lower bound and summing preimages proves the claim in each selector majority and then in their physical sum. [Local physical comparison](a-finite-copy-penalty-erases-the-first-path-readout.md#local-physical-comparison-at-every-original-strength)

Partition into \(s=\lceil g/L\rceil\) intervals of length at most \(L\). For each interval of length \(n\) store one donor index for each distinct observed \(2n\)-bit fragment and certify that the table has \(4^n\) entries. A whole bank of \(N\) independent particles fails certification with probability at most
\[
       s\,4^L\exp[-N A_y 2^{-c_y L}].
\]
Thus \(L=(\log_2 N-O(\log\log g))/c_y\), rounded down with a sufficiently large subtraction, gives certification with any fixed inverse-polynomial failure probability. Alternatively redraw the bank until it passes. Once the displayed upper bound is at most \(1/2\), the expected number of banks is at most two. Building and checking one bank takes \(O(Ng)\) operations on the decoded old pairs. Lookup copies the literal terminal and bridge values from at most \(s\) donors. A separate late-law generator can supply the requested values and the conditional remaining variables, or the full named sample at once. For any such generator the certified dictionary implements its same full output law. An exact late generator remains an input to this comparison. [Dictionary and lookup](../experiments/covering_shared_corner_blocks.py)

## A necessary word and the price of the early switch

Consider the old word with **all terminals preferred and all bridges false**. In any interval on which it occurs, change the terminals to disfavored and the bridges to true, holding all helpers fixed. This is a bijection of the rare and common local fibers with the old exterior fixed. It saves \(2n\) odd crossing parities. No matched guard is worsened. At least \(2(n-3)_+\) matched old clauses have their terminal and both bridge endpoints inside the interval. At switch one each of these starts with exactly one failed guard for either helper value and ends with both guards satisfied. The Hamming bound from the preceding comparison still applies. Hence the rare interval probability, uniformly given all its old exterior, is at most
\[
      \exp[(98n+288)/500]\ q_+^{\,2n+48y(n-3)_+}.
\]
For a fixed allocation to \(s'\le s\) contiguous arcs, multiply these bounds over the arcs. For repeated donors first condition only on their other required disjoint fragments. Fresh particles multiply the resulting group bounds. Then union over the \(L_s=N+\sum_{j=2}^s\binom gj N^j\) possible schedules. The probability of representing this single old word is at most
\[
     L_s\exp[(98g+288s)/500]\,q_+^{(2+48y)g-144ys}.                  \tag{1}
\]
When donors of both switches are granted, \(y=0\) gives a common lower price for universal coverage. For \(s=O(g/\log g)\), (1) tends exponentially to zero if \(s\log_2 N/g\) lies below \((2+48y)\log_2(1/q_+)-98/(500\log 2)\) by fixed slack. This is a necessity for a dictionary that must supply every word, even with adaptive cut locations. The native passing-event lower bound for the physical moment uses a separate event of near-unit late probability.

The reference odds satisfy \(q_+\le2q_-\), so the upper and lower interval prices above differ by less than 55 for switch one and less than seven for switch zero. Their leading coefficients 50 and 2 thus persist under the actual fixed-syndrome physical comparison. The two rates also have an exact whole-fiber check. In one homogeneous chart of odds \(q\), the rare-to-common mass ratio after summing all \(2g\) early old-clause helpers is \(q^{50g}\) at switch one. At switch zero it is \(q^{2g}[(1+q^{24})/2]^{2g}\). The calibrators, shared tail normalization and fixed switch crossing cancel within each comparison.

Ordinary early sampling gives switch one with probability \(>1-2^{-64m}\), so the switch-one dictionary has polynomial expected cost in units of early draws. A switch-zero draw obtained by waiting in that same population requires more than \(2^{64m}\) ordinary draws in expectation. Its cheaper interval rate is operational when conditional switch-zero access is provided. Both dictionaries transfer only old terminal and bridge values to the later switch. [Switch-stratum probabilities](ordering-a-matching-prefix-with-shared-corner-variables.md#pricing-the-inherited-terminal-values-on-the-physical-path)

The checker certifies donor labels for 5,184 complete old words and rejects three incomplete dictionaries. It tests 880 arbitrary block resets and 880 rare-to-common maps on native signed guard rows, with 69 whole-cycle switch-one comparisons attaining the exact \(50g\) odd-count gain. Twelve rational whole-fiber sums reproduce the two switch formulas. [Reproduction](../experiments/check_shared_corner_block_dictionary.py)

    python3 -Bu experiments/check_shared_corner_block_dictionary.py
