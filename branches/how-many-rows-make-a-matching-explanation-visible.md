# How many additional rows make a matching explanation observable?

On the flat Boolean gate source, the amount of new evidence required depends on what is supplied. For \(G\) gates at the original fixed temperature on either printer:

* An arbitrary augmentation by proper signed ternary clauses needs \(\Omega(G\log G)\) total rows for even inverse-polynomial probability of an exact matching on the **original** discrepancies.
* Given one realizable error list, \(O(G\log G)\) rows suffice to preserve and approximate its entire native conditional distribution. This attains the lower order on sources with a known unique list, while the number of raw and private realizations can still be exponential.
* The three-channel construction which penalizes collisions without prescribing a list can require \(\Theta(G^2)\) rows **on those same unique-list sources**, even if a different penalty is chosen at every intersecting pair with full knowledge of the instance.

All three statements allow the known optimum or witness to be supplied as specified. For the upper bound with a supplied list, a realizable list determines a representative by Gaussian elimination. Enforcing only that list on a source with several lists changes the target. [Gate construction](flat-native-weights-on-boolean-matching-explanations.md) · [Finite penalties and the unconditioned hard source](finite-native-penalties-for-intersecting-matching-errors.md)

## A lower bound for every extension of the source

Let \(s'\) count all proper signed source clauses, including new clauses of arbitrary signs, multiplicities and auxiliary raw names. Use the same native printer and fixed temperature. After integrating the private names, a single source bit \(i\) of occurrence \(d_i\) has both conditional probabilities at most
\[
                \frac{1}{1+K^{-d_i}},\qquad K=\max_j H_j/\min_j H_j>1 .
\]
This follows from the likelihood ratio of its two settings, even after fixing all other raw bits. Averaging over unrevealed bits preserves the bound. It does not assume independence of neighboring coordinates.

Every matching explanation satisfies every parity equation of each clean module. These equations have rank \(R=306G\). Before seams, each module has 54 raw bits and three free choices (one twin difference and two high bits). In each wire's path a new module meets its predecessor in both bits of one common fiber. Either specified pair of values on this fiber can be realized, since its high bit and twin difference are independently free. Thus each seam removes two raw coordinates and two dimensions of the solution space, preserving the sum of the ranks across the modules. With six modules per gate the claimed rank follows.

Choose \(R\) independent pivot columns and fix all nonpivot bits. The pivots have at most one setting consistent with the clean equations. Reveal these required settings consecutively, including the possibility that no solution exists. Applying the conditional probabilities above bounds the probability of matching by
\[
 \prod_{i\text{ pivot}}(1+K^{-d_i})^{-1}
 \ \le\ (1+K^{-3s'/R})^{-R}.
\]
The last inequality uses convexity of \(z\mapsto\log(1+K^{-z})\), its monotonic decrease, and the fact that the sum of all pivot occurrences is at most \(3s'\). The bound survives averaging over the exterior and projection of the complete microscopic draw. For any fixed \(c>0\), matching probability at least \(G^{-c}\) therefore requires
\[
 s'\ \ge\ \frac{R}{3\log K}\,[\log R-\log\log G-O_c(1)] .
\]
Indeed \(K^{-3s'/R}\le\exp(c\log G/R)-1=O_c(\log G/R)\). Subtracting the \(1792G\) base rows leaves the same leading order for added clauses. This counts ordinary clauses subsequently passed through the native printer. It allows unlimited degree at selected new or old sites.

## What one known list buys

First, a simple way to obtain matching probability near one is to pin the bits of a known raw representative \(x_0\) with the four-clause unary orbit used in the finite-penalty construction. Write \(d=H_0H_1/(H_2H_3)<1\). With \(B\) such groups per site, a mismatched bit has conditional odds at most \(K^{32}d^B\) because the base degree is at most 32. A union bound gives failure probability at most \(qK^{32}d^B\) on \(q\) original sites. Logarithmic \(B\) suffices at fixed strength.

These pins concentrate even inside the matching sector. There the unpinned raw weight is constant, so the relative weight of \(x\) to \(x_0\) is exactly \(d^{B\,\mathrm{dist}(x,x_0)}\). Flipping the largest two whole shores preserves every parity and acts as a bijection even within a *fixed* list. In each paired orbit at least one word has distance at least \(q/3\) from \(x_0\). The genuine uniform conditional therefore gives this event probability at least \(1/2\); the pinned conditional gives it at most \(2^q d^{Bq/3}\). Its reverse moment against the genuine law is at least \(2^{-q-2}d^{-Bq/3}\). Matching probability alone says little about the distribution of raw explanations.

Instead protect the *syndrome* of a supplied list \(e_*\). At every original row append \(B\) copies of the four parity-corner clauses favoring its corrected raw RHS. These act directly on the three original variables. Apart from a common factor, a raw word of error list \(e\) acquires weight \(r^{B j}\), where \(r=H_0H_2^3/(H_1^3H_3)<2^{-252}\) and \(j=\mathrm{dist}(e,e_*)\). Every nonempty syndrome fiber has the same raw cardinality, by linearity of the received parity equations.

For each such word, its original physical weight divided by the common weight in the \(e_*\) fiber is at most \(K^{336j}\). A clean module with any syndrome change is charged to one changed row, hence there are at most \(j\) affected modules. Each has 288 rows. Every unaffected module still has constant shore highs and one common twin difference, which fixes its whole clean truth histogram. A module belongs to just two crossing groups of four clones each; each such group uses sixteen rows in total. Charge all crossing groups incident to the affected modules, and charge at most \(j\) further groups that themselves contain a changed row. Every remaining crossing group sees four identical raw triples at each address and the same error indicators as \(e_*\), so it still has product \(EO^3\). At most \(288j+16(2j+j)\) rows require the crude single-row factor \(K\).

Consequently the augmented partition divided by the contribution of \(e_*\) is at most
\[
                 (1+K^{336}r^B)^s,\qquad s=1792G .
\]
Inside \(e_*\) the original full native distribution is preserved after discarding added private names (retaining the common anchor). For the target supported on that fiber, the reverse moment of the resulting full original output equals the reciprocal of the augmented fiber probability. Taking \(sK^{336}r^B\le\eta\) makes this cost at most \(e^\eta\). The explicit stream uses \(B=350+\operatorname{bitlength}(s)+p\) to take \(\eta=2^{-p}\), since \(K<2^{260}\). This needs \(O(G(\log G+p))\) rows and does not require a witness count. [Explicit orbit stream](../experiments/native_collision_penalties.py) · [Signed rank and tilt checks](../experiments/check_native_pins_for_a_rare_matching_sector.py)

## A separate collision price on every edge still costs quadratically

Take a Boolean flag \(y\), \(m\) padding bits, and a chain of \(k\) equality gates. Compute \(\mathrm{off}=\neg y\); impose \(\mathrm{off}\,\mathrm{pad}_i=0\) on each pad. Put \(a_0=y,\ a_k=0\). Each of the \(k\) gates imposes \(a_j=a_{j-1}^2\). There is just one accepting valuation, with all chain and pad bits zero. There are \(m+k+1\) gates before any optional tautology. This produces a known unique matching list and a full affine fiber.

For each \(j\), take \(y=1\), ones up to \(a_{j-1}\), zeros from \(a_j\) onwards, and arbitrary pad bits. Only gate \(j\) fails. Flip its polarity to construct all these raw realizations, then evaluate the original signed rows. As in the finite-penalty proof, the four \(00\) clone quartets now have the complementary triple of errors. The twelve intersecting row pairs form a set \(T_j\) independent of the padding, the high solutions and the global twin complement. Indeed the \(00\) crossing uses module labels \((R,R,a_j)\) with \(a_j=0\), so its relative twin differences and minority address are fixed. Sets \(T_j\) are disjoint for distinct gates. Each near-matching list has the same raw multiplicity as the valid list, and the native weight of each raw word relative to a valid word is \(r^2\). Different breakpoint and padding choices give disjoint raw assignments because their logical differences are recoverable from the raw word.

Let a procedure choose arbitrary pair prices \(u_e\in(0,1]\) multiplying each simultaneous error, once per intersecting pair. The odds for just these competitors against the valid sector are
\[
                   2^m r^2 \sum_{j=1}^k\prod_{e\in T_j}u_e .
\]
This is a sum over distinct valid raw preimages of the modified systems, all evaluated on the original signing. For each pair separately, take the actual native three-channel implementation with \(L_e\) orbit repetitions, or omit the pair at price one. The realized \(u_e=(2r^{L_e}/(1+r^{2L_e}))^2\ge r^{2L_e}\). Writing \(M=\sum_e L_e\), convexity of the decreasing exponential and disjointness give
\[
                     \Pr(w=0,\mathrm{matching})^{-1}
                     \ \ge\ 1+2^m r^2\,k\,r^{2M/k}.
\]
All common channel normalizers cancel in the same \(w=0\) section; any additional \(w=1\) mass can only lower the probability. The inequality is uniform in the reference bias. In particular to achieve probability at least \(G^{-c}\) requires
\[
              M\ \ge\ \frac{k}{2\log_2(1/r)}
                    \bigl(m+\log_2 k-c\log_2 G-2\log_2(1/r)\bigr).
\]
For balanced \(m,k=\Theta(G)\) the actual ordinary row cost \(24M\) is \(\Omega(G^2)\). The uniform \(L=11G,\ B=21G\) construction achieves the matching upper order. The result permits input-dependent prices and full knowledge of the unique solution. The syndrome pins above use that knowledge in a different family of literal constraints and preserve the full raw and private conditional at \(O(G\log G)\) cost. [Literal breakpoint and individual-price control](../experiments/check_individual_collision_prices_along_a_guard.py)

The open issue is the size needed for arbitrary added rows to preserve *all* feasible list weights on general guarded inputs without a list catalog. Existing bounds leave a gap between \(G\log G\) and \(G^2\). None of the constructions supplies a general efficient sampler for the native law.
