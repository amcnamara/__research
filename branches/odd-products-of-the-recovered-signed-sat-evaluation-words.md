# Odd products of the recovered signed SAT evaluation words

**Paused research checkpoint, November 30, 2026.** The argument below prices an odd product of the actual parity solutions saved by the signed inverse, conditional on its complete-inventory hypotheses. The implementation has been drafted. End-to-end finite verification on the two native printers remains pending. [Draft numbered constructor](../experiments/odd_right_characters_from_recovered_signed_sat_domains.py) · [Full signed inverse](which-trimmed-folded-sat-banks-come-from-the-same-occurrence-list.md) · [Existing noise price](positive-noise-prices-for-shared-right-characters-on-the-sat-reduction.md)

## The phase left by one saved word

Fix a true domain \(D\) on one recovered right scope and a common allowed old label \(y\). Pull its saved signed opposition solution back to the unfolded mask cube as \(B_y\in\{-1,1\}\). A complement of the mask reverses the sign, so all its Fourier weight is on odd subsets of \(D\). For each of the \(3u\) old coordinates take an incident left dictator arm forced at \(y\). Each other label differs in some coordinate and therefore lies in at least one of the resulting optional sets \(O\).

For one such arm the retained equations have zero opposition error. Conditioning on this underlying tuple, the ideal error is at most \(\xi=5^u(\delta^{3^u}+2\rho/(1-\rho))\). Collisions obey the folded relation. The archived Fourier energy inequality gives \(\sum_{T:T\cap O\ne\varnothing}\widehat B_y(T)^2\le\xi/\bar e\), where \(\bar e\ge\delta^2\). Summing the coordinate bounds covers every odd Fourier subset other than \(\{y\}\). Hence
\[
  1-|\widehat B_y(\{y\})|^2\le 3u\,\xi/\bar e .
\]
For some single sign \(s_{D,y}\), the probability over a uniform mask that \(B_y\) disagrees with \(s_{D,y}\chi_{\{y\}}\) is \((1-|\widehat B_y(\{y\})|)/2\le3u\xi/(2\bar e)\). This argument permits disconnected components in an observed parity graph. [Folded Fourier identity](reading-signed-sat-domains-after-entire-folded-tokens-are-erased.md) · [Tuple erasure bound](union-evaluations-through-punctured-signed-sat-domains.md)

Let \(\beta\) be the odd common set of right labels constructed from the recovered old center. Taking the XOR of the saved words uses one copy of each received site gauge, because \(|\beta|\) is odd. Within a fixed true \(D\), the product of the signs \(s_{D,y}\) is constant on both queried masks. It preserves equality of the two right literals in the complement-doubled charge. Both endpoints have uniform mask marginals, so the extra ideal loss is at most \(3u|\beta|\xi/\bar e\) by the union bound. This comparison permits a different sign in each underlying domain.

Since \(|\beta|\le3^u\), at \(u\ge4\), \(\delta=2^{-25}\) and \(\rho\le\delta^2/(64\cdot175^u)\), the extra error is at most
\[
  3u\,15^u\delta^{3^u-2}
  +\frac{3u(3/35)^u}{32(1-\rho)} <10^{-4}.
\]
Both terms decrease from repetition four. Applying the published printing factor \(C<1.01\) gives \(C(5/64+10^{-4})<3/32\) whenever the earlier positive-noise estimate supplies the \(5/64\) ideal price. Reoptimizing physical pivots can only reduce the constructed loss.

The five-neighbor cell center has old clause error at most \(3/160\), and each unsigned scope has one forbidden corner. If the preferred centers differ on the disjoint copies, write \(v_i\) for their old error fractions. The copies have equal sizes. Conditional on selecting distinct copies, their clauses are independent. Thus \(\mathbb E|\beta|\) is bounded by the normalized elementary symmetric polynomial of degree \(u\) in \(1+2v_i\). Averaging two arguments at fixed sum increases their product and leaves the other terms fixed or increases them. Consequently this polynomial is at most \((1+2\bar v)^u\). This supplies the earlier \(u\bar v\le10^{10}\) sufficient condition without identifying a common gauge across copies. For the cell bound this covers integral \(u\le533{,}333{,}333{,}333\) within the stated legal parameter hypotheses. [Five-neighbor estimate](four-signed-choices-for-five-distinct-neighbors-of-a-repeated-sat-pair.md)

## Implementation and remaining check

The draft uses the recovered axes to turn each feasible truth-pattern key into an old Boolean point. It checks for a partition into \(u\) disjoint triples and verifies the cardinality of the full common product before constructing the odd list, including on wrong divisors. The saved named solutions at those points are XORed in their received frame. The numbered wrapper calls the earlier scored entries and the ordinary signed quotient, omission and private-word routines. Syntax and import were the validation boundary at pause.

The pending discriminating test is a received-only local section on a calibrated numbered packet. Reconstruct the allowed corner words from its signed triangle and probe records, hold one old center fixed, compare its single-nearest and odd-product words, and evaluate both complete bit maps on both native formats. Record earlier zero-cost exits separately. The complete mask-domain entry requires at least \(2^{2400}\) explicit sites already at repetition four, beyond the replay host's length limit. [Finite execution boundary](bit-cost-and-wrong-divisors-of-the-public-signed-sat-count-reader.md) · [Calibrated finite parser](../experiments/reading_signed_sat_multiplicities_with_two_calibrated_banks.py)
