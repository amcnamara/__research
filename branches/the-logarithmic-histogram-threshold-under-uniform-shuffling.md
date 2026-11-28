# Exponential cost at the logarithmic histogram threshold under ordinary shuffling

Fix any original strengths and any supplied legal selector roles on the equality cycle. With probability at least \(1-e^{-\alpha n}\) under an ordinary uniform permutation of the labeled private body, **the same printed order has full physical importance cost \(C\ge e^{c n}\) for every calibrated cyclic pattern histogram of every length**
\[
                         1\le\ell\le\lfloor\log_2 n\rfloor-B .
\]
Here \(c,\alpha>0\) and the finite integer \(B\) depend only on the fixed compiler strengths, and \(n\) is sufficiently large. Arbitrary layout-specific histogram weights, mixtures and physical completions are allowed. The deterministic supplied-role ordering has the same guarantee with certainty. This matches the range previously established by a partition-weighted random generator. [Ordinary uniform shuffle event](an-ordinary-uniform-shuffle-of-the-physical-cycle.md) · [Deterministic prescribed-role order](adverse-cycle-orders-with-prescribed-selector-roles.md) · [Earlier logarithmic envelope](growing-pattern-histograms-on-the-physical-cycle.md)

A physical correlation between the *first two* sites of each certified triple crosses a fixed macroscopic cut. This permits constant-size raw observations around the sites for every histogram length. Only the number of possible window-count vectors then depends on \(\ell\).

## An active-majority affinity bound across a fixed cut

Each of the two order results supplies \(m\ge\theta n\) triples at every certified layout, with \(\theta>0\) fixed. For the uniform shuffle this is the event in its equation (4), followed by deterministic conflict thinning. Each triple has distinct donor bits, disjoint across triples and lying in the final raw half. Its first raw center \(X_i\) lies in \([n/32,3n/32)\) and its second \(Y_i\) lies in \([5n/32,7n/32)\), up to the integer endpoints. Within each lane the centers are at least three sites apart. The pair pin hosts are joined by a short selector path, and all of their supplied clause hosts, including remote gate hosts, lie in the pair's buffered neighborhoods. The third center \(Z_i\) is in a different lane.

For \(0\le s\le\lfloor n/128\rfloor\), put two separator intervals of \(s\) raw bits starting at \(\lfloor n/8\rfloor\) and \(\lfloor15n/32\rfloor\). The two open arcs left after removing them have length at least \(n/3\) for sufficiently large \(n\). Every \(X_i\) lies in one arc and every \(Y_i\) in the other. Both separator intervals stay a linear distance from the paired centers, and are outside the donor pool. Denote them together by \(S\) and the open arcs by \(L,R\).

Let \(P\) be the physical raw law conditioned on active selector majority. Consider any law \(Q_0\) in which the interiors \(L,R\) are independent conditional on \(S\). The separator distribution and both conditional interior laws can be arbitrary. Reveal **every** raw bit other than the \(X_i,Y_i\), including both separators, each \(Z_i\), the raw neighbors and donors. A pair is eligible when its four raw neighbors are one and the donors that buffer its focal letters are zero. There are at most a fixed \(d_p\) such donors per pair. For the shuffled certificate one can use \(d_p=2Lt_*\) from the uniform order proof. For the deterministic order its published fixed donor cap suffices. These observed patterns use disjoint sets of raw bits across pairs.

Under \(P\) either raw bit value has conditional probability at least \(e_0=[1+(342/341)^{21a}]^{-1}\) at any further raw observations. Set \(b=e_0^{4+d_p}\). The probability of fewer than \(bm/2\) eligible pairs is at most \(e^{-bm/8}\), by sequential binomial domination. At a fixed positive-probability exterior, \(Q_0\) still splits across the two arcs. Its conditional \(X_i,Y_i\) table is a product even after any previous pairs are revealed and all future ones are summed. Every observed site is prescribed separately in its own arc or in the already fixed separators. Eligibility and the order in which pairs are examined depend only on the exposed exterior.

For an eligible pair in \(P\), its conditional covariance is at least \(\Gamma/2>0\) at the same exterior and pair prefix, where \(\Gamma\) is the strength-dependent wired pin-path lower bound. To verify the conditioning on the third site explicitly, replace only the true donor runs of the pair patch. In the shuffled case these can be two distinct runs around each individual focal label. All factors involving \(X_i,Y_i\) or the relevant interior selectors are scalar after this substitution. The actual third site is part of the fixed raw exterior in this comparison. In the wired pair reference the attractive selector path has covariance at least \(\Gamma\). Interchange the grown minority components of **the pair seed alone** with the reference replica, all their hosted auxiliaries, and the two raw centers. The third site and all other observed raw coordinates stay fixed. The raw conditioning leaves the component deletion and majority-preservation bounds valid. Using only the pair weakens both the run-error and escape union bounds. Thus the actual conditional pair is within \(\Gamma/20\) in total variation of the wired pair. Its covariance differs by at most \(3\Gamma/20\). [Path bound under arbitrary observations](adverse-cycle-orders-with-prescribed-selector-roles.md#why-every-component-of-a-seed-is-exchanged) · [Scattered fixed-order contractions](an-ordinary-uniform-shuffle-of-the-physical-cycle.md#a-patch-can-occur-in-scattered-positions)

Any product pair has zero covariance. Its distance from the physical conditional pair in total variation is at least \(\Gamma/6\), and their Hellinger affinity is at most \(u=\sqrt{1-(\Gamma/6)^2}<1\). Put the eligible pairs first in the reveal order. Sum the square-root densities backwards, bounding the remaining conditional affinity by one and then gaining a factor of \(u\) at each eligible pair. This bounds the conditional affinity by \(u^{\#\mathrm{eligible}}\). Cauchy–Schwarz on the low-count exterior gives
\[
       H(P,Q_0)\le e^{-bm/16}+u^{bm/2}\le 2 e^{-\delta n},
       \qquad \delta=b\theta\min\{1/16,-(\ln u)/2\}>0 .          \tag{1}
\]
This bound is uniform in \(s\), the separator values as averaged in the two laws, and the choice of conditional product. The active-majority probability in the original target is at least \(31/32\).

There are consequences for two other observables on this same cut. A source Gibbs law with arbitrary site-specific factors lying in cyclic intervals of length at most \(s+1\) splits conditional on \(S\), so (1) gives exponential full importance cost throughout that range. Applying (1) to \(P_S P_{L\mid S}P_{R\mid S}\) and using \({\rm KL}\ge-2\ln H\) gives \(I_P(L;R\mid S)\ge 2\delta n-2\ln2\). For the original full raw law \(\pi\), reveal the binary majority bit \(A\) in the entropy chain rule. This gives
\[
    I_\pi(L;R\mid S)\ge I_\pi(L;R\mid S,A)-\ln2
          \ge (31/32)(2\delta n-2\ln2)-\ln2 .
\]
The affinity in (1) was established for the active-majority chart. The full-source information conclusion uses the majority bit explicitly.

## Paying for the partial histogram on each arc

Take \(s=\ell-1\). Every cyclic length-\(\ell\) window meets precisely one open arc. It cannot fit in a separator, and moving from one open arc to the other requires at least \(\ell+1\) positions. Conditional on the separator bits, the histogram is the sum of a partial count vector from each arc. Define the following \(Q_0\). Draw the separator bits uniformly. On each side independently choose a feasible partial histogram uniformly, then choose a uniform indexed interior word with those counts and separator bits.

For an indexed word \(w\), let its two conditional partial fibers have sizes \(v_L,v_R\). Its full histogram fiber contains the Cartesian product of these fibers and has size at least \(v_Lv_R\). Every histogram-calibrated law obeys \(Q(w)\le1/(v_Lv_R)\). With \(d=2^\ell\) patterns and \(m_L+m_R=n\) windows on the two sides, this gives the pointwise comparison
\[
 Q(w)\le K_\ell Q_0(w),\qquad
 K_\ell=2^{2s}\binom{m_L+d-1}{d-1}\binom{m_R+d-1}{d-1}.
\]
Indeed the number of feasible partial histograms is bounded by the number of weak compositions of the corresponding window count. Hence
\[
                  \ln K_\ell\le 2s\ln2+2d[\,1+\ln(1+n/d)\,] .
\]
Choose \(B\) so \(4(B+2)2^{-B}<\delta\). The function \(x[1+\ln(1+1/x)]\) is increasing for \(x>0\). At \(d/n\le2^{-B}\), the second term in the last bound is at most \(2^{1-B}(B+2)n\le\delta n/2\). The first term is \(O(\log n)\), so \(\ln K_\ell\le\delta n\) for all the claimed lengths at sufficiently large \(n\). All these comparisons use the same certified order event. [Conditional-product envelope for calibrated histograms](growing-pattern-histograms-on-the-physical-cycle.md#a-conditional-product-covering-every-histogram-calibration)

Combining (1) with \(Q\le K_\ell Q_0\) gives \(H(P,Q)\le2e^{-\delta n/2}\). Since \(\pi\ge(31/32)P\), projection and \(C(P,Q)H(P,Q)^2\ge1\) yield
\[
              C_{\rm full}\ge (31/32)^2 e^{\delta n}/4 .
\]
This holds simultaneously for every allowed calibration. It prices the histogram by the number of partial count vectors, without requiring long constant-color neighborhoods in the physical target. The known coefficient-dependent upper bound using true histogram weights still applies on every layout at sufficiently large constant times \(\log n\). The behavior between the two coefficients is unresolved.

The exact finite checks cover 21,888 indexed raw words at 15 cut and window choices. They verify normalized conditional products, each partial Cartesian fiber, and the pointwise envelope, including an atom ratio of 1,600. Eighteen additional physical pair tables with the third bit fixed have positive covariance both before and after an exterior bit is revealed. Eighteen cut-product tables retain zero covariance under the corresponding pins. [Exact reproducer](../experiments/cut_envelope_on_shuffled_cycles.py)

    python3 -B experiments/cut_envelope_on_shuffled_cycles.py
