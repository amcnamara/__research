# Exact full sampling on a signed expander at the original compiler strengths

The balanced degree-nine bipartite double admits an exact expected-polynomial draw of the entire physical configuration at **every originally permitted fixed** \(a,J,K\), on the contiguous packet layout below. This includes the two active orientations, the passive sector, ties and all ternary spins. The construction also works for a degree-at-most-twelve signed source with a certified Laplacian margin \(4/5\). Its running time is measured in the printed input size. [Compiler and strength inequalities](interior-selector-marginal.md) · [Degree-nine double and escape obstruction](passive-escape-on-a-signed-expander.md)

## References and the physical packet expansion

Let \(f(x)\) count failed signed edges, with multiplicity. Each edge \(uv\) prescribes a parity. Use the two padded implications encoding it with the repeated trailing literal in the private gates. A failed edge violates exactly one implication. For a reference \(c\), sign each satisfied edge \(+1\) and each failed edge \(-1\). Let \(L_c\) be the sum of the edge Laplacians with these coefficients. For an indicator \({\bf1}_D\),
\[
 f(c\oplus{\bf1}_D)-f(c)={\bf1}_D^{\mathsf T} L_c{\bf1}_D .
\]
If \(L_c\succeq(4/5)(I-{\bf1}{\bf1}^{\mathsf T}/n)\), this gain is at least \((2/5)|D|\) for \(|D|\le n/2\), for either \(c\) or its complement. A consistent signing supplies \(c\) by graph traversal. On the degree-nine double the second largest adjacency eigenvalue is at most \(\max(1+5\sqrt2,7)\), so its unsigned Laplacian gap exceeds \(4/5\). With frustration, a promised reference satisfying the matrix inequality can also be recovered by the synchronization SDP and checked using rational arithmetic. A concrete degree-eleven family with \(n/2\) failed edges at the optimum admits direct recovery by linear equations. [Spectrum of the double](passive-escape-on-a-signed-expander.md) · [SDP recovery](frustrated-spin-charts.md) · [Distant frustrated matching](frustrated-perfect-matching-at-original-strengths.md)

Use one packet for each raw pin, each pair of five-row gates at a raw edge, each selector reward, each selector edge with both directions and all repetitions, and the neutral probe. Keep the original disjoint allocation of work selectors, the degree-eight selector expander and the shifted connector. The packets have respectively \(a,10a,a,2Ja,1\) private pairs. All bridges have the original length \(K\). Let \(D,S\) record deviations of raw bits and selectors from a chart center. The passive center has both words zero. The two active centers have selectors all one and raw word \(c\) or \(\bar c\).

Sum the private bits, ternary pairs and internal bridges of each packet at its actual controls, retaining the two endpoint indices. Each interpacket bridge is a common constant times \({\bf1}{\bf1}^{\mathsf T}+\kappa P\), where \(P\) is the appropriate permutation and \(\kappa=3/(1024^K-1)\). Mark by \(T\) the boundaries taking the permutation term. Denote the resulting trace in chart \(i\) by \(F_i(D,S,T)\), and write \(E_i=F_i(\varnothing,\varnothing,\varnothing)\). All these numbers are exactly computable by three-state transfer in polynomial bit time, including large supports. The empty terms can differ even at complementary active references.

Make a clique of the raw sites, selector sites and two boundary marks touched by each packet. The maximum raw degree in this host is at most \(3+5\Delta_x\le63\). The selector and boundary degrees are at most 33 and 10 respectively. Take \(d=64\). With no marked boundaries the trace factors into scalar packet sums. For marked boundaries, normalize each packet by its sum and test the permutation equalities on the independent endpoint pairs. Distinct occupied components touch disjoint packets. This proves the identities
\[
 \frac{F_i(D,S,T)}{E_i}=\prod_C \frac{F_i(D_C,S_C,T_C)}{E_i},\qquad
 F_i(D,S,T)\le\kappa^{|T|}F_i(D,S,\varnothing),
\]
where \(D_C,S_C,T_C\) restrict the three sets of marks to component \(C\). [Endpoint construction and factorization](perfect-passive-sampling-on-the-signed-expander.md#the-ordering-and-the-exact-expanded-mass)

## A bound uniform in the originally permitted strengths

Write \(\rho=1+\kappa,\ \lambda=(2559/2560)^a,\ t=2\lambda/(1+\lambda^2)\). The compiler gives \(\lambda\le2^{-96}\), \(Jh\ge6\) for the selector edge expansion \(h\), and \(\rho^{2D_1}\le2\) for \(D_1=a(5+16J)+1\). Temporarily delete every internal bridge. At homogeneous selectors the sum of both gates of a raw edge is independent of the raw bits in the passive phase. In the active phase it has ratio \(t\) on a failed edge relative to a satisfied edge. Passive pins contribute \(\lambda^{|D|}\), and active pins are constant. Thus the isolated raw ratios are exactly \(\lambda^{|D|}\) and \(t^{f(c\oplus{\bf1}_D)-f(c)}\), respectively. [Private gate identities and finite controls](../experiments/active_packet_gauge_weights.py)

To put the internal bridges back in the zero-mark term, each packet with \(l\) pairs changes its isolated scalar by a factor in \([b_-^{l-1},b_+^{l-1}]\) after common normalization, with \(b_+/b_-=\rho\). This holds for every control word and after the positive private-bit sum. Only the touched packets enter a comparison. Changing \(j\) raw bits touches at most \(j\) pins and \(\Delta_x j\) edge packets, costing at most \(\rho^{121aj}<8^j\), since \(121a<6D_1\). Next change selectors at the **actual** raw word. Each changed selector controls at most one pin or one of the two directions of a raw edge. Dropping a failed active direction gains at most \(1/t\le1/\lambda\), flipping a pin gains at most \(1/\lambda\), and a reward gains at most two. All selector equalities together give \(\lambda^{J|\partial S|}\). The probe has equal isolated totals. A changed selector touches at most eight equality packets, one work packet and one reward, giving internal distortion at most \(\rho^{a(16J+11)|S|}\le2^{|S|}\). The probe has no internal bridge. Both bounds use the whole touched packet, including any private choices.

In each chart cap the number of selector sites in an individual component by \(N/2\). In active charts also cap the number of raw sites by \(n/2\). Assign zero activity outside these caps. Inside, the last two comparisons give
\[
 w_i(C)\le p_i^{|D_C|}(4\lambda^5)^{|S_C|}\kappa^{|T_C|},
 \qquad p_{\rm passive}=8\lambda,\qquad p_{\rm active}=8t^{2/5}.
\]
Here \(t\le2^{-95}\). Also \(K\ge3\): Bernoulli's inequality gives \((2559/2560)^{1280}>1/2\), so \(a>96\cdot1280\). If \(K\le2\), then \(2D_1\kappa\ge10a\cdot3/(2^{20}-1)>1\), contradicting \((1+\kappa)^{2D_1}\le2\). Consequently \(w_i(C)\le r^{|C|}\) with \(r=2^{-28}\) at **all** the stated strengths.

## Choosing a chart and retaining its physical configurations

Let \(Z_i\) be the partition sum of all compatible component collections in chart \(i\), with the individual caps imposed. Draw \(i\) with probability proportional to \(E_i Z_i\) using certified insertion ratios. Then draw its gas exactly by coupled birth and deletion maps. Both algorithms take expected polynomial bit time with this common envelope and degree bound. [Exact chart choice](exact-chart-choice-from-small-insertion-ratios.md) · [Perfect gas sampler](perfect-passive-sampling-on-the-signed-expander.md#an-exact-draw-without-a-partition-estimate)

Assign each actual selector word to its nearer homogeneous phase, ties to passive. In the active phase assign the raw word to its nearer reference, breaking raw ties in favor of the first reference. Restart the **entire chart choice** if the sampled chart disagrees with this assignment. Each retained configuration was possible in that chart because its total defects obey the individual component caps. It has a unique retained chart, with expanded mass \(F_i(D,S,T)\) times a common constant. Discarding \(T\) then gives the joint physical raw and selector marginal. At these controls draw the private gates, rewards and physical spins by full cyclic suffix transfer. This restores the shifted connector and all its interior spins.

For the cost of the restart, fix any region \(U\) of sites on which a majority is checked. A specified compatible family of components has joint inclusion probability at most the product of its activities, by deleting that family. Expand \(2^{|\mathrm{occupied}\cap U|}\) as a product of \(1+(2^{|C\cap U|}-1){\bf1}_{C\ {\rm present}}\). There are at most \(d^{2(k-1)}\) connected size-\(k\) sets at a given vertex by rooted traversal. Thus the log of the expectation is at most
\[
 |U|\sum_{k\ge1}d^{2(k-1)}(2^k-1)r^k
 =|U|\,r/[(1-d^2r)(1-2d^2r)] .
\]
The probability of at least half the sites being occupied is exponentially small in \(|U|\) by Markov's inequality. A uniform constant bound, including very small nonempty regions, follows also from \(\Pr(v\ {\rm occupied})\le r/(1-d^2r)\) and Markov's inequality on the count itself. Summing the latter bound over the two majority checks gives rejection probability at most \(4r/(1-d^2r)\).

The same argument gives a deterministic relative approximation scheme for the full partition on these families. Compute the \(E_iZ_i\) to the desired relative tolerance by insertion ratios. The canonical rejection bound is \(O(e^{-cn}+e^{-cN})\), so the relative bias of their summed masses is within tolerance for \(n\) sufficiently large compared with \(\log(1/\eta)\). Otherwise enumerate the \(O(n)\) raw and selector sites and use full cyclic transfer for the remaining variables, in time polynomial in \(1/\eta\). Known common transfer factors restore the original normalization. For the named probe event, multiply its tested unary by \(1+{\bf1}_{\rm event}\). The two probe controls have pointwise likelihood ratio at most \(342/341\) even under this tilt. Only the additional selector factor \((342/341)^{|S|}\) is needed, which preserves the envelope. The ratio of tilted to ordinary partitions minus one gives a deterministic additive approximation to this marginal. The same estimates apply to a fixed number of regions of size comparable to \(n\).

## Scope and reproduction

On the indexed pair of Margulis regions joined by a matching of size \(m/64\), one may choose both regional orientations independently. Its endpoint estimate gives the same \(2/5\) slope in each of the four active charts, including the two centers with every matching edge violated. Taking a separate nearest-reference test in each region gives the full physical sampler on this layout and an exact sampler for the matching-weighted homogeneous interiors. [Regional estimate and the joint interior law](sampling-the-matching-weighted-expander-interiors.md)

The implementation exposes the full draw for the degree-nine family as `FullPacketSampler(PacketRing.double(side,a,J,K)).sample()`; signed instances can supply a reference for exact margin checking. Run the following from the repository root.


```sh
python3 -B experiments/active_packet_gauge_weights.py
python3 -B experiments/bounded_activity_chart_choice.py
python3 -B experiments/full_packet_expander_sample.py
python3 -B experiments/check_passive_packet_sample.py
```

The literal short-repetition controls compare both majority masses against 4,096 Boolean completions. The chart-choice test includes comparisons within \(2^{-57}\) of an exact chart boundary, and the full driver exercises all stages on a dilute finite control. The original-strength conclusion uses the uniform bounds above. An unrestricted SAT source can lack the raw energy margin needed for these charts. The construction leaves both primary implications open. [Full sampler](../experiments/full_packet_expander_sample.py) · [Chart-choice checker](../experiments/bounded_activity_chart_choice.py)
