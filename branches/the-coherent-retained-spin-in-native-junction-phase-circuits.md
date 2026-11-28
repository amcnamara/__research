# Coherent use of the common retained spin in literal clause-phase circuits

On the connected perfect source covers of logarithmic incidence girth, shallow circuits applying a phase to every actual printed clause still have superpolynomial full native importance cost. This bound includes the common retained spin shared by all clauses. For \(p\) commuting phase layers, its coherent evolution increases the probability of any event on the other qubits by at most \(2^{p-1}\) relative to dephasing that spin at the phase layers. The factor is attained at every depth on connected chains of the same printed packets. Two uniform native phase layers already entangle source bits arbitrarily far apart. [Source covers and loss margin](private-local-randomness-on-high-girth-junction-covers.md) · [Both literal printers](sat-loss-at-five-row-private-junctions.md)

## Pricing the actual circuit

The target \(P\) is the entire five-row Gibbs law at \(t=2^{-256}\) on either the \(19s\)- or \(25s\)-row encoding of the \(s\)-clause source. The proposal begins with a product input over the one common anchor and the remaining sites. Each of \(p\ge1\) native phase layers applies \(\exp(i\gamma_\ell{\bf1}_{\ell\ {\rm fails}})\) on each printed row \(\ell\). These gates commute, including gates sharing the anchor. Between layers allow any one-qubit unitary \(U_j\) on the anchor and arbitrary product mixers on other sites. An initial or final product rotation is absorbed into preparation or readout. The usual all-plus input, common cost angle per layer, and common one-qubit \(X\) mixer are included. More generally the nonanchor mixers can act within each source-site or private clause register as defined below. The input blocks, angles and mixers may be chosen by base name, row position, and layer, with identical choices on the two copies of each base object. Shared parameter choices can depend on the whole input, provided the resulting local schedule can also be run on the paired cover.

Write the diagonal cost layer as \(\sum_{b=0}^1 |b\rangle\langle b|\otimes D_{j,b}\). Each \(D_{j,b}\) is the unitary obtained by setting the one anchor bit to \(b\) in *every original row*. Start the anchor in \(a_0|0\rangle+a_1|1\rangle\). For a path \(h=(h_1,\ldots,h_p)\) define the coefficient and normalized nonanchor output by
\[
  c_h=a_{h_1}\prod_{j=1}^{p-1}(U_j)_{h_{j+1},h_j},
  \qquad |\psi_h\rangle
   =M_pD_{p,h_p}\cdots M_1D_{1,h_1}|\psi_{\rm in}\rangle .
\]
After tracing the final anchor, the coherent event probability on the rest for any effect \(0\le E\le I\) is
\[
    P_{\rm coh}(E)=
      \sum_{b=0}^1\left\|\sum_{h:h_p=b} c_h\sqrt E\,|\psi_h\rangle\right\|^2 .
\]
The final anchor rotation drops out of this trace. Dephasing the anchor in the computational basis at every phase layer gives \(P_{\rm deph}(E)=\sum_h|c_h|^2 P_h(E)\), where \(P_h(E)=\|\sqrt E\,|\psi_h\rangle\|^2\). The squared coefficients sum to one by the column norms of the unitaries. There are \(2^{p-1}\) paths in each final-bit sector. Cauchy–Schwarz within sectors gives
\[
           P_{\rm coh}(E)\le 2^{p-1} P_{\rm deph}(E).
\]
The result extends to mixed product inputs by convexity or local purification. It also bounds the probability achievable using small anchor rotations more closely. For a pure anchor write \(|a|=(|a_0|,|a_1|)^\mathsf T\), with entrywise absolute values also on matrices. The triangle inequality within each sector gives
\[
  P_{\rm coh}(E)\le
  \big\|\,|U_{p-1}|\cdots |U_1|\,|a|\big\|_2^2\,\max_h P_h(E)
  \le\prod_{j=1}^{p-1}\bigl(1+2|(U_j)_{00}(U_j)_{01}|\bigr)\,\max_h P_h(E).
\]
The entrywise modulus of a two-dimensional unitary has equal diagonal entries and equal off-diagonal entries, giving the last norm bound. A computational-basis permutation creates no additional factor.

## The frozen paths on the printed microscopic names

Use the paired sources with \(2n\) variables, maximum occurrence \(D=3072\), \(s\ge1792n\) clauses and base incidence girth \(>2L\), with \(L=\lfloor(\log_{6145}n)/2\rfloor\). Once the anchor is fixed, group the ten or thirteen private names of each printed clause at its base clause node. An endpoint row involving a source literal acts on that one source variable and its own clause block. The helper row with that literal has the same support. All other rows, including the closing pads and the optional retained triangles, act within one clause block after freezing the anchor. Thus every fixed-history gate lives within a vertex or on a single edge of the **source** incidence graph.

In the backward propagation of an observable through one commuting cost layer, gates disjoint from its initial support cancel before the remaining gates act. Its support grows by at most one incidence edge. Block-local mixers leave the block support unchanged. At \(p\le L-2\) the failure of one original source clause consequently has a tree cone of radius at most \(p+1\) on every fixed history. The cones, including the actual row symbols, nonanchor registers and states, agree between the two covers. The NO source has at least \(7s/64-2\) violations at every word. The corresponding conditional mean lower bound therefore holds on YES for each path separately.

The conflict coloring for these cones uses at most \(K=2\cdot6142^{p+1}\le2\sqrt n\) colors. Same-color clause failures have disjoint backwards circuits and product inputs. The centered exponential moment bound from Hölder across colors gives, for each history, probability at most \(\exp[-s/(8192K)]\) that its source has loss below \(3s/32+De\), for \(e\le s/(256D)\). [Mean transfer, coloring and integer margins](private-local-randomness-on-high-girth-junction-covers.md)

Allow a selector to inspect the whole formula and the complete measurements, choose among \(T\) candidates, change up to \(e\) source bits, and use any completion on the microscopic bits. A passing report requires one incoming source to satisfy the preceding relaxed loss event, even if the selector also measured the final anchor. Marginalizing over the anchor is therefore sufficient. The candidates may be dependent if their marginal laws satisfy the circuit conditions, or be fresh conditional runs with permitted parameter choices after previous observations. A union bound, the coherent path bound and Cauchy–Schwarz on the native passing event give
\[
  Q(V<3s/32)\le T\,2^{p-1}e^{-s/(8192K)},\qquad
  \sum_z P(z)^2/Q(z)\ge
       \frac{(1-2^{-18s})^2}{T\,2^{p-1}}\,e^{s/(8192K)} .
\]
The actual YES law has \(P(V<3s/32)>1-2^{-18s}\) in each printer. For a polynomial number of candidates the displayed moment remains \(\exp(\Omega(\sqrt n))\) throughout this logarithmic depth range. Distinct advice at the two copies of a site is outside the parameter hypothesis. For instance, independent one-site rotations chosen from a known lifted witness can directly prepare its source bits. The bound concerns the specified circuit class and the full positive target.

## An exact nonlocal phase and sharp interference at every depth

Take a connected path of proper positive source clauses \((x_j,u_{j-1},u_j)\), with a distinct first-port bit \(x_j\) at each position. In the literal printer initialize every nonanchor path vertex to zero, every right bit and helper to one, every optional triangle spin to one, and the closing pads to zero. Keep these sites fixed. With anchor \(a\), the only possibly costly five-row packet is the first one, with loss \(a(1-x_j)\). The closing rows contribute \(1-a\); each optional triangle has a zero and a one. Hence the **full literal loss of this clause block** is exactly \(1-a x_j\). Connector source bits may be fixed to zero. Applying the uniform phase angle \(\pi\) to the rows of a chosen set \(S\) of blocks gives, up to a scalar sign,
\[
        W_S=|0\rangle\langle0|\otimes I+
             |1\rangle\langle1|\otimes B_S,\qquad B_S=\prod_{j\in S} Z_{x_j}.
\]
In particular \(W_S X_a W_S=X_a B_S\). With the anchor in \(|+\rangle\), two such layers and the intermediate rotation \(\exp(-i\theta X_a)\) apply \(\exp(-i\theta B_S)\) to an **arbitrary** active source state and return the anchor to \(|+\rangle\). All rows can receive the same \(\pi\) phase on a path of any length: first bits at unused positions are fixed to zero. Taking two active endpoint bits gives a distant two-qubit \(ZZ\) phase in two native cost layers.

For sharpness at any \(p\ge2\), use \(p-1\) disjoint source pairs and \(B_j=Z_{x_j}Z_{y_j}\). Let \(W_j\) be the displayed controlled string for pair \(j\). The \(p\) phase layers, in time order, are
\[
       W_1,\quad W_2W_1,\quad W_3W_2,\quad\ldots,\quad
       W_{p-1}W_{p-2},\quad W_{p-1},
\]
with just two copies of \(W_1\) at \(p=2\). Each intermediate product is one commuting layer, using angle \(\pi\) on both selected pairs of clause blocks and zero on the other blocks. Use \(\exp(-i\pi X_a/4)\) at every intermediate anchor mixer. Regrouping the unitary into \(p-1\) conjugated rotations gives \(\prod_j \exp(-i\pi X_a B_j/4)\). The anchor stays factored at the end and the input \(|+\!+\rangle\) on each pair becomes \(\exp(-i\pi Z_x Z_y/4)|+\!+\rangle\). Measure \(Y_x,Z_y\) by a final one-site rotation on \(x\) and computational measurement. Their product has expectation one, since conjugating \(Y_xZ_y\) by the pair rotation gives \(X_x\). Each marginal is fair, so both outcomes are equal with probability one on every pair.

On a fixed anchor history the source receives a product of \(Z\) operators. Every pair before its final measurement is a product of \(X\)-eigenstates. All its measured bits are independent fair coins, including between pairs. Thus the event that all \(p-1\) pairs agree has probability \(2^{-(p-1)}\) on **each** history and in the dephased law, and probability one under the actual coherent circuit. This realizes the full \(2^{p-1}\) ratio. The event used for sharpness is a source correlation on the connected chain. The native witness bound above uses the original loss verifier on the high-girth covers.

Two independent calculations on one fully free signed source clause use every named quantum spin. One evolves the complete literal integer state vector; the other conditions the loss formula on anchor histories and sums their Gaussian-integer amplitudes. Across both printers 147,456 conditioned cost entries and 128 source atoms agree. With all spins initially plus, common \(X\) mixers of angle \(\pi/4\), and the two common cost phases \(\pi/2,\pi\) (positive sign convention), the coherent and dephased source laws have total variation \(1/16\) bare and \(25/2048\) decorated. The distant-pair and multi-pair controls evaluate 1,144,704 literal rows and 280 individual histories, with paths through length 41 and sharp factors through 32. On the double-cover fixtures 10,736 literal row supports and 576 actual frozen cone comparisons passed. [Independent path and complete state evolutions](../experiments/coherent_anchor_in_native_junction_phases.py) · [Literal echo and support checks](../experiments/check_coherent_anchor_in_native_junction_phases.py)
