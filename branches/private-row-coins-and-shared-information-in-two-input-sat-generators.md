# Private row coins and shared information in two-input SAT generators

Consider the genuine retained row law \(P\) and the successful event of the two-input theorem. Each output can now use any private randomization in addition to its two shared input bits. Conditional on the shared variables and chart, the row outputs have independent private randomness. A shared input site can occur in any number of outputs. A single product chart still satisfies \(H(P,Q)\le e^{-cm}\) uniformly over the actual signings and all \(1/256\le w\le1\), with a possibly smaller absolute \(c>0\). [Deterministic charts and the true finite-energy bound](two-input-boolean-generators-for-the-retained-sat-law.md)

### Four conditional probabilities per row

For each possible assignment \(z\) of the at most two shared variables, introduce an independent Bernoulli bit \(R_{i,z}\) with that row's output-one probability at \(z\). On a draw, return the bit at the realized address. Only one entry per row is used. This realizes the given conditional law exactly even when the original private sampling involved a continuous variable. A constant-probability-zero or -one entry may be fixed. In binary squarefree coordinates the output is
\[
                    \sum_z \mathbf1_{\{X_{\partial i}=z\}}R_{i,z}.
\]
Each indicator is the product of at most two Boolean literals, so every nonconstant term has degree at most three and uses sites from the row's list of at most six inputs. Pins of any shared bits or private table entries preserve this form. If a surviving row function uses a private variable, at least one nonconstant coefficient containing it occurs in that row alone. Such a row cannot participate in a formal dependency. The remaining deterministic functions on at most two shared sites have the graphic reduction with row lifts of weight at most two. The named-coordinate puncturing step therefore gives the same \(127p+q\ge m/64\) after deleting at most \(m/128\) rows.

Here is the requisite character bound after fixing high-occurrence and low-probability bits. Assume the remaining input probabilities are in \([s,1-s]\) and each input occurs in at most \(\Delta\) rows. In any binary linear combination of the row functions write \(t\) for its number of nonconstant monomials. At least \(t/7\) distinct monomials are maximal under support inclusion because a support of size three has at most seven nonempty subsets. Connect two variables if they appear in the same row. This graph has maximum degree at most \(5\Delta\), and each variable belongs to at most \(64\Delta\) possible monomials. Greedily select maximal monomials and remove those meeting the chosen support or a neighbor of that support. At least
\[
                  t/K\quad\text{survive in the selection},\qquad
                  K=7\cdot 3(1+5\Delta)\,64\Delta .
\]
After conditioning on all other sites, the coefficient on each full selected support stays one, as it has no strict superset in the polynomial. No monomial meets two selected supports. Each resulting independent block therefore takes each Boolean value with probability at least \(s^3\). The signed character has magnitude at most \(\exp(-2s^3t/K)\).

Apply the pivot-coordinate Fourier sum in the two-input proof with \(a=2s^3/K\). There are at most \(6m\) shared and private incidences. Among 768 nested bias and degree differences one has at most \(m/128\) incidences. Choose consecutive thresholds with \(6\sqrt{s_{i+1}}\le b(s_i,\Delta_i)/8\) and \(3\log2/\Delta_{i+1}\le b(s_i,\Delta_i)/8\), using the new \(a\) in \(b\). Summing the square roots of the extreme pin probabilities costs at most \(\exp(bm/4)\) as before. This proves the all-temperature conclusion, including mixtures with the square-root weight factor and \(o(m)\) informed row edits. This private randomness is independent between rows conditional on the shared bits. Joint private draws for a whole block constitute a different allowed dependence.

On the separate connected native Fano family, replacing each stochastic gate by its modal value at each shared address changes its marginal output with probability at most \(t\), where \(t\) is the variation distance of the seven-row block from its target. Indeed each row occurs in a true triple parity. Given the shared sites and other row-private draws, that parity prescribes one output, and its violation probability bounds the expected conditional minority probability from above. The modal chart is consequently within \(8t\) of the target. The deterministic Fano gap gives \(t\ge1/400000\). The disjoint-block proof then applies to stochastic charts as well. Three shared inputs per output still suffice on that family. [Fano block and matching upper](three-local-hot-rows-on-a-connected-native-fano-family.md)

### Sharp shared information cost for a full proposal

Let a countable chart label \(J\) have probabilities \(a_j\). Conditional on \(J=j\), the shared input bits may have an arbitrary joint law \(\nu_j\). Conditional on these bits, the private row draws are independent as above. Define \(T_j=D(\nu_j\Vert\bigotimes_v(\nu_j)_v)\) using natural logarithms. For sufficiently large \(m\) the least possible
\[
                       H(J)+\sum_j a_j T_j
\]
among full labelled-record proposals with reverse moment at most \(B\) is \(\Theta(m/B)\) for \(1\le B\le e^{cm/4}\). Correlation of the shared input law is charged after any unobserved internal randomization. The two upper constructions below use the actual target distribution.

For each \(j\) replace its shared input law by the product of its own single-site marginals and leave the row kernels intact, giving \(Q_j^0\). With \(L=cm\ge16\), the preceding theorem gives an event \(E_j=\{P\ge Q_j^0\}\) with \(P(E_j^c)+Q_j^0(E_j)\le e^{-L}\), by summing the smaller atom at each word. Intersect these events over the at most \(e^{L/2}\) heavy labels \(a_j\ge e^{-L/2}\), obtaining \(E\) of target mass at least \(1-e^{-L/2}\). Cauchy–Schwarz gives \(Q(E)\ge P(E)^2/B\ge1/(2B)\). If the light labels have mass at least \(1/(4B)\), then \(H(J)\ge L/(8B)\). Otherwise the joint event that the label is heavy and the output belongs to \(E\) has mass \(u\ge1/(4B)\) under the proposal. Its mass under the same label law and the product references is at most \(e^{-L}\). Relative entropy under the two input experiments is \(\sum a_j T_j\). Data processing to that event bounds it below by
\[
                      u[L-\log(e/u)]\ \ge\ L/(8B)
\]
in the given range. This is the heavy-label argument previously used for correlated bonds, now applied to the genuine thermal row record. [Original information transfer](correlated-bonds-on-joined-expanders.md)

For a construction using only correlated shared bits, take a single latent bit per row and give their joint vector the law \(Q=(1-1/B)U+(1/B)P\), with \(U\) uniform on all row words. Reading each bit gives moment at most \(B\), and \(T(Q)\le D(Q\Vert U)\le m\log2/B\) by convexity. Alternatively, keep the bits independent conditional on a label that specifies the uniform branch or the actual row word on the rare target branch. Its entropy is at most \(h(1/B)+m\log2/B=O(m/B)\). These are sharp information costs for full-record acquisition. Computing one included marginal to the decision accuracy is still open on general good folded inputs.

The finite checker enumerates 2,187 partial private tables and 3,504 exterior assignments for surviving maximal terms. Direct sums also verify 360 cubic characters, 60 conditional output atoms, and 24 rare-word and product-reference experiments. The heavy-label argument specializes the earlier correlated-bond transfer to genuine SAT row records. [Private-channel and entropy controls](../experiments/check_private_row_coins_on_two_shared_sat_bits.py) · [Earlier event and relative-entropy argument](correlated-bonds-on-joined-expanders.md)
