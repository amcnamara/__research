# Exact ten-site variation for two-thirds SAT passage

Consider any emitted word law on the eleven-pivot cell that preserves the supplied pins and parities and passes the native cutoff with probability at least two thirds. Its most distinguishable ten-site window on the first shore has total variation from uniform at least **0.0000306619401602** for even vulnerable parity and **0.0001796028986289** for odd parity, with the displayed lower decimals rounded down. Both infima are attained. The smaller sharp tolerance is over seven times the earlier sufficient \(1/250000\) bound. One randomized test selects ten physical names before reading the sampled word. It achieves this worst-case acceptance gap for every qualifying law. [Exact rational tables](../experiments/parallel_sat_local_variation_certificates.json) · [Ten-site observation](../experiments/variation_needed_for_local_parity_sat_passage.py)

## The finite variational problem

Let \(f(i,j)=1_{\min(i,j)\le6}\) on the unordered pairs of fifteen-site vulnerable counts with the required parity. Every passing physical word has \(f=1\). The received signed bijection attains passage on every pair with \(f=1\). Permuting each bank and exchanging the banks preserves \(f\) and cannot increase the largest ten-site variation. Thus it suffices, for a construction, to choose a nonnegative probability table \(q\) on those pairs. The lower bound applies to arbitrary laws through the same symmetrization. [Sharp nine- and ten-site calibration](ten-site-calibration-at-the-signed-parallel-sat-passage-threshold.md)

For a ten-site window meeting the two banks in \(a,b\) sites, take \(a\le b\), \(a+b=10\), and let \(e=(u,v)\) be its observed vulnerable counts. Write
\[
 H_{a,u}(i)={i\choose u}{15-i\choose a-u}/{15\choose a},\qquad
 P_{s,e}(i,j)=\tfrac12\{H_{a,u}(i)H_{b,v}(j)+H_{a,u}(j)H_{b,v}(i)\},
 \quad s=(a,b).
\]
Binomial coefficients outside their range are zero. The reference law is \(U_{s,e}={a\choose u}{b\choose v}/2^{10}\). Within a bank ordering, individual bit patterns with the same counts have equal probability, both under the exchangeable construction and under the reference law. The total variation of the count table therefore equals that of all 1,024 individual bit patterns.

Minimize \(\max_s\operatorname{TV}(\sum q_{ij}P_s(i,j),U_s)\) over \(q\) with \(\sum f q\ge2/3\). The rational primal tables use 31 even-parity and 22 odd-parity count atoms. They each pay exactly two-thirds passage. In the maximizing local split, and in fact in all six splits, they have exactly the variation recorded in the certificate. Marginalization bounds every smaller window by the same radius.

## One test witnessing the lower bound

The dual gives nonnegative split probabilities \(\lambda_s\) summing to one, scores \(0\le h_{s,e}\le\lambda_s\), a constant \(A\) and a nonnegative reward \(B\). On every feasible count pair the rational numbers satisfy
\[
       \sum_{s,e} h_{s,e}P_{s,e}(i,j)\ \ge\ A+Bf(i,j).
\]
Sample the split with probabilities \(\lambda_s\), choose the order of the banks fairly, and select uniform subsets of the two prescribed sizes. Read the ten exterior bits from the actual numbered physical word, undo their literal signs and count \(e\). Emit a one with probability \(h_{s,e}/\lambda_s\). All ten addresses are selected before any of these ten reads. The reference acceptance is \(R=\sum_{s,e}h_{s,e}U_{s,e}\). A law with passage at least two thirds has acceptance at least \(A+2B/3\). Because each split’s score lies between zero and one after division by its weight, this also certifies that some ten-site marginal has total variation at least \(A+2B/3-R\).

| Vulnerable parity | Reference acceptance \(R\) | Exact gap, shown numerically | Positive count atoms |
|---|---:|---:|---:|
| Even | 0.473914649545 | 0.00003066194016023335 | 31 |
| Odd | 0.496956363671 | 0.00017960289862893941 | 22 |

The attaining word law places each possible window at precisely this distance from uniform. Any test that chooses up to ten first-shore addresses independently of the new word and processes their values has acceptance advantage at most this distance on that law. The displayed randomized observation is therefore minimax optimal in this input model. If all ten-site variations are strictly smaller than the parity's radius, two-thirds passage is impossible. At equality the supplied distribution reaches two thirds. The observation uses the actual conditional parity; an algorithm given a mixture of unknown parities is a different test.

The numerical linear program was used only to propose the active cells and inequalities. Exact integer linear systems of orders 32 and 23 recovered rational primal and dual candidates. A separate verifier recomputed every local variation, every payoff bound and the primal-dual equality without a numerical solver. It additionally rejected an overpaid passage reward. The receiver sampled or constructed 404 complete physical words over both original files, including every positive count atom at both bank orders where distinct. The code made 3,960 actual named-bit reads with ten different source names per observation. Both stored stream hashes, the literal scores and the incoming pins and parities were checked. The same signed file admits a deterministic perfect word and the fully uniform first marginal has the lower one-cell passage previously computed. [Native callback and rational verification](../experiments/check_ten_site_variation_on_the_numbered_sat_cell.py) · [Full-uniform comparator](passage-probabilities-for-correlated-uniform-parity-sat-words.md)

Four Python suites covering the optimal observer, the window-order comparison and both parent word readers passed from a clean archive of signed 04c25aa1. Lean 4.19.0 also reproduced the bank partition bound. This result contributes to family 947. [Catalogue](../catalogue/results/941.md#result-947)
