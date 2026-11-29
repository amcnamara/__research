# Full native sampling on decoded balanced vote layers

The two five-row printers at \(t=2^{-256}\) admit exact expected-polynomial-time sampling and a deterministic fully polynomial relative approximation scheme for their absolute partition functions on the good ordinary balanced vote layers. The algorithm starts with the signed microscopic rows and returns values on every received name. The result is simultaneous over the legal reserved signs and matching, site switches, and row, literal and variable permutations on the same good scopes. The source has \(n\) sites per shore, \(s=Dn\) clauses and the original sufficiently large fixed degree \(D\). These scopes have probability \(1-o(1)\) under the original construction. The goodness hypothesis and its probability come from the earlier source theorem. [Type kernels and nearest-center source gap](which-pair-directions-identify-the-original-vote-types.md) · [Construction of the ordinary layers](signed-literal-votes-at-a-wrong-parity-minimum.md)

## Recovering the four centers and their thermal weights

Signed reprinting recovers a source and a bijective signed map back to the received native coordinates. The homogeneous incidence kernel identifies the three shores. The two-dimensional unsigned binary pair kernel on each shore identifies its unordered type halves. Taking all eight orientations of the actual literal vote and checking the printed OR rows finds a word of loss zero. Its four even whole-shore translations form \(G\). Every perfect candidate belongs to this same translate class on the good event. Some of the four centers can have positive loss after marking a matching. Keep all four and retain their individual thermal weights. The centers have mutual distance \(2n\). For every source word \(y\) and every nearest \(g\in G\), the earlier result gives
\[
                       V(y)-V(g)\ \ge\ (D/25)|y\oplus g|.
\]
Here \(V\) counts failed source clauses. Finding a perfect word supplies the center list. The remainder of the argument prices the full physical distribution. [Microscopic decoder and signed reprint](../experiments/recovering_signed_five_row_paths.py) · [Source certificate](which-pair-directions-identify-the-original-vote-types.md#why-the-candidate-list-contains-every-witness)

Let \(h_j\) be the sum over all private names of one printed source row with \(j\) true literals and either fixed value of the anchor. The literal table gives \(h_j=2\,\mathrm{clause\_weight}(1^j0^{3-j},t)\). The factor two counts the closing pad. Define \(u_j=h_j/t^{[j=0]}\). Exact substitution in these four rational numbers gives \(0<\max u_j<8\min u_j\) for both printers. Write \(H(y)=\prod_e h_{j_e(y)}\). Changing \(k\) sites affects at most \(Dk\) row factors. For each nearest center,
\[
       H(y)/H(g)\le 8^{Dk}t^{Dk/25}\le 2^{-7Dk}.
       \tag{1}
\]
The global native partition is \(2Z\), where \(Z=\sum_y H(y)\). The remaining factor two counts the shared anchor once. [Literal singleton enumeration and polynomial](../experiments/check_sat_loss_at_five_row_junctions.py)

## Covering every word by connected defects

Join raw sites that occur in a common source clause. This graph has maximum degree at most \(2D\). For any finite set of binary centers, the condition for \(g\) to be a nearest center to \(g\oplus S\) is
\[
       2|S\cap(g\oplus h)|\le |g\oplus h|
                    \quad\text{for each center }h .
       \tag{2}
\]
It follows by subtracting the two Hamming distances. If \(S\) satisfies (2), every subset of \(S\) satisfies it. Ties use the weak inequality.

In the chart for \(g\), give a nonempty connected set \(C\) activity \(H(g\oplus C)/H(g)\) when \(C\) satisfies (2), and activity zero otherwise. Compatible sets are disjoint and nonadjacent. No row can meet two components of \(S\), so their ratios multiply to \(H(g\oplus S)/H(g)\). The chart therefore gives the *exact same* unnormalized weight \(H(y)\) to each word it admits, upon multiplying by \(H(g)\). In particular, each nearest chart admits the word because all its components pass (2). A nonnearest chart can admit a word too. This matters for normalization and for the final draw.

Each admitted component obeys (1) when tested alone. Use uniform rational proposal rate \(r=1/[32(2D+1)^2]\). Its closed-neighborhood sum is at most \(1/32\), and \(2^{-7D}\le r\) at the registered degrees. The activity is accordingly at most \(r^{|C|}\). It can be computed by tallying the four literal types and raising known integer row weights to the differences of their counts. The integers have polynomial bit length. The weighted polymer sampler on induced subgraphs now gives exact expected-polynomial-time draws and deterministic relative insertion-ratio intervals at polynomial cost for fixed \(D\). Its hypotheses hold for every induced host with the original activities. The same construction underlies the earlier known-parent physical sampler. For the general low-temperature contour-counting context see Helmuth, Perkins and Regts, published in *Probability Theory and Related Fields*, arXiv v4, June 2023. [Weighted gas and complexity proof](physical-xor-tables-with-the-parents-supplied.md) · [Algorithmic Pirogov–Sinai theory](https://arxiv.org/abs/1806.11548v4)

Let \(Z_g\) denote the gas partition without its prefactor. Choose a chart in proportion to \(H(g)Z_g\), using the exact vacancy-coin selector, then draw its components. Keep the word only if the chosen center is its lexicographically first nearest center. Exactly one term of weight \(H(y)\) survives for every \(y\). Writing \(Z_*=\sum_g H(g)Z_g\), the acceptance probability is \(Z/Z_*\ge1/4\). All prefactors are available up to a common scale, even for imperfect centers. Finally draw the fair anchor and the exact conditional path, helper, decoration and pad bits on each printed row, and map them back to the received names. This gives reverse second moment \(C=1\) on the full law. The cover and the \(1/|G|\) acceptance bound apply to any finite computable center list with the same factorization and component activity bound. [Exact chart selector](../experiments/known_parent_xor_gas.py) · [Named conditional completion](../experiments/winding_at_signed_five_row_junctions.py)

## Deterministic absolute counts

If \(g\) admits a word owned by another center \(h\), then \(|y\oplus g|\ge |g\oplus h|/2=n\). Multiplying (1) component by component gives \(H(y)\le H(g)2^{-7Dn}\) throughout this part of the chart. There are at most \(2^{3n}\) raw words per chart, and \(\sum_g H(g)\le Z\) since the centers are distinct. Consequently
\[
                  Z\le Z_*\le(1+\delta)Z,\qquad
                  \delta=2^{-(7D-3)n}.
                  \tag{3}
\]
This also improves the acceptance bound to \(1/(1+\delta)\).

For \(4\delta\le\epsilon\le1\) give each of the \(3n\) insertion ratios per chart relative width \(\epsilon/(24n)\), telescope, multiply by the prefactors and add the four lower and upper bounds. Divide the lower sum by \(1+\delta\), then multiply both ends by two. The resulting absolute native interval has upper/lower ratio at most \((1+\epsilon/4)\exp(\epsilon/8)\le1+\epsilon\). When \(\epsilon<4\delta\), enumerate all raw assignments and sum their exact weights. The number \(2^{3n}\) is then smaller than \((4/\epsilon)^{3/(7D-3)}\). The row products already sum every microscopic assignment. Both precision regimes are polynomial in the printed length and \(1/\epsilon\).

The ordinary constructor is a promise algorithm. It checks the signed reprint, structural kernels, orientations, and literal witness. Its sampling guarantee on a growing family uses the uniform nearest-center inequality above. The optional \(\mathrm{verify\_gap}\) path checks that inequality exhaustively on the raw cube and rejects a failure. Perfect-word recognition alone would allow inputs violating it. The verifier test includes a reduced 64-row instance where this happens. The result covers the specified source ensemble. Constructing the needed centers and establishing a gap for arbitrary SAT inputs remain open. [Sampler and absolute counter](../experiments/sampling_decoded_balanced_vote_layers.py) · [Exact masses, cover comparisons and full printed draws](../experiments/check_sampling_decoded_balanced_vote_layers.py)

The finite replay checked 42,672 center/word memberships on sparse host graphs. It included 2,413 tied words and 6,797 words admitted by an extra chart. On a reduced 96-clause source with two marked rows, direct enumeration checked all 512 chart atoms across the two printers and all six absolute count intervals, including exact enumeration at fine precision. On an ordinary 3,072-clause packet with twelve stubs per participating half-site, the two shuffled microscopic inputs had 58,368 and 76,800 rows. Four full draws on each filled all 30,727 and 39,943 received names respectively. Each printer produced both anchor values on the fixed tapes. These are finite tests at one packet; the asymptotic guarantee uses the original sufficiently large fixed degree.
