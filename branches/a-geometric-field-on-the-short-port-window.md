# Reading one occurrence port under a geometric field

On the complete doubled SAT image, a computable weight on the first copy's raw occurrence ports makes **one specified port** equal the SAT decision with probability \(1-\exp(-\Omega(N))\). Here \(N\) is the number of selectors. The weight uses unary factors and a path of binary factors. Either exact exclusions or strictly positive rational entries suffice. All other physical variables are summed with their original weights. The conclusion holds on every legal physical order and at every originally admissible fixed strength, for sufficiently large inputs on the proper three-literal frontend. Sampling this reweighted ensemble remains open.

A fixed-strength endpoint expander now realizes the designated bit's decision gap with linear growth. Bounded contacts on unencoded raw bits give the complete nested path exponentially small probability. The endpoint construction retains the original free-copy weights and quantifies the effect of a one-ring insertion. [Fixed-strength readout](a-fixed-strength-port-readout-from-the-two-window-endpoints.md)

## A single normalized ensemble

Let \(p_0,\ldots,p_K\) be the successive first-copy masks in the short decision window. Each step changes one distinct port from zero to one. Let \(u_i\) be the port changed at step \(i\), and \(Z_j\) the full unnormalized physical mass at \(p_j\). Use \(\kappa=\log_2(1/\lambda)\), where \(\lambda\) is the compiler's rational violation penalty. The short-window result gives \(3N\le\kappa K\), \(\kappa\ge21504\), and the following three bounds. On NO, \(Z_j/Z_{j-1}\le4\lambda\) for all \(j\). On YES, \(Z_K/Z_0\ge2^{-113\kappa K/128}\). On either promise, changing one raw port at any fully specified first-copy mask changes its mass by a factor between \(2^{-2\kappa}\) and \(2^{2\kappa}\). The hypotheses include a fixed bound on occurrences. The short-window construction handles the finite smaller sizes separately. [Mask constructor, endpoint theorem and single-port bounds](a-short-window-of-native-port-queries.md)

Set \(b=\lfloor15\kappa/16\rfloor\), \(F=2^b\), and \(h=\lceil K/128\rceil\). Fix the ports outside the window to their common values in the masks. On the ordered window ports require \(x_{u_i}\ge x_{u_{i+1}}\), and weight every one there by \(F\). There is exactly one allowed mask with \(j\) leading ones, and its weight, including the physical completion, is
\[
                  X_j=F^j Z_j .
\]
There is no division by an individual mask's partition. The event \(x_{u_h}=1\) is precisely \(j\ge h\). All constants and the designated port follow from the printed input. With rational \(\lambda\), integer comparison of \(2^{16b}\) with \(\lambda^{-15}\) finds the field without transcendental arithmetic.

On NO, \(X_j/X_{j-1}\le u=4\lambda F\le 2^{-\kappa/32}\). The sum of the tail starting at \(h\) is at most \(u^h\) times the sum starting at zero, by matching the \(j\)-th term to the \((j-h)\)-th. Thus
\[
                 \Pr_{\rm NO}(x_{u_h}=1)\le 2^{-\kappa K/4096}.
\]
On YES the endpoint alone weighs at least \(2^{(7\kappa/128-1)K}X_0\). The single-port bound gives \(X_j/X_0\le2^{3\kappa j}\) at every intermediate mask. Each of the \(h\) terms with the readout zero has \(j<K/128\). Dividing their sum by the endpoint lower bound yields
\[
                 \Pr_{\rm YES}(x_{u_h}=0)
                    \le h\,2^{-(\kappa/32-1)K}
                    \le h\,2^{-\kappa K/64}.
\]
The intermediate ratios on YES may vary arbitrarily within the stated bounds. Since \(\kappa K\ge3N\) and \(K\) is at most the number of ports, both error bounds decay exponentially in \(N\).

## Positive factors on the raw bits

Let \(L\) be the total number of first-copy ports, including those outside the window. At a first-copy word \(x\) count the disagreements with \(p_0\) outside the window and the adjacent \(01\) patterns inside it. Write their sum as \(D(x)\). Replace the entire raw prior by the positive weight
\[
             F^{\sum_{i=1}^K x_{u_i}}\,\tau^{D(x)},
             \qquad \tau=(\lambda^4/2)^L .
\]
This form releases every first-copy port. It leaves the \(K+1\) path weights intact. Any other mask has physical mass at most \(\lambda^{-2L}Z_0\), by flipping the differing sites one at a time. Its field factor is at most \(\lambda^{-L}\) and its violation factor is at most \(\tau\). Summing at most \(2^L\) masks bounds their total mass by \(\lambda^L Z_0\). The hard-path ensemble is the soft ensemble conditioned on a legal mask. Their total variation distance, including all hidden variables, is at most \(\lambda^L\). Each stated readout error increases by at most this amount.

The positive penalty has bit length polynomial in the explicitly represented input at fixed strengths. Its magnitude depends on \(L\). These are additional raw factors on the specified physical law. Implementing them within the original fixed-strength compiler and sampling the reweighted ensemble efficiently remain open.

## What sampling or counting would supply

At sufficiently large sizes a draw within total variation \(1/4\) of the reweighted target already decides SAT with bounded error by reporting \(x_{u_h}\). A uniform bounded-error polynomial-time quantum procedure supplying that draw, or the designated bit with comparable accuracy on both promises, would give \({\rm NP}\subseteq{\rm BQP}\). Under the external premise \({\rm P}={\rm BQP}\), it would give \({\rm P}={\rm NP}\). No such procedure is established here.

The hard-path partition relative to \(Z_0\) is at most \(1/(1-u)\) on NO and at least \(2^{(7\kappa/128-1)K}\) on YES. The positive version adds at most \(\lambda^L\) to the NO upper bound. Consequently \(10\%\) relative estimates of the reweighted mass and the cold mass distinguish the promises by comparing their ratio to two for all sufficiently large inputs. The cold relative counter is already available on the elementary packet order used in the cited construction. The static readout needs no such counter. [Cold-anchor relative count and its layout hypotheses](exact-completion-at-a-cold-port-anchor.md)

The checker builds the unary and pair factors from the existing window constructor, compares their direct weights with the one-dimensional sums, verifies the tail bounds with exact rationals, and checks the normalization in both transfer directions on a small doubled physical ring. The small ring tests the weight identity at weak parameters. The original-strength error estimates follow from the inequalities above. [Implementation and controls](../experiments/geometric_port_mask_ensemble.py)

    python3 -B experiments/geometric_port_mask_ensemble.py
