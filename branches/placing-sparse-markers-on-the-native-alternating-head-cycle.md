# Sparse equivariant markers with a deterministic gap on the head cycle

Let \(k\) be the cycle length and \(L=2^d\ge2\), with \(2L<k\). There is a translation-equivariant rule using independent site seeds that places a marker within \(4L-4\) steps to the left of **every** site, counting distance zero. Its expected number of markers is at most \(3k/L\). The worst gap \(4L-3\) between consecutive markers is attained on periodic inputs. The rule uses only two disjoint parity measurements per scale. This gives the alternating-head circuit a set of sites to visit with a deterministic limit on each local search and a constant-probability \(O(k/L)\) bound on the total visits. [Native cycle and target law](alternating-heads-in-native-phase-circuits.md)

## Cyclic construction

Run the scales \(R=L,L/2,\ldots,2\) in that order. At site \(i\) let \(c_R(i)\) be a Bernoulli bit of mean \(1/R\), independent over scales and sites. A scale sends a flag to \(i\) if at least one of the following two parities is one:
\[
 \bigoplus_{u=1}^R c_R(i-u),\qquad
 \bigoplus_{u=R+1}^{2R}c_R(i-u).
\]
All addresses are modulo \(k\). A candidate \(c_R(i)=1\) places a marker at \(i\) if no earlier scale sent \(i\) a flag. After scale two every site still lacking a flag places a marker. Take the union of these marks. Every candidate participates in both parity computations even if its own mark was suppressed. This detail allows both the deterministic coverage proof and the density calculation. The output is unchanged up to the same rotation if the input rows are rotated. [Reference implementation](../experiments/equivariant_sparse_markers.py)

If a terminal candidate or any earlier candidate is suppressed, one of the nonzero parities supplies an actual candidate at a strictly earlier scale \(R\), at most \(2R\) steps back. Following these predecessors stops at a marker. The total distance traveled is at most \(\sum_R2R=4L-4\). Thus every cyclic gap is at most \(4L-3\) and at least \(\lceil k/(4L-3)\rceil\) sites are marked.

For sharpness take period \(G=4L-3\). In each period put just one raw candidate at each scale, at position \(t_R=\sum_{S>R}2S\). Each such candidate flags the next \(2R\) sites: its own copy of the period supplies exactly one bit to one of the two windows, as \(2R<G\). These contiguous flagged intervals partition offsets \(1,\ldots,G-1\). Every later candidate is suppressed and no flag reaches a period start. The marker set is precisely the period starts. Repeating this construction on any even multiple of \(G\) gives the sharp distance on an even head cycle.

## Exact density

For a single site at scale \(R\), its candidate and the two windows are independent. The probability of even parity in each window is
\[
 a_R=\tfrac12\big[1+(1-2/R)^R\big].
\]
If \(p_L\) is the probability of marking a fixed site starting at scale \(L\), independence of future rows gives the exact recursion
\[
 p_1=1,\qquad p_R=1/R+(1-1/R)a_R^2p_{R/2}.
\]
The first term counts a mark whether or not the site is flagged at the current scale. Since \((1-2/R)^R\le e^{-2}<1/7\), \(a_R^2<16/49<1/3\). Induction gives \(p_L\le3/L\). In fact for \(L\) tending to infinity through powers of two,
\[
 Lp_L\ \longrightarrow\ \frac{1}{1-(1+e^{-2})^2/2}.
\]
To see convergence, multiply the recursion by \(R\). The coefficient of \((R/2)p_{R/2}\) converges to \((1+e^{-2})^2/2<1\) and is bounded by \(2/3\). Iterating and bounding the geometric tail proves the limit. The marginal does not depend on \(k\) once \(k>2L\).

In particular the same unconditioned output simultaneously has cyclic gaps at most \(4L-3\) and at most \(12k/L\) markers with probability at least \(3/4\). Coverage can be evaluated on every seed, including the all-zero rows which mark all sites. Exhaustion of 262,368 finite schedules verifies both coverage and equivariance. Weighted enumeration gives \(p_2=5/8\) and \(p_4=12527/32768\). The checker also reconstructs suppression paths and attains the sharp gap through \(L=64\). [Exact checks](../experiments/check_equivariant_sparse_markers.py)

## Actual native marker circuit

At each translate, initialize \(d\) raw first-path bits independently with the specified one-site amplitudes. Keep the shared anchor, head scratch and second path vertices at zero. Use two scratch leaves for the parities. Shift the raw bit array one site to the right \(2R\) times, adding it to the first scratch leaf for the first \(R\) shifts and the second for the next \(R\). Add their Boolean OR to a saved flag using two CNOTs and a Toffoli. Reverse the shifts and additions to restore both scratch leaves and the raw array. This works coherently for every computational-basis input.

Once all flags are recorded, a live-prefix bit is true at \(i\) precisely when neither a raw success nor a flag has previously occurred there. While it is true, an own candidate marks the site; otherwise the flag can suppress all later candidates. A live terminal marks the site as well. These cases are disjoint, so the circuit can add each of them to one output bit by XOR. Reverse the live-prefix and flag computations after using them. The raw bits and output marker remain; every other workspace bit, including each head, returns to its initial zero.

The native endpoint rows implement CNOT through the head in either direction. A leaf shift uses two swaps. A leaf-to-leaf XOR uses three cost pulses, and a Toffoli on three first-path bits uses 18 by computing the parity phases through the head. These are the same literal signed endpoint gates in the bare and decorated printers. The resulting marker generator uses \(3d+4\) first-path leaves per edge, within the available \(4\lceil\log_2k\rceil\), and exactly
\[
       72\sum_{R=L,\ldots,2}R+174d+3=144(L-1)+174d+3
\]
translation-equivariant native cost layers. Its cost is linear in the coverage radius. It uses zero anchor rotations. For the even cycle at \(k=6,L=2\), the checker replays every raw word; across sizes it tests 706 complete marker permutations with scratch restoration. Separate tests re-read 9,472 original signed endpoint phases and check 132 local unitary columns with exact cyclotomic arithmetic. [Native gate compiler and checks](../experiments/native_sparse_marker_pulses.py)
