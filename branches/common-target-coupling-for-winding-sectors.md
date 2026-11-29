# Exact winding sector selection with a shared proposal target

Suppose a positive finite mixture has \(M\) sectors of unknown masses \(Z_i\). For each ordered pair \(i\ne j\) suppose we can draw a fresh acceptance coin with probability \(a_{ij}\), satisfying
\[
 Z_i a_{ij}= Z_j a_{ji},\qquad
 \max(a_{ij},a_{ji})\ge c>0.
\]
An exact sector draw uses \(O(c^{-1}M(1+\log M))\) such coins in expectation. It uses neither the masses nor a ranking of the sectors. For the native winding-path sampler the bidirectional annealed bridge supplies \(c=1/16\). With \(k\) failed paths at most \(4^k\) sectors give exact full sampling in expected \(4^k 2^{O(B)}\operatorname{poly}(s)\) time. Here \(B\) is the maximum ternary-scope multiplicity, \(s\) counts source clauses, the feasible center roles are fixed, and the construction allows supplied original-site pins on either registered printer at \(t=2^{-256}\). The existing randomized relative count already takes \(4^k 2^{O(B)}\operatorname{poly}(s,1/\epsilon,\log(1/\alpha))\) time at failure probability \(\alpha\). [Native sectors and annealed acceptance proof](minimum-cost-windable-path-covers.md) · [Exact sector selector](../experiments/common_target_sector_coupling.py)

The one-pin construction in signed 29528666 reduces the actual sector count to \(M=2^b\), where \(b\le2k\) is the number of exposed interior bits after optimizing among minimum-defect covers. On the tested \(BB\) packet alphabet \(b=k\). The symmetric bit-noise bridge there has the same stepwise log-oscillation bound as the two-pin bridge. Hence exact full sampling takes expected \(2^b2^{O(B)}\operatorname{poly}(s)\) time, matching the sector exponent of the randomized relative count. The distinct compatible-corner gas also gives polynomial sampling on its registered extensive torus family. [One-pin sectors and winding-preserving interpolation](minimum-cost-windable-path-covers.md#one-interior-pin-and-a-bridge-through-constant-tensors)

## One target for all current states

Draw one target \(J\) uniformly among all \(M\) labels. Fix \(J\). For every other \(i\), send \(i\) to \(J\) on acceptance of an independent \(i\to J\) coin and otherwise fix \(i\). This describes a random map on the whole label set. Its one-point kernel has off-diagonal entries \(a_{ij}/M\), so the normalized masses are stationary by detailed balance. In a forward composition expose the map only on the current image. All unqueried coins have independent completions to a full map.

Let \(b\) be the current image size and \(b'\) its size after one map. Always \(b'\le b\). When the target lies in the image, each accepted arrow from a different image point removes one point. Each unordered pair in the image contributes at least \(c/M\) to the expected decrease, giving
\[
 \mathbb E[b-b'\mid{\cal I}]\ \ge\ c\,b(b-1)/(2M).
\]
This estimate uses no bound on the ratios \(Z_j/Z_i\). For \(b>1\), on a decrease,
\[
 1/b'-1/b\ \ge\ (b-b')/[b(b-1)],\qquad
 H_{b-1}-H_{b'-1}\ \ge\ (b-b')/(b-1),
\]
where \(H_0=0\). Both inequalities hold with equality zero on a hold. Telescoping up to a bounded time or coalescence and then increasing the time gives a mean coalescence time at most \(2M/c\). The expected sum of the live image sizes before coalescence is at most \(2M H_{M-1}/c\). This second estimate counts the actual bridge calls needed to trace all starting points.

## Independent blocks in backward chronological order

Compute a forward block of \(L=\lceil4M/c\rceil\) independent maps starting with all labels. Its total expected charge in live sources is at most \(2M H_{M-1}/c+L\), including the single trajectory continued after coalescence. By Markov's inequality the block is constant with probability at least \(1/2\). To form its input-to-output map, store the list of origins at each live label. Scan only live labels at each step. Combine accepted fibers into the largest arriving list. Each copied origin then belongs to a list at least twice as large as before. This costs at most \(M\lfloor\log_2 M\rfloor\) element copies per block, plus the live scans and one final traversal. Label indices and uniformly random targets use \(O(1+\log M)\) bits each.

Start with a one-step newest block; a constant map here completes the draw in one step. If its map is not constant, generate fresh length-\(L\) blocks going back in time. With a known suffix map \(S\) and a newly generated older block \(D\), replace \(S\) by \(S\circ D\). Stop when its image is a singleton. Each older block is independent of the decision to request it. The expected number requested is at most two. To prove exactness, fix any number of blocks, start a stationary label independent of their maps at the oldest endpoint, and run it forward. Its final law is stationary. On coalescence by that horizon the reported image is its final label for every start. The probability of disagreement tends to zero with the number of blocks. Thus the common image at stopping has exactly the normalized sector law. The singleton case needs no calls.

For the winding application, each acceptance bridge in either direction takes \(2^{O(B)}\operatorname{poly}(s)\) expected time. Conditional on any history, the next requested bridge has this same uniform upper bound. The bound on their expected number therefore transfers to expected bit time even when an individual bridge cost depends on its outcome. One fresh exterior given the sampled sector, followed by the true conditional of the internal and private bits given that exterior, gives a full draw with reverse second moment one. The small-exterior case can continue to select a sector by exact enumeration. Any smaller certified sector decomposition with the same bidirectional guarantee substitutes its own \(M\) in this result. [Sampling entry point](../experiments/correcting_failed_three_scope_paths.py)

## Short blocks for the native annealed bridge

The original two-pin bridge has a favorable-direction acceptance floor of \(7/8\). Consequently the sector constructor may use blocks of \(\lceil32M/7\rceil\) steps. This estimate also applies to any replacement bridge satisfying the same step bound. Let \(P\) be the product law of the forward auxiliary draws and \(Q\) that of the reverse draws listed in forward order. Then \(Q/P=R/\mathbb E_P R\). In the favorable direction \(\mathbb E_P R\ge1\), so the mean acceptance is at least \(\mathbb E_P\min(1,Q/P)=1-\|P-Q\|_{\rm TV}\).

The bidirectional bridge uses \(m_0\) intervals of \(K\) linear steps. Consecutive local table ratios lie in \([(1+1/K)^{-1},1+1/K]\) on every word. For a single log ratio \(U\), the log moment generating function has second derivative equal to its tilted variance, which is at most \((\sup U-\inf U)^2/4\). Integrating twice and using independence across the \(m_0K\) steps yields
\[
 D(P\|Q)=\log\mathbb E_P R-\mathbb E_P\log R
 \ \le\ (m_0K)\,[2\log(1+1/K)]^2/8\ \le\ m_0/(2K).
\]
The log-sum inequality on the positive and negative parts of \(P-Q\) reduces the divergence to a binary one, which is at least twice squared total variation by the second derivative bound \(1/[p(1-p)]\ge4\). Thus favorable acceptance is at least \(1-\sqrt{m_0/(4K)}\), equal to \(7/8\) at the published \(K=16m_0\). A constant bridge accepts in its favorable direction with probability one. This derivation uses only the auxiliary draws whose likelihood depends on the exterior. Deterministic scalar changes can be included in \(R\) and have zero log oscillation.

## A sharp cost example with unary winding tables

For this implementation the logarithm in the number of bridge calls is necessary, even with fixed positive unary tables. Use \(m\) binary label bits, \(M=2^m\), and \(m\) binary exterior bits. For sector \(x\), give exterior \(y\) weight \(\prod_i A_{x_i}(y_i)\) with \(A_0=(8,24)\) and \(A_1=(3,1)\). All factors wind. At Hamming weight \(j\), the sector mass is \(32^m8^{-j}\). One available acceptance coin is ordinary Metropolis for these masses, with one direction accepted surely on each pair. The following lower bound holds for any reversible acceptance coins with these masses when the algorithm calls the coin at each live source distinct from the target.

Write \(N_j=\binom mj\). A single label \(x\) at weight \(j\) leaves in one step with probability at most
\[
 p_x \le M^{-1}\left(\sum_{l\le j} N_l+\sum_{l>j} N_l 8^{j-l}\right).
\]
Indeed \(a_{xy}\le\min(1,Z_y/Z_x)\). For \(\lceil m/4\rceil\le j\le\lfloor m/3\rfloor\), successive binomial coefficients going down have ratio at most \(1/2\), and the weighted coefficients going up have ratio at most \(3/8\). Thus \(p_x<3N_j/M\). Each such initial label stays at itself throughout the first \(t\le M/(6N_j)\) maps with probability at least \(1/2\). Unmoved labels are distinct image points, regardless of their dependence under the shared targets.

Sum these survivors over times \(0\le t<M\) of one full block. Each of the indicated layers contributes at least \(M/12\) in expectation by summing through \(\lfloor M/(6N_j)\rfloor\). There are \(\Theta(m)\) layers. At most one live label per step avoids its coin by being the target, so at most \(M\) is lost from this lower count. The one-step newest block triggers another block except with probability at most \((9/16)^m\): if the all-zero label stays and is not the target, its image and the target remain distinct. Union bounding the event that it is the target or leaves uses \(\sum_l N_l8^{-l}/M=(9/16)^m\). The next block is independent and includes at least \(M\) forward steps. The resulting \(\Omega(M\log M)\) expected calls match the upper bound at fixed \(c\). This prices the full-image block implementation in the positive-table oracle model. The example's product masses are explicit and can also be sampled directly when that representation is used. [Finite coupling and layer checks](../experiments/check_common_target_sector_coupling.py)

## Reproducible controls

Exact enumeration checks two 16-step auxiliary bridges with 65,536 binary records each, including detailed balance after the accept/reject test. For three-sector laws the checker tests the live-set drift and the probability law of compositions. Across 288 prescribed target-and-coin sequences, evaluating only live labels gives the same maps as advancing every original label, with 2,603 distinct live-source calls. One witness sequence forces the newest map to retain two images and the older block to coalesce, so reversing the chronological composition would return the wrong label. The fixed-table residence estimates are checked over 58 binomial layers. On a separate nine-row signed source with one failed path, each printer's four unnormalized sector masses agree with enumeration of all 128 source assignments. These finite observations test the acceptance kernel and coupling separately from the positive-table expected-runtime argument. [Checker](../experiments/check_common_target_sector_coupling.py)

    python3 -Bu experiments/check_common_target_sector_coupling.py
