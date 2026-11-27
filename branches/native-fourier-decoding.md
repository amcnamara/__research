# Decoding the Fourier labels of a signed NAE verifier

Consider the bounded-occurrence signed NAE stage of the guarded SAT reduction, with \(N\) tests on \(n\) used Boolean sites and loss \(V(x)\). Decoded quantum interferometry (DQI) prepares local Fourier labels coherently, computes their shared syndrome, and seeks to erase the labels before Fourier measurement. Here the natural label is a choice among four even subsets of a native triple: the empty subset and its three pairs. On this alphabet the optimal single-label decoder for the positive local filter is a polynomial-time minimum join in the **actual incidence graph**. Its probability of recovering the transmitted label string is nevertheless exponentially small throughout the guarded reduction at sufficiently low temperature. This persists for arbitrary per-clause phases on the three allowed relative assignments. [Jordan et al., published DQI algorithm, Nature 2025](https://doi.org/10.1038/s41586-025-09527-5) · [Cycle codes and DQI, September 2026 preprint](https://arxiv.org/abs/2609.40036) · [Guarded reduction](contextual-plane-relaxation.md)

## The exact Boolean word amplitude

Write the relative bits of a triple as \(y=(x_i+x_j,x_i+x_k)\in\mathbb F_2^2\). Its literal polarities give one forbidden value of \(y\). Use a function with magnitude \(\lambda\) on this value and magnitude one on the other three, for \(0\le\lambda<1\). Allow arbitrary local phases. Normalize the four values as a unit vector and take its unitary two-bit Walsh transform to obtain local amplitudes \(a_e(u_e)\). The distribution of the label string before decoding is the product of the \(|a_e|^2\). Let \(Bu\) be the symmetric difference of all its selected pairs, a vector on the original sites. Put
\[
 F_b=\sum_{u:Bu=b}\prod_e a_e(u_e).
\]
When the filter has positive squared norm, character orthogonality shows that the normalized state with amplitudes \(F_b\), followed by Hadamards on the syndrome register, gives the classical law proportional to \(\lambda^{2V(x)}\). The identity sums complex amplitudes throughout each fiber. On YES the resulting law gives mean loss at most \(n\log 2/[2\log(1/\lambda)]\) for positive \(\lambda\), by Shannon entropy and partition function at least one. At zero on a YES its support is exactly the satisfying words. At zero on NO every fiber sum vanishes. A fixed sufficiently small positive \(\lambda\) suffices for constant mean slack on the stated gap image because \(n=O(N)\). [Temperature and native gap](gate-packet-spin-proposals.md)

For nonnegative real local values, one empty label has probability \(p_0=(3+\lambda)^2/[4(3+\lambda^2)]\), while each other label has probability \(p=(1-\lambda)^2/[4(3+\lambda^2)]\). Regard a nonempty label as its two incidence edges at the test node. A label string of syndrome \(b\) is precisely an edge set in this bipartite graph whose odd vertices are the sites of \(b\). Every test has degree three, so its selected even subset has size zero or two exactly. Maximizing label probability amounts to selecting the fewest such incidence edges. This is a minimum \(T\)-join, obtainable by pairing terminals via minimum-weight matching on shortest-path distances, with disconnected components handled separately. Ties can be settled deterministically. The kernel consists of even subgraphs; its minimum nonzero block weight is half the incidence girth when a cycle exists. This calculation has already removed the local redundancy of describing a single triangle by three independent edge bits. [Edmonds and Johnson, minimum joins and matching](https://doi.org/10.1007/BF01580113)

## How much information the labels contain

For the hard local filter \(\lambda=0\), the three allowed amplitudes have equal modulus \(1/\sqrt3\) in the local relative-bit basis. For **every choice of their phases** the Shannon entropy of the four Walsh outcome probabilities, in bits, is at least
\[
 H_* = H(3/4,1/12,1/12,1/12)=2-\tfrac12\log_2 3>1.
\]
The maximum individual probability is at most \(3/4\) by the triangle inequality. To bound the sum of any two probabilities, split the relative input positions by the nonzero difference of the two Walsh characters. One half includes two supported points and the other has one. The identity \(|z+w|^2+|z-w|^2=2(|z|^2+|w|^2)\) then gives a sum at most \((4+1)/6=5/6\). Sorting the probabilities, intersect these two inequalities with the ordered simplex. Its six vertices are
\[
 (1,1,1,1)/4,\quad (1,1,1,0)/3,\quad
 (5,5,1,1)/12,\quad (5,5,2,0)/12,\quad
 (4,1,1,0)/6,\quad (9,1,1,1)/12 .
\]
They follow by choosing three tight inequalities in addition to normalization. Entropy is concave, and evaluating the six vertices gives its minimum at the last, attained by equal allowed phases. The [checker](../experiments/native_fourier_decoding.py) verifies the vertex list with rational arithmetic and compares their entropies by integer powers.

Let \(\rho=\operatorname{rank}_{\mathbb F_2} B\). A list decoder of size \(L\) can accept at most \(L2^\rho\) complete label strings, even if its selections depend on every clause and all the phases. Randomization does not increase the maximum. For any fixed \(\alpha>1\), Hölder's inequality gives
\[
 \Pr[\text{true label in list}]
 \le 2^{(1-1/\alpha)\,[\rho+\log_2 L-\sum_e H_\alpha(|a_e|^2)]}.
\]
Here \(H_\alpha\) is Rényi entropy of order \(\alpha\). For any fixed \(\eta>0\) one can choose a fixed \(\alpha>1\) close enough to one that each entropy exceeds \(H_*-\eta\) at \(\lambda=0\). Indeed the convex function \(\sum p_i^\alpha\) has its maximum at a vertex of the same finite polytope, and Rényi entropy tends to Shannon entropy at each vertex. For this \(\alpha\), continuity on the compact phase torus gives the same conclusion, with an additional \(\eta\) loss, for all sufficiently small fixed positive \(\lambda\). Hence \(\rho/N\le H_*-3\eta\) makes the success probability exponentially small for polynomial list size, uniformly in the phases. This bounds the branch that erases labels by guessing them from their syndrome and postselecting correct recovery. A circuit processing unselected residual labels coherently calls for a different analysis.

On the project's original square compiler write \(m\ge1\) for the old ternary clause count, \(k\) for the reference count, and \(E\) for the nonloop reference-expander edge multiset. The count of used sites is at most
\[
   3m+9m+72m+96m+k+J|E|=180m+k+J|E|,
   \qquad N=192m+2J|E|.
\]
The reference graph is connected, so \(J|E|\ge k-1\). In particular \(\rho\le n\le N-12m+1\le N\). The entropy obstruction therefore holds on **every output, including every YES**, even for an optimal unbounded-computation single-representative decoder. Low physical temperature, tractable matching, and a planted Boolean word can all coexist with this obstruction. [Native counts and synchronization](two-plane-projection-choice.md#a-bounded-degree-reduction-preserving-the-raw-minimum)

## A local obstruction at every fixed temperature

The same failure on the native compiler holds at **every fixed** \(0\le\lambda<1\), including arbitrary local phases. For any two Walsh entries, splitting into two pairs of relative inputs bounds their summed probabilities by
\[
 \frac{2^2+(1+\lambda)^2}{2(3+\lambda^2)}=1-a,\qquad
 a=\frac{(1-\lambda)^2}{2(3+\lambda^2)} .
\]
For any nonzero translation \(d\) of the local label group and local law \(P\), the two unordered pairs \(\{u,u+d\}\) have maxima summing to at most \(1-a\). Thus \(\sum_u\min(P_u,P_{u+d})\ge2a\).

Take two tests sharing a pair of sites. Toggling their respective labels by the direction representing that pair leaves the global syndrome unchanged. Reveal as side information the orbit of their joint label under that simultaneous toggle. Even knowing the orbit, the two equal-syndrome candidates have total Bayes error
\[
 \tfrac12\sum_{u,v}\min(P_u Q_v,P_{u+d}Q_{v+d'})
 \ \ge\ \tfrac12\sum_{u,v}\min(P_u,P_{u+d})\min(Q_v,Q_{v+d'})
 \ \ge\ 2a^2.
\]
For disjoint pairs of test registers, reveal each orbit and all remaining labels. This side information determines the syndrome. Independence of the product law gives optimal whole-string success at most \((1-2a^2)^k\) for \(k\) pairs, or \(L\) times this for a list of size \(L\). Disjointness here is of test registers; arbitrarily many pairs may share source sites.

In the actual source-first square compiler each of the 24 guards of an old clause starts with a native test on its first two old sites and a fresh private bit. They furnish \(12m\) disjoint pairs regardless of all other rows. This proves exponential whole-label ambiguity on every output at every fixed \(\lambda<1\). It survives fixing and removing the common references so long as these first native tests remain and the product Fourier representation is retained. The entropy bound above needs no such repeated site pairs and applies on other low-rank hosts as well.

The overlap argument extends to other local filters. For a normalized local amplitude in the truth basis and its Fourier amplitude \(a\), the Fourier coefficient of the truth *probability* at direction \(d\) is \(\sum_u a_u\overline{a_{u+d}}\). Its absolute value is at most the classical fidelity \(\sum_u\sqrt{P_u P_{u+d}}\). If this coefficient has magnitude \(c>0\), Cauchy–Schwarz on \(|\sqrt P-\sqrt{P'}|(\sqrt P+\sqrt{P'})\) gives translation overlap \(\sum\min(P,P')\ge1-\sqrt{1-c^2}\). For a three-literal OR with the same magnitude filter on its lone forbidden word, **every** nonzero direction has \(c=(1-\lambda^2)/(7+\lambda^2)\), including any one shared variable. Thus after eliminating native auxiliaries and using one ordinary Fourier filter per old OR, any matching of \(k\) clause pairs sharing at least one site gives true-label success at most \(L[1-(1-\sqrt{1-c^2})^2/2]^k\). This includes linear incidence hypergraphs with no repeated site pair. It applies on the previous high-girth gap lift with linearly many intersecting clause pairs: within each old clause its retained triples number at least \(TK/1024\) in total and all but at most \(K\) cannot form an independent family after deleting the endpoints of a maximal intersection matching. More sharply at least \((1-1/1024)TK\) triples survive by the lift's deletion cap. Since \(T=8192\), the matching has linear size. [Gap lift and deletion guarantee](source-incidence-powering.md#a-full-gap-image-with-prescribed-constant-incidence-girth)

## End-to-end success for the positive real filter

For the guarded native signed NAE image, the obstruction to single-representative postselection extends to **every choice of temperature**, including \(\lambda\) tending to one with input size, for the nonnegative real filter. To see this, let \(D\) bound native site occurrence, and let \(g<1/4\) be its fixed NO threshold. Each triple fails with probability \(1/4\) on a fair independent Boolean word. Replacing one site changes \(V\) by at most its occurrence \(d_i\), and \(\sum_i d_i^2\le3DN\). Bounded differences gives a fraction at most \(\exp[-c_0N]\) of words beating the threshold, with \(c_0=2(1/4-g)^2/(3D)>0\).

After postselecting any single guessed label per syndrome, allow arbitrary extra phases on the selected labels. The unconditional amplitude for any final word on that successful branch has absolute value at most
\[
  2^{-n/2}\sum_u |a(u)| =
  2^{-n/2}\left(\frac{3-\lambda}{\sqrt{3+\lambda^2}}\right)^N .
\]
The single-block factor tends to one as \(\lambda\uparrow1\). Fix \(\lambda_0<1\) close enough to one that its squared exponential factor from \(\lambda_0\) to one is at most \(\exp(c_0N/2)\). Summing squared amplitudes over the below-threshold words gives joint success at most \(\exp(-c_0N/2)\) in this temperature range. For \(\lambda\le\lambda_0\) the native paired-test bound gives exponentially small branch probability even before reading the word. Thus no temperature yields inverse-polynomial unconditional native success on this full image in the positive-real one-guess construction. A polynomial list of separately tested branches changes the union bound by at most the list size. Arbitrary phases on allowed truth patterns can increase the Walsh one-norm near \(\lambda=1\); the hot-filter amplitude bound uses positivity or a local character phase. A different circuit using the other residual branches is still a possible direction. [Bounded differences](forest-gap-derandomization.md#separating-the-proposal-while-charging-the-original-tests)

## What a successful representative would have to preserve

For the positive real filter set \(\beta=2\sqrt{p_0p}+2p\), the overlap of the square roots of a block's probability distribution with any nonzero translate. Let
\[
    Z=\sum_{c\in\ker B}\beta^{|c|},
\]
where \(|c|\) counts nonempty tests. The sum of the absolute cross products \(|a(u)a(v)|\) over all ordered distinct label strings with the same syndrome is exactly \(Z-1\), with \(a(u)=\prod_e a_e(u_e)\). This follows by grouping by \(c=u+v\). Retain the largest-magnitude entry \(a(u_b)\) in every syndrome fiber. The total discarded squared mass is at most \((Z-1)/2\): each discarded squared term is bounded by its absolute cross product with the retained term, counted in both directions. The squared Euclidean distance between the coherent fiber sums \(F_b\) and the retained vector is at most \(Z-1\). The discarded squared mass is bounded by retained–discarded absolute cross products, while the other terms in the squared error are bounded by discarded–discarded cross products. Both are included in \(Z-1\). Thus when \(Z-1\) is small, matching, reversible label subtraction, and correct-label postselection prepare a state within \(O(\sqrt{Z-1})\) in trace distance of the desired normalized state. The postselection succeeds with probability at least \(1-(Z-1)/2\). This triangle-error estimate is uniform in literal signs. Incidence forests have \(Z=1\), giving exact preparation up to gate precision.

Character expansion of the kernel indicator gives \(Z\ge 2^{-\rho}(1+3\beta)^N\): the omitted character terms are products of factors \(1+3\beta\) or \(1-\beta\), all nonnegative. At \(\lambda=0\), \(\beta=2/3\), so a code of rank at most \(N\) has \(Z\ge(3/2)^N\). Recovering the true signed sums on the guarded family must therefore allow significant coherent overlap if approached through these local factors. A sufficient bound for a forest does not furnish a uniform SAT algorithm. The unresolved quantity is the signed sum within each fiber at a cost and normalization that preserve the probability of a low-loss native word.

## A word algorithm from the quadratic phase on cycles

At \(\lambda=0\) with nonnegative real input amplitudes the Fourier sign at a label string is \((-1)^{q(u)+\ell(u)}\), where \(q(u)=\sum_e\mathbf1[u_e\ne0]\pmod2\) and \(\ell\) is linear and records the literal polarities. For \(u_e=(a,b)\), its summand is \(a+b+ab\). Its polar form \(J\) is the direct sum of the nondegenerate alternating forms of dimension two. Compute the rank \(r\) of \(J\) restricted to \(K=\ker B\). There is a **deterministic polynomial-time word failing at most \(r/2\) native tests for every signing**. This uses the shared sites and does not require any Fourier-label decoder to succeed.

For any test set \(S\), write \(\rho_S\) for the rank of all its pair vectors. A partial selection of one pair from each represented test, with all selected pairs independent, leaves at best
\[
 h=\max_{S\subseteq[N]}(|S|-\rho_S)
\]
unrepresented tests by the independent transversal theorem. One can find a largest selection by graphic and partition matroid intersection. The selected pairs are a forest on the sites. Require opposite *literal* values along each selected pair and solve these signed equations by traversal; the resulting word can fail only among the \(h\) unrepresented tests. The project previously used independent transversals for general rank-two normals. Here their deficit is priced by the Fourier cycle phase. [Independent transversal argument](shortened-css-readouts.md) · [Edmonds and Fulkerson](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn3p147_A1b.pdf)

Indeed the kernel supported on \(S\) has dimension \(2|S|-\rho_S\) inside the nonsingular \(2|S|\)-dimensional alternating space. Its radical has dimension at most the dimension \(\rho_S\) of its orthogonal complement there. The rank of the polar form on this subspace is at least \(2(|S|-\rho_S)\) and at most \(r\). Hence \(h\le r/2\). In particular any NO instance of gap \(g\) has \(r\ge2gN\). The quantity is computable directly from the scope matrix; equivalently \(r=2N-2\rho+\operatorname{rank}(BJB^\mathsf T)\), since \(K\) and its symplectic orthogonal have the same radical. A signing can still be easy with large \(r\).

For example put a variable on every edge of a loopless cubic multigraph and a signed NAE test at each vertex on its three incident edges. The binary incidence graph subdivides every edge of that multigraph once. Two incidence cycles have even overlap since each shared original edge contributes both its halves. The polar product on a test equals the parity of overlap of the two selected incidence subsets there, so \(r=0\). The forest selection constructs a perfect word for every signing, at arbitrarily large graph width. Replace each original edge by a path with its middle link doubled; the resulting graph stays cubic, contains the original as a minor, and now has linearly many disjoint test pairs sharing the two middle-edge variables. The positive word construction and the exponential single-label recovery obstruction therefore hold on the same connected examples.
