# Recovering primary words from XORs of local pattern tags

Let \(H\) be an undirected \(D\)-regular graph on the \(n\) primary positions, with normalised adjacency \(W\), nonconstant absolute spectral radius at most \(\lambda\), and normalized Laplacian gap at least \(g>0\). A loopless simple graph suffices. Put \(L_u=\{u\}\cup N(u)\). For a binary primary word \(x\), print a one-hot field recording \(x|_{L_u}\) at each center, and one recording \(x|_{L_u\cup L_v}\) at each edge \(uv\). Call the concatenation \(T(x)\). Its length is at most \(n2^{D+1}+(Dn/2)2^{2D+2}\). All Hamming errors below count *individual tag bits*. Turning an error fraction relative to the full tag length into an error budget per primary position costs this fixed factor.

**Theorem.** Given one binary sketch, a deterministic polynomial algorithm lists tuples of at most four primary words. If the sketch differs in at most \(E\) bits from \(\bigoplus_{i=1}^r T(x_i)\), \(1\le r\le4\), and the unknown \(x_i\) have pairwise Hamming distance at least \(\delta n\), one listed tuple simultaneously approximates the \(r\) words up to a permutation. For fixed \(\delta>0\), choosing sufficiently small \(\lambda\), followed by sufficiently small \(E/n\), makes the error on **each** word less than \(\delta n/4\). The degree and the tag length per primary bit are then constant. The accuracy can be made any fixed positive constant by these choices. No values or names of the words are supplied to the algorithm.

## From local one-hot fields to permutations

For each guess \(r=1,\dots,4\), take the lexicographically ordered list of on-patterns at each center when it has size \(r\). Otherwise use any deterministic list of \(r\) distinct patterns; if that many distinct patterns cannot occur, discard the guess. At edge \(uv\), restrict each of its on-patterns to both endpoint neighborhoods. If this gives precisely the graph of a bijection between the two lists, record that permutation, and otherwise record an arbitrary fixed bijection. Edges are unoriented, with inverse bijection for the reverse direction.

For two words with disagreement set \(S\) of density \(p\ge\delta\), a center at which their patterns coincide has \((W1_S)_u=0\). The mean square of \(W1_S-p\) is at most \(\lambda^2p(1-p)\). Thus the collision fraction is at most \(\lambda^2(1-p)/p\). A union bound over at most six pairs, plus the visibly or invisibly corrupted center fields, bounds the fraction of bad centers by
\[
 \alpha=6\lambda^2/\delta+E/n.
\]
At any other center the local list is precisely the \(r\) distinct true patterns. Name its positions by their hidden true word. Extend these names arbitrarily to permutations at every bad center solely for analysis. Every uncorrupted edge between good centers then carries precisely the true change of names. The bad edge fraction is at most
\[
 \beta=2\alpha+2E/(Dn).
\]
An edge field on the union is important here. Its two restrictions associate patterns at opposite endpoints even when single-site primary values agree.

## Deterministic recovery from the graph of permutations

Build the \(r\)-sheet lift with vertices \((u,i)\) and edges matching the observed names. Write \(L\) for its normalized Laplacian. Replacing every edge permutation by the hidden true one yields \(L_0\), a disjoint union of \(r\) copies of \(H\). Its nullspace \(S\) consists of functions constant on each true sheet and has gap \(g\) to the remaining spectrum. The two lifts disagree at at most \(\beta|E(H)|\) base edges.

For a unit vector \(f\) on the lifted vertices let \(e=f^\mathsf T Lf\), and let \(h_u\) be the Euclidean norm of its \(r\) values at \(u\). Norm differences contract under the matched vector differences along each edge. Base Poincaré therefore gives \(\sum_u(h_u-\bar h)^2\le e/g\). If \(p_u\) is the fraction of faulty edges incident to \(u\), then \(\sum p_u\le \beta n\), \(p_u\le1\), and \(\bar h^2\le1/n\). Consequently
\[
 \sum_u p_u h_u^2\le 2\beta+2e/g,\qquad
 f^\mathsf T L_0f\le4\beta+(1+4/g)e .
\]
For the second inequality the cost of a replaced edge in the unnormalized energy sum is at most \(2(h_u^2+h_v^2)\). The energy normalization is \(1/D\) on the sum over unordered base edges. For unit \(f\in S\), every fiber norm is \(1/\sqrt n\) and the observed energy is at most \(2\beta\). The minimax principle gives
\[
 \lambda_r(L)\le 2\beta,\qquad
 \lambda_{r+1}(L)\ge (g-4\beta)/(1+4/g).
\]
The second inequality uses the energy bound on \(S^\perp\). Choose constants so these intervals are separated. Each of the bottom \(r\) orthonormal eigenvectors has squared norm outside \(S\) at most \(a=[4\beta+(1+4/g)2\beta]/g\). For their projector \(P\) and the ideal projector \(P_S\) this gives \(\|P-P_S\|_F^2\le2ra\), by taking traces.

The rows of \(\sqrt n P_S\) consist of \(r\) orthonormal vectors, one repeated on each sheet. Compute an approximation \(\widetilde P\) with \(\|\widetilde P-P\|_F\le\xi\). Except on a fraction at most \(16(\sqrt{2ra}+\xi)^2\) of centers, each of their \(r\) scaled rows is within \(1/4\) of the ideal vector in Euclidean distance. Indeed the sum of the squared row errors divided by \(n\) is \(\|\widetilde P-P_S\|_F^2\). Define a center to be usable if this holds and its local pattern list is correct, losing total fraction at most
\[
 \zeta=\alpha+16(\sqrt{2ra}+\xi)^2 .
\]
Enumerate every anchor center. Treat its list positions as temporary names and, at each other center, match the observed rows to the anchor rows by minimum total squared distance over permutations. If both centers are usable, each correct distance is at most \(1/2\) and every incorrect distance at least \(\sqrt2-1/2\), so the correct matching uniquely minimizes the sum. Read the center bit in the matched pattern. With a usable anchor all \(r\) output words have Hamming error at most \(\zeta n\). There are at most \(4n\) tuples across the nonempty guesses. A zero surviving multiplicity is covered by also listing the empty tuple. Spurious anchor outputs can be tested against the downstream source or code.

All computations may be rational. Fix a rational threshold strictly between the bounds for the \(r\)-th and \((r+1)\)-st eigenvalues, using the promised upper bound on \(\beta\). On arbitrary malformed guesses the same computation still returns a list. With \(M=I-L/2\) use the polynomial \(q_t(z)=\Pr[\mathrm{Bin}(t,z)\ge t\theta]\) for a rational \(\theta\) strictly between the corresponding reversed lazy-eigenvalue bounds. The two separations are fixed positive constants. The scalar binomial tail bound gives uniform error \(\exp(-\Omega(t))\) on both spectral intervals. Choosing \(t=O(\log(rn/\xi))\) makes \(q_t(M)\) a Frobenius approximation within \(\xi\). The matrix has rational entries with common denominator \((2D)^t\) and the binomial polynomial has integer coefficients. Matrix operations and comparisons of squared distances take polynomial bit time. Thus numerical eigenvector conventions, an SDP oracle, and knowledge of the hidden permutations are unnecessary.

An SDP gives a second recovery proof. Choose unit vectors \(v_{ui}\) orthonormal within every center and minimize the average, over edges and positions, of \(\|v_{ui}-v_{v,\pi_{uv}(i)}\|^2\). The Gram constraints are positive semidefiniteness and identity diagonal blocks. Giving each hidden sheet its own orthonormal vector has objective at most \(2\beta\). For a feasible solution within additive \(\tau\) of optimal, replace the faulty matchings by the true ones in this energy for analysis. The energy is then at most \(6\beta+\tau\), since squared distances are at most four. Base Poincaré on each true sheet bounds the mean over centers and sheets of squared distance from its sheet mean by \((6\beta+\tau)/(2g)\). Outside a fraction \(8r(6\beta+\tau)/g\) of centers, every vector is within \(1/4\) of its own sheet mean. Correct anchor matches there have distance at most \(1/2\), and wrong matches at least \(\sqrt 2-1/2\) by orthonormality at the target center. Exclude the additional \(\alpha\) fraction with incorrect pattern lists and apply the same anchor rounding. The Gram matrix has dimension \(rn\); the identity is strictly feasible in its equality slice and every feasible Gram entry is bounded by one. Fixed additive precision suffices. The rational spectral filter above supplies an independent implementation.

## Approximate code words and cancellation

Changing one primary bit changes at most \(D+1\) local fields and \(D(D+1)\) edge fields. Each changed field toggles two tag bits. Thus \(T\) is Hamming Lipschitz with constant \(2(D+1)^2\). Suppose at most four source words have the dichotomy that any pair is within \(\rho n\) or separated by at least \(\delta n\), where \(2\rho<\delta\). Closeness is an equivalence relation by the triangle inequality and the dichotomy. Substituting one representative per class costs at most \(8(D+1)^2\rho n\) tag bits in total. Even multiplicities then cancel exactly. Apply the theorem to the odd classes, adding this cost to the input sketch error. If approximation is required to each original member of such a class, also add \(\rho n\) to its representative error.

This is an algorithm for a noisy XOR of tags of a few unknown words. It assumes the primary distance dichotomy or the separated representatives. It recovers approximate primary words even when their tags came from near-codewords. An additional code decoder can return an exact nearby codeword only within that decoder's established radius. In particular, choose the graph parameters first and then lower the allowed primary near radius and tag noise relative to its fixed degree.

The [checker](../experiments/local_tag_synchronization.py) constructs actual one-hot fields on overlapping scopes, corrupts center and edge fields, and runs a rational polynomial in the observed lift to recover the words. It also tests the cancellation and single-bit tag cost.
