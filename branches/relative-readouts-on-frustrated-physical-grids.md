# Reading a vector of relative parities on a frustrated physical grid

For each of \(2^k\) private row orders on the same connected unsigned 24-copy XOR path, a pair of opposed matching observations leaves a vector of \(k\) opposite-corner XORs. At fixed original strengths its true physical law recovers the \(k\) order signs to Hamming distance at most \(k/8\) with probability at least \(1-2^{-4k}\). Every edge of an even square grid is present, every elementary square is frustrated and there are no unary rewards. The readout is invariant under global spin complementation.

Suppose \(R\) arbitrary joint proposal laws for this vector are common to the layouts at a given size. The sampler may choose their mixture weights after seeing the entire layout and complete all microscopic variables using its exact physical conditional. For some layout its full relative second moment satisfies
\[
 C\ \ge\ \frac{1}{R}\left(\frac{2}{1+2^{-19}}\right)^k .
\]
The sign of every cell is readable with one prescribed native row query. This prices the information in the order for a connected family of observed physical laws. Both the underlying unsigned source and the two observations stay fixed across all orders. [Earlier anchored scalar readout](reading-a-planar-signed-cut-from-native-row-order.md)

## Equal inventories and an extensive set of frustrated squares

Use a \(2l\)-by-\(2l\) open square grid and partition its vertices into \(k=l^2\) disjoint \(2\)-by-\(2\) cells. Inside each cell denote the corners clockwise from the upper left by \(Y,P,F,Q\). Give each edge of \(YPF\) multiplicity \(4H\) and each edge of \(YQF\) multiplicity \(H\). All edges between cells have multiplicity **one**. Request equality on vertical edges and parity equal to the zero-based row number modulo two on horizontal edges. For cell \(i\) add \(\sigma_i\) modulo two to the sign of every edge incident to \(Y_i\). This is a vertex gauge change, so the sign around every elementary face remains odd, including faces crossing between cells. The two path requests predict \(\sigma_i\) and \(1-\sigma_i\) for \(D_i=x_{Y_i}\oplus x_{F_i}\).

Allocate \(3+\deg_w(v)\) consecutive complementary rail pairs to each logical vertex \(v\), where \(\deg_w\) counts multiplicity. The first matching opposes the two rails of each pair. The offset matching opposes the second rail to the next first rail cyclically within each vertex. A positive OR on each offset pair also enforces this same support because the first matching supplies exactly one one per pair. Thus each word of the \(4k\) free orientations \(x\) has a unique feasible path-parity word of weight \(K/2\). Each relative vector has \(2^{3k}\) such words. Use one fresh slot per incidence, pairing the rails of the two endpoints according to the requested edge sign and crossing their mates as well. Perform one complete native crossing round per paired site. All unused letters and the final probe retain the buffered format. With \(c=4k-4l\) connectors the path length is \(K=24k+4(10Hk+c)\). At fixed \(H\) the numbers of physical rows and variables are linear in \(k\). The matchings, named rows, multiplicities and strengths agree across the \(2^k\) layouts. The fully frustrated logical graph has growing treewidth.

The target in each layout is the original physical Gibbs law **conditioned on the two matching observations**. Both selector majorities and every private variable are summed. At a full orientation \(x\) its unnormalized canonical mass in phase \(b\) has log
\[
       A_b+g\gamma_b^2 S_\sigma(x)+E_b(x),
       \qquad g=(2/21325)\theta,\quad
       \theta=3/(1024^{k_s+1}-1),
\]
where \(S_\sigma\) counts satisfied edge rewards with multiplicity. Fix the originally admissible \(a=200000,\ J=k_s=190\); both phases have \(\gamma_b>1/2\). Two orientations differing on \(s\) physical parity sites satisfy
\[
\left|E_b(x')-E_b(x)\right|\le s e_{\rm loc}+4\,2^{-N},\qquad
 e_{\rm loc}=120\xi+12\zeta(120\xi+1008a\theta).
\]
Here \(N\) counts selectors, \(\xi\le 2^{-96(2J/5-5)}\), and \(\zeta=1204\xi+[8072a+\max(2016a,(32J+1010)a+2)]\theta\) can use this upper value of \(\xi\). The local estimate deletes the work zones of the changed parity sites in both fixed-word gases. Each zone has at most 120 selectors and \(1008a\) spacers. The remaining normalized activities agree, including at shared parents. The incident singleton spacer differences produce the displayed reward, and the two insertion errors cost at most \(12\zeta\) times the removed rate. The final term accounts for the true majority restrictions. Direct rational substitution gives \(\zeta<1/16,\ 256 e_{\rm loc}<g\). [Native signed crossing coefficients](signed-pair-interactions-from-physical-row-order.md) · [Local remainder at any pair of equal-weight words](a-sat-bit-on-bounded-neutral-matching-cycles.md#repeating-the-physical-interaction)

## A conditional physical bound for each cell

Set \(H=\lceil64/g\rceil\) once. Fix all orientations except \(Y_i,P_i\). On a word with \(D_i\ne\sigma_i\), exactly one strong path edge fails. Set
\[
     x'_{Y_i}=x_{F_i}\oplus\sigma_i,\qquad x'_{P_i}=x_{F_i}.
\]
Both strong edges now pass. Only \(Y_iQ_i\) can lose a weak reward and at most four unit connectors can lose a reward. Thus \(S_\sigma(x')-S_\sigma(x)\ge3H-4\). The two weighted degrees are at most \(5H+2,8H+2\). Their alternating cycles have at most \(26H+20\) physical sites between them. Each image has at most two preimages on the fixed exterior, one for each old \(P_i\).

In each phase the log gain per repaired word is at least
\[
  g(3H-4)/4-(26H+20)e_{\rm loc}-4\,2^{-N}
  \ \ge\ gH/2-1\ \ge31 .
\]
Consequently the wrong-to-correct conditional odds are at most \(2e^{-31}<2^{-40}\). The inequality uses \(H\ge8\) and \(\log 2<3/4\). Summing the two phases and summing any compatible exteriors preserves it. In particular, given any prefix of other **relative** readings in any order, the next cell's mistake probability is at most \(p=2^{-40}\). This argument allows correlations across cells in the true physical law.

Any specified \(j\) mistakes therefore have probability at most \(p^j\). Taking \(j=\lfloor k/8\rfloor+1\) gives probability at most \(2^k p^j\le2^{-4k}\) of leaving the required Hamming ball. This conclusion uses the full law at every fixed exterior and holds uniformly in \(\sigma\).

## Full cost of a common menu

Write \(P_\sigma\) for the relative-vector law and \(Q_j\) for the \(j\)-th common proposal marginal. Let \(V(k,r)=\sum_{i=0}^r\binom{k}{i}\). Greedy packing gives at least \(2^k/V(k,2r)\) centers with pairwise disjoint radius-\(r\) balls. For one center in this packing the sum of its ball masses over the menu is at most \(R V(k,2r)/2^k\). With \(r=\lfloor k/8\rfloor\), Cauchy–Schwarz on that event gives exponential full cost. Using every center improves the denominator volume to \(V(k,r)\), because each word belongs to exactly that many balls.

A bound close to one bit per cell uses the same conditional test. Put \(u_\sigma(x)=\sqrt{P_\sigma(x)}\) and \(\rho=2^{-19}\). At a shared prefix the affinity of the next two binary conditionals is at most \(2\sqrt p=\rho\) when their sign requests differ. Each square-root term has one wrong probability at most \(p\). When the signs agree the affinity is at most one. Summing backwards over common prefixes yields
\[
      \langle u_\sigma,u_\tau\rangle\le\rho^{d(\sigma,\tau)}.
\]
The nonnegative Gram matrix has maximum row sum at most \((1+\rho)^k\), which bounds its operator norm. For each unit vector \(\sqrt{Q_j}\), the sum of the squared affinities with the \(u_\sigma\) is at most this same quantity. For a layout-dependent mixture \(Q_\sigma=\sum_j w_{\sigma j}Q_j\), subadditivity of the square root and Cauchy–Schwarz over \(j\) give
\[
     \langle u_\sigma,\sqrt{Q_\sigma}\rangle^2
        \le\sum_j\langle u_\sigma,\sqrt{Q_j}\rangle^2 .
\]
Hölder's inequality gives \(1\le C(P,Q)^{1/3}\langle\sqrt P,\sqrt Q\rangle^{2/3}\), where \(C(P,Q)=\sum_x P(x)^2/Q(x)\). Projecting any full proposal to the relative vector can only reduce its moment. Hence \(\sum_\sigma C_{\rm full}(\sigma)^{-1}\le R(1+\rho)^k\), proving the claim, including zero-support proposals. For comparison, partition the signings into \(R\le2^k\) roughly equal groups and use the uniform average of the true vector laws within each group. Selecting the correct group and filling its vector from the exact physical conditional gives worst moment at most \(\lceil2^k/R\rceil\). This upper comparison grants the known-layout probabilities.

## Native row probes and finite checks

The positive slot at each incidence is public. At the first crossed copy of \(Y_iP_i\), its second work letter is the original output pin at the positive or negative rail of \(P_i\) according to \(\sigma_i\). The two possible signed tuples are distinct. One prescribed query per cell therefore recovers the complete sign vector, which is a prediction within \(k/8\) of a fresh physical readout except with the probability bounded above. Every other individual row address also depends on at most one sign. The number of copies, the occupied intervals, the boundary between groups and all remaining buffered rows are independent of signs. A crossed work letter can read only the sign of its own edge, and two gauged \(Y\)'s are never adjacent. [Indexed grid and native probes](../experiments/relative_readouts_on_frustrated_grids.py)

With NetworkX installed, run the checker below. Its finite grids decode 5,208 literal crossed site groups, verify 2,144 matching words and count 2,864 local repairs. Independently pinning every selected face diagonal in a signed planar dual and multiplying by two global lifts reproduces all 120 enumerated sector sums, including on a \(4\)-by-\(4\) grid. There are 97 prefix odds comparisons. At the stated original strengths \(H\) has 1,928 binary digits and the rational physical log-gain floor exceeds 46. The large multiplicities are indexed. There are 128 native sign probes, 222 further row-address checks, 256 affinity comparisons at nonproduct binary laws and 81 tested query subcubes. The finite signed-sector enumeration tests the leading reward table; the uniform local remainder supplies the full physical result. [Reproduction](../experiments/check_relative_grid_readouts.py)

    python3 -Bu experiments/check_relative_grid_readouts.py
