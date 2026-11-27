# Contracting the private fibers of the guarded NAE verifier

Fix the old SAT source word \(x\) and use the source-first guarded Mermin–Peres reduction. Let \(V(x,y)\) count failed native triples, including synchronization, on private word \(y\). For rational \(0<t<1\), put
\[
 Z_x=\sum_y t^{V(x,y)} .
\]
For the positive Fourier filter of amplitude \(\lambda^V\), use \(t=\lambda^2\). Fix reference multiplicity \(J\) with \(Jh>1\), where \(h>0\) bounds edge expansion below, and choose \(t\) sufficiently small as specified below. There is a deterministic FPTAS for \(Z_x\) and an exact expected-polynomial sampler for its normalized conditional law for **every** \(x\), on YES and NO. A uniform \(x\)-controlled polynomial-size circuit prepares the positive square-root conditional state to inverse-polynomial error. Consequently preparing the complete normalized positive Fourier-fiber vector is equivalent, up to this accuracy and polynomial overhead, to preparing the old-source state of amplitudes proportional to \(\sqrt{Z_x}\). [Native compiler](contextual-plane-relaxation.md) · [Walsh filter and normalization](native-fourier-decoding.md)

## The ordered table and its square frequencies

Write \(W(a,b,c;r)=\sum_s t^{[a=b=s]+[1-s=c=r]}\). For six literal values \((a,b,c,d,e,f)\) and references \(r_1,\ldots,r_4\), the mass after summing the seven private helpers is
\[
 L=\sum_{u,v,w} W(a,b,u;r_1) W(1-u,c,v;r_2)
                         W(1-v,d,w;r_3) W(1-w,e,f;r_4).
\]
For old literal values \(\ell\), the mass of the entire guarded block is
\[
 H_\ell(r)=\sum_{\sigma\in\{0,1\}^9}
       \prod_{(j,f)\ {\rm guard}}
       L(\ell,\sigma|_j\mathbin{\oplus}f;\ r_{j,f}).
\]
Here \(j\) ranges over six parity contexts, \(f\) over their four forbidden words, and \(r_{j,f}\) contains four distinct references. The 512 terms each have 24 factors and include all \(9+24(3+4)=177\) private block bits. Conditional on the references, draw the square from these 512 weights, the split helpers from the eight terms of \(L\), then each NAE helper from its two weights. Controlled square-root versions of these finite draws give the coherent conditional state.

For uniform zero references abbreviate the table to \(L(\ell,z)\) and write \(E=\prod_{|z|\ {\rm even}} L(\ell,z)\) and \(O=\prod_{|z|\ {\rm odd}}L(\ell,z)\). A failed context contributes \(E\), a passed one \(O\), since the forbidden words form a parity coset. The map \(P\) from nine square bits to their six parities is the incidence matrix of connected \(K_{3,3}\). Its image is the even subspace with fiber size 16. For the odd target \(\pi=(0,0,0,0,0,1)\), the number of mismatches has counts \(96,320,96\) at \(1,3,5\), giving
\[
 H_\ell(0)=96EO^5+320E^3O^3+96E^5O .
\]
At \(t=0\), the masses at \(\ell=001\) and \(011\) are respectively \(456311900350638858240\) and \(14492808370694508280068853324800\). Both old literal patterns satisfy the clause. The table takes six distinct values at \(t=0\) and also at \(t=1/2\). A weight depending only on old violation count would change these relative masses.

The partial square Walsh transform has at most **22 nonzero frequencies out of 512** for homogeneous references when the split and NAE helper frequencies are zero. Translation by \(\ker P\) kills the coefficient at every \(w\notin\operatorname{im}P^{\mathsf T}\). Otherwise write \(w=P^{\mathsf T}u\) and \(j=|u|\). Summing over odd mismatch words gives the unnormalized coefficient
\[
 8(-1)^{u\cdot\pi}
 \left[(O+E)^{6-j}(O-E)^j-(O-E)^{6-j}(O+E)^j\right].
\]
The complete expression is invariant under replacing \(u\) by its complement. All ten complementary classes of weight three vanish. The remaining classes have representatives of weights zero, one or two. Complementing the assignment gives the uniform-one reference version. The formula applies to the amplitude transform itself by using its amplitude parameter in the local tables.

## Conditional partition with all references free

Let \(k\) count reference vertices, \(\mathcal E\) the multiset of nonloop edges, and \(\partial r\) the disagreeing edges. Each synchronization pair has total loss \([r_i\ne r_j]\) independently of its private bit. Every nonvanishing full positive-filter Fourier coefficient thus has zero frequency on these private bits. The mass on the references is
\[
 W_x(r)=2^{J|\mathcal E|}t^{J|\partial r|}
          \prod_B H_{\ell_B(x)}(r|_B),\qquad Z_x=\sum_r W_x(r).
\]
Every individual reference occurs in at most one work test. Flipping it changes that test's loss by at most one at fixed private word. Positivity gives the integrated single-flip bound \(t\le H(r')/H(r)\le t^{-1}\), uniformly in \(x\).

Add a clique on the 96 references of each old block to the reference expander, obtaining a host of constant maximum degree bounded by \(D\ge2\). In phase \(c\) write \(r=c^k\oplus\mathbf1_S\). For connected nonempty \(C\) with \(|C|\le k/2\), set
\[
 w_{c,x}(C)=W_x(c^k\oplus\mathbf1_C)/W_x(c^k)
             \le q^{|C|},\qquad q=t^{Jh-1}.
\]
A work factor touches at most one component of \(S\), and expander boundaries add. The ratio on a union of pairwise nonadjacent components is their product. Each weight is computable in polynomial time in \(|C|\) with local input access using its incident blocks. Choose \(t\) so \(D^2q<1/2\), \(q<[e^2(2D+1)]^{-1}\), and \(a=2\sqrt q<1\). These fixed constants can meet the native gap filter's low-temperature requirement.

Let \(G_c\) be the polymer partition with this component cap. Discarding configurations for which \(c\) is not the canonical majority of \(r\) removes at most \(2^kq^{k/2}=a^k\) times the empty term from each gas. All canonical configurations appear once, with ties assigned deterministically. The sum \(\sum_c W_x(c^k)G_c\) therefore approximates \(Z_x\) to relative error at most \(a^k/(1-a^k)\). The connected-polymer counting theorem supplies deterministic relative estimates of \(G_c\) to tolerance \(\eta\) in time polynomial in \(k,1/\eta\). It applies on every residual induced host with the original activities and cap. Whenever \(a^k\) is too large for tolerance \(\eta\), enumerate all \(2^k\) reference configurations, since then \(k=O(\log(1/\eta))\). This gives the FPTAS for \(Z_x\). [Mann and Waite, Theorem 1](https://arxiv.org/html/2512.10134v1#S3)

For exact classical sampling use the two-chart large-component rejection algorithm on reference vertices, with no bridges, baseline \(W_x(c^k)\), and deterministic component increments \(w_{c,x}(C)\). These increments are evaluable even on large components and satisfy its pointwise bound. Upper counts select the charts. The final rational rejection uses the evaluated target weight and tests the canonical majority. Its trial success is at least \((1-a^k)/(2(1+1/(8k)))\), a positive constant at fixed parameters. Draw the block privates by the explicit conditionals and synchronization bits fairly. [Two-chart rejection construction](causal-polymer-rejection.md#a-proposal-with-evaluable-probabilities-including-large-components)

## A clean conditional quantum state

The following branching procedure gives a circuit whose history can be uncomputed. For target Euclidean-norm error \(\epsilon\), choose \(\eta\) a sufficiently small constant times \(\epsilon^2/(k+1)\). Enumerate references directly if \(a^k>\eta\). Otherwise truncate both gases to components of size at most \(L=O(\log(k/\eta))\), choosing \(L\) so that
\[
 k\sum_{s>L}D^{2(s-1)}q^s\le\eta .
\]
A component's probability in the gas is at most its activity by deletion of its closed neighborhood. A rooted depth-first traversal bounds the number of connected size-\(s\) sets containing a vertex by \(D^{2(s-1)}\). Truncation therefore costs probability at most \(\eta\) in each gas.

Prepare amplitudes for the two phases using their computable baselines and relative estimates of the truncated partitions. Within a phase process the least remaining vertex \(v\) of the residual graph \(G\). The empty branch has mass \(Z(G-v)\). Each allowed connected \(C\ni v\) has mass \(w_{c,x}(C)Z(G-N[C])\), where \(N[C]\) is its closed neighborhood. Enumerate its polynomially many short candidates, estimate each residual partition multiplicatively to \(\eta\), normalize, and prepare the square-root amplitudes. Each prefix queries a fresh positive gas with unchanged activities. Even on rare histories its next-step TV error is \(O(\eta)\), since every nonzero unnormalized branch weight has the same relative accuracy. The full path law differs in TV by \(O((k+1)\eta)\). Positive square-root vectors have Euclidean distance at most the square root of twice this TV bound. Increase arithmetic and rotation precision to make the total gate synthesis error at most \(\epsilon/4\). Truncation retains the hypotheses of the counting theorem, including on every induced residual host.

The occupied set \(S\) and phase determine every choice. The first unprocessed vertex's component in \(S\) recovers its branch, allowing the history and workspaces to be uncomputed. Convert \(S\) to \(r\) and XOR the canonical majority into the chart bit. The canonical sector now has chart bit zero. In the exact augmented untruncated gas the other sector has probability at most \(a^k\le\eta\); the vector is within \(\sqrt{2\eta}\) of its normalized canonical sector, which has the desired reference amplitudes. Truncation costs at most \(\sqrt{2\eta}\) more in norm in the joint two-chart gas. Approximating the truncated branch probabilities gives the error bounded above. In the small-\(k\) direct branch prepare references from the exact finite list of weights with no chart ancilla. Finally complete the private blocks coherently. The norm error includes any amplitude with nonzero leftover work bits.

Call the resulting controlled circuit \(U\). Its old word remains untouched, so orthogonality of the control sectors gives the same norm error on arbitrary superpositions. Applying \(U\) to the source state of amplitudes \(\sqrt{Z_x/\sum_z Z_z}\) with clean ancillas gives the full positive native Gibbs vector. Conversely \(U^\dagger\) on that vector recovers the source state to the same accuracy. Hadamards relate the full word and Fourier vectors. The unconditioned source state remains open. Pointwise multiplicative evaluation of \(Z_x\) leaves the problem of combining different old words.

The exact checker enumerates all seven helpers for every one of 64 guards and 16 reference patterns at \(t=0,1/2\). It checks 8,192 square Fourier coefficients, 32 reference flips in inhomogeneous positive blocks, and all 64 atoms of a two-chart control with interacting fields. Run the checker with Python 3 from the repository root. [Exact checker](../experiments/guarded_fiber_contraction.py)

## Coherent samples on a connected family of explicit source signs

Take any loopless bounded-degree graph. Give each vertex \(v\) an old bit \(x_v\) and each edge \(e=uv\) a private old output \(z_e\). For one ordinary XOR packet print the four ordered old clauses on \((x_u,x_v,z_e)\) forbidding exactly the assignments with \(z_e\ne x_u\oplus x_v\). A complementary packet forbids the other four. Put two ordinary packets on each edge for YES, or an ordinary and a complementary packet on every edge for an old NO fraction \(1/8\). These signings have identical graph wiring, whose source incidence width can grow with the graph. Apply the native guarded NAE compiler above to **every** old clause. Full normalized positive coherent native Gibbs preparation is polynomial on both families at common sufficiently strong fixed parameters.

For common reference phase \(c\), write \(H^{(c)}_\ell=H_\ell(c^{96})\). The literal truth tuple of the clause forbidding \(f\) on input word \(z\) is \(z\oplus f\). Summing its logarithmic potential over the four forbidden words therefore traverses one full parity coset. Define \(A_c=\prod_{|\ell|\text{ odd}}H^{(c)}_\ell\) and \(B_c=\prod_{|\ell|\text{ even}}H^{(c)}_\ell\). For a correct output an ordinary packet has weight \(A_c\), an incorrect one \(B_c\). A complementary packet interchanges them. With two ordinary packets the two weights are \(P_c=A_c^2,\ Q_c=B_c^2\); with opposite packets both are \(A_cB_c\). Conditional on its endpoint bits the sum \(P_c+Q_c\) is constant. The homogeneous source law has independent fair vertex bits and independent error bits \(d_e\) with probability \(Q_c/(P_c+Q_c)\) of one, mapped bijectively to \(z_e=x_u\oplus x_v\oplus d_e\). The chart baseline after summing all sources is the explicit \(2^{|V_{\rm graph}|}(P_c+Q_c)^{|E_{\rm graph}|}2^{J|\mathcal E|}\).

Use the vertex and error bits as the independent chart seed coordinates. Give a real reference the three-coordinate scope of the edge containing its old clause. Further join any reference sites with intersecting scopes. The host remains bounded-degree uniformly in graph size. For fixed seeds the reference-defect ratio on a component \(C\) is the same ratio as before. It depends only on the seeds in its scope and is bounded pointwise by \(q^{|C|}\). Different components use disjoint seed coordinates. Thus integrating gives the component activity equal to the expectation of this ratio over its independent local seeds. Both the activity and its seed law tilted by that ratio are computable in \(\exp(O(|C|))\) operations. Choose \(t\) sufficiently small for this enlarged degree.

The two-chart counting and rejection argument now integrates the old bits as well. For coherent preparation use the same truncated component branching. After fixing the support, generate each short component's seeds coherently from its tilted local law, and untouched seeds from their independent chart law. Enumeration of the \(O(L)\) relevant bits per component is polynomial. The path and seed bookkeeping can be uncomputed from phase, reference configuration and seeds. Convert the old seeds in place to \((x_v,z_e)\) by the bijection, then clear the chart with the canonical majority. On a retained chart this gives the correct source and reference amplitudes jointly, with the truncation and approximation errors already proved. Finally append each guarded block's private state. This prepares the full positive vector even on connected old-source graphs of unbounded treewidth. The satisfiable and unsatisfiable signings here are recognizable from their packets. General old-source preparation remains open.
