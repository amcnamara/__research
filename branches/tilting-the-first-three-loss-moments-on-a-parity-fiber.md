# A source witness from the first three loss moments

On the signed five-row source, three exact moments give a polynomial witness test beyond both published parity-pin certificates. There are connected perfect sources of growing affine rank on which the new test succeeds at extensive excess. There are also connected perfect and gap-NO sources with identical first \(c\log s\) loss moments on the uniform parity fiber, the same number of clauses \(s\), and cold native log partitions more than \(18s\) bits apart. The positive test now runs in the ordinary source solver before recursive branching. [Affine parity-fiber solver](affine-residuals-for-the-original-five-row-source-promise.md) · [Native compilation and original promise](sat-loss-at-five-row-private-junctions.md)

## The strict quadratic test

Let the \(m\) intact ternary parity equations be consistent. Parameterize their exact solution fiber by uniform independent bits \(z\). Let \(V(z)\) count the failed ordinary clauses, \(e\) their number, \(s=4m+e\), and \(g=3s/32\). The literal Walsh table of \(W=8V\) is \(W(z)=\sum_h c_h(-1)^{h\cdot z}\), with at most \(7e\) nonconstant terms. The expansion works on overlapping or rank-deficient ordinary scopes.

Write \(\mu=c_0\) and \(v=\sum_{h\ne0}c_h^2\). The moments \(m_j=\mathbb E W^j\) through three are
\[
 1,\quad \mu,\quad \mu^2+v,\quad
 \mu^3+3\mu v+6\!\!\sum_{\substack{0<h<k<l\\h\oplus k\oplus l=0}}\! c_hc_kc_l .
\]
The last sum uses pairs and a lookup of their XOR. Form the symmetric integer matrix \(M_{ij}=4m_{i+j+1}-3s\,m_{i+j}\) for \(i,j=0,1\). This represents \(\mathbb E[(4W-3s)(a+bW)^2]\). It is a rescaled version of the requested matrix in \(1,V\) and has the same negative-direction test. The moment computation takes \(O((e+1)^2)\) integer operations on masks and coefficients of polynomial bit length.

Put \(M=(\begin{smallmatrix}u&v_1\\v_1&w\end{smallmatrix})\). A negative diagonal gives a coordinate direction. With nonnegative diagonals and negative determinant use \((-v_1,u)\) when \(u>0\), or \((w+1,-2v_1)\) when \(u=0\). These give strictly negative rational scores. Fix the free bits one at a time, keeping this same tilt. Substitute zero into the current Walsh table and recompute the expectation. The one-branch expectation is twice the parent minus the zero branch, so one can always retain or lower the score. As soon as the raw conditional mean drops below the threshold, ordinary conditional expectations suffice for the remaining bits. The final strict negative score implies \(V<g\). The code lifts the named word, checks every intact equation, and verifies the failed ordinary clauses. On the perfect-versus-\(g\) promise this certifies YES and supplies the previously proved \(9s\)-bit native score interval for either printing. A positive-semidefinite matrix leaves the existing search available. [Moment entries](../experiments/tilted_moments_on_affine_source_fibers.py) · [Named extraction and integration](../experiments/affine_residuals_at_five_row_junctions.py)

## A growing source beyond the actual pin certificates

Take \(k\ge14\) divisible by seven. Force four distinct names to zero with the four homogeneous three-name parity equations on their three-element subsets. Comparing equations forces all names equal, and one equation then forces zero. Make \(k\) copies of each of three roots \(X_1,X_2,X_3\), using one of those zero names and one intact equation per extra copy. This uses \(m=3k+1\) intact equations.

On every triple with one copy of each root put a single ordinary clause. Assign forbidden corners \(1,\ldots,7\) cyclically by the sum of the three copy indices modulo seven. Each nonzero corner occurs \(K=k^3/7\) times. Finally attach \(L=2\lfloor K/16\rfloor\) ordinary clauses to \(X_1\), each with a distinct fresh positive pair. Use each sign of \(X_1\) in half of those rows. All scopes are proper and distinct. The source incidence graph is connected, every ordinary clause has local rank three, and \(e=7K+L>52m/3\). The all-zero roots and positive fresh bits extend to a perfect source.

On the uniform fiber,
\[
 V=K{\bf1}_{X\ne000}+U,\qquad U\ \sim\ \mathrm{Binomial}(L/2,1/4)
\]
with \(U\) independent in distribution of \(X\). Given the roots exactly half the attached clauses test their disjoint fresh pairs. In the Walsh table of \(8V\), each of the seven nonzero root characters has coefficient \(-K\), the constant equals \(7K+L\), and all other nonzero coefficients have absolute value one. The pure \(X_1\) contributions of the fresh clauses cancel. The supported rank is \(3+2L=\Theta(e)\).

A simultaneous pin set of the published kind spans no other supported character. At most one of its basis members can be a nonzero root character, since the sum of any two distinct such characters is also present. Its total credit is therefore at most \(K+2L+2\), irrespective of the basis chosen by the algorithm. After that credit, four times the remaining scaled mean minus \(3s\) is at least \(3K-7L-12m-8>0\) for all displayed sizes. The largest single credit is \(K\). Both strict pin tests miss.

Use the explicit tilt \(V-K-L/8\). On \(X=000\), \(U\le L/2\le K/16\), \(g\ge21K/32\), and the magnitude of the tilt is at least \(15K/16\). This event has probability \(1/8\). On the other seven root values the tilt has conditional second moment \(\operatorname{Var}U=3L/32\), and \(V-g\le17K/16\). Consequently
\[
 \mathbb E[(V-g)(V-K-L/8)^2]
 \le-\tfrac18\,\tfrac{19K}{32}\left(\tfrac{15K}{16}\right)^2+
 \tfrac{17K}{16}\tfrac{3L}{32}<0 .
\]
At \(k=14\) the actual single and simultaneous credits were 392 and 440, with surviving rank 99. At \(k=21\) they were 1,323 and 1,487, with rank 331. The extracted words both had zero literal loss. At \(k=14\) the native lifts scored all 56,316 bare and 74,100 decorated clauses. The checker also exhausted 5,509 affine words and compared 796 exact moment matrices. On 256 independent satisfiable ordinary triples the matrix is positive definite, and the existing search still finds a perfect word. [Printed sources, pin comparisons and native lifts](../experiments/check_tilted_moments_on_affine_source_fibers.py)

## Which loss moments an incidence cover preserves

Suppose the ordinary signed clause incidence graph has girth greater than \(2r\). In a cover, variables on distinct sheets are independent fair bits; each clause retains its three signed ports. On every \(q\)-sheet cover the first \(r\) cumulants of \(V\) are exactly \(q\) times those on the base, independent of the sheet permutations.

For a direct proof let \(I_c\) be the failure indicator of clause \(c\), and use the formal series
\[
 \log\mathbb E\prod_c(1+u_c I_c).
\]
A coefficient whose support is a disconnected set of clauses is zero. Setting all other variables \(u\) to zero gives a product of independent factors before taking its logarithm. Each connected support of at most \(r\) lifted clauses projects into a connected base incidence graph containing at most \(r\) distinct clauses. The girth assumption makes that image a tree. A tree lifts to \(q\) disjoint copies, so every connected base support has exactly \(q\) copies, with identical joint indicator law and coefficient for any multiplicities. This accounts for all terms through degree \(r\). Substituting \(u_c=e^t-1\) yields the ordinary cumulant claim. Equal-sheet covers then have equal raw loss moments through \(r\).

At each used base \(A\) name attach one intact parity equation on that name and two fresh bits. On the exact solution fiber each assignment of the old names has the same number of extensions, for every lift used below. Thus the cumulant identity applies to the ordinary loss on the actual intact fiber.

### Perfect and far connected lifts

Use a connected, linear tripartite ordinary hypergraph, with one vertex in each of \(A,B,C\) per clause, \(e_0\) clauses and \(v_0\) used variables. Take a signing on which every assignment loses at least \(7e_0/64\). The high-density bases below have a cycle in their \(A,C\) projection, since pairwise linearity makes all \(e_0\) projection edges distinct and \(e_0>v_0\).

In both covers, take an even number \(q\) of cyclic sheets, attach each \(A\) port to its own sheet, and shift the \(C\) port on one chosen edge of that cycle forward by one. Other \(C\) shifts are zero. For the NO lift, all \(B\) shifts are zero. Compared with \(q\) independent copies, at most one ordinary clause per sheet changes, giving loss at least \(q(7e_0/64-1)\) for every word. For the YES lift, if the first two forbidden bits are \(a,b\), shift that \(B\) port by \(a\oplus b\oplus1\). Assign every old bit the parity of its sheet. The first two forbidden values can never occur together; the fresh intact parity equations can all be satisfied. On both lifts, traversal of the designated \(A,C\) cycle changes the sheet by one. Since the base is connected, this transitive return proves connectedness of both full signed source instances, including their intact tails.

There are \(e=qe_0\) ordinary clauses and \(m=q|A|\) intact equations. On the bases below, \(q(7e_0/64-1)\ge3(e+4m)/32\). The NO bound is independent of whether the intact equations are satisfied. The YES normalized native log partition is nonnegative. The NO upper bound is \(n+3e-189s/8\) for \(n=q(v_0+2|A|)\) used names. At the stated densities \(n+3e<45s/8\), giving a separation of more than \(18s\) bits after restoring the common native normalization. The two covers have identical sizes and local projection ranks. [Native score and scale on both promises](affine-residuals-for-the-original-five-row-source-promise.md)

### A concrete topology for three moments

Use three parts indexed by \(\mathbb Z_M\), with \(M=3^{13}\). Let \(D\) be the \(2^{13}=8192\) integers whose thirteen ternary digits are zero or one. Put one clause on \((A_i,B_{i+d},C_{i+2d})\) for every \(i\) and \(d\in D\). Any two ports determine their edge since two is invertible modulo \(M\). Three distinct edges sharing three distinct vertices in a cycle would give \(2d_0=d_1+d_2\bmod M\). Both sides lie between zero and \(M-1\), with no carries in base three. Thus all three differences agree, forcing the same edge. The incidence girth is at least eight. Differences zero and one ensure connectedness and provide an \(A,C\) cycle through the zero edge.

Choose a uniform independent forbidden corner on every ordinary clause. At a fixed assignment the loss is binomial with mean \(e_0/8\), \(e_0=8192M\). Hoeffding's inequality and the \(2^{3M}\) assignments bound the probability of any loss below \(7e_0/64\) by \(2^{3M}\exp(-e_0/2048)<1\). A far signing therefore exists. One can define it as the first signing passing exhaustive verification; the explicit topology and the counting argument do not require an efficient algorithm to find that signing. All even sheet counts yield the promised pair. The finite checker tests analogous smaller topologies, including 32 equal-three-moment cover pairs and 25 pairs with different fourth moments. The first observed difference of the fourth moments of \(8V\) was 288. These small controls verify the cover identity; the far guarantee above uses the large-degree count.

### Matching a logarithmic number of moments at bounded occurrence

Take \(D=8192\) independent uniform perfect tripartite matchings on three parts of size \(M\). Each matching pairs every \(A\) independently by permutations to \(B\) and \(C\). For \(\ell\le M/2\) the expected number of simple incidence cycles with \(\ell\) clause nodes is at most \((6D)^\ell\). To see this, specify at most \((3M)^\ell\) ordered variable lists and \(D^\ell\) matching labels for successive pairs. For each matching, expose the required distinct triples one at a time. If a port needed for a new pair has already been used, a distinct required triple is impossible. Otherwise the remaining perfect tripartite matching is uniform, so the chance that the prescribed pair shares a triple is at most \(1/(M-\ell)\). Pairs in the same part are infeasible. Multiplication gives the bound, allowing overcounts of each cycle.

Put \(r=\lfloor\log M/(4\log(6D))\rfloor\). The expected number of cycles of lengths through \(2r\) is at most \(2M^{1/4}\). Some realization has at most \(\sqrt M\) such cycles. Removing at most one clause from each leaves at least \(DM-\sqrt M\) ordinary triples, with incidence girth greater than \(2r\). A connected component has density \(e_0/v_0\ge D/4\) for all large \(M\), by averaging over the at most \(3M\) variables. This component has a cycle, so its size grows as \(r\) grows. It is linear once \(r\ge2\).

The same sign count now has upper bound \(2^{v_0}\exp(-e_0/2048)<1\). At this density \(7e_0/64-1\ge3(e_0+4|A|)/32\) for large sizes, and the native score separation follows as above. Take just two sheets. Since \(s\le2(D+12)M\), there is a fixed \(c>0\) for which all moments through \(c\log s\) agree on both original promises. Each original source variable has at most \(D+4\) clause occurrences. The existence proof uses a high-girth subgraph and a far signing chosen by counting.

On the NO member \(V\ge g\) everywhere, so every quantity \(\mathbb E[(V-g)p(V)^2]\) is nonnegative. On its perfect partner the same holds whenever \(2\deg p+1\le r\). Thus a test whose complete observation consists of these global moments, sizes and local ranks cannot decide the two promises or achieve the \(9s\)-bit native accuracy on both. The constructive test above reads the actual signed table during conditional extraction. Two small connected lifts of a graph with incidence girth twelve also give identical first five moments. Their sixth binomial moments differ by exactly \(1/131072\), by direct subset probabilities. [Cyclic lift printer](../experiments/three_loss_moments_on_affine_covers.py) · [Cumulant, scope and higher-order controls](../experiments/check_three_loss_moments_on_affine_covers.py)
