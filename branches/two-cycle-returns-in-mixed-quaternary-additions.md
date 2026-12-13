# Two cycle returns in mixed quaternary additions

In the normalized four-digit network, take two vertex-disjoint simple cycles such that deleting their edges leaves a connected graph. On each cycle \(i\), let one of its edge matrices admit a decomposition into permutation matrices in which a crossed permutation is selected with probability at least \(b_i>0\). The other edges, signs and vertex charges are arbitrary. For **every** demand the original fair spanning-tree proposal passes with probability at least
\[
                         b_1 b_2/32 .
\]
The statement applies on the aligned quotient or after suppressing series, parallel and leaf regions. It can certify irreducible graphs with no edge in the convex hull of crossed permutations. The exact tree trial then supplies uniform named source witnesses and the full balanced physical sampler at fixed retained order. [Normalization and four-digit reductions](root-acceptance-through-quaternary-series-and-parallel-regions.md) · [Cycle-pair test](../experiments/return_support_on_two_quaternary_cycles.py)

## Independent shifts around the two cycles

Join the cycles with a shortest path \(P\) between their vertex sets after deleting their cycle edges. Its interior avoids both cycles. Its endpoints are their anchors. Let \(H\) be the union of the cycles and the path, and let \(D\) contain the cycle vertices other than the anchors. In the graph remaining after removing all edges of \(H\), every component meets \(P\). Indeed, before deleting the path edges the graph was connected, and the removal of such edges can only separate components touching path vertices.

Expose the exterior subject to the equations at the vertices outside \(H\). The shifts that this exterior supplies to **all** vertices of \(D\) are independent uniform digits under this conditioning. To see this, prescribe any vector on \(D\) in addition to the exterior equations. The full set of equations then occupies the complement of \(P\). The forest rooted in \(P\) gives probability \(4^{-|V\setminus P|}\) for every prescription. With \(H\) open the exterior equations alone have probability \(4^{-|V\setminus H|}\). Their ratio is \(4^{-|D|}\). This argument permits fixing all independent unary charges first. The shifts on \(P\) may depend on the resulting record.

Independently sample the permutation representation of each matrix inside \(H\). At a nonanchor cycle vertex the equation gives a signed translation \(x\mapsto -x-c\) from one incident digit to the next. Around a cycle, propagation defines a permutation \(f\) from one incident digit at the anchor to the other. After imposing the nonanchor equations, the anchor receives \(x+f(x)\) for a fair digit \(x\). If \(f\) is crossed, this has three possible values of masses \(1/2,1/4,1/4\). For example the bit swap gives \(0,3,3,2\); independent signed translations of its two ends preserve the three-value property, as can also be checked on the sixteen crossed permutations.

Track the image of the partition into opposite pairs. A uniform signed translation fixes the distinguished partition and interchanges the other two with probability \(1/2\). The first crossed edge necessarily moves the distinguished partition. Before any subsequent crossed edge the two nondistinguished states are equiprobable. Its probability \(a\) of being in the distinguished state therefore updates to \((1-a)/2\). Aligned steps preserve this probability. After \(m\) crossed steps the probability of a crossed return is \(\tfrac23(1-(-1/2)^m)\). In particular this probability is at least \(1/2\) whenever \(m\ge1\). Reversing the traversal uses the inverse permutations and leaves their alignment types unchanged.

Thus the two cycles independently supply three-outcome laws with joint probability at least \(b_1b_2/4\). On that event the connecting path, for any realized shifts on it, carries the first law by a permutation. Its support and a translate of the reflected second support intersect in at least two digits. Each intersection contributes at least \(1/16\). All nonroot equations within \(H\) cost the same \(4^{-(|H|-1)}\) for every exterior and permutation record, by the open-equation identity. Consequently averaging the conditional passes preserves the lower bound \(b_1b_2/32\) for the original tree procedure.

## Certification and a family with increasing width

For a crossed permutation \(f\) supported by an edge matrix \(P\), one can assign it probability \(\min_a P_{a,f(a)}\). Subtract that multiple of its permutation matrix and decompose the equal remaining row and column sums. The maximum of these sixteen lower bounds is a certificate, and the pure crossed-mixture test gives \(b=1\) when applicable. Every positive entry of any two-terminal table built by the earlier reductions has an absolute lower bound: immediately subordinate one-terminal messages have positive floor \(4^{-B_4}\), and the two-terminal support argument applies to the remaining expression. Thus even a numerically evaluated positive certificate gives a size-independent iteration bound on the original source class. The implementation accepts a supplied cycle pair or searches one shortest cycle through each edge and tests pairs. The latter is a polynomial-time sufficient search.

Replace each edge of a square torus with a diamond between two boundary edges. Attach two triangles by three separate links each and replace their edges and links by the same construction. Using signed four-digit permutations on the two paths and conserved cells for degree-two vertices gives, after suppression and up to endpoint signed translations, the matrix
\[
 \begin{pmatrix}
  1&0&0&0\\
  0&0&1/2&1/2\\
  0&1/2&1/4&1/4\\
  0&1/2&1/4&1/4
 \end{pmatrix}.
\]
Each connection permits a crossed permutation of weight \(1/4\) and fails the pure crossed-mixture test. The original quotient's distinct-neighbor core also peels away: each diamond arm has a two-port component, after whose removal the two branch vertices each have one neighbor. The suppressed graph contains the torus, and deletion of both triangle edge sets leaves it connected. The uniform tree floor is \(1/512\) for all sizes. The fixed deterministic entry in the displayed matrix illustrates why the two-cycle calculation can work with partially noiseless connections.

The checker verifies 10,368 complete shift records, 1,536 three-value return joins, all 4,096 demands on each of a deterministic and a stochastic graph, and literal draws on the 7,548- and 15,548-clause torus instances. It rejects a pair whose edge deletion disconnects the exterior. A graph for which all three tests fail may still admit uniform witnesses. The universal positive root probability remains a separate question. [Finite identities and signed torus printer](../experiments/check_return_support_on_two_quaternary_cycles.py)

## Two theta subgraphs with arbitrary attachments

Take two vertex-disjoint theta graphs in the normalized network. In each, one branch consists of a single marked edge between the ends of two other internally disjoint paths. If the marked edge supports a crossed permutation with mixture weight \(b_i\), then every demand passes with probability at least \(b_1b_2/8\). The exterior may disconnect when the two subgraphs' edges are removed. A shortest path joining the vertex sets supplies one attachment vertex in each theta, possibly in the interior of a long branch. With the connected union open, its exterior equations have their usual uniform mass. All induced shifts inside the union may be fixed arbitrarily. [Recognition and original tree sampler](../experiments/two_theta_root_support.py)

Condition on all internal edge permutations. In a theta whose marked edge is crossed, choose as one long branch a path containing the attachment (either one when the attachment is an end). Suppress the other long branch. The marked edge and the suppressed branch then act in parallel by permutations \(f,g\), with \(f\) crossed and \(g\) arbitrary. Their sums at the two ends have the joint histogram
```math
       T_{uv}=\#\{(a,b): a+b=u,\ f(a)+g(b)=v\}.
```
The two remaining path segments transport these sums to the attachment by two arbitrary permutations \(j,k\), allowing any fixed charges and empty path segments. The residual histogram there is \(h_z=\sum_{j(u)+k(v)=z}T_{uv}\), with denominator 16. This follows by the same one-open-equation normalization as for a single cycle. Both long paths may have arbitrary length.

The finite calculation is given here with its full range. Loop over the sixteen \(f\) with \(f(0),f(2)\) of different parities and over all 24 permutations \(g\). Increment \(T_{a+b,f(a)+g(b)}\) for each of the sixteen digit pairs, using residues modulo four. Of the 384 tables with multiplicity, 128 have twelve positive cells and 256 have nine. Among the 24 distinct tables, loop over all \(24^2\) choices of \(j,k\), sum the cells as above and sort the resulting histogram increasingly. The resulting list is
\[
 (0,4,4,8),\ (0,4,6,6),\ (1,2,4,9),\ (1,3,3,9),\
 (2,2,4,8),\ (2,4,4,6),\ (3,3,4,6),\ (4,4,4,4).
\]
For two entries of this list the minimum scalar product, putting one in reverse order, is 32. A path between the two attachment sites permutes the first residual before adding it to the second. Independence of their internal digit draws gives probability at least \(32/16^2=1/8\) for each final value, for every exterior. This finite local bound is attained by pairing the first histogram with itself in opposite orders. The independent marked edges both select a crossed permutation with probability at least \(b_1b_2\).

More generally, two independent vertex charges \(\mu,\nu\) anywhere in a connected network give the bound \(\sum_{i=1}^4\mu_{(i)}\nu_{(5-i)}\), where the entries are sorted increasingly. Condition outside a shortest path between their sites. A doubly stochastic path matrix is a mixture of permutations and the reversed pairing minimizes the scalar product. A single charge gives at least its least entry. These statements apply to charges already computed by eliminating branches. On the printed mixed torus the two-theta certificate gives \(1/128\), with every effective edge still outside the pure crossed hull. The checker also covers all 1,225 pairs of four-draw charge histograms. [All tables and original named output](../experiments/check_two_theta_root_support.py)
