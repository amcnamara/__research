# An extensive frustrated matching at the original expander strengths

There is an explicit infinite family of degree-eleven signed equality sources with exactly \(n/2\) unavoidable failures and shortest contradictory cycle of length \(\Omega(\log n)\). Solving one rational linear system on the printed clauses recovers the two complementary minimizing words. Relative to either word, changing up to half the sites costs at least one additional failure per changed site. This supplies both active references for the original-strength three-chart physical sampler on its packet layout. [Three-chart sampler and compiler conditions](three-chart-sampling-at-original-expander-strengths.md) · [Earlier signed-expander construction](frustrated-spin-charts.md)

## Completing a distant matching

Supply a connected simple ten-regular graph \(H\) on an even number \(n\) of sites with second largest adjacency eigenvalue at most six. Infinite explicit families follow from Morgenstern's degree-\(q+1\) construction at \(q=9\). A bipartite regular graph has equal shores and hence even order. When starting with a nonbipartite Ramanujan graph, its connected bipartite double cover has eigenvalues given by both signs of the old spectrum and retains the required second eigenvalue bound. [Morgenstern, *Existence and Explicit Constructions of q + 1 Regular Ramanujan Graphs for Every Prime Power q*](https://doi.org/10.1006/jctb.1994.1054)

Choose an integer \(\ell\ge1\) with \(n>5B_\ell\), where \(B_\ell=1+11(10^\ell-1)/9\) bounds the size of a radius-\(\ell\) ball at maximum degree eleven. For instance \(\ell=\lfloor (\log_{10}n)/2\rfloor\) works for all sufficiently large \(n\). We construct a perfect matching \(M\) of additional edges. In the growing graph \(G=H\cup M\), maintain
\[
   d_{G-e}(a,b)>\ell\qquad(e=ab\in M).
\]
An edge inserted between currently distant sites creates only cycles of length at least \(\ell+2\), preserving the condition for every previous edge. Deletion also preserves it.

Take a free site \(u\) and match it to any free site farther than \(\ell\), when available. Otherwise all free sites lie in one ball of size at most \(B_\ell\). Their number is even. Take a second free site \(v\). More than \(2B_\ell\) edges are already matched since \((n-B_\ell)/2>2B_\ell\). At most \(2B_\ell\) of them have an endpoint in either radius-\(\ell\) ball about \(u,v\). Choose an edge \(ab\) avoiding both balls, delete it and insert \(ua\), then \(vb\).

To verify the second insertion, write \(G'=G-ab\). Any short simple path from \(v\) to \(b\) after inserting \(ua\) would have to use the new edge, since \(b\) was far from \(v\). Traversing it from \(u\) to \(a\) would require an \(a\)-to-\(b\) subpath in \(G'\), longer than \(\ell\) by the invariant. The other traversal would require a \(v\)-to-\(a\) subpath, also longer than \(\ell\). Thus both insertions are legal. Each iteration covers two more sites. Breadth-first searches and fixed tie orders give a deterministic polynomial-time construction. Make \(H\) positive and \(M\) negative. Every contradictory signed cycle uses an edge of \(M\), so its length is at least \(\ell+2\). The girth guarantee here concerns cycles of negative sign product.

## Recovering the reference and its energy margin

In the displayed orientation the signed adjacency is \(S=A_H-A_M\), with row sum nine. On the space orthogonal to the constant vector the largest Rayleigh quotient of \(A_H\) is at most six. The symmetric permutation matrix \(A_M\) has norm one. Consequently \(S\) has a simple largest eigenvalue nine and every other eigenvalue is at most seven. Equivalently, with \(P=I-\mathbf1\mathbf1^\top/n\),
\[
   L=(10I-A_H)-(I-A_M)=9I-S\succeq 2P.
\]
At the all-equal word all \(n/2\) matching edges fail. Flipping a set \(D\) of size \(k\) gives the exact excess
\[
   V(D)-n/2=|\partial_H D|-|\partial_M D|
       =\mathbf1_D^\top L\mathbf1_D
       \ge 2k(1-k/n)\ge \min(k,n-k).
\]
Thus the two constant words minimize, and every other word incurs a strict excess. Each of the \(11n/2\) signed equalities prints as two complementary repeated-tail implication clauses. A failed equality accounts for exactly one failed clause, giving a minimum raw clause loss fraction \(1/22\).

Switch now by an arbitrary hidden word \(h\in\{\pm1\}^n\) and relabel the sites. In the new labels read the signed adjacency \(S'\) from the printed complementary pairs, counting each equality once. Its top eigenspace is the span of the switched word. Solve \((9I-S')z=0\) by exact rational elimination and fix the first coordinate to \(+1\). This recovers \(h\) up to global sign in deterministic polynomial bit time, without identifying the matching. The argument uses the algebraically largest eigenvalue. Pair orientations, slot labels within the complementary pair, and the global name of either reference leave this recovery valid.

For the physical application, either recovered center \(c\) has \(V(c)=n/2\), and at the active reference selectors the isolated source ratio is \(t^{V(c\oplus D)-V(c)}\), where \(t=2\lambda/(1+\lambda^2)\) for the packet gate loss parameter \(\lambda\). If \(D\) is a chart component of size at most \(n/2\), the ratio is at most \(t^{|D|}\). The physical theorem takes the signed source, this computable reference, maximum degree eleven and the unit excess per flipped site. Its chart weights use the actual frustrated reference energy and physical spacer factors. It gives exact sampling in expected polynomial bit time at the specified original strengths and layout. This conclusion applies to this signed source family. Constructive search for arbitrary gap-SAT sources remains open. [Physical normalization and sampling theorem](three-chart-sampling-at-original-expander-strengths.md)

## Finite controls

Run `python3 experiments/distant_matching_signed_reference.py`. The order-nine projective plane gives a 182-site ten-regular base. Both incidence matrix products have diagonal ten and off-diagonal one, certifying nontrivial adjacency eigenvalues of magnitude three. A legal prescribed partial matching forces the two-edge repair. The checker then recovers the hidden word from 2,002 shuffled clauses by modular elimination, certifying rational nullity one and directly testing the integer eigenvector. On a separate 12-site degree-ten base it exhausts all 4,096 raw words, verifies the excess inequality, and finds exactly two minimizing words with six failures. Geometric controls on a 172-site cycle exercise repairs at radii two, three and four and check the alternate distance of every new matching edge. [Executable construction and controls](../experiments/distant_matching_signed_reference.py)
