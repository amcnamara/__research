# A degree-two probe at fixed activity on a high-girth apex graph

For the unweighted antiferromagnetic Ising law with weight \(2^{\#\mathrm{cut}}\), estimating one edge to additive error \(1/10\) on every graph in an explicit family suffices for SAT decision. The graph is simple, has logarithmic girth, and becomes planar after deleting one vertex. The queried edge meets a degree-two vertex. A maximum cut is supplied. Degrees of the original logical vertices grow. A complementary algorithm samples the entire physical law in expected polynomial time when contracting the degree-two chains leaves sufficiently weak interactions outside a computable forest. [Guarded exact-one graph](apex-cuts-exact-one.md)

## Compressing and sampling the chains

Fix an integer activity \(w>1\), and let \(\rho=(w-1)/(w+1)\). A path of length \(l\) has endpoint transfer matrix \(\left(\begin{smallmatrix}1&w\\w&1\end{smallmatrix}\right)^l\). Up to an endpoint-independent factor, the two possible entries are \(1\pm(-\rho)^l\). The ratio of the more likely to the less likely endpoint relation is

\[
 R_l=(1+\rho^l)/(1-\rho^l).
\]

Find the maximal degree-two chains by traversal. Components that are single cycles admit a direct two-state dynamic program. Retain both endpoints of the queried edge as extra terminals if needed. Loops on the contracted graph supply constants. Parallel chains may be combined by multiplying their equal and unequal transfer entries. Compute the ratio \(R_e\ge1\) of the larger product to the smaller. In particular opposite signs at different path parities can cancel. Take a maximum spanning forest of these effective edges, using the ratios themselves for comparisons. This minimizes the sum of the omitted logarithms by the spanning-tree greedy rule. Use the exact rational product \(M=\prod_{e\text{ omitted}}R_e\) for a certificate.

Draw the exact tree spin law on all branch vertices (an arbitrary forest root is fair), and accept with probability equal to the product of the observed omitted entries divided by their per-edge maxima. The acceptance probability is at least \(1/M\), and the accepted sample has exactly the required endpoint law. Given endpoints, draw the interior of each original chain independently using suffix transfer counts. The same computation works after fixing named vertex colors by tree dynamic programming. Supplying the two colors of a pinned edge up to global complementation suffices to condition on its parity. All integers in the calculation have polynomial bit length for fixed \(w\). Exact rejection therefore costs expected polynomial time if \(M\) is polynomial in the explicit graph size.

For a simple sufficient size bound, remove a forest of short chains and suppose every remaining chain has length at least \(L\), with at most \(h\) remaining chains. The short chains in this statement must themselves form a forest on the contracted graph. Taking that forest within a spanning forest bounds \(\log M\) by \(h\log R_L\) before cancellation of any parallel chains. For \(\rho^L\le1/2\) this is at most \(3h\rho^L\). Thus lengths at least \(\log_{1/\rho}h\) on the remaining chains give constant expected rejection cost (up to the finitely many small values of \(h\)). This covers the previously constructed long single-path replacements at any fixed activity, even though the marked optimum still decides SAT at zero temperature.

## Amplification at the very same activity

Start with the old six-edge-per-clause apex multigraph with a known dummy of value \(4m\), and guard \(t\) equal in color to the apex \(r\) on the marked branch. Pin the absolute orientation at \(r\) for the calculations. Write \(n\) for the number of nonapex logical vertices. Use \(q=6\) free guard-one bits, so there is exactly one old optimum with \(t\ne r\), and \(H=64\,\#\mathrm{SAT}\) with \(t=r\). Choose an odd \(L\ge3\) of order \(\log(n+2)\), for example the smallest odd integer at least \(\log_3(n+2)\) and at least three. Replace *every* old edge occurrence by \(K=(n+8)3^L\) internally disjoint length-\(L\) paths. Add a fresh vertex \(y\) with the two direct edges \(ry,ty\), and one additional private length-\(L\) path from \(r\) to \(t\). Query the event \(y=r\). For this construction the activity is always \(w=2\), hence \(\rho=1/3\). All graph sizes are polynomial and all path copies are explicit.

Summing the long paths produces \(R_L^{KC}\) up to a common factor when the old cut has value \(C\). Put \(U=R_L^K\); the inequality \(\log((1+x)/(1-x))\ge2x\) gives \(U\ge\exp(2(n+8))\ge 5\cdot 2^{n+5}\). The additional length-\(L\) path supplies a relative factor \(R_L\) when \(t\ne r\). The two probe edges then give a combined factor of five for \(t=r\) and \(4R_L\) for \(t\ne r\), up to one common scale. Here \(R_L\le14/13\), so five is the larger. The dummy alone contributes \(4R_L U^{4m}\). All old nonoptimal assignments contribute at most \(5\cdot 2^n U^{4m-1}\), giving nonoptimum probability below \(1/32\). Among old optima, the conditional probability of \(t=r\) is \(5H/(4R_L+5H)\) on YES and zero on NO. In the full law this gives \(\Pr(t=r)>0.95\) on YES and \(\Pr(t=r)<1/32\) on NO.

Finally the actual degree-two probe has conditional probabilities \(\Pr(y=r\mid t=r)=1/5\) and \(\Pr(y=r\mid t\ne r)=1/2\). Thus

\[
 \Pr(y=r)=\tfrac12-\tfrac3{10}\Pr(t=r),
\]

which is below 0.215 on YES and above 0.490 on NO. Threshold \(0.35\) works even with additive error \(1/10\). This is a positive-probability measurement of one actual edge in a fixed-activity graph. A uniform bounded-error polynomial quantum estimator would put SAT in BQP, giving P=NP under the external premise P=BQP. The estimator is open.

All parallel paths have private interiors. Every cycle uses at least one full long path, so the graph is simple with girth at least \(L\), which is logarithmic also in its polynomially related output size on the bounded-occurrence source. Deleting \(r\) leaves a planar arrangement of parallel paths and one leaf. The distance between distinct original branch vertices is at least \(L\) except for the single short route through \(y\) between \(r,t\). At zero temperature the best long-path contribution on an old coloring is \(K((L-1)6m+C)\). If \(t=r\), the two-edge probe contributes two and the additional long path contributes \(L-1\). If \(t\ne r\), they contribute one and \(L\). The combined contribution is always \(L+1\). Thus the true optimum is \(K((L-1)6m+4m)+L+1\), and the old dummy gives an explicit maximum cut. [Direct finite checks](../experiments/fixed_activity_apex_paths.py)
