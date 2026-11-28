# Predicting the active signs from the implication loss after the free pin

Fix every \(D\) spin to \(+\) in the four-relation template. The positive \(ABC\) rows on the complete occurrence-split image have disjoint work edges between \(B,C\), since every occurrence clone is fresh. Even the augmented dummy work rows have this property. The other three face types create seeds and pair demands. This permits a deterministic search for the next active signs from the printed clauses. Its certificate concerns the loss of an *explicit right completion* as a function on \(A\); it accounts for higher-order interactions induced by that completion. [Fixed-sign source and free class](one-free-and-two-pinned-classes-of-native-clauses.md)

## The maximal right assignment

Use bits with \(1\) meaning positive. Let \(x_B\) indicate \(b=+\), and let \(x_C\) indicate \(c=-\). For a word \(a\) of \(A\)-bits the four row types have the following interpretation.

| Face | Requirement |
| --- | --- |
| Positive \(ABC\) | \(x_B\Rightarrow x_C\) for \(a=1\), and \(x_C\Rightarrow x_B\) for \(a=0\) |
| \(ABD\) | Force \(x_B=0\) if \(a=0\) |
| \(ACD\) | Force \(x_C=0\) if \(a=1\) |
| \(BCD\) | Demand \(x_B\lor x_C\) |

Starting at the forced zeros, follow the work implications **backwards**. Assign zero to all reached sites and one to the rest. This is the coordinatewise greatest assignment satisfying every work row and both seed types. Every reached site is forced, and any implication with a zero conclusion now has a zero antecedent. Each demand is monotone increasing. Let \(F(a)\) count the missed demands on this assignment. This is its exact printed loss, and \(F(a)=0\) precisely when \(a\) extends perfectly. The unrestricted minimum at a fixed \(a\) may be smaller when positive loss is unavoidable, since it can trade away a work row or seed.

When the underlying simple work graph is a matching, every missed demand is detected from the seeds at its two endpoints and their respective work neighbors, and the work orientations on those pairs. Matching includes isolated vertices and allows parallel work edges for this statement. At bounded occurrence each demand has a constant-size guard truth table; each guard occurs in boundedly many tables. Construct the tables directly by enumerating their guards and applying the stated reachability rule. All results below extend whenever these tables and the joint environments in the next paragraph can be enumerated in polynomial time. The complete gap image already has work paths of depth at most one once \(A\) is pinned. This directed depth alone does not select \(a\).

## The sign of each mixed difference is computable

For a guard pair \(i,j\) define the mixed difference by
\[
   \Delta_{ij}F(z)= F(z,1,1)-F(z,1,0)-F(z,0,1)+F(z,0,0).
\]
Compute its minimum \(m_{ij}\) and maximum \(M_{ij}\) over all other bits. Only tables containing both guards contribute. Enumerate the union of their remaining guards, evaluating the **sum** at each setting before taking its extrema. This permits cancellations. The union has bounded size on the matching family at fixed maximum occurrence, so all these extrema are polynomial-time computable. Pairs that never share a table have zero difference.

Orient bits by a candidate word \(y\), writing \(F_y(x)=F(y\oplus x)\). Define nonnegative costs for the two parities by
\[
 c_{ij}(0)=\max(0,M_{ij}),\qquad c_{ij}(1)=\max(0,-m_{ij}),\qquad
 K(y)=\sum_{i<j} c_{ij}(y_i\oplus y_j).
\]
Flipping one of \(i,j\) negates the mixed difference; changing the background variables permutes the backgrounds. Thus each cost is exactly the positive part of the worst mixed difference in the requested orientation. In particular \(K(y)=0\) means \(F_y\) is submodular. Detect such an orientation by the allowed pair parities: a pair with neither cost zero makes this certificate impossible, two zeros impose nothing, and one zero gives one signed parity equation. Propagate these equations on the guard graph, retaining predecessors or checking every edge against the final labels.

On the complete source, \(D\) is free on every word and NAE is invariant under simultaneous reversal. On YES some \(A\)-word \(w\) and its complement therefore both extend with \(D=+\). Thus \(F(w)=F(\bar w)=0\). This hypothesis on the two perfect completions is also sufficient on other instances. A zero-cost orientation \(y\) **itself extends perfectly**, as does its complement. The missing active prediction is obtained by solving the signed graph computed from the implication tables; the original word is obtained by the backward reachability rule.

More generally for any \(y,w\), put \(S=\{i:w_i\ne y_i\}\). Rectangle telescoping gives
\[
 F(y)+F(\bar y)-F(w)-F(\bar w)\ \le\
             \sum_{i\in S,j\notin S} c_{\{i,j\}}(y_i\oplus y_j)\ \le\ K(y).
\]
Indeed in the coordinates of \(F_y\), add the bits of the complement of \(S\) one at a time, comparing the increment starting above \(S\) to the increment starting above the empty set. Add the bits of \(S\) in any fixed order inside each difference of increments; every pair across the cut occurs in one mixed difference. This proves the earlier zero-cost assertion and shows that trying both gauge orientations gives native loss at most \(K(y)/2\) on the stated YES promise. The two actual losses can always be evaluated for an unconditional output check.

There is a polynomial way to get a candidate even with incompatible pair preferences. Subtract the smaller cost on every pair, accumulating their sum \(K_0\). The remaining objective is the weighted number of failures of the cheaper-parity requests, with weight \(|c_{ij}(1)-c_{ij}(0)|\); let \(W\) be the total weight. Thus \(K_0+\) weighted parity loss equals \(K(y)\) pointwise. A signed-pair semidefinite relaxation of weighted loss with value \(s\) and deterministic hyperplane rounding give a word of weighted loss at most \(\sqrt{Ws}+\xi\) for additive tolerance \(\xi>0\), using the edgewise angle bound and weighted Cauchy–Schwarz. Use optimization and rounding precision within a reserved slack. If \(W=0\) every word achieves \(K_0\). Therefore \(K_0+\sqrt{Ws}+\xi\) below twice the target raw budget certifies recovery on YES. This test uses the actual higher-order completion function; existence of a small value of this bound on every YES remains open. [Signed-pair rounding](rounding-anchor-occupation-tables.md#recovering-a-globally-consistent-parity)

## A coupled family with a fourth-order projected interaction

Construct a bundle with distinct guards \(a_0,a_1,\ldots,a_k\). Give it one work row \(ABC(a_0,b,c)\). For each \(i\ge1\) add two complete three-face equality packets, one on \((a_i,b,\widehat c_i)\) and one on \((a_i,\widehat b_i,c)\), each with its own \(D\) site. Here \(b,c,\widehat b_i,\widehat c_i\) are private to this bundle, with distinct hatted sites. Each packet has zero loss exactly when its three active spins agree, and its loss is independent of its \(D\) sign pointwise. Work edges remain a matching. Bundles can overlap on guards along any bounded-degree hypergraph.

This bundle contributes exactly \(k\) times the indicator that the \(k+1\) spins \((-a_0,a_1,\ldots,a_k)\) are not all equal to the computed \(F\), in these displayed sign coordinates. If both leaf signs occur then \(x_B=x_C=0\) is forced by seeds. Each positive leaf loses its demand on \((b,\widehat c_i)\) and each negative leaf loses its demand on \((\widehat b_i,c)\). The other demand at that leaf passes because its private paired site can be set to one. If all leaves have sign \(t\), only one of \(x_B,x_C\) is initially forced zero. The work edge forces the other zero precisely when \(a_0=t\). That loses one demand for each leaf. Otherwise all demands pass.

For \(k=3\) the cost has a nonzero fourth-order Fourier coefficient, since the indicator of equality of four signs has nonzero coefficient \(1/8\) at their full product. When the demanded guard signs of all bundles are consistent, orient by any such word. In that orientation each term charges a nonconstant set. Its mixed difference is nonpositive: the differences for a fixed pair are \(-k\) when the remaining spins are all zero or all one and zero for a mixed remaining set (for this four-site case). The algorithm discovers a zero-cost gauge even if the participating guards and their polarities are relabeled. A connected example of arbitrary size takes guards on an even cycle of length at least eight. At each index use it as center and take the guards at offsets \(1,3,5\) as its leaves. Alternating guard signs fit all bundles, while either constant \(A\)-word forces at least one native failure per bundle. Indeed satisfying both packets at each leaf makes \(b=c=a_i\), which fails the work row when the center has the same sign. Guards are all in the same public class.

On this family the **raw** cost on the uneliminated sites has no submodular sign orientation. The three pairs among \(a_0,b,c\) each have a positive coefficient from their work triangle. No packet contains any two of these three, and no other bundle uses the private \(b,c\). A submodular orientation of the raw quadratic objective would need to reverse the sign of all three edges of this triangle by vertex switches, contradicting their positive sign product. The projected orientation criterion therefore applies on a coupled family with fixed degree, an extensive number of frustrated raw triangles, and no passing class-constant \(A\) prediction. It concerns the specified completion, without a claim that all other preprocessing fails on these bundles. [Exact reachability, mixed-difference and bundle checks](../experiments/predicting_active_signs_from_the_projected_implication_loss.py)

## Averaging the two complementary profiles can make the certificate exact

Use \(H(a)=(F(a)+F(\bar a))/2\) in the mixed-difference calculation. Evaluate each local demand table and its bitwise reversal on the same scope before assembling pair environments. For any pair, reversing all guards preserves the sign of the mixed difference and complements its background. The resulting derivative is the average of two derivatives of \(F\), so both orientation costs for \(H\) are at most the corresponding costs for \(F\). This operation therefore never increases \(K(y)\) for any gauge \(y\). On the free-class YES promise \(H(w)=H(\bar w)=0\); the rectangle bound yields \(H(y)\le K_H(y)/2\). Testing both \(F(y)\) and \(F(\bar y)\) gives an actual word with loss at most \(H(y)\).

A 14-row example gives strict improvement. Use work rows on \((a_1,b_1,c_1)\) and \((a_0,b_3,c_3)\), and four full equality packets on \((a_0,b_0,c_1),(a_2,b_1,c_3),(a_2,b_2,c_1),(a_1,b_3,c_0)\), with a private \(D\) per packet. In order of masks \(a_0+2a_1+4a_2\), the exact \(F\) values are
\[
                       (3,1,0,1,1,0,2,2).
\]
The mixed difference of guards \(0,2\) takes both \(-1\) and \(+1\), so neither choice of relative orientation makes \(F\) submodular. In contrast, averaging gives exactly
\[
                 H(a)=\mathbf1[a_0=a_1]+\tfrac32\mathbf1[a_1=a_2].
\]
Both alternating guard predictions extend perfectly. One can identify the last guard of each such cell with the first of the next, keeping all right sites private. The symmetric profiles add, and the alternating requirements remain consistent for any length of chain. Each cell's original mixed difference on its two end guards still changes sign because no other cell contains both. The connected family therefore preserves the separation at bounded occurrence.
