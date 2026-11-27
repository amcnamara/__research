# Noise on the ten-symbol forest verifier

Use the doubled verifier with \(m\) clause vertices and \(3m\) native incidences. A word beats the NO threshold when it fails fewer than \(\gamma m\) native tests, where \(0<\gamma\le1/8\). After sampling the clause symbols, the Boolean vertices can respond optimally. The forest may use the whole input and is fixed before sampling its labels. Write \(\Delta\) for the bounded maximum native degree. [Reduction and score](balanced-projection-residual.md#a-projection-verifier-with-the-same-minimum-loss) · [Canonical forest and five-way draw](balanced-forest-rounding.md)

## Two switches and arbitrary symmetric incidence noise

At each incidence \(e=(C,v)\), give the clause its uniform ten-symbol law. Obtain the Boolean label by reversing the symbol's projected vote with any fixed probability \(\delta_e\in[0,1]\). Every resulting edge table has the same vertex marginals, including a fair Boolean bit. Root any forest and use its edge conditionals. Along an edge from a clause to a variable, transmit the vote with an independent flip. From a variable to a clause, flip the incoming bit with the same probability and use the five-way uniform draw on its compatible symbols. Condition on all retained edge flips. They now act as fixed signs while the root labels and clause seeds remain independent. This also permits an arbitrary joint pattern of flips drawn before these labels and seeds.

For two votes at the same variable \(v\) from distinct clauses, at least one of whose two incidences is missing, the conditional correlation magnitude is at most \(1/25\). It is zero across components. Otherwise let \(z_1,\ldots,z_k\) be the distinct variable vertices on the simple path between the clauses. It makes
\[
 k-1+\mathbf1_{z_1\ne v}+\mathbf1_{z_k\ne v}
\]
coordinate switches, including the endpoints. For \(k=1\), a path through \(v\) would retain both incidences, so both endpoints switch. For \(k\ge2\), the two end variables are distinct and at least one endpoint switches. Each switch has transfer magnitude \(1/5\), since the two-coordinate counts are \((2,3,3,2)\). The fixed flips may change the sign. Both votes are fair under the conditioning. Thus their disagreement probability is at least \(12/25\).

The missing incidences give at least \(m/2\) disjoint pairs. Indeed, the undoubled incidence graph has \(3m/2\) edges, \(m/2+n\) vertices and \(c\) components, giving \(n\le m+c\). At most \(m+n-c\) incidences can be retained. Pair the incidences at each even-degree variable and count pairs containing a missing edge. A vote traced back through at most two switched clauses remains unresolved with probability at most \(1/25\). Each switch passes the input on only one of five independent seeds, and fixed edge flips do not change which maps resolve the vote. The two traces need not be independent. Thus each pair contributes a locally certified conflict with probability at least \((12-2)/25\). The expected number of certificates is at least \(m/5\), a margin of at least \(3m/40\) over the raw NO threshold. The certificates use only seeds within native distance five of their starting clauses. The bounded-differences proof therefore gives exponentially small success, uniformly over all forests and all symmetric noise rates, even after the optimal Boolean response.

## Perturbing the native edge tables

More generally, let \(Q_e\) be locally consistent joint tables on the actual domains. Zero-probability entries and positive mass on failed incidences are allowed. Let \(P_e\) be a reference system of symmetric-noise tables as above, with independent flips, and put \(T=\sum_e\|Q_e-P_e\|_{\rm TV}\). Take \(L=3\sum_{j=0}^{5}\Delta^j\). For the forest proposal from \(Q_e\), if \(s=(1/5-\gamma)m-22LT>0\), its probability of beating the threshold obeys
\[
         \Pr[Z<\gamma m]\le \exp\!\left(-\frac{4s^2}{5mL^2}\right).
\]
In particular, total distance \(o(m)\) from *any* such reference leaves exponential failure on every YES of the specified reduction.

To see this, represent the reference root draw or state transition at each vertex by a random map on all possible parent labels. The independent seed at a nonroot vertex includes the flip on its incoming incidence. Use the shared five-way coupling at clause vertices so that a resolved vote is constant for every upstream input. At a root, couple its reference and target draws with mismatch probability equal to their marginal total variation. Charge this to any incident native edge. Each native edge is charged by at most two roots. At another vertex, let \(p_x,q_x\) denote the parent masses on its retained incoming edge and \(P_x,Q_x\) the child row distributions. Choose the reference row when \(q_x=0\). By the triangle inequality,
\[
 \sum_x p_x\|Q_x-P_x\|_{\rm TV}
 \le \|Q_e-P_e\|_{\rm TV}+\|q-p\|_{\rm TV}
 \le 2\|Q_e-P_e\|_{\rm TV}.
\]
All reference parent values have mass at least \(1/10\). Given the reference random map, couple each row output to its target row by a maximal coupling, using fresh randomness at that vertex. The target map has the required row marginals. Its chance of disagreeing with the reference map on *any* input is at most \(20\|Q_e-P_e\|_{\rm TV}\). The vertex seeds remain mutually independent. Over all vertices the expected number of changed maps, counting roots, is at most \(22T\).

Count a reference certificate only if every map in the radius-five balls about its two starting clauses agrees on all inputs. Its two votes then have the same resolved values in the target sample even if a more distant map changes the incoming labels. One changed map spoils at most \(L\) certificates, since each nearby clause contributes at most three paired votes. The retained certificate count has mean at least \(m/5-22LT\), is a lower bound on the optimal Boolean loss, and changes by at most \(L\) per vertex seed. There are at most \(5m/2\) seeds. Bounded differences gives the displayed bound.

One measurable sufficient condition uses the total mass \(b\) assigned to failed incidence tests and the total clause entropy deficit \(h=\sum_C(\log10-H(Q_C))\). As reference choose zero flips. Moving each actual bit onto its projected clause vote costs exactly its failure probability in total variation. Replacing the resulting clause law by the uniform one costs \(\|Q_C-U\|_{\rm TV}\). The entropy Hessian bound \(\log10-H(q)\ge\tfrac12\|q-U\|_2^2\) and Cauchy–Schwarz give \(T\le b+3\sqrt{5mh}\). Hence even tables with new support on forbidden pairs fail exponentially if \(b=o(m)\) and \(h=o(m)\). The score here holds the sampled clause symbols fixed through Boolean reconciliation. Updating clause symbols afterward changes the algorithm. [Exact coupling checks](../experiments/noisy_projection_forests.py)
