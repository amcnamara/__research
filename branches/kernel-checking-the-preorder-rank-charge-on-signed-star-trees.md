# Checking the rank deficit on the original edges of a signed-star tree

The original arbitrary-tree separator bound holds when the root has no remaining stars and when a new piece shares information jointly with several previous branches. In the pinned Lean kernel, **\(\texttt{StarTree.tree_width}\)** proves
\[
             a\,(dn-N)_+ \ \le\ nW
\]
for a rooted binary tree on \(n\) distinct leaves. The finite hypotheses are rank \(d|A|\) on every set of at most \(b\) leaves, total rank at most \(N\), positive integral \(a,b\) with \(2(a-1)\le b\), and width at most \(W\) on the original edges selected by the grouping. A leaf can carry an entire subspace. The input to the proof is the actual tree, with all its leaf names. [Lean declaration and grouping](../lean/StarTreeRankDeficit.lean) · [Parent signed-star theorem](exact-tree-messages-for-whole-star-comparisons-on-the-spaced-lift.md)

At each child whose still ungrouped leaves number at least \(a\), the implementation records their list as a piece and closes the edge to its parent. It keeps the entire child subtree and the accumulated outside list as the two shores of that edge. At a fork it concatenates the two remaining lists and their closed pieces. It prepends a newly closed piece to the pieces already closed below it. The root keeps its remaining leaves even if this list is empty. The outputs permute all input leaves, including multiplicities. Each closed piece has between \(a\) and \(b\) leaves, and the root has at most \(b\). These are \(\texttt{gather_valid}\) and \(\texttt{gather_sized}\).

For any piece after the root, all its leaves belong to its recorded subtree and **all** previously visited leaves are on the recorded outside shore. The invariant is proved recursively even when two earlier branches jointly span vectors from the present piece. Write \(R\) for the rank of the span of the subspaces carried by a list. Its zero, monotonicity and diminishing returns are the three fields of the public rank interface. For vector spaces the increase from adding \(Z\) to \(U\) is \(\dim Z-\dim(Z\cap U)\), which proves diminishing returns under \(U\subseteq V\). Repeated labels give the same span. These elementary finite-rank laws are explicit hypotheses of the Lean declarations.

Write \(p_i\) for the new piece, \(U_i\) for the preceding list, and \(\lambda_i\) for its physical edge's two-shore intersection dimension. Monotonicity of rank overlap gives
\[
  R(U_i)+R(p_i)-R(U_i p_i)\le\lambda_i .
\]
Thus even the individual positive deficit \((R(p_i)-\lambda_i)_+\) is at most the increase in prefix rank. Summation yields the stronger checked inequality
\[
     R(p_{\rm root})+\sum_{i\ne{\rm root}}(R(p_i)-\lambda_i)_+
       \le R(\mathrm{all}).
\]
In particular \(dn-N\le\sum_i\lambda_i\), and the number of closed edges is at most \(n/a\). The stated division-free conclusion follows. The stronger inequality also proves the parent's density estimate directly. Edges with width below \((d-\epsilon)a\) each contribute more than \(\epsilon a\) for \(0<\epsilon\le d\). There are fewer than \(N/(\epsilon a)\) when any exist.

For the spaced signed SAT lift take any retained \(n\ge15P/16\), \(d=19\), \(N=60P/D\), \(b=\lfloor H/20\rfloor\) and \(a=\lfloor b/2\rfloor+1\). Suppressing degree-two vertices and rooting a subcubic tree at a subdivided edge gives the binary tree used here. The two halves of the subdivided edge describe the same pair of shores of that original edge. The successful short-boundary event implies the required \(19|A|\) local rank. This probabilistic expansion and the identification of the signed comparisons remain external to the finite Lean proof. At the registered replication the resulting maximum is \(\Omega_D(P^{4/5})\). This counts the information required to represent attainable profiles on the specified tree. Computing a single passing word from the signed input remains open. [Nineteen-comparison projection](every-whole-star-order-has-a-wide-interface-on-the-spaced-sat-lift.md) · [Repaired socket event](near-tree-boundaries-in-the-repaired-signed-socket-lift.md)

The module imports \(\texttt{Std.Tactic}\) on Lean 4.19.0, commit \(\texttt{6caaee842e94}\). With trust level zero and warnings as errors, \(\texttt{\#print axioms}\) for \(\texttt{gather_valid}\) reports \(\texttt{propext}\). The results for \(\texttt{gather_sized}\), \(\texttt{preorder_deficit}\), \(\texttt{tree_positive_deficits}\) and \(\texttt{tree_width}\) each report \(\texttt{propext}\) and \(\texttt{Quot.sound}\).
