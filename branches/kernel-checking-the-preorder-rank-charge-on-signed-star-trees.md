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

## Binary comparison matrices

**\(\texttt{StarTree.Binary.signed_star_tree_width}\)** instantiates the bound with the actual binary masks carried by each star. In this declaration the caller supplies the column bound \(v<2^N\) for each received mask and the local rank hypothesis. The module proves the global bound \(R(\mathrm{all})\le N\), monotonicity and diminishing returns for arbitrary such masks. No rank-law premise is required in this specialization. The external typical-socket hypothesis supplies the local independence. [Concrete binary specialization](../lean/StarTreeBinaryRank.lean)

The reference rank counts a generator when it lies outside the subset-XOR span of the later masks. The kernel proves that these subset sums are closed under XOR, that swapping adjacent generators preserves the rank, and that adding the same front list has decreasing incremental rank as the existing list grows. Commuting the lists gives the right-extension law used by the tree theorem. The \(N\) coordinate units span every mask less than \(2^N\). Clearing the top bit leaves a mask less than \(2^{N-1}\); induction suffices. This definition enumerates finite subset sums for verification. Ordinary binary elimination computes the same rank in polynomial time. Literal evaluations of all exterior words on 180 zero, repeated and general short mask lists matched the kernel's value. The concrete width declaration reports exactly \(\texttt{propext}\) and \(\texttt{Quot.sound}\).

## Nonlinear states and finite controls

A tree edge with finitely many states gives one rectangle of possible left and right records per state. If every pair in that rectangle is globally attainable, every accepted left record has the same restriction to the intersection. Pair either left record with the same accepted right record to see this. The kernel checks the counting step even for overlapping rectangles and a target list with repeated records. If each restriction occurs at most \(M\) times in the list, \(\texttt{StarTree.sound_tree_state_capacity}\) bounds the number of accepted target records by \(M\) times the number of states. For the uniform affine profile, equal-size linear fibers give \(M=|\mathcal C|/2^\lambda\); covering fraction \(\gamma\) requires at least \(\gamma2^\lambda\) states. The kernel declaration explicitly takes the per-class mass bound and Cartesian soundness. Its axiom report lists \(\texttt{propext}\) and \(\texttt{Quot.sound}\). [Finite rectangle theorem](../lean/StarTreeRectangleCoverage.lean)

The independent checker assigns leaves by *decreasing depth*, then sorts the selected original edges in preorder. Across 60,480 ordered groupings on six names it found 10,080 empty roots and checked 100,800 actual edge charges. All 84 independently generated grouping records submitted to Lean matched its recursive result, including the two original shores. An exhaustive evaluation of a four-bit code checked 12,416 class masses on 3,968 signed cuts. Sixty sound rectangles attained the fractions \(1/4,1/2,3/4\) with one, two or three states on the selected cut, across 36,050 menus.

The signed control uses six proper 15+15 stars. On corresponding rows the three pairs of exterior sites are \((x_i,z_i),(y_i,z_i),(x_i,y_i)\), with two independent copies and arbitrary calibrated literal flips. The third list of nineteen sign-corrected comparisons is the sum of the first two lists. On the three paired pieces, the last span has dimension 38. It intersects each preceding span trivially and is contained in their sum. Each set of two stars has its full local rank 38. The named microscopic writers emitted 3,420 and 4,500 rows. Reading the original signed incidences back from those rows yielded all 9,576 comparison values tested. This is a finite check on proper stars. The growing lift uses its separately proved socket event. [Independent projection and native checker](../experiments/check_preorder_rank_on_original_tree_edges.py)

Run the following with the compiler specified in \(\texttt{lean/lean-toolchain}\). The checker builds the three modules and their dependency closures in fresh directories, checks the compiler revision and checks the kernel's axiom reports.

~~~sh
python3 -B experiments/check_preorder_rank_on_original_tree_edges.py --lean /path/to/lean
python3 -B experiments/check_exact_tree_messages_for_whole_star_comparisons.py
~~~
