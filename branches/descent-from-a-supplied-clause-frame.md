# Deciding whether a supplied clause frame admits a local improvement

Let the loss of a Boolean word be its number of violated raw clauses. From any word (b) take its explicitly computable canonical three-dimensional frame. Embed it in four dimensions. On the space of exact real unit frames for the same compiled rows consider the score
\[
 F(U)=\sum_C\|p_{g_C}\|^2+11\sum_{j\text{ scalar gate}}\sqrt{h_j}.
\]
Here (g_C) marks the unique false pattern in clause (C), (p_i=(u_O-u_i)/2), and (h_j) is the sum of the eigenvalues below the two largest in the four-entry Gram matrix of scalar gate (j). The [rounding and interpolation theorems](changing-the-rank-of-a-clause-frame.md) give two facts. Every exact frame, in any dimension, rounds to a raw word of expected loss at most (F(U)). For any two Boolean words there is an explicit rank-at-most-four path with every scalar vector in a shared plane and score equal to the weighted mean of the two endpoint losses.

**At a canonical frame, local minimality of this score is equivalent to global optimality of its raw word.** This holds for any allowed dimension at least four; it also holds on the restricted space where all scalar vectors share a plane and only the private guards use transverse dimensions. If (b) is optimal then (F(U)\ge\mathrm{OPT}=F(U_b)) everywhere by rounding. If a better word (w) exists, the four-dimensional path from (U_b) to (U_w) has score
\[
    F(U_b)\cos^2\theta+F(U_w)\sin^2\theta.
\]
For every sufficiently small positive angle the score is strictly below its initial value and the frame converges to (U_b) as the angle tends to zero. The path has zero scalar penalty even when (b,w) differ on most variables. This establishes descent arbitrarily close to the given point. The initial derivative can vanish.

## A fixed starting assignment at a constant loss fraction

Start from a proper ternary gap-SAT source with perfect completeness and fixed rational gap (\gamma>0). For (m) original clauses let (k=\lfloor\gamma m/2\rfloor). One may repeat the source a constant number of times to ensure (k\ge\gamma m/4>0). Add one selector (s). For each clause ((l_1\lor l_2\lor l_3)) print the two proper ternary clauses
\[
 (\neg s\lor l_1\lor u_C),\qquad(\neg u_C\lor l_2\lor l_3)
\]
using a fresh (u_C). For each of (k) fresh variable pairs (a_i,b_i), print all four ((s\lor \pm a_i\lor\pm b_i)) with the four sign combinations. At the all-zero starting assignment (s=0) and every (u_C=0). All source gadgets pass and exactly one clause per fresh pair fails. The total loss is (k), a constant fraction of the (2m+4k) output clauses. The selector has unbounded occurrence.

At (s=0) every word costs at least (k). At (s=1) optimizing the (u_C) leaves exactly one failure for each violated original clause and zero otherwise. The four-clause blocks then always pass. Hence the output optimum is exactly (\min(k,\mathrm{OPT}_{\rm old})). YES gives a satisfying word. On gap-NO the all-zero starting word already attains the global minimum (k). On these explicit frames an algorithm deciding the existence of strict local descent decides the gap source. For canonical inputs the decision also belongs to NP by the better-word certificate above. Testing local minimality on these canonical inputs is the complementary decision. This proof makes no claim about the complexity on bounded-occurrence output formulas.

The strict improvement can have polynomially visible size. Use the maximum Euclidean displacement of any site. On YES the second endpoint is satisfying, so each private guard is either zero throughout or changes from (e) to (g_0=\cos\theta(\cos\theta\,e+\sin\theta\,f)). A switching private event is (\cos\theta\,R_\theta P e), with (P) its initial projector and (R_\theta) rotation in the (e,f) plane. Its displacement from (Pe) is at most (1-\cos\theta+2\sin(\theta/2)\le2\theta) for (0\le\theta\le1). Scalar events change by at most (\sin\theta). Passing to sign vectors (u=e-2p) gives maximum displacement at most (4\theta). For any (0<r\le1) choose (\theta=r/4). The score improvement is then (k\sin^2(r/4)\ge k r^2/(4\pi^2)). On NO even unrestricted displacements in any feasible dimension admit zero strict gain. An inverse-polynomial-radius decision with inverse-polynomial relative gain on YES therefore retains the hardness.

## Why the penalty matters outside the scalar plane

Dropping the local plane penalty from the score permits a strict improvement even at a globally optimal Boolean word. Use as raw clauses the 16 positive triads of the Peres catalogue and the 72 orthogonal pair exclusions. Express each exclusion as two proper clauses ((
eg x_ilor
eg x_jlor z),(
eg x_ilor
eg x_jlor
eg z)) with fresh (z). The raw formula is unsatisfiable by the [exact catalogue check](pure-states-in-clause-subspaces.md). Nevertheless, assign its ray variables their three-dimensional projectors and its dummy variables the zero projector. In each raw clause the three projectors commute. Their joint pattern projectors, with false pattern zero, sum to the identity and have the required individual marginals.

Take any optimal raw word (b), of positive loss (k), and the orthogonal sum of a scalar axis (e_0) with this three-dimensional space. For a unit vector (e_1) in the latter set (e(t)=sqrt{1-t},e_0+sqrt t,e_1). For every scalar event, including all flags and partial sums, set (p_i(t)=sqrt{1-t},b_i e_0+sqrt t,P_i e_1), with (b_i) denoting its value in the canonical extension. These vectors add on every scalar gate and satisfy (e(t)cdot p_i=|p_i|^2). The initially active false flags become (sqrt{1-t},e_0); all others stay zero. For their private guards take the canonical projectors on the space spanned by (e_0) and the two-plane perpendicular to (e_1) in the qutrit. Scale their event vectors by (sqrt{1-t}). This satisfies all private gates and unit-length conditions for the origin (e(t)). Rotating the entire frame continuously can fix the origin at (e_0). The feasible path starts at the specified canonical frame up to a fixed orthogonal embedding. Its unpenalized guard loss is ((1-t)k). Along this path the score's scalar penalty is at least (tk) by the rounding bound. Thus even the sign of the descent test changes when local plane error goes uncharged.

This comparison gives a stopping test for local algorithms. Proving that every erroneous canonical start on a satisfiable source has an improving direction is already possible. Finding such a direction with a certified decrease, or deciding that one exists on the promise above, requires new algorithmic information about the clauses.

The [finite checker](../experiments/descent_from_clause_frames.py) exhausts the switch and split-clause costs, compares complete small YES and NO images with their stated starting loss, and checks the rational interpolation scores and coordinate displacements.
