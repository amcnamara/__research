# The rank cost of approximating disjoint balanced tables by one regular matroid

For a direct sum of labelled binary matroids, the least rank of a perturbation to a regular matroid has an exact formula in terms of the two directional costs on each summand. A single changed matrix row can regularize two disjoint Fano planes, and this factor of two is sharp for arbitrarily many planes. On the original deterministic balanced SAT print, global rank \(O(\log s)\) cannot recover a regular model even after discarding all but a fixed fraction above the local rank fraction, which is close to \(1/30\). The estimate holds for the first table certified by the original search, on both YES and NO. A stronger search with positive relative dependency distance gives a larger bound.

## Directional costs under contraction

Work over \(\mathbb F_2\) on fixed labelled columns \(E\). A representation \(A\) has evaluation code \(C=\operatorname{row}A\subseteq\mathbb F_2^E\). For another representation with code \(B\), write
\[
             a(C,B)=\dim C-\dim(C\cap B),\qquad
             b(C,B)=\dim B-\dim(C\cap B).
\]
The least rank of the difference over aligned representations, allowing row operations and zero rows, equals \(\max(a,b)\). Indeed a rank-\(t\) difference has a row space of dimension at most \(t\) that supplements each code to contain the other. Conversely keep a common basis for the intersection and extend it to each code. Match the new rows position by position, padding with zeros. Their differences have rank at most \(\max(a,b)\). A literal entrywise rank-\(t\) approximation to a prescribed representation is therefore covered too. Orthogonal complement interchanges the two costs. Coordinate projection can only decrease each cost, since the common code projects into the intersection of the images. These formulas agree with the established perturbation distance of represented matroids. [Geelen, Gerards and Whittle, §10, bounded rank perturbations](https://www.math.uwaterloo.ca/~jfgeelen/Publications/structure.pdf)

**Theorem 1.** Partition \(E=E_1\sqcup\cdots\sqcup E_L\), and suppose the original code is \(C=\bigoplus_i C_i\) on these blocks. Let \(\mathcal F\) be a minor-closed class of represented binary matroids, and use their labelled evaluation codes. For every \(B\in\mathcal F\) there are \(B_i\in\mathcal F\) on \(E_i\) satisfying both inequalities
\[
                 \sum_i a(C_i,B_i)\le a(C,B),\qquad
                 \sum_i b(C_i,B_i)\le b(C,B).                 \tag{1}
\]
If \(\mathcal F\) is closed under direct sums too, the exact minimum rank distance from \(C\) to \(\mathcal F\) is
\[
      \min_{B_i\in\mathcal F}
           \max\left\{\sum_i a(C_i,B_i),\,\sum_i b(C_i,B_i)\right\}.       \tag{2}
\]
In fact the minimal attainable pairs in the coordinatewise order can all be attained by direct sums. This includes regular, graphic and cographic matroids with loops and coloops allowed.

For a code \(X\), let \(X^{(i)}\) be the words vanishing on blocks strictly before \(i\). Let \(X_i'\) be the projection of \(X^{(i)}\) to \(E_i\). The projection kernel is \(X^{(i+1)}\), so \(\sum_i\dim X_i'=\dim X\). In a column representation, requiring that a linear functional vanish on the preceding columns is exactly passing to the quotient by their span. Evaluating it on \(E_i\) deletes all subsequent elements. Consequently \(B_i=B_i'\) represents a minor of \(B\), even if \(B\) couples every block. For \(K=C\cap B\) one has \(K_i'\subseteq C_i\cap B_i\), because \(C_i'=C_i\). Subtract \(\sum_i\dim K_i'=\dim K\) separately from the corresponding sums for \(C\) and \(B\). This proves (1). The direct sum of the resulting \(B_i\) has precisely their summed costs, and choosing a direct-sum candidate proves the converse in (2). The same filtration works over any field for fixed representations.

Let \(d_i\) be the individual optimal rank distances. Equation (1) implies \(2\max(a,b)\ge\sum_i d_i\). In particular a rank-\(t\) perturbation to a regular representation can hide at most \(2t\) disjoint nonregular summands. For a larger, coupled original formula it suffices that the selected summands form a direct sum **after restricting the original column labels**. The candidate undergoes that same restriction before (1) is applied.

## Sharpness on the two Fano repairs

Present \(F_7\) by all seven nonzero binary columns of dimension three, labelled by their binary values \(1,\ldots,7\); choose label \(e=7\). In its evaluation code \(C_F\), the subspace \(C^-=\{x:x_e=0\}\) projects the configuration along its seventh column and leaves that element as a loop. This is a graph with a loop and three doubled edges on a triangle, with pairs \(1,6\), \(2,5\) and \(3,4\). Its costs are \((1,0)\). With \(u_e\) the unit coordinate on that label, \(C^+=C_F+\langle u_e\rangle\) makes \(e\) a coloop. The remaining six columns are the edges of \(K_4\). Its costs are \((0,1)\). The two code identities can also be read off from the endpoints in the checker. The Fano plane itself is nonregular. [Regular matroid decomposition and excluded minors](https://doi.org/10.1016/0095-8956(80)90075-1)

On two blocks choose \(C^-\) on the first and \(C^+\) on the second. In a literal representation, use two rows vanishing on \(e\) and one other row as the first block's basis. Replace that third row by the unit on \(e\) of the **second** block. This one changed row gives a graphic matroid. For \(L\) planes perform this operation on disjoint pairs, and project one remaining plane if \(L\) is odd. Equation (1) gives a matching lower bound of \(\lceil L/2\rceil\) against every regular candidate. All planar graphs in the control have graphic duals, and the orthogonal-complement formula covers the dual Fano family as well.

## The unchanged degree-30 reduction

Use \(S\) for the number of smoothed 60-slot stars before the last clone lift. There are at most \(b=1+60D^{60}\) colors, with \(D\) and \(b\) fixed. Equal-colored stars share no exterior variables. Their \(T=\lfloor(1-\tau)CN\rfloor\) tuples each use private pivots, and their clone names inherit their distinct exterior variables. The column representation \(A=M^{\mathsf T}\) of original parity rows restricted to one color is therefore a direct sum on its star tables. This independence in site coordinates holds although all stars of one color use the very same numerical tuple list. Write \(s_0=30ST\). [Smoothed coloring, clone names and join schedule](growing-incidence-girth-at-the-hard-repair-shore.md)

Keep any selection \(R\) of original rows and suppose its row matroid admits a rank-\(t\) change to a regular representation. Write \(r_i\) for the retained count in each table and \(d_i\) for its local distance to regularity. Restrict the global candidate to each color and apply (1). Then \(\sum_i d_i\le2bt\). For the original first-valid choice let \(d_N=3\cdot2^{\lfloor L_N/2\rfloor}-2\), where \(L_N=\lfloor(\log_{2+60bC}N)/8\rfloor\). This is a lower bound on the support of every nonzero row dependency in every retained selection. Put \(\xi_N=K\log(30T)/d_N\) and \(u_*=(T+60N)/(1-\xi_N)\) when \(\xi_N<1\), using the constant \(K\) of Knauer v2, Theorem 1.4. A retained selection larger than \(u_*\) is nonregular. Thus, for sufficiently large \(N\),
\[
                  |R|\le S u_*+2bt(30T-u_*).                    \tag{3}
\]
This also prices arbitrary row-vector replacements paid separately from the rank perturbation. Delete their labels first and use (3) on all remaining rows. It applies to the dual error-check representation by the orthogonal-complement identity. [Local regular bound](thirty-regular-parts-are-necessary-in-a-single-balanced-clone-table.md) · [Knauer, September 2026 arXiv v2, Theorem 1.4](https://arxiv.org/html/2609.02080v2)

There is a stronger bound for retaining a fixed excess. Put \(\theta_N=(T+60N)/(30T)\) and fix \(\varepsilon>0\). If \(|R|\ge(\theta_N+\varepsilon)s_0\), at least a fixed positive fraction of the \(S\) tables retain \((\theta_N+\varepsilon/2)30T\) or more rows, by averaging \(r_i/(30T)\in[0,1]\). In each such table the original dependency code on \(u=r_i=\Theta(T)\) labels has dimension at least \(c u\) for some fixed \(c>0\) and minimum distance at least \(d_N\).

Apply the short-circuit packing inequality to that dependency code and the regular approximant's cycle code. If the local distance \(q\) is less than \(cu/2\), the approximant has dimension at least \(cu/2\). Its circuit basis has total weight \(O(u\log u)\), so \(\Omega(u)\) independent basis words have weight at most \(K_c\log u\). Sums of up to \(j=\lfloor(d_N-1)/(2K_c\log u)\rfloor\) of them give distinct cosets modulo the intersection with the original dependency code. For sufficiently large \(N\), \(q\ge\log_2\binom{\Omega(u)}j=\Omega(d_N)\). Indeed \(d_N=\Theta(N^\gamma)\) for \(\gamma=\log 2/(16\log(2+60bC))\in(0,1)\), so \(j=\Theta(d_N/\log u)\) and \(\log(u/j)=\Omega(\log u)\). The alternative \(q\ge cu/2\) also suffices. This uses just the original girth test and the local packing proof. Consequently
\[
                t=\Omega(SN^\gamma)
                   =\Omega\left(\frac{s_0}{(\log(s_0+3))^{(1-\gamma)/2}}\right).       \tag{4}
\]
The final expression uses the registered choice \(N=\max(N_0,\lceil\sqrt{\log(S+3)}\rceil)\). The \(SN^\gamma\) statement retains its meaning for larger chosen alphabets. [Short-circuit packing inequality](linear-dependency-distance-in-a-balanced-clone-table.md)

With the separate strengthened search that requires linear dependency distance in each table, the same independent local packing estimate and (1) give \(t=\Omega(s_0\log\log T/\log T)\) against regular approximants at the same fixed excess. For the graphic and cographic classes the local graph-subspace theorem gives \(\Omega(T)\) distance in each table of fixed excess. Summing by (1) gives **linear global rank cost \(\Omega(s_0)\)** on this strengthened print. The additional distance condition belongs to that search. On the unchanged full prejoin print, even without Knauer's theorem the elementary graphic and cographic exclusions on a single table yield \(t\ge S/(2b)\) for either graph class. [Strengthened table and its local estimates](linear-dependency-distance-in-a-balanced-clone-table.md) · [Elementary graph exclusions](thirty-regular-parts-are-necessary-in-a-single-balanced-clone-table.md)

The subsequent regular-matroid small-support theorem supplies the same $\Omega(T)$ local estimate for every regular candidate on the strengthened print. Equation (1) therefore gives $\Omega(s_0)$ global regular rank cost at fixed retained excess, using Seymour's decomposition and the stronger table selection. [Regular small-support theorem](small-support-subspaces-in-regular-matroids.md)

The connected output takes a fixed \(H\) copies of each prejoin component, with a site identification inside each group. Write \(J\) for all added connector and padding rows, including optional opposite pairs when present. Select, separately in each component, the copy with the most retained rows. Their union recovers a restriction of the original prejoin print, with at least \((|R_{\rm full}|-J)/H\) retained labels. Thus (3) lifts to \( |R_{\rm full}|\le J+H[Su_*+2bt(30T-u_*)]\), and (4) applies whenever the selected average passes its stated threshold. This count preserves the sources on both promises and handles arbitrary deletion patterns across the copies. The fixed tree for an empty YES branch lies outside the assertion.

## Finite checks

The checker tested 59,840 flag comparisons over all five-coordinate binary candidate spaces, both block orders and every direct sum on the two prescribed blocks. The summed local costs were strictly smaller in 15,288 cases. For every pair of three-coordinate original codes it independently searched every partition-matroid code on six labelled columns. All 256 full Pareto frontiers agreed with (2), over 877 eligible models among the 2,825 subspaces. It checked the two Fano repairs on all labelled restrictions and the aligned and dual distance formulas through sixteen Fano summands. The computed cost at sixteen was eight. The asymptotic SAT estimates use the published girth and circuit-basis bounds; these small tests check the new linear-algebra step. [Reproducer](../experiments/check_rank_perturbations_across_disjoint_balanced_tables.py)
