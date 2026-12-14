# Exact Schur complements for individually prescribed framed vertex-minors

Iteration 13. Fix a simple graph whose vertices are helper sites and named terminals $T$, with $`k=|T|`$. Write its adjacency in helper/terminal order as
```math
                    \begin{pmatrix}A&P^T\\P&C\end{pmatrix}.
```
Attach a named private pendant to each terminal. For any simple graph $H$ on $T$ let $`H^*`$ have those same pendants. The following test is for each individual labelled target, allowing local complementation at any surviving name. [Positive pins and the single matching reduction](framed-positive-pins.md)

**FS-SCHUR.** The framed host has $`H^*`$ as a named vertex-minor exactly when some helper subset $S$ and binary diagonal $D$ make $`B=A[S]+D`$ invertible and
```math
                   \mathop{\mathrm{offdiag}}\nolimits(C+P_S B^{-1}P_S^T)=H.
```
The empty helper subset gives the zero correction. This is an exact certificate with polynomial verification, leaving an unrestricted search over $S,D$.

**Pullback.** For any graph with adjacency $G$ use its homogeneous binary graph space $`L(G)=\{(x,Gx)\}`$. Local complementation at $i$ sends $x$ to $`x'=x+e_i(Gx)_i`$. In the local pairs $`(x_j,(Gx)_j)`$, this adds the second coordinate to the first at $i$, adds the first to the second at every neighbor, and leaves all other pairs unchanged. Thus each surviving site's pair transforms by an invertible two-by-two linear map, including when the pivot is itself retained. Deleting a site restricts its first coordinate to zero and forgets its pair. Inducting over any sequence therefore pulls all helper deletions back to a choice of a single line at each original helper and transforms the projected surviving space to the final graph space by individual invertible maps at the retained names. This is a homogeneous graph-space argument separate from the centered affine transfer of ordinary induced-even supports.

Let $S$ consist of the helpers whose chosen line is not $`x_i=0`$. At these sites the line has equation $`(Gx)_i=D_{ii}x_i`$. Omit the other helpers and put $`B=A[S]+D`$, allowing singularity at this step. The helper constraints give $`Bx_S=P_S^T x_T`$. On the pendant set $L$, the surviving projection is $`(x_L,x_T)`$, since its neighbor parity is $`x_T`$ and $`x_L`$ is free. The target $`H^*`$ has pendant projection dimension $2k$, and this dimension is unchanged by the individual maps at the leaves. Hence *all* $`x_T`$ are possible. We obtain $`\mathop{\mathrm{im}}\nolimits P_S^T\subseteq\mathop{\mathrm{im}}\nolimits B`$, or equivalently $`P_S\ker B=0`$. Choose $Y$ with $`BY=P_S^T`$. The new parity at the core terminals is $`x_L+(C+P_SY)x_T`$, regardless of which helper solution lifts the input; the effective matrix is symmetric since $`P_SY=Y^TBY`$. Diagonals here are ordinary local shears.

For a subset $U$ of a graph, its binary cut-rank equals $`\dim(L(G)|_U)-|U|`$, because the $x$ coordinates on $U$ are free and the additional parity variation comes from the crossing adjacency. Diagonal loops have no effect on this expression. The cut-rank at every retained subset is consequently invariant under individual site maps. In a framed graph choose a cut with the whole $i$-th core/leaf pair on its left, the $j$-th pair on its right, and all other cores on the left and their leaves on the right. The other $k-2$ leaf columns give independent unit pivots, whose removal leaves only the core $ij$ entry. The cut-rank is exactly $`k-2+H_{ij}`$. Applied to the effective graph above, this determines every off-diagonal entry even in the presence of arbitrary terminal and pendant operations. In particular, differently labelled core graphs never become locally equivalent after this framing.

If $B$ is singular choose a full-rank nonsingular principal submatrix $`B[R]`$. Such a principal basis exists: take coordinate vectors whose classes form a basis modulo the radical of the symmetric form; the induced form on that quotient is nondegenerate. The columns of $B$ indexed by $R$ span its image. We can solve $`BY=P_S^T`$ with every row outside $R$ zero, giving $`P_SY=P_R B[R]^{-1}P_R^T`$. This proves necessity with an invertible helper block.

**Realization.** Conversely delete helpers outside $S$. Eliminate a diagonal-one pivot of $B$ by locally complementing that helper and deleting it. On the remaining off-diagonal entries this is precisely its rank-one Schur update; keep the updated auxiliary diagonals for subsequent steps. When all remaining diagonals are zero, invertibility gives an edge with principal block $`J=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)`$. Pivot this edge by its three local complementations and delete both ends; the Schur update is the sum of the two cross outer products of their external columns. The remaining auxiliary block stays invertible. These operations never pivot a retained site and never affect the private leaf edges. The final simple core adjacency is the required off-diagonal Schur complement.

## FS-COLORS. Independent terminal colors and a positive two-port application

For the named matching target, assign a vector $`z_i\in\mathbb F_2^k`$ to every site of the unframed host, prescribing $`z_t=e_t`$ at the terminals. The target is attainable if and only if $`z_i`$ and $`(Gz)_i=\sum_{j\sim i}z_j`$ are linearly dependent at every site. The forward direction takes the rows of $`B^{-1}P_S^T`$ at the selected helpers and zeros at the others. Conversely let $S$ contain the nonzero helper colors; local dependence determines an appropriate diagonal there. The complete set of basis vectors at the terminals gives $`B Z_S=P_S^T`$, including the compatibility for every terminal input. The terminal conditions give the zero off-diagonal Schur result. For a general target use $`(Gz)_t+H_t`$ in place of the parity at each terminal, where $`H_t`$ is its row of the specified core adjacency.

For three named terminal pairs there is a deterministic polynomial search for an individual target whenever the three original helper-neighborhood rows of $P$ have rank at most two and at most two distinct nonzero values. In rank zero no correction is possible. In rank one write $P=tq^T$; the two possible symmetric corrections are $0$ and $tt^T$, realized respectively by the empty subset and a single diagonal-one helper where $q$ is one. For rank two let $p,q$ be the two distinct rows, choosing $p$ to be the repeated row if there is a repetition. Write $P=FQ$ with $Q$ having rows $p,q$. Every row of $F$ is $`0,e_1`$, or $`e_2`$. A correction $FRF^T$ with $`R=Q_S B^{-1}Q_S^T`$ has zero entries at zero rows, one common cross entry $`h=R_{12}`$, and possibly a required $`R_{11}=d`$ from the repeated type. Reject inconsistent equalities. If there is no repeated type, try both $d$.

Use the helper graph $A$ with two fresh logical roots $a,b$ having incident helper columns $p,q$ and mutual adjacency $h$. Seek compatible two-bit spins on this graph such that $`s_a,s_b`$ are independent and $`(Gs)_a=d s_a`$. This is a three-readout balanced instance: in BT-NORMAL take masks $`e_a`$, $`G_a+(1+d)e_a`$, $`e_b`$. At $a$ the first two aggregate colors are in the same local line. Both are nonzero exactly when $`s_a\ne0`$ and the specified local slope is used, in which case the aggregates both equal $`s_a`$. The orbit criterion then requires precisely that $`s_b`$ be independent. Calibrate the two root colors to the standard basis by a common invertible map. The helper equations give $`B Z_S=Q_S^T`$ by the same argument as above. The equation at $a$ imposes $`R_{11}=d`$ and $`R_{12}=h`$; the equation at $b$ imposes the symmetric cross condition and allows either $`R_{22}`$. The converse follows by reading off the colors from a realizing Schur complement. The constructive three-readout solver returns the colors, which give $S,D$ after removing any invisible radical. [Complete balanced algorithm](balanced-three-completion.md)

When the three rank-two rows are all nonzero and distinct, their pair interactions can fix both diagonal entries of $R$ as well as the cross entry. This last individual-target case does not follow from the three-readout construction above.

## FS-PIVOT. A fixed bipartite obstruction to ordinary binary matroid minors

In the **named pivot-minor** version the criterion in FS-SCHUR holds with $D=0$. A standard edge pivot (the three local complementations with no relabelling of its ends) interchanges first and second coordinates at each pivot endpoint, leaving both unchanged elsewhere. This follows by solving the two endpoint graph equations across their principal $J$ block. Consequently each pulled-back helper deletion line is $`x_i=0`$ or $`(Gx)_i=0`$ even when pivot edges used retained names. The full-projection and mixed-cut argument above is unchanged. Conversely an invertible alternating helper block can be eliminated using only edge pivots. This comparison addresses the common identification of bipartite fundamental-graph pivot-minors with binary matroid minors. [Ascoli and coauthors, *Almost All Graphs Are Vertex-Minor Universal*, 2026, introduction and bipartite pivot statement](https://drops.dagstuhl.de/storage/00lipics/lipics-vol392-approx-random2026/html/LIPIcs.APPROX-RANDOM.2026.38/LIPIcs.APPROX-RANDOM.2026.38.html)

Take roots $0,1,2$, helpers $3,4,5,6$, and edges
```math
            04,\ 05,\ 06,\ 12,\ 15,\ 16,\ 23,\ 34,\ 35 .
```
The core is bipartite on shores $`\{0,1,3\}`$ and $`\{2,4,5,6\}`$; adding pendants preserves bipartiteness. The helper graph consists of a two-edge star centered at 3 and isolated vertex 6. Its only nonsingular alternating principal subsets are empty, $34$ and $35$. Their residual core-edge sets are $`\{12\}`$, $`\{02,12\}`$ and $`\{02\}`$. Thus even unrestricted choices of named pivots cannot extract the three disjoint named edges. Yet all four helper sites with $D=I$ give invertible rows $(7,3,5,8)$ in helper-index bit order and $P$ has rows $(14,12,1)$. The rows of $`B^{-1}P^T`$ read by columns give $(14,11,7)$, and the only nonzero off-diagonal entry of the correction is $12$. The target matching is reached. Hence a direct replacement by the corresponding binary-matroid minor test loses even this fixed target on its native bipartite input class.

The [checker](../experiments/framed_schur_targets.py) compares every individual target against unrestricted named local-complementation orbits on small inputs, compares the pivot-only variant independently, and verifies the explicit bipartite separation and the balanced logical-root reduction.

## FS-QUOTIENT. Even all projected terminal bases can miss the simultaneous obstruction

On roots 0,1,2 and helpers 3 through 7 take the sixteen edges
```math
  01,05,07,12,13,14,15,17,24,25,26,36,37,47,57,67 .
```
The full individual-target list consists of exactly the six masks $1,2,3,4,5,6$, using bits for the terminal edges $01,02,12$. Direct enumeration of the $3^5$ helper choices in FS-SCHUR gives this list. Hence neither the matching nor the triangular core target is attainable. The three prescribed positive pins have no ordinary induced-even extension by FR-FRAME. Direct independent enumeration over the $8^5$ possible helper colors also rules out the FS-COLORS extension of $(1,2,4)$.

Nevertheless every surjective two-dimensional quotient of the terminal basis colors has a legal extension, even if all three terminal neighbor sums are required to be *zero* in the quotient, including at roots whose color became zero. For each nonzero kernel direction the following table gives a two-bit quotient up to a common change of basis and a literal extension; entries are integer masks.

| Kernel | Colors at 0,1,2 | Colors at 3,4,5,6,7 |
|---:|---|---|
| 1 | 0,1,2 | 0,3,2,0,3 |
| 2 | 1,0,2 | 3,0,0,0,0 |
| 3 | 1,1,2 | 0,2,0,3,1 |
| 4 | 1,2,0 | 1,2,0,0,2 |
| 5 | 2,1,2 | 0,1,3,3,2 |
| 6 | 1,2,2 | 0,1,3,0,1 |
| 7 | 3,1,2 | 0,0,1,0,0 |

Thus testing all dimension-two projections independently fails even with globally synchronized terminal self terms. The witnesses above use different choices of helper lines. An approach requiring common helper measurements across projections retains more information.

The checker compared all eight possible three-terminal target graphs against actual named local-complementation and pivot orbits on all three- and four-vertex cores and on sampled larger cores, along with two-terminal tests. In all it compared 117 complete target lists using 14,199 LC orbit states and 2,197 pivot orbit states. It also checked 672 full logical-root response/slope instances. The separate [boundary-rank reduction](framed-boundary-rank.md) treats both prescribed logical slopes simultaneously and extends FS-COLORS to the full rank-two case.
