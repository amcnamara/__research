# When ternary star elimination leaves a binary Gauss sum

In the zero-temperature tight-cell graph with private centers integrated, a cut edge has two fillings and an uncut edge one. Consider its pinned partition \(Z=\sum_b 2^{|\partial b|}\) modulo seven. Summing an independent set of sites separates an explicit ternary quadratic phase from a Boolean sign. There is a deterministic test for evaluating the remaining sum, even with fields on linearly many sites of a planar graph of unbounded width. Two exact encodings delimit the test. [Physical minimum-filling interpretation](routed-cut-entropies.md)

## Sum the stars

Work in \(\mathbb F_7\) with \(\omega=2\) of order three. A bit \(b\) has ternary spin \(s=1+b\in\mathbb F_3^*\), with spin one at a pinned zero. A unit edge contributes \(\omega^{s_i s_j-1}\), since its two possible exponents are zero and one in \(\mathbb F_3\). Multiple edges only require their multiplicity modulo three. Drop pinned–pinned edges, which always contribute one; write \(M\) for the sum of the remaining multiplicities. Select an independent set \(Y\) among the free sites of the reduced interaction graph. Write \(P_0(s)\) for the remaining visible pair and field terms, and write the terms at \(y\in Y\) as \(s_y L_y(s)\), where \(L_y=h_y+\sum_i m_{yi}s_i\) includes its pinned neighbors. Then
\[
 \sum_{u=\pm1}\omega^{uL}=2(-1)^{[L\ne0]}\omega^{-L^2}.
\]
For \(L=0\) this is two. At either nonzero ternary value it is \(\omega+\omega^{-1}=6=-1\). Consequently the exact answer is
\[
 Z=2^{|Y|}\omega^{-M}
       \sum_{b\in\mathbb F_2^n}(-1)^{P(b)}\omega^{D(s)},\qquad
 P(b)=\bigoplus_{y\in Y}[L_y(1+b)\ne0],\quad
 D=P_0-\sum_y L_y^2.
\]
Reduce \(s_i^2=1\) in \(D\). Its constant, field and pair coefficients are explicit. At bounded visible star degree the Boolean algebraic normal form of \(P\) follows by a constant-size truth table per star, aggregating equal monomials modulo two. For trivalent stars with all three coefficients nonzero, the cubic coefficient equals \([h_y\ne0]\). Signs of the three coefficients just complement some input bits, leaving this top coefficient unchanged. At zero field exactly six of the eight words have nonzero sum. At nonzero field exactly five do. Stars of visible arity at most two always have Boolean degree at most two.

If \(D\) is constant and \(\deg P\le2\), binary quadratic Gaussian elimination evaluates \(Z\) exactly in polynomial time. More generally, suppose \(D=D_0+\sum_{i\in U}h_i s_i\) and \(\deg P\le2\). Keep the arbitrary nonzero field sites \(U\). Define their unary factors \(u_i(b_i)=\omega^{h_i(1+b_i)}\). Form the alternating polar matrix \(H\) of \(P\). For \(z\in\mathbb F_2^n\) the Walsh sum \(G(z)=\sum_b(-1)^{P(b)+z\cdot b}\) has support precisely
\[
       W=\{z:z\cdot v=P(v)+P(0)\text{ for every }v\in\ker H\}.
\]
Translation by a radical vector proves the vanishing condition. On its complement choose a symplectic basis of the polar form, and sum independently over each two-bit block and each radical coordinate. When consistent the result is \(\pm2^{n-\operatorname{rank}(H)/2}\), which stays nonzero in \(\mathbb F_7\). For each pair \((a,b)\) with phase \(ab+pa+qb\), its sum is \(2(-1)^{pq}\).

Intersect \(W\) with the coordinate subspace of words supported on \(U\), writing \(V\) for the resulting affine set. Empty intersection gives zero. Otherwise the visible sum after removing \(\omega^{D_0}\) is
\[
    2^{-|U|}\sum_{z\in V}G(z)
       \prod_{i\in U}\big(u_i(0)+(-1)^{z_i}u_i(1)\big).
\]
This is ordinary binary Fourier inversion over \(\mathbb F_7\); frequencies outside \(U\) never occur. Linear elimination finds \(V\), so the running time is \(2^{\dim V}\operatorname{poly}(n)\).

There is a complementary direct bound. Fix the field bits \(x=b_U\), and sum over the remaining bits \(b_J\). The quadratic part on \(J\) is fixed and its linear term depends affinely on \(x\). Translation by the radical of \(H_{JJ}\) therefore gives a linear system in \(x\). Its solution set \(A\) is exactly the support of that partial Gauss sum, by the same symplectic calculation. Summing the given unary factors times the partial sums over \(A\) takes \(2^{\dim A}\operatorname{poly}(n)\); this direct version even permits arbitrary evaluable residual interactions supported entirely on \(U\). Either support can be empty. Both tests use the actual coefficients and pins without guessing a witness. A supplied small set hitting every surviving Boolean cubic monomial can first be fixed by branching, with the changed fields and ranks calculated per branch.

## Planar controls and two exact boundaries

The necessary sign operators have planar implementations on the original unit tight cells. For a single hidden star of arity \(d\le3\), choose \(L=h+\sum_i s_i\) with all spoke multiplicities one. Add \(h\bmod3\) zero-pinned spokes at the star. Print direct multiplicity two between each pair of its visible neighbors and \(2h\bmod3\) pinned spokes at each visible neighbor. These are the pair and field coefficients of \(L^2\), so \(D=-(h^2+d)\) is constant for that star. All pins can be distinct zero leaves. The trivalent cell fits in a triangular disk with the three visible sites on its boundary and the hidden star inside; the direct pairs run along the sides. Extra pinned leaves and parallel edges fit in private neighborhoods. Expanding each printed edge to its tight cell preserves this embedding and gives a zero-energy microscopic extension for every terminal word.

At \(h=2\) the corrected unary star gives exactly \(2(-1)^a\), the corrected binary star gives \(3(-1)^{ab}\), and the corrected ternary star gives \(2(-1)^{1+a+b+c+abc}\) modulo seven. Indeed its zero condition is occupancy one. Appending three corrected unary stars to the ternary star gives exactly \(5(-1)^{abc}\). Products use independent hidden spins and multiply these known nonzero scalars.

For an explicit positive family put a field bit \(x_i\) at every site of a growing square grid. On each grid edge \(ij\) add a visible bit \(z_{ij}\) and the phases \((-1)^{z_{ij}(x_i+x_j+d_{ij})}\) using corrected binary signs on its two half-edges and a corrected unary sign if \(d_{ij}=1\). Print a nonzero ternary field at every grid site by pinned spokes. Summing all \(z_{ij}\) imposes the affine parity conditions along the whole grid. The direct support \(A\) is empty if the offsets have an inconsistent cycle, and otherwise consists of two complementary field words. It has dimension one regardless of the grid width and number of field sites. Additional quadratic signs along grid edges can distinguish these two words without changing the support. The physical graph contains the grid as a minor. The algorithm computes the two sectors by its partial Gauss system. This is modular cancellation; the positive zero-energy measure still has a lift for every original word.

**Retaining only a ternary field can preserve the whole problem.** Take an arbitrary original plane pinned graph. For every edge \(uv\) add one visible bit \(t\), two corrected binary signs with phases \(tb_u,tb_v\), and one fresh pinned spoke supplying \(\omega^t\). If an endpoint is pinned, use its known bit zero and omit its sign. For every old boundary assignment,
\[
       \sum_t(-1)^{t(b_u+b_v)}\omega^t
                  =3\,2^{[b_u\ne b_v]}\quad(\bmod 7).
\]
The two values are \(1+2=3\) and \(1-2=6\). Corrected sign-gate scalars are known units. The edge corridors stay planar, and all new pair interactions in the *ternary residual* have canceled. Thus every original pinned partition is recovered from a quadratic Boolean sign plus unary ternary fields at the new sites. Arbitrarily many nonzero linear fields cannot be discarded from the tractability test just because the ternary pair matrix is zero.

**A Boolean cubic alone can preserve exact planar source counts.** Given a proper positive planar exact-one system, let \(a,b,c\) be the bits of a clause. Enforce its parity and three pair exclusions using four independent binary Fourier bits:
\[
 \sum_{t,p,q,r}(-1)^{t(1+a+b+c)+pab+qbc+rca}
      =16\,[a+b+c=1\text{ as integers}].
\]
Every phase on the left is a product of the unary, pair or triple gates above. Place the parity bit in the old clause disk with spokes to the boundary ports. Put each of the three Fourier pair-check bits and its triple gate in a narrow triangle along its own side of the boundary triangle, leaving the parity spokes in the center. Unary gates fit at their own sites. This replaces a planar clause by a planar gadget, and shared old variables remain shared. All ternary residual fields and pairs now cancel identically; the remaining cubic terms each involve one private pair-check bit. The residue divided by the explicit gate scalars and \(16^m\) equals the source solution count modulo seven. The reduction covers every positive planar exact-one input, including the project's guarded source. It preserves that residue, which can vanish for a positive number of satisfying words. No decision conclusion for those cases follows from this identity alone. [Guarded planar source](polyhedral-dimer-completion.md)

The finite control enumerates 42 raw corrected-star signatures, all eight exact-one boundary words, 1,728 quadratic-sign and unary-field sums, all 16 offsets around one square, and 64 pinned graph copies of the residual-field encoding. Its binary Gauss evaluator eliminates quadratic pairs and checks the Walsh support against the radical equations. [Reproducer](../experiments/ternary_stars_binary_gauss.py)
