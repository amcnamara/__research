# Uniform feasible joins on the neutral physical grid

On an \(r\)-by-\(s\) rectangle of grid vertices, assign an opposed pair of unsigned 24-copy physical path parities to every grid edge. Observe the set \(T\) of vertices with odd degree in the orientation word. For any feasible \(T\), a spanning-tree join plus independent fair bounded-face bits draws a uniform feasible orientation \(U_T\). Grant the proposal an exact full microscopic draw at its sampled orientation.

There are fixed original compiler strengths and a legal private order, independent of \(T\), on which this proposal has **exponential full relative second moment**. Let \(g=\lceil(r-1)(s-1)/2\rceil\), where \(r,s\ge2\). For a fixed \(\delta>0\) and all sufficiently large rectangles the moment is at least \((1+4\delta^2)^g\). Both side lengths may grow. All faces, path parents, selectors and colors are free. The same conclusion holds for the even-by-even square torus with \(g=rs/2\). The exact sampler which includes the marked physical correction has moment one at every original strength and order on these same instances. [Physical grid sampler](physical-sampling-with-neutral-square-face-coordinates.md)

## Independent edge readings from alternate faces

Write \(u_e\) for the first parity of the opposed pair on edge \(e\). Choose a particular \(T\)-join \(u^0\). With the usual face basis \(F_j\), the uniform proposal is the image of independent fair bits \(f\) under
\[
              u=u^0\oplus\bigoplus_j f_j\,\partial F_j .
\]
On a rectangle choose the larger checkerboard class of bounded faces, breaking a tie in favor of the top left face. Designate the top edge \(e_j\) of each chosen face \(j\). Chosen faces have disjoint edge sets. Replace their coordinate \(f_j\) by \(y_j=u_{e_j}\) and keep every unchosen face coordinate. At a fixed setting of the latter, \(y_j\) is \(f_j\) plus a known bit, since no other chosen face uses \(e_j\). The change of coordinates is an affine bijection. The \(y_j\)'s are therefore independent fair bits under \(U_T\), including after an arbitrary choice of the remaining coordinates. Changing only \(y_j\) toggles the four edges of \(F_j\), changes its designated edge, and leaves every other designated edge unchanged. This works for interior faces as well as for boundary faces.

For a torus with even side lengths at least four, omit one face from color zero and choose all of color one. Retain the two winding coordinates along with the unchosen faces. The preceding triangular change of variables holds at every value of the winding bits. The proof below also allows any particular \(T\) or mixture of the uniform homology classes with the same fair local choices. [Face and winding bases](physical-sampling-with-neutral-square-face-coordinates.md#affine-coordinates-for-any-feasible-demand)

## One switched rail per chosen face

On each designated edge mark **only its first physical parity**, whose value is \(y_j\), and all 24 work copies on that path edge. The mate and the nondesignated pairs are unmarked. In either homogeneous chart each opposed pair always has one odd member. Its closed reference contribution is independent of the orientation, including when physical parents are free.

Use the existing equality letters as buffers separating the repeated work controls. On each of the 21 controls of a marked copy, replace the first two buffered repeats \(c,1,c,1\) by \(c,c,1,1\). The ones denote ordinary signed selector equality letters which are true in both homogeneous phases. Surplus buffers isolate the unique probe and its demanded spacer. This permutes the original named rows. There are enough buffers at the strengths used below. The printed constructor returns the row permutation and the new demand position. [Legal buffer inventory and switched control](planar-joins-on-the-physical-xor-path.md#a-change-of-physical-order-that-prices-a-failed-control)

For precision, write \(\theta=3/(1024^{K+1}-1)\), let \(\lambda\le2^{-96}\) be the original repeated work penalty, and put \(d=2/21325\). For a homogeneous work word, grouping these two repeats changes the sum of singleton spacer coefficients by exactly \(d{\bf1}[c=0]\). This follows from the three-color endpoint transfer. With a true first control its singleton coefficients at true and false successors are \(9/25\) and \((9\cdot341+1)/(5(5\cdot341+1))\); with a false first control they are both \(1/3\). The four-term difference of the switched segment gives the stated \(d\).

For homogeneous phase \(b\), put \(p_0=\lambda/(1+\lambda)\), \(p_1=2\lambda/(1+\lambda)^2\), and write \(G_b(z)=(1+(-1)^z(1-2p_b)^{24})/2\) for the physical edge's closed parity probability. The average excess number of false work controls at odd versus even parity is
\[
   \gamma_b=\lambda\,\partial_\lambda\log(G_b(1)/G_b(0))
      =\frac{96\lambda p'_b(1-2p_b)^{23}}{1-(1-2p_b)^{48}}>\tfrac12 .
\]
Indeed \(1-(1-2p_b)^{48}\le96p_b\), while \(\lambda p'_b/p_b\ge(1-\lambda)/(1+\lambda)\). The even number of copies makes the formula independent of the parent values. The closed conditional law of those parents is the same before and after the face flip.

Compare two complete feasible words differing only at \(y_j\), in the order zero to one. The four flipped grid pairs change four physical edges each way. Thus the first-order unswitched term, which prices all false repetitions with the same coefficient, has zero difference. Only one switched rail changes, and it goes from even to odd. In each homogeneous phase the difference of singleton spacer activities in the log odds is exactly
\[
                           d\,\theta\,\gamma_b .
\]
This comparison holds for *every* setting of every other coordinate. A boundary edge shared with an unchosen face does not need a prescribed orientation.

## Controlling the rest of the physical graph

Here the number of path parities being changed is always eight. The fixed-word physical estimates for eight changed edges therefore apply without enlarging the host to a whole grid. For \(J\) a multiple of five, let \(\xi=\lambda^{2J/5-5}\) and set
\[
  D=960\xi+8064a\theta,\qquad
  \zeta=1204\xi+[8072a+\max(2016a,(32J+1010)a+2)]\theta .
\]
The affected physical zones have total rate at most \(D\), and \(\zeta\) bounds the closed-neighborhood rate of the fixed-word host. Outside those zones the two normalized marked gases agree: an untouched path-edge parity factor is independent of its parents. For \(\zeta\le1/16\), deleting the affected sites in the same order in both gases bounds the nonsingleton log-odds error by \(12\zeta D\). In one gas the insertion log ratio at a site of rate \(r_v\) differs from its singleton activity by at most \(6 r_v\zeta\). This bound sums the connected rate products through the site and includes the loss of vacancy at its neighbors. The possible singleton selector difference costs at most \(960\xi\). Restricting both cases to the proper canonical selector majority adds at most \(4\,2^{-N}\), where \(N\) is the printed selector count. The error is uniform in the complete syndrome. [Insertion proof and canonical error](planar-joins-on-the-physical-xor-path.md#uniform-error-after-the-other-parities-are-fixed)

Take an admissible fixed \(a\), then \(K=J\) a sufficiently large fixed multiple of five that \(960\xi+12\zeta D<d\theta/8\). Such values exist since \(\lambda\le2^{-96}\), hence \(\xi/\theta\to0\) and \(\zeta\to0\) as \(J=K\) increases. For example the checker verifies \(a=200000,\ J=K=190\) with the original spacer inequalities. At sufficiently large \(N\), \(4\,2^{-N}<d\theta/8\) as well. The true log odds favoring \(y_j=1\) are then at least \(d\theta/4\) in *each* canonical phase. Their positive mass sums obey the same odds inequality. In particular, even after averaging over all but a prefix of the chosen edge readings, the next one has probability at least
\[
                   \tfrac12+\delta=(1+\exp(-d\theta/4))^{-1}.
\]
The value of \(\delta\) is very small at the displayed fixed strengths, and it is independent of the grid size and the demand.

## Reverse second moment on the correct support

Let \(P_j\) be the physical joint law of the first \(j\) chosen readings and let \(C_j=2^j\sum_x P_j(x)^2\). If the next bit after prefix \(x\) has probability \(p_x\), then
\[
 C_{j+1}=2^j\sum_x P_j(x)^2\,2(p_x^2+(1-p_x)^2)
          \ge (1+4\delta^2) C_j .
\]
Thus \(C_g\ge(1+4\delta^2)^g\). Coarsening the orientation word to these readings can only decrease the full moment by Cauchy–Schwarz. With exact microscopic completion the moment is precisely \(\sum_u P(u)^2/U_T(u)\); any other completion with the same orientation law has at least this cost. Every sampled orientation satisfies all demands. The discrepancy comes entirely from their physical probabilities. With even grid area one can take \(T\) to consist of every vertex, in which case every feasible join contains at least \(rs/2\) edges. The proof also works with empty \(T\).

## Reproduction

Run `python3 -B experiments/check_uniform_neutral_grid_join.py`. It checks the distinguished-edge coordinate map on all small demands and both rectangle and torus growth. A renamed 24-copy \(3\)-by-\(3\) grid exercises the permutation of actual equality buffers. The archived two-face control uses fixed parents; its four literal masses have excess moment \(7.60348\cdot10^{-34}\). A second native transfer sums **all** path parents, two free selectors, work bits, rewards and colors, using opposite ordinary selector implications as the two buffers. This two-copy miniature has four feasible orientations. Its excess moment is between \(8\cdot10^{-28}\) and \(9\cdot10^{-28}\), and the designated reading favors one at either setting of the other face. These finite runs use short repetitions. The growing-family bound uses the original 24-copy compilation and fixed admissible strengths. [Coordinate and layout constructor](../experiments/uniform_joins_on_the_neutral_grid.py) · [Literal, rational and full-completion controls](../experiments/check_uniform_neutral_grid_join.py)
