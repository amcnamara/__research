# Choosing spectral directions from signed NAE clauses

A polynomial list of rank-five subspaces chosen before reading the literal signs misses some satisfiable bounded-occurrence inputs. This remains true if the list knows the graph, all test scopes and their endpoint weights, and the solver can choose *any* positive semidefinite unit-diagonal Gram after reading the signs. On the same family the printed signs give a rank-one solution in linear time.

## A quantitative obstruction

Fix a connected loopless regular graph on \(n\) vertices of bounded degree, with normalized Laplacian gap \(\lambda>0\). A constant-gap family makes all the following loss thresholds constant. Choose a sign vector \(s\) and print, for each edge \(ij\), the two signed ternary NAE rows
\[
 (x_i,-s_i s_j x_j,y_{ij}),\qquad (x_i,-s_i s_j x_j,-y_{ij}).
\]
Use equal row weights and a private site per edge. The logical sites have endpoint weights \(2/(3n)\) and the private sites together have weight \(1/3\). For a PSD correlation matrix \(G=VV^\top\) with unit rows \(v_i\), the predicted rejection of a row with signed vectors \(a,b,c\) is \((1+a\cdot b+b\cdot c+c\cdot a)/4\). Cancellation of the two private terms gives the mean prediction
\[
 L=\tfrac14\,\mathbb E_{ij}(1-s_i s_j G_{ij}).
\]
This identity holds for every unit Gram, even when a single row's prediction has no probabilistic interpretation.

Let \(D\) contain the endpoint weights on its diagonal and set \(K=D^{1/2}GD^{1/2}\). For a fixed subspace \(U\) in site-index space write \(P_U\) for its orthogonal projector, and let \(Q\) project onto the restriction of \(U\) to its \(n\) logical coordinates. Put \(\rho=\|Q s/\sqrt n\|^2\). If \(\rho\le1/2\) and \(L\le\lambda/256\), then
\[
                         \operatorname{tr}((I-P_U)K)>1/6.
\]

Indeed let \(u_i=s_i v_i\), \(m=n^{-1}\sum_i u_i\). The graph Poincaré inequality, applied separately to the vector coordinates, gives
\[
 \delta=n^{-1}\sum_i\|u_i-m\|^2
     \le {\mathbb E_{ij}\|u_i-u_j\|^2\over2\lambda}
     =4L/\lambda,\qquad \|m\|^2=1-\delta.
\]
The trace in the claim is the squared Frobenius distance of \(D^{1/2}V\) from matrices with every column in \(U\). Restricting rows to the logical sites gives a lower bound on this distance. Their normalized matrix has rows \(s_i m/\sqrt n\) plus a residual of Frobenius norm \(\sqrt\delta\), with common endpoint factor \(\sqrt{2/3}\). Project away \(Q\) and use the triangle inequality. The trace is at least
\[
 \tfrac23\left[\sqrt{(1-\rho)(1-\delta)}-\sqrt{\delta}\right]_+^2 .
\]
Here \(\delta\le1/64\), and \(\sqrt{63/128}-1/8>1/2\), giving the claim.

For uniform independent signs \(s_i\) and a fixed rank-\(r\) subspace, a Euclidean \(1/2\)-net on the unit sphere of its logical restriction has at most \(5^r\) points (pack disjoint radius-\(1/4\) balls). If \(\rho>1/2\), some net point has absolute inner product with \(s/\sqrt n\) greater than \(1/(2\sqrt2)\), by approximating the *normalized projection*. For a fixed unit vector the two-sided sign tail at this threshold is at most \(2e^{-n/16}\), by the exponential moment bound \(\cosh t\le e^{t^2/2}\). A rank-zero restriction has \(\rho=0\). Thus any sign-independent list of \(M\) subspaces of dimensions at most \(r\) succeeds on a fraction at most \(2M5^r e^{-n/16}\) of gauges if it requires both \(L\le\lambda/256\) and trace outside the chosen subspace at most \(1/6\). The estimate holds conditionally on any coins independent of \(s\). It concerns subspaces in site-index space. All rank-one words already have one-dimensional *vector* coordinates. The encoded signs distinguish their directions in site-index space.

## An input-dependent control and its limit

Read the two rows on each edge. Propagate the printed edge parities from a root to recover \(s\) up to a common flip and assign private sites arbitrarily. The resulting word gives \(L=0\) and its normalized weighted sign vector spans an exact one-dimensional range of \(K\). This is ordinary signed graph synchronization. The spectral gap enters only in the robustness of the obstruction to fixed lists. [Bandeira, Singer and Spielman](https://arxiv.org/abs/1204.3873)

There is a cheap test of how much this operation buys on a mixed instance. Find pairs of rows with the same signed shared literals and opposite third literal (allow row permutation and simultaneous sign reversal). Both rows can pass only when the shared literals are opposite. Propagate those forced parities. For any chosen \(b\) consistent components, enumerate their \(2^b\) orientations. Discard rows certified true by an opposite literal pair in one oriented or unoriented component. If the remaining rows touching a site outside the chosen components have total weight \(\eta\), some enumerated orientation on any YES has loss at most \(\eta\) after arbitrary parity-consistent completion. In that orientation take the values of a satisfying word on the chosen components. Its wholly covered rows pass, and the discarded rows pass in every completion. Enumeration with \(b=O(\log n)\) and direct scoring gives a polynomial test whenever \(\eta\) is strictly below the promised NO loss. Components can for instance be selected greedily and the resulting \(\eta\) computed directly. No guarantee on that greedy choice is needed for the certificate.

The existing bounded-degree gap compiler prints such pairs for reference synchronization. After those references agree, its two work rows per source clause still have minimum rejection exactly the original false-clause indicator, upon optimizing the private choice. Propagating the reference signs alone therefore leaves the source SAT problem. The next test for an input-dependent spectral construction is whether it recovers relations among the original sites after eliminating these synchronization rows. [Pointwise compiler identity](two-plane-projection-choice.md) · [Exact controls](../experiments/input_dependent_native_directions.py)
