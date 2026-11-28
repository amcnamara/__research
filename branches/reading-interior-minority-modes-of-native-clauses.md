# Reading a native sign word from an interior eigenvector

A site register of dimension \(N\) can encode the signs of an \(N\)-bit word as relative amplitudes. On the family below, filtering a **non-ground** energy of a matrix built from the printed NAE clauses prepares this state with probability \(1/N\). Pair measurements and a deterministic update give an exact passing word. The same matrix has a classical polynomial-time eigensolver. This gives a constructive test of which information must survive quantum preparation, without providing a speedup over classical linear algebra.

The example has connected, bounded-occurrence instances of growing incidence girth. The ordinary unweighted sign-correlation SDP has optimum *strictly below* the minimum raw loss, and the previously specified equal-magnitude Fourier circuit with any complex phases and any covariant decoder has exponentially small chance of reaching even \(0.001\) loss fraction on the same instances. The site-register procedure uses neither the cloud partition nor the unknown site switches in its extraction. [Native lift](lifting-native-nae-with-small-pair-correlation-error.md) · [Ground-state SDP on a different template](recovering-native-signs-on-high-girth-lifts-by-spectral-certificates.md) · [All-phase readout bound](syndrome-fidelity-of-native-minimum-join-readout.md#a-bound-without-articulation-points)

## The minority count supplies the energy

In a proper signed NAE formula, let \(A\) be the zero-diagonal symmetric matrix with each tested pair \(i,j\) contributing the product of its two literal signs to \(A_{ij}\). Then \(8V(x)=2m+x^\top A x\) on raw sign words. If \(h\) is perfect, count at site \(i\) the number \(k_i\) of incident clauses in which its literal has the minority sign. A majority literal sees one opposite and one equal neighbor, whereas a minority literal sees two opposite neighbors. Consequently
\[
(Ah)_i=-2k_i h_i .
\]
A constant minority count \(k\) places \(h/\sqrt N\) at energy \(-2k\) of \(A\). More generally one can test any input-derived candidate profile \(p_i\) at energy zero of \(A+2\operatorname{diag}(p)\). At the correct profile a simple eigenvalue isolated by an inverse polynomial suffices to read **all** signs. This works at an interior eigenvalue, without positivity of the shifted matrix. At bounded degree, integer profiles constant on each of \(O(\log N)\) supplied classes can all be tried in polynomial time. Every candidate word is checked against the original clauses. No claim that unrestricted minority profiles have this structure is needed.

Prepare the maximally mixed site state, for example by retaining one half of a uniform correlated pair of \(N\)-level registers. Measure a narrow spectral window containing the isolated eigenvalue. Its rank-one ideal outcome has probability \(1/N\) and leaves the pure eigenstate. A known inverse-polynomial separation permits only polynomial precision and evolution time for phase detection. The site matrix is polynomial-size, explicitly given and real symmetric; it is also sufficient to compute an approximation to its spectral projector classically and compile a basis rotation. If necessary, classically trying every well-separated simple eigenvalue removes even the need to specify its location. The mixed starting state avoids a dependence on the unknown sign sum of the target mode.

For a mode \(v\) close to \(h/\sqrt N\) up to sign, estimating each entry of \(vv^\top\) to additive \(\eta/N\) costs polynomially many accepted copies at inverse-polynomial \(\eta\). For the diagonal use site indicators and for an off-diagonal entry measure \(|i\rangle\langle j|+|j\rangle\langle i|\), of norm one. Simultaneous accuracy follows by repetition and a union bound. The resulting matrix has operator error at most \(\eta\), so its leading unit vector approximates \(v\) up to sign with error \(O(\eta)\), by projection onto \(v^\perp\). Approximate spectral filtering before postselection can use error polynomially smaller than \(1/N\) times the desired accuracy. If the final vector has Euclidean distance \(e\) from \(h/\sqrt N\), rounding signs makes at most \(e^2N\) mistakes up to a common flip.

## A simple interior mode when the unweighted SDP fails

The following twelve rows have six raw sites \(0,\ldots,5\). In each listed triple the first literal is negated and the other two are positive.
\[
\begin{array}{rrrr}
(4,0,5)&(4,2,3)&(0,1,5)&(0,2,3)\\
(3,0,1)&(3,0,5)&(2,0,4)&(2,0,1)\\
(1,2,5)&(1,2,3)&(5,1,3)&(5,2,3).
\end{array}
\]
All scopes are distinct. The only perfect raw words are constant, as checked on all 64 words. Every site is the minority twice at the all-plus word. The signed matrix is
\[
A=\begin{pmatrix}
0&1&-3&-3&0&1\\1&0&-3&-1&0&-1\\-3&-3&0&4&-2&0\\
-3&-1&4&0&-1&-3\\0&0&-2&-1&0&-1\\1&-1&0&-3&-1&0
\end{pmatrix}.
\]
The signs of the unpivoted \(LDL^\top\) pivots at \(A+5I\) are \(+++++-\), and those at \(A+3I\) are \(++-+-+\). Thus exactly one eigenvalue lies in \((-5,-3)\), namely the simple \(-4\), with another below \(-5\). At \(u=(0,0,-1,1,0,1)\) we have \(u^\top(A+4I)u=-2\). An explicit feasible rank-two Gram with negative relaxed loss uses the unit vectors \(((1-z_i^2)/(1+z_i^2),2z_i/(1+z_i^2))\) for \(z_i=u_i/10\). Its raw objective is \(-93/10201\).

## Exact recovery after growing-girth lifting and pruning

Use the deterministic pair-mixing lift with \(K\) sheets, \(T\) copies per old clause and pair-transport norm at most \(\lambda\) on mean-zero sheet vectors. Take fixed constants with \(\lambda\le10^{-6}\) and \(T\ge10^6\), choosing \(T\) sufficiently large to achieve the specified \(\lambda\). Delete only centers on short cycles as in the cited lift. At most two incident rows are removed per site, the deleted fraction \(\beta\) tends to zero, and girth is \(\Omega(\sqrt{\log K})\). Use \(K\) sufficiently large that \(\beta\le10^{-6}\). Let \(N=6K\). Names may be permuted arbitrarily and raw sites independently switched with the corresponding literal changes. Complementing all literals in any one row also preserves both its loss and its matrix. [Pair-mixing construction](lifting-native-nae-with-small-pair-correlation-error.md) · [Per-site pruning proof](recovering-native-signs-on-high-girth-lifts-by-spectral-certificates.md)

In the ungauged coordinates of the proof, the pre-pruning matrix \(\widetilde A\) preserves the cloud-constant space, where it acts by \(TA\). On its orthogonal complement \(\|\widetilde A\|\le2\lambda DT\), where \(D=7\) is the maximum old occurrence. This follows by bounding each of the three transported pair products on the mean-zero subspace and summing \(2ab\le a^2+b^2\) over incidences. Consequently the eigenvalue \(-4T\), with normalized sign vector \(\bar h=h/\sqrt N\), is simple and separated from every other eigenvalue by at least \(T\). Deletion changes the matrix by a symmetric perturbation of maximum absolute row sum and hence norm at most four. In the final matrix \(A'\) there is a simple eigenvalue in \([-4T-4,-4T+4]\) and no other eigenvalue within \(T-4\) of \(-4T\). For its unit vector \(v\), projecting the eigenvector equation onto \(\bar h^\perp\) gives \(\|P_{\bar h^\perp}v\|\le4/(T-4)\). After a common sign choice \(\|v-\bar h\|\le4\sqrt2/(T-4)\). Site measurement to vector accuracy \(10^{-4}\), or ordinary matrix diagonalization to that accuracy, gives a word with error fraction less than \(10^{-6}\).

To correct the remaining bits, apply the same update at every site using the printed \(A'\):
\[
x_i^{\rm next}=-\operatorname{sgn}((A'x)_i)
\quad\text{when }(A'x)_i\ne0,
\]
and retain the old bit on a tie. Let \(E\) be the current error set after orienting \(h\), \(e=|E|\), \(\rho=e/N\), and let \(G\) be the unsigned pair adjacency before deletion. The absolute number of neighbor incidences is bounded by \(G\), including after pruning. Since \(-h_i(A'h)_i\ge4T-4\), an erroneous next bit requires \((G1_E)_i\ge2T-2\). The cloud-constant part of \(1_E\) has squared norm \(\sum_j |E_j|^2/K\le6\rho e\). On that space \(\|G\|\le2DT\); on its complement the same pair-mixing calculation gives \(\|G\|\le2\lambda DT\). Hence
\[
|E_{\rm next}|\le
 \left[\frac{2DT}{2T-2}\left(\sqrt{6\rho}+\lambda\right)\right]^2 e .
\]
Even at \(\rho=10^{-4}\) the multiplier is below \(1/2\). Starting at the rounded mode, \(O(\log N)\) simultaneous updates return \(h\) or its complement exactly.

The negative SDP direction survives. Before deletion the diagonal correction at \(h\) is the scalar \(4T\). The matrix \(\widetilde A+4TI\) has an eigenvalue below \(-T\) on the old cloud-constant subspace. On deletion the matrix \(A'-\operatorname{diag}(h\odot A'h)\) moves by norm at most eight, so it still has a negative direction. Perturbing the feasible unit Gram vectors \((h_i,0)\) to \((h_i\sqrt{1-\epsilon^2 u_i^2},\epsilon u_i)\) along such a direction decreases the objective to second order by the negative quadratic value divided by eight. The unweighted SDP therefore has optimum below zero even after deletion and arbitrary site switching. Reweighted relaxations are a separate matter.

## Uniqueness and the measured loss on the same family

Suppose a lifted word has raw loss fraction at most \(v\). In the gauge with \(h\) all plus, sample the old bits independently with the measured sign frequencies in their own clouds. Pair mixing and deletion bound the expected old *count* of failures by
\[
\epsilon=12(v+\beta+3\lambda/4).
\]
Since only the two constant old words pass, this product draw is constant with probability at least \(1-\epsilon\). In particular for each two distinct clouds the product of their mean spins is at least \(1-2\epsilon\). When \(\epsilon<1/2\), all six means have the same sign and each absolute value is at least \(1-2\epsilon\). Thus the lifted word is within \(\epsilon N\) bits of a constant word, restoring the hidden switch afterward. For a perfect lifted word \(\epsilon<10^{-4}\). Every perfect word is fixed by the printed update, by the minority identity and the tie convention. Contraction therefore proves the only perfect relative word is \(h\)'s.

For comparison, each distinct old pair other than \(1,4\) occurs. The unsigned base pair Laplacian dominates that of \(K_6\) minus one edge, hence is at least \(4I\) on the complement of constants. On nonconstant sheets the full unsigned lift Laplacian is at least \((2d_{\min}-2\lambda D)TI\), with \(d_{\min}=3\). It therefore dominates \(4T\) on the complement of global constants before pruning. Every set of at most \(N/2\) sites consequently has at least \(T\) bichromatic clauses per site of the set, since each bichromatic clause contributes two crossing comparison edges. Pruning reduces this by at most two per site. In particular the pruned family is connected.

The unpadded all-phase atom bound for the covariant Fourier decoder now applies with cut expansion \(H\ge T-2\). Put \(3^t=29/20\). Every comparison word has probability at most
\[
2\biggl[\frac{1+\sqrt{20/29}}2\left(1+(29/30)^{T-2}\right)\biggr]^N .
\]
At \(v=0.001\) the preceding product-cloud estimate gives \(\epsilon<0.01203\). The raw Hamming balls about \(h,-h\) have the same relative image, of size at most \(\exp[NH_{\rm bin}(\epsilon)]\), using natural-log entropy. Combining the two bounds gives probability below \(2e^{-0.02N}\) of loss fraction at most \(0.001\) for all sufficiently large \(K\), for every equal-magnitude complex local OR filter and every covariant residual decoder. The site-register readout instead returns the exact word with bounded probability and polynomial resources. Both statements concern these actual input clauses. On arbitrary native instances, minority counts need not supply any recognizable profile with a useful isolated mode.

Run \(\texttt{python3 experiments/reading_interior_minority_modes_of_native_clauses.py}\) to verify the small template by exhaustive words, exact rational inertia and explicit Gram loss. On a separate finite, dense Cartesian lift the checker permutes and independently switches all sites, drops rows on disjoint site sets, recovers the signs by the interior eigenmode, and corrects all single-bit perturbations. That control checks extraction on finite matrices. The growing-girth existence uses the cited lift theorem. [Finite control](../experiments/reading_interior_minority_modes_of_native_clauses.py)
