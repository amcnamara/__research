# Three-device agreement on the public Pauli table of the folded SAT gap

On the complete labelled part of the twelve-qubit SAT reduction, the largest three-copy shared-site acceptance is \(0.125091590\) to nine decimal places if all devices measure the supplied table. Allowing each device to transpose its whole table separately in each copy raises the optimum to \(0.416666701\). Both numbers optimize over the entire tripartite state, including entanglement between copies. The same effects apply on both SAT promises. On the two microscopic printers the corresponding transposition optima are \(0.563723673\) and \(0.555528751\). Relative to these bulk answers, a fraction \(\xi\) of exceptional source rows changes a \(t\)-copy probability by at most \(1-(1-\xi)^t\). The registered connector and calibration budget is at most \(2^{-53}\). [Signed SAT reduction and protected native measurements](the-folded-sat-gap-with-a-public-fixed-width-pauli-realization.md)

In each coordinate select an occurrence uniformly, retain its named variable, and sample both requested clauses independently from its incident occurrences. Select one of the three device pairs uniformly for the entire test. A device jointly measures the commuting observables of its clause on its own register for that coordinate and returns the resulting singleton. At a common site compare the **named** bit. The shared projection of a singleton is its full \(t\)-bit tuple, so acceptance requires all \(t\) equalities. The local products or the native protective subparities make the answers legal. Summing the other clause outcomes leaves exactly the shared-site spectral measurement, even for a state entangled across the devices and copies. The occurrence convention agrees with uniform named-site questions on regular inputs. It fixes the convention on the nonequiregular sources here. The original degree-five readout and the earlier four-dimensional guarded construction are separate applications of the same comparison. [Singleton comparison](reading-a-reusable-sat-table-from-three-quantum-clause-responders.md) · [Guarded family with an input-dependent operator](the-same-state-optimized-clause-operator-on-opposite-sat-promises.md)

## The literal distribution on each print

Put \(d=2^q,\ n=d^2\), and let \(U\) be uniform on all \(n\) unsigned Pauli directions, including the identity. The pivot \(Q\) is uniform. Conditional on \(Q\), the first endpoint \(A\) is uniform in \(Q^\perp\) and the other endpoint is \(B=A+Q\). For a fixed nonzero axis, \(n/2-1\) nonzero values of \(Q\) admit it. The \(Q=0\) contribution to its probability is \(1/n^2\). For axis zero all \(n-1\) nonzero pivots admit it. Each admitted nonzero pivot contributes \(2/n^2\). Translation by \(Q\) preserves \(Q^\perp\). Both endpoint laws are therefore \((1-1/n)U+\delta_I/n\). This calculation is exact conditional on every old numbered source row because the complete radix refinement has the same multiplicities at every pivot.

The direction law on a uniform occurrence has the form \(uU+(1-u)\delta_I\). The following counts contribute one source clause, in the registered pivot-first order. A scalar in the first column is a forced identity direction. \(Q,A,B\) in the other columns can themselves be identity.

| Print | Forced scalar | \(Q\) | \(A\) | \(B\) | \(u\) |
|---|---:|---:|---:|---:|---:|
| Ordinary | 0 | 1 | 1 | 1 | \(1-2/(3n)\) |
| Bare | 23 | 14 | 6 | 14 | \((34-20/n)/57\) |
| Decorated | 29 | 20 | 6 | 20 | \((46-26/n)/75\) |

The native path has successive directions \(0,Q,B,0\) since \(Q+A=B\). Each of its three five-row units contributes four copies of each incident path vertex, six of the literal direction, and one scalar helper. The four closing rows are entirely scalar. The optional rows at a step add four copies of the preceding vertex and two of the following one. This proves all native counts directly. Scrambling names, signs, numbered rows and within-row slots after printing preserves them. Same-type socket shuffles, repairs and uniform replication preserve each bulk row's directions, including on the nonfallback thirty-five-qubit lift. Sparse connectors and optional rank calibration contribute their actual directions separately. For \(t\) independent draws, couple all coordinates away from those rows to get the stated perturbation, uniform in the state and hence also after maximization. A scalar fallback can have acceptance one. [Named extension](../experiments/public_pauli_labels_on_folded_sat_stars.py) · [Same-type socket construction](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md)

## One shared site

Set \(c=1/d,\ b=u/2,\ a=1-b\). Write \(F_{ij}\) for swap and \(E_{ij}\) for the projection onto \(\Phi=d^{-1/2}\sum_x|xx\rangle\) on that pair. Hermitian Paulis form an orthogonal matrix basis of squared norm \(d\). Completeness in matrix entries gives \(\sum_p P_p\otimes P_p=dF\). Partial transposition gives \(\sum_p P_p\otimes P_p^T=d^2 E\). The common signed gauge cancels in the product of the measured bits. The one-site success effect on a same-convention pair is \(aI+bc F\); on an opposite-convention pair it is \(aI+b E\). A prescribed opposite pair sharing \(\Phi\) agrees perfectly on every question.

With all conventions equal, the exact one-site maximum is \(p=a+bc\). Three equal pure states attain the upper bound on all pairs at once. With party three transposed, set \(J_1v=|v\rangle_2|\Phi\rangle_{13}\) and \(J_2v=|v\rangle_1|\Phi\rangle_{23}\) in ordered registers. Then \(J_1^\dagger J_2=cI,\ E_{13}=J_1J_1^\dagger,\ E_{23}=J_2J_2^\dagger\), and \(F_{12}J_1=J_2\). The top eigenvalue of \(E_{13}+E_{23}\) is \(1+c\) by its two-column Gram matrix. The normalized sum of the two embeddings of any unit \(v\) is a simultaneous top vector for this sum and \(F_{12}\). Consequently
\[
  \min \Pr(\text{one mismatch}) =
  \begin{cases}
      u(1-1/d)/2 & \text{same convention on all devices},\\
      u(1-1/d)/3 & \text{one convention differs}.
  \end{cases}
\]
Local changes of basis and arbitrary spectator registers preserve the optimum. Even the smaller error exceeds \(1/6\) on all three bulk prints at both registered widths. This prices the hypothesis of the earlier low-rejection cover rounder. It does not bound the classical optimum on a satisfiable formula. The relation between the two maximally entangled fractions is the familiar singlet-monogamy calculation of Kay, Kaszlikowski and Ramanathan, PRL 103 (2009). Here each formula also contributes its swap term and an explicitly counted identity weight. [Singlet monogamy](https://doi.org/10.1103/PhysRevLett.103.050501) · [Tripartite cover rounder](sharp-tripartite-disagreement-on-anticommuting-pauli-clause-directions.md)

## The same device pair is asked in every coordinate

With all devices untransposed in every coordinate, the exact \(t\)-copy value is \(p^t\), by the same simultaneous maximizing product vector. For one fixed transposed device, write \(K,H_1,H_2\) for the three local pair effects in the order \(12,13,23\). The full effect is \((K^{\otimes t}+H_1^{\otimes t}+H_2^{\otimes t})/3\). For each basis vector \(v\), the two embeddings \(J_1v,J_2v\) span an invariant plane, orthogonal to the planes for other basis vectors. In these linearly independent, nonorthogonal columns the three matrices are
\[
 K=\begin{pmatrix}a&bc\\bc&a\end{pmatrix},\qquad
 H_1=\begin{pmatrix}1&bc\\0&a\end{pmatrix},\qquad
 H_2=\begin{pmatrix}a&0\\bc&1\end{pmatrix}.
\]
On the orthogonal complement both \(H_i\) equal \(aI\), and \(K\le pI\). Replacing such a sector by the normalized symmetric vector in a plane gives \(K\)-expectation \(p\) and both \(H_i\)-expectations \(a+b(1+c)/2\ge a\). The other coordinates' pair effects are positive. Sector decomposition and this replacement therefore put the optimum in the tensor product of planes. There the full matrix is strictly positive in the displayed basis, since \(K\) has positive entries. Its Perron vector is invariant under permuting coordinates. The value is the largest eigenvalue of the following \((t+1)\)-square rational matrix, where column \(j\) represents a uniform word of weight \(j\):
\[
 M_{ij}=\tfrac13\sum_{R=K,H_1,H_2}
    [z^i](R_{00}+R_{10}z)^{t-j}(R_{01}+R_{11}z)^j .
\]
Complement symmetry further identifies \(j\) with \(t-j\). At \(t=3\) this gives a quadratic equation; the program encloses the larger root by rational bisection. The true values for \(q=12\) are enclosed by the last column below, and \(q=35\) lies in the same three intervals.

| Print | Three-copy common convention at \(q=12\), rounded | Three-copy optimum with transpositions |
|---|---:|---:|
| Ordinary | 0.125092 | \((0.416666,0.416667)\) |
| Bare | 0.345693 | \((0.563723,0.563724)\) |
| Decorated | 0.333401 | \((0.555528,0.555529)\) |

These optima allow each party to choose its transposition separately in each coordinate, before receiving questions. In mixed-convention coordinates, changing the distinguished party permutes the three pair labels, up to local unitary permutation of the party factors for this calculation. For an integer \(m\), expand the trace of the \(m\)-th power of the sum of the three pair tensors. It is a sum over pair-label words \(w\in[3]^m\) of products of the local traces \(\operatorname{Tr}(R_{w_1}\cdots R_{w_m})\). They are nonnegative because swaps, maximally entangled projectors and the identity have nonnegative computational-basis entries. Each mixed coordinate has exactly the same list up to permuting the words. Hölder's inequality bounds their product sum by the trace power for aligned orientations. Taking \(m\)-th roots and passing to the limit bounds the top eigenvalue; alignment attains it. An all-same coordinate contributes precisely the simultaneous factor \(p\). A mixed plane's symmetric vector attains at least \(p\) on each of the three pair effects, so replacing an all-same coordinate cannot decrease the best mixed-convention value. Shared classical choices, or coherently controlled direct sums of the two conventions with block-diagonal measurements, obey the same bound.

For fixed \(d,u>0\) in the range above, the mixed optimum tends to \(1/3\). One fixed Bell pair in every coordinate attains at least \(1/3\). The norm \(\kappa=\|\sqrt{H_1}\sqrt{H_2}\|\) is less than one because the top projections have overlap \(1/d<1\). Applying the two-column Gram bound to the tensor-power square roots gives an upper bound \((1+\kappa^t+p^t)/3\). The common-convention value tends to zero.

The checker evaluates actual addressed rows at widths 1, 2, 12 and 35, including 119,700 bare and 157,500 decorated occurrences and 23,760 after hidden permutations. It compares 8,736 integer matrix entries with the literal Hermitian Paulis and 3,060 repeated-word entries with the reduced transfer. These effects use the published site measurements. General context-dependent measurements, name-dependent witness generation, and the conditional P versus NP objective remain open. [Exact matrix and root enclosures](../experiments/agreement_on_public_pauli_labelled_stars.py) · [Reproducible checks](../experiments/check_agreement_on_public_pauli_labelled_stars.py)
