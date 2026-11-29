# Sharp same-question agreement for three quantum clause devices

Let \(\delta_{ij}\) be the original hidden-tuple rejection probability of devices \(i,j\), and \(e_{ij}\) their probability of different 27-address signatures when both are asked the same uniform three-copy clause question. On every proper exactly-five-occurrence input,
\[
 e_{ij}\le18\delta_{ij},\qquad
 \bar e\le(27/2)\bar\delta
\]
for finite-dimensional quantum devices sharing one state. Bars denote the mean over the three unordered pairs. Both coefficients are attained on growing connected formulas by fixed-dimensional states and legal short lists. The underlying comparison holds for arbitrary local POVMs and any number of parties. The same-question quota alone gives 1125, which is sharp over bipartite no-signalling laws. [Kernel-checked finite signature and numbered port sampler](kernel-checking-hidden-addresses-in-three-device-clause-signatures.md)

## Conditioning on the question shared by the referee

Reveal the three hidden variable names \(U\) to the analysis. Conditional on \(U\), the two right questions in the original game are independent uniform choices among its 125 numbered completions. First choosing one uniform right question \(R\) and its uniform hidden slots produces the same law of \((U,R)\). At the same right question, the kernel certificate shows that different signatures give a projected rejection on at least a ninth of these hidden slots. The local outcomes are independent of the referee's slots given the questions. Therefore \(e_{ij}\le9d_{ij}\), where \(d_{ij}\) is the projected error with the two completions of \(U\) coupled to be equal.

For a fixed \(U\), purify the common state to a unit vector \(\psi\). Define \(v_i(R)\) to be the direct sum of \(E_i^t(R,U)\psi\) over projected answers \(t\), coarsening the device's own POVM by the true hidden slots. These operators are used to analyze the test. Their implementation by a device need only report its original list. Each \(v_i\) has norm at most one since \(0\le E_i^t\le I\) and \(\sum_t E_i^t=I\). Real parts of the inner products \(\langle v_i(R),v_j(S)\rangle\) are exactly the agreement probabilities, since operators on different devices commute. Twice a pair rejection probability is its squared vector distance plus the two nonnegative terms \(1-\|v_i\|^2,1-\|v_j\|^2\). These terms have the same means under equal and independent completions.

For \(b\ge2\) parties, write \(m_i=\mathbb E v_i(R)\), \(z_i(R)=v_i(R)-m_i\), \(V=\sum_i\mathbb E\|z_i\|^2\), \(M_0=\sum_{i<j}\|m_i-m_j\|^2\). The sums of the expected squared distances on all pairs are
\[
 D_{\rm ind}=M_0+(b-1)V,\qquad
 D_{\rm equal}=M_0+bV-\mathbb E\|\textstyle\sum_i z_i(R)\|^2.
\]
It follows that the ratio for summed rejections is at most \(b/(b-1)\), including the nonnegative POVM terms. Taking two parties gives 2 and taking all three gives \(3/2\). Average over \(U\) and apply the ninefold signature bound. This proof also applies to positive projected-answer Gram vectors with the stated agreement and norm properties.

For \(N\) numbered completions the exact distance identity before normalization admits an integer sum-of-squares check. Write \(x_{ir}=v_i(r)\), \(A_i=\sum_r x_{ir}\), \(T_r=\sum_i x_{ir}\). Then
\[
\begin{split}
 b\sum_{i<j,r,s}\|x_{ir}-x_{js}\|^2
 -(b-1)N\sum_{i<j,r}\|x_{ir}-x_{jr}\|^2
 =\sum_{i<j}\|A_i-A_j\|^2+(b-1)\sum_{r<s}\|T_r-T_s\|^2 .
\end{split}
\]
After expansion each ordered Gram coefficient depends only on equality of its two party indices and equality of its two completion indices. The kernel checks these four coefficient identities for arbitrary integer \(b,N\). The passage from device POVMs to Gram vectors and the finite Hilbert-space expansion are the paper arguments above. [Formal coefficient identity](../lean/ThreeDeviceVarianceCoefficients.lean)

## Equality on growing connected numbered inputs

Take classes \(A_i,B_i,C_i\) on a cyclic index set of size \(L\ge5\). For each \(\ell=0,\ldots,4\) print all proper positive clauses \((A_i,B_{i+\ell},C_{i+2\ell})\). Each variable occurs exactly once per layer. The layer-zero triples join all three colors in a cell and layer one connects consecutive cells. All scopes are distinct. Assign \(A,B,C\) the values \(0,0,1\). Use the baseline singleton of this word and the alternate three-list obtained by the three nonzero choices of flipping the \(A\) bit in the first and second copies. These answers are legal on every question. Full-list signatures always differ. On shared variables their projected answers differ just when the first two hidden names are \(A\) sites, an event of probability \(1/9\).

For the pair coefficient use two qubits in the antisymmetric singlet. For the triplet coefficient use the completely antisymmetric state of three qutrits. More generally in the determinant state of \(b\) parties of dimension \(b\), if all measure the same rank-one projector and its complement, exactly one nominates the alternate list. In an orthonormal basis starting with that projector's unit vector, the state is a signed sum over permutations of all basis labels. Each basis word contains that label exactly once. Invariance of the determinant line under a common basis change proves the assertion for each projector.

Use the three right-clause layer numbers to select one of 125 rank-one projectors from a tight frame whose average projector is \(I/b\). At any given \(U\), a uniform incident question picks a uniform frame index. For \(b=3\), use 39 copies of the coordinate basis and two regular tetrahedra with vertices \((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)\) normalized by \(\sqrt3\). For \(b=2\), use 61 pairs of antipodal Bloch vectors and one equilateral trine. Both frame sizes are exactly 125.

On equal questions, the flags of a particular pair differ with probability \(2/b\). On independent questions their mean effects are \(I/b\), hence the flags differ with probability \(2(b-1)/b^2\). The latter is detected on exactly \(1/9\) of hidden tuples. Thus the pair experiment has \(e=1,\delta=1/18\), and the three-party experiment has \(\bar e=2/3,\bar\delta=4/81\). The formulas and the devices have explicit descriptions on every \(L\). They certify the optimal comparison constants. Every constructed formula also has a displayed satisfying assignment.

## Consequences for the sequential SAT readout

With \(Q=m^3\) three-copy questions, the parent proof for a random reader gives expected stored-table disagreement at most \(\bar\delta+2(1+\sqrt{2(Q-1)})^2\bar e\). Substitution reduces its full coefficient to
\[
                1+27(1+\sqrt{2(Q-1)})^2 .
\]

For singleton outputs, a mismatch in the three bits of the first clause is visible on at least a third of its hidden choices. The same averaged proof bounds the corresponding same-question error by \((9/2)\bar\delta\). The reference line fixes the other two clause questions. To compare that line error, work at fixed \(U\) and first average each party's projected-answer vector over its independently drawn first incident clause, keeping the other two right clauses as a common parameter. The averaged vectors still have norm at most one. Independent parameters give the original independent questions. Equal parameters give the line experiment with the same second and third clauses. The pair rejection formula survives this first average because the two first clauses were drawn independently. Projecting just the first-site answer can only reduce the original rejection. The variance inequality therefore bounds the averaged reference-line error by \((3/2)\bar\delta\). The original majority decoder now has expected old fractional loss at most
\[
        3\big[3/2+9(1+\sqrt{2(m-1)})^2\big]\bar\delta.
\]
The global input requirement for a useful quantum strategy is unchanged. Providing suitable states and measurements on every YES input would be additional computational work. [Sequential reader and old loss guarantee](reading-a-reusable-sat-table-from-three-quantum-clause-responders.md)

Lean 4.19 verified the ordered Gram coefficient identity for every integer number of parties and completions, with only propositional extensionality and quotient soundness. Its use for actual POVMs is the Hilbert-space argument above. Independently, 150 finite vector arrays gave the exact sum-of-squares slack and twelve line couplings respected the partial-sharing bound. The checker evaluated all 2,744 three-qutrit Born probabilities for the seven distinct frame projectors and both outcomes on each party. At 25, 65 and 155 printed clauses the named incidence counts gave the same sharp ratios on both the singlet and determinant strategies. [Formal coefficient identity](../lean/ThreeDeviceVarianceCoefficients.lean) · [Exact determinant-state and printed-layer tests](../experiments/check_sharp_same_question_agreement_on_quantum_clause_devices.py)

~~~sh
python3.13 -B experiments/check_sharp_same_question_agreement_on_quantum_clause_devices.py --lean "$(command -v lean)"
~~~

