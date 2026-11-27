# Mixed-unitary Schur channels on the masked SAT image

Fix a proper three-literal gap-SAT source with perfect completeness and NO loss at least $\gamma m$, and fix a torus side $k\ge4$. On its printed $N$-label masked distance table set $C_{ij}=1-2d_{ij}$. The Schur channel $\Phi_C(E_{ij})=C_{ij}E_{ij}$ is rational, unital and trace preserving. Complete positivity follows from the Gram representation below. At fixed $k,\gamma$, this polynomial-time map gives a many-one gap reduction with the following properties. [Masked source, labels and decoder](masked-clause-cut-laws.md)

* On YES, $C$ is an average of sign outer products. Each satisfying word supplies its own exact ensemble, so $\Phi_C$ is a mixture of diagonal sign conjugations.
* On NO, $C$ has constant entrywise distance from the convex hull of real planar unit-vector Gram matrices. The channel has constant diamond distance from every mixture of arbitrary unitaries. A single explicit randomized one-use experiment with a four-dimensional reference accepts $\Phi_C$ perfectly and rejects every such mixture with constant probability.
* On both, $C$ has an explicit polynomial-size average of real Gram matrices of rank at most four. Tensoring $\Phi_C$ with the completely depolarizing qubit channel gives an explicit polynomial-size mixture of unitaries on both classes.

## The planar bound on this table

A native disjoint Boolean sum $a+b=c$ has the sign row $v=e_a+e_b-e_c-e_O$, with $+1$ denoting bit zero after orienting at $O$. Its target obeys $v^TCv=0$. Indeed, at its host the two summands represent disjoint tuple events, their union represents the output, and the local joint signs obey the row on every atom. All their pair moments agree with the printed entries, including the common labels and the zero-distance quotient. The two marks have $C_{OI}=-1$. Each raw clause has two tori with $2k^2$ stars in total. Each star has at most eight sums of lists of at most 64 tuple events, hence at most 512 binary gates. Write $G=1024k^2$. A decoded raw failure requires coincident rounded marks or at least one failed gate among these $G$ slots, since passing the local sums selects consistent legal atoms and their vertex charges sum to the two required products. This implication is pointwise.

Write $D_{ij}=\mathbb E\operatorname{Re}(z_i\overline z_j)$ for an arbitrary ensemble of unit phases. This parameterizes the convex hull of the real planar Gram matrices. Suppose $\max_{ij}|D_{ij}-C_{ij}|\le\epsilon$. For each gate, the squared distance between the two phase midpoints has mean $v^TDv/4\le4\epsilon$ by $\|v\|_1\le4$. Round all labels along the same random oriented diameter, orient at the rounded mark $O$, and read raw wire parities. For midpoint separation $h$, the probability that the two rounded sign sums differ is at most $4\sqrt h$. Jensen's inequality gives failure probability at most $4(4\epsilon)^{1/4}$ per gate. For the marks, comparing $z_O$ with $-z_I$ gives coincidence probability at most $\mathbb E|z_O+z_I|/2\le\sqrt{\epsilon/2}$, using angle divided by $\pi$ at most half the chord. Thus the rounded word has expected fraction of failed raw clauses at most
$$
4G(4\epsilon)^{1/4}+\sqrt{\epsilon/2}.
$$
In particular on NO, $\epsilon>(\gamma/(16G))^4$ since substituting that value makes the bound strictly smaller than $\gamma$. Symmetrizing an ensemble under complex conjugation exactly recovers its real table as a complex phase outer-product mixture. [Planar midpoint rounding lemma and proof](pure-states-in-clause-subspaces.md#what-one-angular-rounding-of-a-pure-state-preserves)

## Removing off-diagonal unitary amplitudes

Use the diamond norm without a factor of one half. If $\Psi=\mathbb E\operatorname{Ad}_U$ is at diamond distance $\delta$ from $\Phi_C$, put $y_i=U_{ii}$ and $z_i=y_i/|y_i|$, taking $z_i=1$ at zero. Testing input $E_{ii}$ and measuring the complement of $i$ gives $1-\mathbb E|y_i|^2\le\delta/2$. Compressing the output on $E_{ij}$ to entry $ij$ gives $|\mathbb E y_i\overline y_j-C_{ij}|\le\delta$ since $\|E_{ij}\|_1=1$. Finally $|z_i-y_i|=1-|y_i|\le1-|y_i|^2$. Telescoping the two factors yields
$$
\max_{ij}|\mathbb E z_i\overline z_j-C_{ij}|\le 2\delta.
$$
At zero error this also proves the toroidal criterion. Conversely a phase ensemble directly supplies diagonal unitary conjugations. The mixture criterion for Schur channels and the general Turing hardness of mixed-unitary detection are established results. Here the reduction uses the full rational table on a specified SAT image, with a fixed NO gap in diamond norm and an explicit depolarizing-qubit realization. [Girard et al., Proposition 12](https://arxiv.org/abs/2003.14405) · [Lee and Watrous](https://arxiv.org/abs/1902.03164)

## A four-dimensional reference and one channel use

Choose with equal probability the mark row $e_O+e_I$ or a gate, the latter sampled by choosing a uniform raw clause and then a uniform slot out of $G$. Pad missing slots by $e_O+e_O-e_O-e_O$. For the selected row list its $l=2$ or $4$ labels $i_s$ with signs $b_s$. Prepare $l^{-1/2}\sum_s|s,i_s\rangle$ and apply the tested channel to the label register. Reject on the orthogonal complement of the aligned span of the $|s,i_s\rangle$, or on the unit vector $l^{-1/2}\sum_s b_s|s,i_s\rangle$ in that span. Orthogonal slot indices make the experiment valid for repeated labels. Basis preparations and these projectors have polynomial-size implementations. The Schur channel has zero leakage and rejection $b^T C_{\rm slots} b/l^2=0$. A sign diagonal from a full satisfying encoding also passes every row.

For a single arbitrary unitary the probability of rejection on the row is exactly
$$
r=\frac1l\sum_s(1-|y_{i_s}|^2)+\left|\frac1l\sum_s b_s y_{i_s}\right|^2.
$$
Cauchy–Schwarz and $|z_i-y_i|^2\le1-|y_i|^2$ imply $|\sum_s b_s z_{i_s}/l|^2\le2r$. Denote average rejection over the whole experiment by $e$. The mark coincidence probability after rounding is at most $2\sqrt e$. On the gate half, the mean squared midpoint discrepancy is at most $16e$, since half the four-term row is twice its normalized sum. Apply the planar bound and sum per clause. The expected raw loss is at most $2\sqrt e+8G e^{1/4}$. On NO this forces $e>(\gamma/(16G))^4$. Rejection is linear in the channel, so the same bound holds for every mixture. The tester gives diamond distance at least $2(\gamma/(16G))^4$ by the operational trace-norm bound. Its classical choice of native row can be made before preparing the reference.

The experiment accepts the printed target on every instance. To extract a word from phases one needs a sampled, reusable list of phases, or an implementation that returns their values on polynomially many labels in the same sampled branch, up to a common phase. A full list at sufficiently small polynomial coordinate error also suffices by the midpoint bound with slack. The averaged target and the experiment alone furnish no such branch access. A uniform BQP decision algorithm distinguishing these channel promises would put SAT in BQP. Such an algorithm is open.

## The depolarizing qubit on every input

Fix the all-zero old word, choose intermediate bits, and use the compressed tracial construction. In each classical seed block the two-qubit star observables are real symmetric, including $Y\otimes Y$. Every tuple projector and sum of tuple projectors is real symmetric by within-star commutation. For each label let $S_i=I_4-2P_i$ be its real orthogonal reflection, with $P_O=0$ and $P_I=I_4$. The normalized-trace pair law gives $C_{ij}=\mathbb E_{\rm seed}\operatorname{tr}(S_i S_j)/4$. Independently choose a uniform standard basis vector $u$ in $\mathbb R^4$. Then $q_i=S_i u$ are unit vectors and $\mathbb E(q_i\cdot q_j)=C_{ij}$. The $O(N^4)$ compressed seeds and four basis columns are explicit even on a gap-NO instance. Every gate holds as an operator identity in each block by additivity of its disjoint projectors. The rank bound applies to each summand of the Gram ensemble. [Two-qubit model and exact star moments](masked-torus-holonomies.md) · [Polynomial seed enumeration](short-masked-cut-encodings.md)

For a real unit vector $q=(a,b,c,d)$ set
$$
U(q)=\begin{pmatrix}a+ib&c+id\\-c+id&a-ib\end{pmatrix}.
$$
This is unitary and $\operatorname{tr}(U(q)U(r)^*)/2=q\cdot r$. In a fixed seed and column, apply the unitary controlled on label $i$ with target $U(q_i)$. Apply independent uniform qubit Pauli conjugations before and after this controlled unitary. On block $E_{ij}\otimes X$ the first average replaces $X$ by $\operatorname{tr}(X)I_2/2$. The second replaces the resulting target factor by $(q_i\cdot q_j)\operatorname{tr}(X)I_2/2$. Averaging the explicit seeds gives exactly $\Phi_C\otimes\mathcal D_2$, with $\mathcal D_2(X)=\operatorname{tr}(X)I_2/2$. This is a finite polynomial-size mixed-unitary decomposition on every input. On the fixed-gap NO image one completely depolarizing qubit thus suffices despite the constant gap for the original system. The general tensor-product characterization via unitary trace correlations is due to earlier work. [Harris, Levene, Paulsen, Plosker and Rahaman](https://arxiv.org/abs/1807.06491)

The [finite control](../experiments/masked_schur_channels.py) builds the projectors on the odd side-four routed torus, compares reflection-column correlations to the Pauli trace, checks quaternion unitaries and the before/after twirl on matrix units, and exercises the one-use row formula with repeated labels and zero diagonal entries. On the side-four block it checked 384 disjoint additions, 2,209 ordered trace pairs and 2,304 twirled matrix units across 24 distinct unit vectors. All 816 one-use tester controls passed with exact dyadic calculations. Reproduce with `python3 experiments/masked_schur_channels.py`.
