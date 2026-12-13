# Protecting a forced prism sign with three tensor indices

Family 947, independent review of [the private affine switch](what-it-costs-to-switch-an-affine-prism-file-in-private.md) at 2a44aef7. The parent gives a fourth-order construction with \(t=B/16\). **Third order suffices at \(t=B/8\)** for the same binary block spaces. Second order can fail even on three ordinary clauses. The improvement uses a restriction to a single forced offset. Under the stronger promise of global decoding distance, a uniform reversible generator also permits a single Walsh extraction of the entire error. This record includes an implementation saturating the noise bound of the relative sign test.

None of these reductions produces the unknown general efficient compiler. With \(\mathsf P=\mathsf{BQP}\) as an external premise, such a uniform bounded-error compiler would give \(\mathsf P=\mathsf{NP}\).

## Information and uniformity

Use binary arithmetic. The fixed public input is \(H\in\mathbb F_2^{r\times B}, y\in\mathbb F_2^B,t\). The promised switch has \(y\notin\mathrm{row}(H)\) and
\[
  d_y=\min\{|v|:Hv=0,\ y\cdot v=1\}>2t .
\]
Here \(|v|\) denotes Hamming weight. A uniform seed \(x\) gives the file \(H^\top x+h y\). The private prefix must answer \(t\) coherent address and XOR-response calls before learning \(h\). The tests below need only the continuation reading all \(B\) bits in order and keeping the caller's previous records. Require error at most \(\epsilon\) in half trace norm on that complete interaction for either choice and each entangled caller. The [history criterion](how-long-a-coherent-prism-can-delay-choosing-its-answer.md) gives existence at this cut. It leaves the cost of the private operation open.

Fix syndrome \(\sigma\). For a small solution \(He=\sigma,\ |e|\le t\) the common sign is \((-1)^{y\cdot e}\). If two such solutions disagree, their difference violates \(d_y>2t\). If \(y=H^\top a\), use \((-1)^{a\cdot\sigma}\) directly. This handles redundant equations as well. Reachability is required for the sign assertion. A claimed small solution must always pass the distance and syndrome checks.

For the algorithm assume explicit, deterministically uniform circuits with polynomial clocks on every string, including off-promise strings. Keep old garbage, purifications of mixed coins and copies of classical outcomes used for later control. Purify the two suffixes **independently**, on fresh padded work spaces. Discarded systems need never interact again in a forward run. This constructs known reversible circuits, including a common initialized prefix. Use the parent's exact controlled and inverse gate convention, or reserve a smaller error for gate synthesis. Unknown state advice, externally supplied irreversible oracles and circuits permitted to loop on invalid promises would require further arguments.

## Recovering one sign

An analysis caller uses a control qubit to select between the idle schedule and the schedule of \(e\), padded with idle calls. An idle response is \(|+\rangle\) and an active response is \(|-\rangle\). Use separate message registers. Undo the address and response preparation after each call, retaining even imperfectly returned registers. The idle schedule is independent of \(e\). Thus at the cut the two arms of the purified joint state are unit vectors \(\phi_0,\phi_e\), with the control untouched. Only the idle arm is needed by the algorithm.

Let \(V_h\) include the entire fresh suffix. On its disclosed bits \(w\) solve \(H^\top x'=w+h y\) by a fixed public rule, and apply \(D_h=(-1)^{\sigma\cdot x'}\) with a fixed default on failure. Then \(U_h=V_h^\dagger D_h V_h\) is an involution. The two suffixes may use different private coordinates. Changing an output purification by arbitrary label-controlled unitaries on its discarded environment cancels in this conjugation.

In the ideal experiment, the product of the branch \(X\) test and the disclosed sign is deterministically \((-1)^{h y\cdot e}\), since \(e\cdot w=\sigma\cdot x+h y\cdot e\). The sign is unchanged by which seed representative is returned. The observable has norm one and acts on caller outputs. The real experiment therefore satisfies
\[
  \Re\langle\phi_e,(-1)^{h y\cdot e} U_h\phi_0\rangle\ \ge\ 1-2\epsilon .
\]
This uses no identification of either implementation purification with an ideal seed. It uses the same counterfactual \(\phi_e\) twice, from the same prefix. For \(0\le\epsilon\le1/2\), the projection of the average of the two signed unit vectors on that common direction is at least \(1-2\epsilon\). In the actual algorithm prepare the idle arm, control the two \(U_h\) on a fresh plus bit and read that bit in the Hadamard basis. The probability of the correct bit, the squared norm of that average, is at least \((1-2\epsilon)^2\). The promised gap is positive for \(\epsilon<(1-1/\sqrt 2)/2\). Allow an inverse-polynomial margin for polynomial-time amplification.

### The threshold for this interference test is attained

Take \(B=3,t=1\), rows \(101,110,011\) and any odd offset. The only nonzero kernel vector is \(111\). In a seed Walsh register accumulate the syndrome of the active call, or zero when idle. At disclosure apply the exact class sign to the history, and for a nonzero syndrome rotate a fresh private flag from \(|0\rangle\) to \(\cos\theta|0\rangle+(-1)^h\sin\theta|1\rangle\), with \(0\le\theta\le\pi/2\). Leave the zero syndrome's flag alone. Invert the seed Walsh transform and supply the file as usual. This is a finite unitary example. The equality threshold uses \(\theta=\pi/4\).

Tracing out the flag attenuates the coherence between zero and nonzero syndromes by \(\cos\theta\), leaving all other blocks intact. It is exactly a mixture of the ideal strategy and one with an additional sign on the whole active subspace at the cut, the latter with probability \((1-\cos\theta)/2\). The mixture bounds the complete transcript error by that probability for every reference and continuation. An equal superposition of idle and a specified active history followed by the \(X\) test with file readout attains it. For a nonzero reachable syndrome, multiplication by the seed character translates the idle Walsh label to that syndrome. Undoing the two flag rotations leaves an angle \(2\theta\) between the corrected vectors. The actual success is \((1+\cos(2\theta))/2=(1-2\epsilon)^2\). At the threshold the test is a fair coin. This limits the specified test. The tiny example is itself easy to solve by reading \(H\).

## Whole-word extraction when all offsets are protected

Assume \(d(\ker H)>2t\), interpreting a trivial kernel as infinite distance. Now a reachable small solution \(e\) is unique. Prepare the uniform superposition of every \(B\)-bit offset \(y\). Run row-space elimination reversibly. On an in-span offset use the direct sign and clean the work. Otherwise reversibly generate the explicit description for that offset. With \(A_y|0\rangle=\phi_{0,y}\) including padded work, apply
\[
             A_y^\dagger U_{0,y} U_{1,y} A_y .
\]
Uncompute the description. The idle vector is common between the two disclosures **within** each offset. It need not agree between offsets. A global phase on any generated preparation or disclosure cancels against its own inverse. The fixed synthesis, control and cleanup circuit must implement these controlled products coherently. A sequence of classical requests to an external generator on measured offsets would not do this. A bounded uniform generator suffices by padding its output and using a reversible evaluator of its polynomial gate list. Any malformed description can be replaced by a valid default before evaluation.

For residual vector \(\psi_y\) the preceding sign test gives
\[
  (-1)^{e\cdot y}\Re\langle0|\psi_y\rangle\ge
  \beta=2(1-2\epsilon)^2-1 .
\]
The clean-work amplitude at \(e\) after the final Walsh transform is \(2^{-B}\sum_y(-1)^{e\cdot y}\langle0|\psi_y\rangle\). Its real part is at least \(\beta\). Thus one run succeeds with probability at least \(\beta^2\) for \(\beta\ge0\), with certainty at zero error. Check the measured address against both \(H\) and \(t\). If there is no small solution, even a syndrome in the linear image cannot cause a false acceptance. At \(\epsilon=1/10\) the bound is \(0.0784\) before repetition. This trades coherent generation for a single Walsh readout, without an overhead of \(B\) separate calls to the sign decoder.

For variable delay the stronger promise admits the [Kudria–Luo, Theorem 6.1](https://arxiv.org/pdf/2611.09497v2#page=23) route via UniqueCircuitSAT at binary radius fraction \(1/2\), with strict distance on both sides. Hashing by pairwise independent affine maps to each length through \(v+1\) for \(v\) input bits isolates a nonempty set with constant probability per sweep. Some length has expected surviving size between \(1/4\) and \(1/2\). Subtract the second factorial moment to get probability at least \(3/16\) of one survivor. Unsatisfiable formulas stay unsatisfiable at every length. This argument retains randomized isolation. In contrast the construction below queries just a protected offset and needs no isolation.

## Three indices for a forced label

Use the binary compatible-label blocks of 2a44aef7. There is a two-label block for each variable and one block of permitted local records per constraint, with conflict on inconsistent shared wires. Different labels of one block also conflict. Use the binary tensor setup of [Kudria–Luo, Sections 5–6](https://arxiv.org/pdf/2611.09497v2#page=19) with the parent's explicit pairwise zeros and equal block sums. For a circuit, include the required output value. An empty block gives immediate failure. Let \(L\) count labels. For each order \(k\), let \(S_k\) consist of symmetric binary tensors zero on any conflicting pair, with equal sums over all blocks when every index but one is fixed. Keep original block equations, including when restricting supports. These are explicit homogeneous equations. In particular every contraction leaves the lower-order constraints on its remaining indices.

For **every** \(T\in S_k\), its sum on a product of \(k\) blocks is independent of the blocks. Replace one factor at a time and use the fiber equality. For one repeated block only constant tuples survive. Thus
\[
               \mu(T)=\sum_{i\in A} T_{i\cdots i}
\]
for every block \(A\), including each of the binary variable blocks. This identity has no division by a factorial. Symmetry is imposed by equality of coordinates, not by averaging in characteristic two.

Let \(M\ne0\) in \(S_2\) have rank one. Binary symmetry forces \(M=aa^\top\). A nonzero row contains at most one selected label per block by the zero rules, and exactly one by comparing its own block sum with each other block. The selected labels cannot conflict. Thus an active row of a rank-one matrix gives an actual extending selection.

Choose the parent encoder \(E\) of length \(Q^2\) with \(Q\) a power of two in \([64L,128L)\). Evaluating a polynomial of degree below \(L\) over \(\mathbb F_Q\) and then applying every binary linear form gives nonzero word weights in \([\delta,U]\), \(U=Q^2/2,\ \delta=63U/64\). A nonzero input has at most \(L-1\) roots and each nonzero value activates half the forms. The encoder is binary linear and has a computable left inverse \(F\). A degree-\(\log_2 Q\) irreducible polynomial can be found here by exhaustive trial division in polynomial time in \(L\).

For independent binary columns \(u,v\), the weights of \(Eu,Ev,E(u+v)\) sum to twice their support union. Thus the first two cover at least \(3\delta/2\) coordinates. In particular a matrix \(M\) of rank at least two gives
\[
                    |E M E^\top|\ge(3/2)\delta^2 ,
\]
since \(EM\) has at least \(3\delta/2\) nonzero rows, and each such row gains weight at least \(\delta\). This two-column estimate is also in [Kudria–Luo, proof of Theorem 6.2](https://arxiv.org/pdf/2611.09497v2#page=24).

**Additional step for one absent label.** Suppose \(i\) belongs to no satisfying selection and \(T\in S_3\) has nonzero matrix slice \(T_i\). Its support lies among labels compatible with \(i\). Rank one there would give a selection extending \(i\), because in the block of \(i\) the only permitted label is \(i\) itself. Hence \(\operatorname{rank}(T_i)\ge2\).

For at least \(3\delta/2\) first encoded coordinates \(a\), the row \((E T_i)_{a,*}\) is nonzero. For each one form the still unencoded matrix
\[
                 M_a=\sum_j E_{aj} T_j \in S_2 .
\]
By symmetry its row \(i\) is exactly \((E T_i)_{a,*}\). Even though \(M_a\) need not be supported on neighbors of \(i\), a rank-one \(M_a\) would now select \(i\) by that row. Hence every one of these matrices has rank at least two. Their full encoded slices are disjoint, giving
\[
 |E^{\otimes3} T|\ \ge\ (9/4)\delta^3
       \ \ge\ (9/4)(63/64)^3 U^3>2 U^3 .
\]
This is where the saved tensor index comes from. The argument in the parent instead fixes one label, obtains a third-order space on its compatible labels with no selection and then recovers that slice inside a fourth-order tensor. There each active encoded slice has rank at least two by the absence of any selection on the restricted support, followed by an extra factor \(\delta\) from disjoint first-mode columns. Both bounds pass strictly. [Lean 4.19](../lean/CubicPrismOffset.lean) at trust zero checks the binary column identity, the union estimate and the final strict integer inequality given the two slice charges. These three declarations use propext and Quot.sound. The tensor and quantum arguments are mathematical proofs.

### The actual offset promise

Set \(B=Q^6,\ t=U^3=B/8\). Eliminate the linear equations, encode a basis of \(S_3\), and put a full parity-check matrix for its image first in \(H\). Append \(\ell=\mu F^{\otimes3}\). Request the syndrome zero except for one on that final row. For the variable's two labels \(i_0,i_1\), take \(y\) to be the row evaluating \(T_{i_1i_1i_1}\) via \(F^{\otimes3}\). Dimensions, including \(O(B^2)\) bits for the checks, are polynomial. All rows are generated without a satisfying assignment.

A real selector \(a\) gives the error \((Ea)^{\otimes3}\) of weight at most \(t\), with the requested syndrome and the selected bit. For \(z\in\ker H\) with \(y\cdot z=1\), the corresponding \(T\) has \(\mu=0\). Both variable diagonal entries are therefore one. If the variable is forced, one of those labels is absent. The cubic estimate gives \(|z|>2t\). In-span offsets use ordinary elimination, including the case that no odd kernel direction exists. If the variable is flexible, two solutions of weight at most \(t\) disagree and the promise fails. Either answer still extends. For an unsatisfiable instance every label is absent, so every nonzero tensor has a nonzero slice at an absent label. No small solution then exists.

Starting from a satisfiable instance, fix variables in succession and recompile on each residual, hardwiring earlier choices. Default any malformed circuit description to a fixed answer within the clock. At every prefix still having an extension, only a forced choice can lose it. For \(v>0\) variables and a sign success advantage \(\gamma>0\) use \(O(\log(4v)/\gamma^2)\) fresh repetitions per variable, making conditional error at most \(1/(4v)\). Summing the probabilities of a first lost extension gives total error at most \(1/4\), and final classical verification of the original assignment never accepts a NO input. The zero-variable case is direct. The deterministic phase reader and exact quantum generator give certainty on all satisfiable inputs. This proves the parent's necessities at the new fraction. Its converse computation of the phase by a polynomial number of satisfiability queries on the written checks also applies here.

For a unique selection, no nonzero kernel tensor can be supported only on that selection. Fiber sums would force a constant value on its full product and hence \(\mu=1\). Thus global distance also holds on unique and empty cases at the new fraction. For multiple selections their small errors already give global distance at most \(2t\). The simultaneous offset argument cannot simply replace the adaptive forced-bit argument.

## Falsification controls

[Exact binary tables, 2cf9a2b7](../experiments/check_protected_offsets_by_full_binary_prism_tensors.py). First impose
\[
           (\neg a\lor b),\qquad(\neg b\lor c),\qquad(\neg c\lor\neg a).
\]
There are three solutions, all with \(a=0\). Use the three two-label variable blocks and the three allowed clause blocks in variable order. A binary matrix can nevertheless have diagonal one on both \(a\) labels, nowhere on \(b,c\), on \(01,11\) at the first clause, nowhere at the second, and on \(00,10\) in \(a,c\) order at the third. Use diagonal matrices on individual blocks. For each two blocks, allowed pairs split into complete rectangles by their common wire, if any. In each rectangle the desired row and column totals agree modulo two by the displayed marginals. Each side has at least one label, so one row and one column suffice to complete the parities. Transpose for the reverse order. This is a symmetric member of \(S_2\) with \(\mu=0\) and the offending bit one. Every row of \(EME^\top\) has weight at most \(U\), across \(2U\) rows, hence the order-two promise fails at \(t=U^2\).

The script checks the original incompatible pairs and all sums, counting the \(Q=1024\) encoder by exact multiplicities. Its actual binary weight is 512,184,156,160 against \(2t=549,755,813,888\). The orders two, three and four have dimensions 14, 4 and 3. At the latter two orders no tensor activates the false diagonal on this system. A flexible variable still gives an actual short difference, of weight 247,612,255,447,810,048 at order three. This counterexample concerns precisely these block spaces.

A separate **compatibility system** tests that the weight estimate is sometimes necessary. Five places must either take distinct colors from four options or all take a common default. A binary block records whether the first place takes the first color. The only true selection uses the default and reports zero. Binary elimination on the four-color subsystem yields a third-order tensor with \(\mu=0\) and a false diagonal. Extend by zero on the default and obtain the two flag coordinates by summing the complementary classes at place one. The code checks the full enlarged tensor on 27 labels independently, including every permutation, conflict and fiber sum. A rank-14 flattening reduces the exact count. Write the rows in a basis of original rows with coefficient matrix \(C\), check the reconstruction on all triples and replace \(E\) by \(EC\) on each index. Count the multiplicity of every resulting linear form. For each pair of forms the third-mode weight is the Walsh count of its ones. All entries are included by multiplicity. At \(Q=2048\), 4,157,440 active first coordinates give total weight 36,735,286,676,226,396,160 against \(2t=18,446,744,073,709,551,616\). Here elimination alone cannot certify that the offset is harmless.

[Entangled transcript checks, eff2816f](../experiments/check_entangled_affine_disclosure_and_walsh_extraction.py). Scramble a nonuniform mixed private record and the seed by a complex unitary, leaving its purification untouched. Use different ancillary rotations at each disclosed seed and on each side. Direct partial traces on 64 full one-query transcripts match the dephasing mixture, including angles zero, \(\arccos(4/5)\), \(\pi/4\) and \(\pi/3\). The latter is beyond the amplification guarantee. The tests compare 696 relative signs with the sharp success formula and 696 in-span cases by elimination. On the repeated-column matrix with rows 1011 and 1100, offset 1000 is protected and 0001 is not. The 16 off-promise checks detect genuine conflicting small representatives. Keeping all residual vectors through Walsh inversion tests 58 reachable small instances, 16 missing syndromes outside the image and six inside the image but too far. All numerical comparisons use tolerance \(10^{-10}\). These small examples build their simulated phases by finite search. They test the transfer and do not supply a polynomial compiler.
