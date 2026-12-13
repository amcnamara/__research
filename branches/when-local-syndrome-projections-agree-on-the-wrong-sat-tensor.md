# When local syndrome projections agree on the wrong SAT tensor

**Exact projected slices can agree in every comparison and still force rejection on a unique satisfying assignment.** This happens for proper 3-CNF inputs of the regular private-file reduction, outside the linear row-space shortcut. The failure persists for every choice of initial linear representative. The opposite proposal of finding even a \(7/5\)-approximate closest word in one specified projected slice would already give ordinary SAT search.

These conclusions concern two different local operations. Neither is required of an arbitrary private circuit. The marked bit on the examples can be read directly from their signed construction.

## The actual positions and the decision at each one

Use the [cubic SAT space](protecting-a-forced-prism-sign-with-three-tensor-indices.md), 07c55192, with the [regular compiler](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md) at \(t=N/8\). There are two labels per input variable and seven satisfying local records per proper ternary clause, as in [gate_space](../experiments/check_protected_offsets_by_full_binary_prism_tensors.py). An inconsistent pair has zero weight. Each slot of the symmetric binary table \(T\) has the same sum on every label block when the other two are fixed. Write \(S_3\) for this linear space, \(\mu\) for the total on a product of three blocks, \(K=\ker(\mu|_{S_3})\). In a repeated block only the diagonal survives. A true selection \(a\) has \(a^{\otimes3}\in S_3\) and \(\mu=1\).

Take the original encoder \(E\) on \(L\) labels at the least power of four \(Q\ge64L\). Its \(n=Q^2\) positions are evaluations of the binary coefficient polynomial followed by a binary linear functional on the field value. Let \(d=63/128\). Every nonzero relative weight is in \([d,1/2]\). The dense code length is \(B=n^3\). Denote a raw contraction by \(\pi_x T=\sum_i x_i T_i\), for a row \(x\) of \(E\).

Request the ordinary SAT syndrome, zero on the homogeneous checks and one on the block total, copied at both cores and zero elsewhere. Assume a normalized \(R\in S_3\), meaning \(\mu(R)=1\). Its existence and an example can be found by elimination. Every solution of the regular equations projects to such a tensor. The ternary chains repeat that same dense word \(E^{\otimes3}R\) at **every** layer, since every chain, tie and tap equation has right hand side zero and omitted coordinates vanish. This holds even when the representative chosen by elimination is heavy. If a solution \(a\) of the formula exists the syndrome is reached, by lifting \(a^{\otimes3}\).

Apply the [two-level decoder](reading-inner-product-from-one-protected-regular-syndrome-bit.md) with the actual kernel \(K\) replacing its diagonal-zero kernel. Grant exact local decoding in the full projected space \(\pi_x K\), even if the sufficient rank assumptions of the original algorithm fail. Compare the received matrix \(E(\pi_x R) E^\top\) to \(EME^\top\) for \(M\in\pi_x K\), accepting inside relative distance \(37/200\). Then compare transposed rows between reported matrices. At the final step fit a kernel tensor to **all** the surviving reports before trying the subtraction, lifting and full weight check. No dropping selected agreeing reports or additional information from an out-of-radius solution is allowed in this specified method.

Every nonzero matrix difference, even rank one, costs at least \(d^2>37/200\) by two applications of the scalar distance. Therefore a position either returns **exactly its received matrix** or erases. The accepted positions are precisely
\[
        G=\{x\text{ a row of }E:\ \exists\, T\in S_3,\quad
                     \mu(T)=1,\quad \pi_x T=0\}.                         \tag{1}
\]
Indeed \(T=R+U\) for some \(U\in K\). Membership is an ordinary polynomial-time linear test at each position and is independent of \(R\). All returned matrices come from one symmetric tensor, so every transposed-row check passes. A support threshold up to the number of survivors changes nothing.

## Complete criterion on satisfiable formulas

If \(a\) is a true selection, every row with \(x\cdot a=0\) lies in \(G\). These rows span the entire hyperplane \(a^\perp\). For \(v\notin\{0,a\}\) the number of rows with \(x\cdot a=0,\ x\cdot v=1\) is
\[
             (|Ev|+|E(v+a)|-|Ea|)/2\ \ge\ (d-1/4)n>0 .
\]
There are at least \(n/2\) reports, more than the decoder's required \(0.28n\).

* If the span has dimension \(L-1\), its unique nonzero normal is the selection \(a\). The kernel fit is \(R+a^{\otimes3}\). In fact any normalized difference vanishing on the hyperplane equals \(a^{\otimes3}\). Its first-mode columns must be multiples of \(a\), and symmetry forces the same in all modes. The dense residual costs \(|Ea|^3\le B/8\), so the full minimization recovers the marked bit.
* If the span has dimension \(L\), linearity in \(x\) forces any interpolant to equal \(R\), contradicting its required zero total. Every layer fails. This includes any input with two different selections, since their distinct hyperplanes span all coordinates. A single extra position with \(x\cdot a=1\) has the same effect on a unique solution.

Thus a polynomial alternative on the first class simply computes (1), takes the normal and verifies the resulting ordinary SAT word. On unsatisfiable inputs verification cannot accept. The criterion also explains why lists, repeated anchors or a better pairwise filter alone cannot fix full rank. Even an oracle performing exact local projections at all \(Q^2\) addresses has already given all the allowed answers.

## A proper input with one genuine selection

The [earlier fourth-order example](what-it-costs-to-switch-an-affine-prism-file-in-private.md#two-finite-tests-of-the-tensor-premise) at 2a44aef7 gives the reusable local parity construction on five vertices with two actual solutions. At a broader level [Buss, Grigoriev, Impagliazzo and Pitassi, Theorem 15](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/lineargaps/journalfinal.pdf) treat different characteristics in polynomial calculus. We need only elementary counting on four vertices. The extra conditions here are an ordinary 3-CNF with a unique assignment, a false contraction at an actual encoder row and the effect on every choice of representative.

Order the first variable \(b\) with its zero label first. Mark the value-one label of a different variable \(y\), and choose \(\eta\in\{0,1\}\). Force three bits \(f,g,h\) to zero by the seven proper clauses excluding the other corners. Use \(f\) to pad binary clauses. Require \(b=0\Rightarrow y=\eta\).

Orient the edges of \(K_4\) from smaller to larger endpoints. Use three Boolean indicators per edge, exactly one true, to specify \(z_e\in\mathbb F_3\). Impose \(b=0\Rightarrow z_e=0\). Add a seventh one-hot symbol \(z'\) equal to \(z_{01}-b\). The two conditional implications per symbol value have literals on \(b\), a source indicator and a target indicator. At each vertex forbid the eighteen triples whose signed sum is nonzero, with positive sign on outgoing edges. Use \(z'\) in place of \(z_{01}\) only at vertex zero. Every test uses three distinct Boolean names. The [constructor](../experiments/normalized_cubic_slices_on_a_signed_three_sat_input.py) duplicates the first forced clause if necessary for an odd number of blocks.

Summation over the vertices forces \(b=0\). All named bits are then fixed and this assignment satisfies the formula. The base example has 26 variables, 121 clauses, 147 blocks and 899 labels.

Now set \(b=1\) locally with either value of \(y\). Each vertex has nine possible assignments to its incident symbols with signed sum one at vertex zero and zero elsewhere, using the original edge symbols. The shifted symbol is computed at zero. At any one, two or three touched vertices choose local records agreeing on all shared edge symbols. Adding one new vertex after \(j\le2\) touched vertices gives exactly \(3^{2-j}\) extensions. There is no assignment on all four vertices.

Assign each variable or clause block to a vertex where its local record can be read. An edge variable can use either endpoint. All wiring of the shifted symbol is at zero. Constants and the choices of \(b,y\) are common. Define a tensor entry on any three labels by counting modulo two the compatible records at their distinct assigned vertices that give those labels. It is symmetric, and conflicting pairs have no extension. Summing the third label over a block either reads one definite label at an existing vertex or sums an odd number of extensions. This is exactly the parity on the first two labels independent of the chosen block. Thus the tensor lies in \(S_3\) and has total one. No summation over four vertices occurs.

Both false tensors vanish on the first label. The first coefficient functional at field point zero is exactly \(x={\bf e}_0\), so this position belongs to \(G\). Yet \(a_0=1\). The criterion proves failure. The false tensors have opposite diagonals at the marked label. Their sum supplies an odd kernel word, excluding elimination of the marked bit by row space. For the unique true answer the [absent-label estimate](protecting-a-forced-prism-sign-with-three-tensor-indices.md#three-indices-for-a-forced-label) protects the marked bit, and [regular lifting](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md#recovering-the-entire-one-eighth-delay) preserves the \(N/8\) promise. The displayed construction has an easy direct solver by the summed charges. The failure belongs to the stated reconstruction procedure.

### Growing ambiguity

Given any proper 3-CNF \(F\) on fresh input bits, include a new variable \(q_i=b\lor a_i\) per clause \(a_i\lor c_i\lor d_i\) and impose \(q_i\lor c_i\lor d_i\). Here \(a_i,c_i,d_i\) are literals. Encode the gate by its three ordinary clauses with binary padding. Use variables that actually occur. The real choices are exactly the solutions of \(F\) with the determined auxiliary values. At \(b=1\) the new variables \(q_i\) are all one and the old input bits may have any fixed values, so both local false tensors persist. Assign these new blocks to vertex zero. Their normalized diagonal images on the old inputs cover the full Boolean cube. Enumeration of all diagonal cosets is exponential in the number of old inputs. One may force a unique actual word with seven clauses on the first triple excluding every nonzero pattern, then clauses \(x_i\lor x_1\lor x_2\) for each remaining bit. This gives the full-rank failure on a growing, linearly sized family with both possible forced signs.

## What granting a nearest projected solution would buy

Take the encoder row \(x={\bf 1}\) given by the first binary coefficient at field point one. Let \(R\) be any normalized representative. Consider finding \(V\in\pi_x K\) minimizing
\[
                  \left| E(\pi_x R+V)E^\top \right|.                    \tag{2}
\]
On the switched family the number of blocks is odd. For any \(T\in S_3\) of total one, \(\pi_{\bf 1}T\) is the sum of that many equal block contractions. It belongs to the symmetric two-index space with total one. The whole affine set \(\pi_x R+\pi_x K\) therefore consists of nonzero matrices in that space.

A rank-one member has form \(aa^\top\) and its support gives an actual selection. Indeed the conflict zeros allow at most one active coordinate per block. The diagonal sum in each block is one, so there is exactly one. Pairwise compatibility recovers every original input bit. Conversely any true selection gives this matrix in the coset by contracting \(a^{\otimes3}\). It costs \(|Ea|^2\le n^2/4\). A member of rank at least two costs at least
\[
                  \frac32 d^2 n^2>\frac75\frac{n^2}{4}.               \tag{3}
\]
The inequality is the two-column union bound on active encoded rows and the scalar lower bound on each. These facts give two different transfers.

1. **Value with no reachability promise.** Both YES and NO give a normalized \(R\) by the explicit local construction, and a valid protected matrix and offset. On NO every label is absent, so the strict cubic distance bound still holds. Distinguishing cost at most \(n^2/4\) from cost at least \((3/2)d^2 n^2\) in (2) decides ordinary SAT by a deterministic polynomial reduction. A candidate with cost at most \(n^2/4\) can be verified by exhibiting its kernel preimage. The canonical syndrome on NO is **not reached**. This last distinction is essential for a value claim.
2. **Solution on reached inputs.** An explicit solution to (2) within minimization factor \(7/5\) on reached YES instances gives the original satisfying assignment by (3). A polynomial-clock solver can be run also on the normalized NO instances with arbitrary output there. Verify its answer and the original formula. Thus such a uniform deterministic or bounded-error quantum solver would give respectively SAT in P or SAT in BQP. Requiring the answer only when the syndrome is reached is enough for this **search** implication. It gives no yes/no distinction from the threshold alone on reached inputs.

These are polynomial statements in the written inputs. There are \(O(L^3)\) raw tensor variables and polynomially many explicit constraints. Contracting a basis and solving for \(R\) require only elimination. Even writing the dense code and (2) literally, with the chosen order of all variables, costs polynomial time since \(Q<256L\) and \(N=O(Q^{12})\). Conversely the unrestricted nearest-word relation can be solved with polynomially many ordinary SAT calls by asking for a bounded weight, finding the least such weight and fixing the preimage bits at that weight. A quantum SAT decision procedure suffices after ordinary error reduction. This does not give such a decision procedure.

In particular, the extra nearest-word operation could find an unknown satisfying input even though simply returning \(\eta\) is already correct for the requested marked sign on every **reached canonical** instance of this construction. The [independent transposed-list filter](filtering-transposed-syndrome-lists-when-most-layers-are-wrong.md) at 2fe6ba37 compares guesses on the returned lists. Here every survivor is compatible with every other survivor, so requiring agreement on any fraction through \(1/2\) leaves all of them. The open task on unrestricted protected matrices is to obtain the needed phase without paying for an unneeded closest assignment.

## Reproduction

[Constructor and binary moments](../experiments/normalized_cubic_slices_on_a_signed_three_sat_input.py) and [checker](../experiments/check_projections_of_unique_three_sat_syndromes.py), signed 88a469fd. Run the checker under Python 3 from a clean source archive. Shared computations group labels with the same nine-state predicate and owner. They count all labelled entries with multiplicities, including repeated labels. The full \(Q^6\) file for the 899-label example is not materialized.

* Both orientations of the 26-variable formula passed all \(4\cdot3^6\) tests of the remaining mode, marker and edge choices after the forced local variables. For each false-sector tag on each orientation the 899 labels gave 146 support masks. All 808,201 pair fibers were checked, 243,747 had nonzero extensions and there were 46,237,517 nonzero labelled triples. The all-label contraction had rank 21. With \(Q=65536\), the first 128 field points already yielded an annihilating span of rank 898, and the first form at zero raised this to 899. The actual selection polynomial was coprime to \(X^Q-X\) in both cases. Its matrix and cube costs were exactly \(2^{62}\) and \(2^{93}\).
* For three smaller proper formulas forbidding all but one, two and three assignments on a single scope, elimination gave dimensions two, three and four. In addition to the respective selection cubes there is a tensor on the three variable blocks alone, one on every triple using all three blocks. Its diagonal is zero. Keeping this extra direction, the checker compressed all 16,777,216 encoder positions by evaluating their restrictions to the true selections and the three variable-block indicators. It compared all 14 normalized initial tensors, every projected competitor, the interpolation test and the \(7/5\)-approximate choices. The unique case succeeds and the two multiple-solution cases fail interpolation.
* The growing ambiguity control checked all 512 inputs at nine original bits for each sign. The false-sector input vectors gave nine independent diagonal differences. An unsatisfiable switched instance with all eight forbidden triples on three inputs retained both normalized tensors on 1,138 labels. Each had 74,807,387 nonzero labelled entries and all-label contraction of rank 21.

These are exact finite checks. The all-representative assertion at large \(Q\), the radius bounds and the ordinary SAT transfers follow from the argument above.
