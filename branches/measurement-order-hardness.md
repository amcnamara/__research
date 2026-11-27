# Finding a good order for explicit measurements is gap-SAT-hard

On a bounded-occurrence extension of the guarded signed NAE reduction, it is NP-hard to distinguish the following two cases. The input supplies a finite list of real rational eight-dimensional reflections on a single system, one per variable. Each is balanced (its trace is zero), each test has three distinct sites, and every test has perfect commuting contextual measurements. The initial state is normalized trace.

- On YES some fixed order gives expected failed fraction at most \(g/4\) and returns a perfect classical word with probability at least \(1-g/4\).
- On NO every classical word fails at least \(g/2\) of the tests, for the same positive constant \(g\) from the original reduction.

The matrices and formula are printed uniformly on both outcomes. Even the relative order of all auxiliary measurements may be prescribed. Each old label has two allowed insertion places, and labels assigned to the same place may keep their original index order. Given a permutation, its expected NAE loss is computable in deterministic polynomial time by propagating the two endpoints of each native pair through the intervening ignored-outcome channels. This proves hardness of the promise decision problem and of finding a good permutation on its YES inputs. The statement concerns the **actual loss** of a complete word. The disturbance certificate for the successful permutations remains unproved. [Guarded reduction](contextual-plane-relaxation.md) · [Pair formula and exact decision given an order](local-gram-rank-rounding.md#a-quantum-measurement-order-that-produces-one-genuine-word)

## A finite list of signed observables

Let \(B_i\) be the guarded reduction's four-dimensional observable at site \(i\). There are six fixed square contexts. In each there are at most four joint spectral atoms, so there are at most \(2^4\) distinct sign functions of the context. The source and reference scalars, the nine square variables, and all prefix and NAE auxiliaries are such functions. Their union is a fixed list closed under negation, of size \(K\le96\). Its matrices have dyadic rational entries. The checker enumerates 68 distinct matrices in the union of all six full sign-function lists.

Replace each input observable by \(A_i=Z\otimes B_i\). Each \(A_i\) is balanced. Within a native triple the \(+Z\) block reproduces the old joint signs and the \(-Z\) block complements all three, preserving signed NAE. The matrix \(H=X\otimes I_4\) anticommutes with every member \(F\) of the doubled signed list \(\{Z\otimes B\}\). Print that entire list in a fixed order independent of the SAT instance. The construction will create one place to insert sites for each signed matrix \(F\).

For any proposed classical word \(w\in\{-1,+1\}^n\), associate site \(i\) to the place indexed by \(F=w_iA_i\). If all sites assigned to that place are measured consecutively, their outcomes \(x_i\) have identical *corrected* sign \(w_ix_i\). Indeed, after relabeling outcomes all these measurements have the same two projectors. Choosing the place for each site can encode an arbitrary word. The instruments themselves are unchanged.

## Passing one common random sign through the list

For each \(F\), use the rational path
\[
 C_F(t)=\frac{1-t^2}{1+t^2}F+\frac{2t}{1+t^2}H,\qquad 0\le t\le1.
\]
Anticommutation makes every point a balanced reflection. Start with \(H\). For each \(F\) in turn, descend from \(t=1\) to \(0\) in steps of \(1/L\) and then ascend back to \(1\), measuring each new point. This uses \(T=1+2KL\) auxiliary measurements. Insert all old sites assigned to \(F\) just after measuring \(C_F(0)=F\).

For consecutive true path points at parameters \(t,s\), the tracial probability of sign disagreement is exactly
\[
 \frac{1-\tau(C_F(t)C_F(s))}{2}
 =\frac{(t-s)^2}{(1+t^2)(1+s^2)}\le L^{-2}.
\]
The unconditional input to the first measurement in any such adjacent pair is normalized trace because the preceding ignored measurements are unital. The inserted old sites repeat the same projectors after sign correction and cause zero discrepancy. Equivalently one may include all repeated sites in the adjacent-pair union bound. There are only \(2KL\) changing steps. Couple the core word to the sign of the first \(H\) measurement times \(w\). The first sign is fair, and with probability at least \(1-2K/L\) every transition agrees. Thus the core law lies within \(2K/L\) in total variation of the uniform distribution on \(w,-w\). This holds for *every* desired word with an order depending on that word.

To score every auxiliary label, print three distinct private copies \(c,u,v\) of its reflection \(C\) and add one signed test \(\operatorname{NAE}(c,u,-v)\). Measure the three copies consecutively at that position. Their equal outcomes make this test pass surely. This preserves balanced observables even for the auxiliary tests. For other orders only the nonnegativity of their failure count is needed.

Choose a fixed integer \(L\ge8K/g\). If the \(N\ge1\) core tests are fewer than \(T\), take \(\lceil T/N\rceil\) vertex-disjoint copies before adding the auxiliary tests. The old-test total \(N_0\) is then at least \(T\). All copies can use the same signed places and the same auxiliary path, so the total number of tests is \(N_0+T\). The new occurrence bound is the maximum of the old bound and one. The output size is linear up to constants depending on the fixed reduction. On YES use a satisfying \(w\) on all copies. On NO the core alone incurs at least \(gN_0\ge(g/2)(N_0+T)\) failures in every word. This gives the claimed constant gap. Applying a deterministic polynomial-time YES order finder on the entire image and evaluating its answer would give \(\mathrm P=\mathrm{NP}\) unconditionally. The successful orders here are witness-dependent.

## Perfect success with a shorter list of auxiliary measurements

If constant probability of perfect success suffices, take just a fresh \(H\) followed by \(F\) at each of the \(K\) places. Insert the old sites assigned to \(F\) immediately after it. Score all \(2K\) auxiliary measurements in private triples as above. Ignoring an \(H\) outcome sends \(F\) to \((F+HFH)/2=0\) in the Heisenberg picture. Given any earlier place outcomes, the next \(F\) sign is therefore exactly fair. Repeated copies of \(H\) with ignored outcomes implement the same dephasing map. The \(K\) place signs are independent fair bits, and they all coincide with probability \(2^{1-K}\). On this event the core word is \(w\) or \(-w\), and all private tests pass. The same disjoint-copy padding preserves the \(g/2\) NO lower bound. This version gives a uniform constant for perfect success, with no assertion that its mean is below \(g/2\).

## Six dimensions and the role of the auxiliary measurements

The same construction works in dimension six over \(\mathbb Q(\sqrt 2)\). Start with the guarded qutrit reduction built from the 33 Peres rays. Each of its 88 fixed guard contexts has at most three joint atoms. Consequently their at most \(88\cdot2^3\) sign functions contain all source, prefix, NAE and reference matrices, and the list is closed under negation. Use \(F=Z\otimes B\) and \(H=X\otimes I_3\); the preceding identities and gap accounting apply with the qutrit reduction's value of \(g\). Exact word-loss evaluation at a supplied order takes polynomial bit time in this fixed quadratic number field. Perfect balanced two-qubit contexts, in contrast, force a globally consistent signed edge in each triple. Measuring each class of identical projectors together makes those edges hold surely. Thus six is the smallest dimension of a fully balanced perfect-context system that admits this order optimization gap. [Qutrit reduction and low-dimensional rounding](low-dimensional-measurement-rounding.md)

On the original guarded representation, merely doubling the dimension preserves a specific obstruction. Every old source and reference label is \(Z\otimes I\), commuting with every other \(Z\otimes B_i\). Their sequential outcomes all agree in every order, so the positive-clause padding still defeats every order there. The added hub mixes the two sectors. Finding a successful order on the extension is hard even after the matrices and the auxiliary measurement positions have been specified. The original uniform quantum constructor remains open. [Padded source obstruction](local-gram-rank-rounding.md) · [Exact matrix and outcome controls](../experiments/measurement_order_hardness.py)
