# One common cost angle suffices for the microscopic cover witness

The perfect-word circuit on the ordinary double covers can use a single angle \(\gamma\) on **every** printed row in each cost layer. Its cost operation is exactly \(\exp(i\gamma V_{\rm printed})\) in both the bare and decorated printers. Products of one-qubit gates between cost layers are addressed by base site and role, identically on both sheets. At fixed source degree \(D=3072\), the circuit still uses \(O(\log n)\) cost layers and polynomial compilation time. It requires the signed base, its projection, and the two designated non-tree ports, and prepares a zero-loss full word on every YES cover under arbitrary private sheet renaming. [Routing tree and microscopic extension](a-native-logarithmic-depth-witness-on-ordinary-double-covers.md) · [Logarithmic lower bound for circuits of the actual printer](the-coherent-retained-spin-in-native-junction-phase-circuits.md)

A four-pulse construction specific to the printed paths brings the full depth bound to $72H+18$, independent of maximum source occurrence. It permits simultaneous copies with a common source. [Four-pulse construction](four-uniform-cost-pulses-per-cover-routing-interaction.md)

## Selecting the root pair with a uniform cost

Choose the first variable \(w\) of one base clause. Let \(M>0\) count *all* base clauses with \(w\) first, \(b\) the number with \(\neg w\) first, and \(c\) the number whose first literal is negative on another variable. Only the two copies of \(w\) and the anchor start in \(|+\rangle\); all other source bits start at zero. In each clause set all three path vertices to a common bit \(t\), equal to one precisely when the first literal is \(\neg w\). Put the right bits and helpers at one, optional triangle spins at \(1-t\), and the closing pads at zero. On the entire active subspace the printed block loss is
\[
               1-(a\mathbin\oplus t)\,{\rm truth}(\ell_1).
\]
The total loss, with root bits \(x_0,x_1\), is exactly
\[
       2(m-b)+2(b-c)a+b(x_0+x_1)-M a(x_0+x_1)
\]
for \(m\) base clauses. Indeed a root-negative block contributes \(a+x-ax\), a root-positive block \(1-ax\), and a negative first literal on a fixed other variable contributes \(1-a\). Every first-port incidence is a bijection of the sheets. Thus the uniform angle \(\pi/M\), followed by known one-site diagonal corrections at the anchor and both roots, implements controlled \(Z_{w,0}Z_{w,1}\) up to a scalar phase. Equal numbers of positive and negative first occurrences are allowed. Two such pulses, the anchor rotation and the equal root rotations of the addressed construction prepare the odd Bell pair. Clear the other initial pins and set the anchor to zero. [Root amplitudes](a-native-logarithmic-depth-witness-on-ordinary-double-covers.md#creating-a-root-orientation-without-choosing-a-sheet)

## Which Pauli terms the full printer supplies

During routing pin the anchor, all right bits, optional triangle bits and pads to zero. The source bits \(x\), the three path qubits per clause, and the helper bits \(z_i\) are active. Store temporary source copies in the helpers. For the port with source literal sign \(\epsilon=+1\) for a positive literal and \(-1\) for a negative one, write \(Z_x,Z_i,Z_p,Z_z\) for Pauli \(Z\) at the source, current vertex, previous vertex and helper. At the first port use \(Z_p=I\). With \(d=0\) bare or \(1\) decorated, its contribution to **four times** the actual pinned loss is
\[
 (I-Z_p Z_i)(3I+\epsilon Z_x)
 +(I+\epsilon Z_x)(I+Z_z)
 +d(I+Z_p)(I+Z_i).
\]
The closing rows add \(2(I+Z_3)\) per source clause. These identities follow by substituting the pins directly into the endpoint rows, helper clause, NAE triangle, and the two closing pairs.

In the resulting polynomial \(4V=\sum_J w_J Z_J\), the pair \(Z_xZ_z\) has coefficient \(\epsilon\). At the first port \(Z_xZ_1\) has coefficient \(-\epsilon\). At either later port \(P=Z_pZ_i\) has coefficient \(d-3\) and \(T=Z_pZ_iZ_x\) has coefficient \(-\epsilon\). These private vertex and helper names identify the terms uniquely. Every support has size at most three. At most \(b_*=\max(2D+1,5)\) distinct nonconstant terms meet any active base qubit: each source occurrence supplies at most two terms involving other names, a helper meets at most two terms, and a path vertex has one unary and at most two terms from each neighboring packet.

## Exact selection of simultaneous interactions

Select any family of disjoint base pairs or triples that occur with the same nonzero \(|w_J|\). Attach a formal vector to each active site. For a selected \(k\)-set give its first \(k-1\) sites separate new basis vectors and its last site their binary sum. Give every unselected site a private basis vector. A support of size at most three has formal sum zero exactly when it is empty or one of the selected supports. In fact the only relations are unions of whole selected sets, and two such sets use at least four sites.

Map each formal basis vector to a label in a binary group of size \(U=2^{\lceil\log_2(2b_*+1)\rceil}\). For each unwanted nonconstant term require that its resulting sum be nonzero. Choose basis images in order. When the last basis image in a constraint is chosen, that constraint forbids one group element. A basis vector occurs at at most two physical sites, so at most \(2b_*\) term constraints involve it. A legal choice always exists and can be made deterministically. Denote the resulting site labels by \(\lambda_v\). The implemented compiler uses the smaller power of two allowed by the actual number of distinct forbidden values to check at each step.

For every group element \(g\), conjugate a common cost pulse by the product of \(X_v\) on sites with \(g\cdot\lambda_v=1\). Use the same labels in both fibers. Over the full group, character orthogonality cancels all unwanted terms. The conjugated Hamiltonians are diagonal, so their exponentials multiply **exactly**. An additional \(X\) conjugation at one site of each negatively weighted selected support aligns its sign. A uniform angle \(4\theta/(U|w_J|)\) per pulse then implements \(\exp(i\theta\sum_{\rm selected} Z_J)\), up to the scalar from the constant coefficient. On a lift this sum contains both actual lifted terms for each selected base term. Each has the projected names of that term, including the incidence specified by the printed row. The procedure acts on arbitrary states of the active qubits, including a helper storing a source bit. Hadamard-sign toggling for pair couplings has a precedent in selective recoupling; the disjoint cubic constraints and the actual pinned printer above give the required operation here. [Leung, Chuang, Yamaguchi and Yamamoto](https://arxiv.org/abs/quant-ph/9904100)

## Turning the selected interactions into the tree circuit

Directly available pairs implement \(\exp(i\pi Z_u Z_v/4)\). Together with one-site \(Z\) rotations these give CZ up to a scalar, and target Hadamards yield CNOT. At ports two and three the desired source-to-current-vertex pair is obtained as follows. Put \(Q=Z_p X_i Z_x\), obtained from \(T\) by a Hadamard at \(i\). Because \(P\) anticommutes with \(Q\),
\[
      e^{i\pi P/4} Q e^{-i\pi P/4}=iPQ=-Y_iZ_x .
\]
The local rotation \(e^{-i\pi X_i/4}\) sends \(Y_i\) to \(Z_i\) under conjugation. Thus three selected-interaction operations, on \(P,T,P\), with the middle rotation on \(Q\) using angle \(-\pi/4\), realize the same \(+\pi/4\) source-pair phase. This operation is independent of the state of the preceding path vertex.

Use the routing tree of height \(H\), the affine CNOT copies with their known voltage offsets, and the reverse pass of the addressed construction. Replace its right-bit stores with the adjacent \(z_i\) registers. Within one of its three source-port groups at a given level, two required supports of up to three sites can intersect only at their source variable. At most \(D\) disjoint batches suffice for each group. Each of the two internal path-edge groups already has disjoint supports. A forward level therefore costs at most \((7D+2)U\) uniform layers, and the reverse pass has the same bound. Three direct storage copies take at most \(3U\) layers. Writing the first literal truths into the final \(v_1\)'s takes at most \(DU\) layers. The remaining pins of the complete zero-loss extension are one-site operations. Including the root pair gives the explicit bound
\[
                  2+U\big[\,2(7D+2)H+3+D\,\big].
\]
At the fixed degree this matches the order of the microscopic depth lower bound. The base and port data determine the site masks and angles in polynomial time. A separate-site rotation schedule is part of the model. A restriction to one common mixer angle on all qubits requires a separate argument.

The checker compared the pinned Pauli polynomial to 180,224 original rows on all active assignments and signings of a single clause. Six small complete circuits emitted 4,628 uniform cost phases. Their 972 selected-interaction operations were checked on every true lifted Pauli support, with 785,320 further original-row evaluations at individual pulse settings and 240 local unitary columns. A root with two positive and two negative first occurrences exercises sign alignment. On both promises of the 130-site base, the checker uses the exact selection identity on the actual lifted interactions, checks 463,912 routed edges, and evaluates 11,534,336 literal root rows and 2,883,584 final rows. The small controls expand the uniform schedules; the large control evaluates their proved action on the two branches. [Uniform-angle compiler](../experiments/uniform_cost_witness_on_ordinary_covers.py) · [Full-row, Pauli and circuit checks](../experiments/check_uniform_cost_witness_on_ordinary_covers.py)
