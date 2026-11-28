# Four uniform cost pulses per cover routing interaction

On the named ordinary double covers, the complete YES witness can be prepared with at most \(72H+18\) uniform cost layers, where \(H\) is the height of the expanded routing tree. This holds for either printer and every private sheet renaming. The coefficient has no dependence on the maximum number of occurrences of a source variable. The input still supplies the signed base, the projection and the two distinguished ports. Each pulse acts on every printed row. The intervening one-qubit rotations can depend on the base site and its role. The circuit produces the two-branch zero-loss state of the original construction. [Routing, root preparation and pinned printer identity](uniform-cost-phases-for-the-microscopic-cover-witness.md)

## A four-element filter from the printed path

During routing the free qubits at one clause are its three source bits \(x_i\), the path vertices \(v_i\) and the helpers \(z_i\). The anchor \(v_0\) is pinned. In the Walsh expansion of four times the full pinned loss, every term involving two or more qubits at port \(i\) has one of the supports

\[
\{x_i,z_i\},\qquad \{v_{i-1},v_i\},\qquad \{x_i,v_{i-1},v_i\}.
\]

At the first port omit \(v_0\) from these expressions. The path pair at that port is then a one-site field. The closing rows also give only a field and a constant. This restriction on supports allows many gates with a common source to share one filter.

Represent the elements of \(\mathbb F_2^2\) by \(0,1,2,3\), with addition given by XOR. Assign label 1 to every source. Start each private path at label zero and form its three successive vertex labels by XORing increments. Use increment 0 for a selected path pair, 1 for a selected source-and-path interaction, and 2 at every unused port. A storage helper gets label 1 if its source–helper pair is selected and label 2 otherwise. Within each tree operation at most one path support is selected per clause. Storage operations may select several distinct helpers of the same clause.

The path term has label sum equal to its increment. The source-and-path term has label sum equal to that increment XOR 1. The source–helper term has label sum equal to the helper label XOR 1. Thus the zero sums on mixed supports identify exactly the requested terms on every clause, including the correct first-port pair. The calculation uses only that clause's private labels. Arbitrarily many other clauses can share the source and use the same source label.

For each \(g\in\mathbb F_2^2\), conjugate a uniform cost pulse by \(X\) on the sites whose label has binary dot product 1 with \(g\). The four diagonal exponents add. Character orthogonality removes every term with nonzero label sum. Align the selected coefficients by conjugating at the private current vertex or helper of each negatively signed term. Those sites occur in no other selected term of the operation. If the common magnitude in \(4V\) is \(c\), a rotation by \(\theta/c\) on the whole cost in each of the four pulses implements the selected interaction with angle \(\theta\). Some one-site terms can have label zero. After undoing the sign alignment, cancel each surviving field with the inverse one-site \(Z\) rotation computed from its coefficient. Only a global phase remains. Each site instruction acts identically on both lifts.

## Whole-circuit depth

A forward tree level has three source-port groups. The first needs one selected interaction. The second and third each need three, using the path-pair conjugation around the source-and-path interaction to eliminate the previous path vertex. Their conjugating path pairs lie in distinct private clauses, so each commutes with every other clause's middle interaction, even at a shared source. The two internal path groups each require one more interaction. A level therefore costs at most \(4(1+3+3+1+1)=36\) uniform cost pulses. The tree reverses at the same cost. When a control serves several targets, the single-site rotations converting pair interactions into controlled-\(Z\) gates accumulate on that control with their full multiplicity.

Preparing the odd root pair takes two uniform pulses. Three storage operations and the final first-port copy each cost four. This proves the bound \(72H+18\). The compiler emits the actual uniform cost angles, sign flips and field cancellations. The certificate concerns exact witness preparation in this circuit model. [Four-pulse compiler](../experiments/four_pulse_cover_witness.py) · [Literal verification](../experiments/check_four_pulse_cover_witness.py)

Four renamed-cover runs checked 216 routing interactions against 849,024 literal pulse-row evaluations. They included 24 batches with shared controls and 170 interactions requiring one-site field corrections. On the separate 8,192-clause base, the routing tree has height six. Both printers emit 162 uniform pulses. Applying the verified routing operations to the two root branches gives zero loss on all 311,296 bare rows and all 409,600 decorated rows in each branch. The checker includes this dense control with `--large`.
