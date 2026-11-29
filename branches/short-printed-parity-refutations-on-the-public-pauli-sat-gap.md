# Short parity refutations on the complete Pauli-labelled SAT gap

On either promise of the support-preserving complete folded reduction, every assignment to the named Boolean sites violates a positive fraction of the specified parity masks. This includes both microscopic printers. The fraction is uniform in the SAT input size at fixed folded-printer parameters. It is also uniform in the number of label qubits \(q\ge4\). A single contradictory sum uses at most 1,572 actual ordinary rows or 6,288 actual microscopic rows. These are the ordinary full parities and the numbered protective masks of the public table. The underlying OR clauses have a perfect assignment on YES. [The complete reduction and its masks](the-folded-sat-gap-with-a-public-fixed-width-pauli-realization.md) · [Exact named operator representations](all-exact-named-operator-tables-on-the-complete-pauli-labelled-sat-gap.md)

## From one old contradiction to named rows

Write \(z=-I\) for a signed Pauli label and \(h=1+\#\{\text{negative literals}\}\bmod2\) for the desired raw XOR of a row. At an old star \(s\), a signed pivot label \(p\) and commuting endpoint labels \(g,k\) with \(gk=z^hp\) give one allowed choice in that row. The ordinary printed variable for the pivot depends on the full tuple of choices at **all thirty** rows. The following comparison cancels that actual variable.

For a focal old row \(e=(x,y)\), choose a distinct companion row in the same star. Consider two allowed choices with the same \(p\). For each choice take the focal and companion parity at the same complete address. Use the same companion digit at the two addresses. Adding the four raw equations equates the two focal exterior sums, since both pivot variables, both companion bits and all signs cancel. Every unused digit may be chosen uniformly. The companion may be fixed across several comparisons as long as its own marginal is uniform and independent of the prescribed focal choice.

Take commuting spectator offsets \(D,C\) and a two-qubit factor commuting with them. For signed labels \(g,k\) of the factor, use the exterior names \(E_x(Dg),E_y(Ck)\), where \(E\) denotes a Boolean value. Set \(u(g)=E_y(Cg)+E_y(C)\) in \(\mathbb F_2\). The preceding comparison for the pairs \((g,1),(1,g)\) gives \(E_x(Dg)+E_x(D)=u(g)\). Its application to \((g,k),(1,gk)\) now gives
\[
 u(g)+u(k)=u(gk)
\]
whenever \(g,k\) commute. Each identity uses at most eight numbered rows. Within both comparisons the signed pivot is determined by the true focal row sign and the actual product of its offset labels.

Choose the following square of signed Pauli labels. All three rows and columns consist of commuting entries.
\[
 \begin{pmatrix}
 XI&IX&XX\\ IZ&ZI&ZZ\\ XZ&ZX&YY
 \end{pmatrix}.
\]
In the first five lines the product of the first two entries is the third. The last column gives \(-YY\). Summing the six additivity identities and the identity for \((z,YY)\) gives \(u(z)=0\), hence \(E_y(zC)=E_y(C)\). This relation on one specified right endpoint costs at most 56 actual rows. The argument uses a scalar assignment only to identify the XOR boundary of the constructed rows. Their XOR is the displayed two-name parity independently of any assignment. [Mermin’s contextual square](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.65.3373) · [Addressed construction](../experiments/short_parity_proofs_on_pauli_labelled_stars.py)

Start with an old contradictory sum of at most ten rows from two opposed five-row proofs. In each touched star choose a companion outside the old conflict, possible with thirty rows. Choose a common signed pivot \(p=DC\) and prescribe the focal left label \(D\). The true right label is \(z^h C\). Use the focal and companion equations together. The companion’s two exterior variables and its sign depend only on the star once its digit is fixed. They cancel in the sum because every old pivot occurs an even number of times. Whenever \(h=1\), insert the 56-row proof replacing \(zC\) by \(C\) at that right name. The number of insertions is odd and at most nine. The construction uses at most \(20+9\cdot56=524\) rows. At \(q=2,3\) choose \(C=D=1\). All remaining exterior names then cancel because they project to the old contradiction, whose right side is one. [Old row-disjoint conflicts and their density](reading-pivot-bits-from-five-received-row-parities.md)

## Three lifts give a width-uniform density

For \(q\ge4\), take two independent commuting involutions on two additional qubits and let \(T_0,T_1,T_2\) be those two signed labels and their product. Thus the product of any two is the third. Perform the construction three times, putting
\[
       (p,D,C)=(T_j,T_{j+1},T_{j+2}),\qquad j\bmod3
\]
in its base rows. In the correction rows use the same \(D,C\) and multiply their product by the required signed two-qubit direction. Add all three proofs. Every old exterior occurrence now receives each \(T_j\) once, whichever side of the old row it occupies. Each named exterior cancels with its other occurrences. Three copies of an odd right side still sum to one. This gives the asserted bound \(L=1572\) for the length, independent of \(q\).

To price the rows by their actual frequencies, conjugate the entire labelled construction by a uniformly random Clifford, including its Pauli signs. In each designated focal choice the left and right axes are independent and commute. Independence follows by projecting onto the two spectator axes. Hence the pivot and left axes are also independent and commute. An ordered independent commuting pair has uniform image among all such pairs. One proof extends it to a symplectic basis by selecting its two duals and completing on the orthogonal complement. The number of completions is the same for all pairs. The signs of two independent images are uniform under a random Pauli conjugation, since the two symplectic linear forms are independent. The explicit sampler instead selects four uniformly random hyperbolic pairs successively with independent signs. Each step chooses a nonzero vector, chooses its partner uniformly from an affine hyperplane, and continues in their orthogonal complement. It has the same law on the required signed labels.

Write \(N=4^q\). In a truly uniform refined address the pivot axis is uniform on \(N\) choices and the left axis is uniform in its perpendicular space. Given a nonzero pivot, this space has size \(N/2\); excluding zero and the pivot gives regular-pair probability
\[
       p_q=(1-1/N)(1-4/N).
\]
For a nonzero pivot take a uniform one of the two raw preimages of the prescribed commuting left axis. Give the companion and other slots uniform digits, sharing digits only where cancellation requires it. Each complete address in the proof, including an address read at the companion row, is distributed as a uniform address conditioned on regularity at its focal slot. Its density is at most \(a_q=1/p_q\) times uniform at that old star. This bound prices all thirty digits jointly. At \(q=2,3\) use the single lift. Only the signed pivot and a single focal digit are prescribed, so \(a_q=(2N)^2\) suffices, with \(L=524\). Projection onto either raw preimage is available. [Literal index and preimage rule](../experiments/public_pauli_labels_on_folded_sat_stars.py)

Let \(S\) count the old bulk rows, \(H\) count row-disjoint old contradictions, and \(\theta=H/S\). A star occurs in at most thirty old contradictions because each touches at least one of its thirty rows. Choose the contradiction uniformly and carry out the randomized construction. For every nonnegative price \(f\) on the refined rows,
\[
       \mathbb E\sum_{r\ {\rm in\ proof}}f(r)
          \le K\,\mathbb E_{\rm uniform\ row} f(r),\qquad
       K=30L a_q/\theta .
\]
Indeed each old star and slot is read at most \(30L\) times summed over the conflicts, counting multiplicities and using the uniform address bound for each read. The old bulk has \(\theta\ge[30(K_0)_{60}k_*^{30}]^{-1}\), where \(K_0\) is the number of copy indices and \(k_*\) the largest signed-list length. All are fixed before the SAT input. The source has at most \(5^u u!\) outer choices per retained variable question and a fixed inner token count. If the bulk is fraction \(v\) of an augmented uniform row law and its rows are retained, replace \(K\) by \(K/v\). The bound uses the full population of old stars, including their integer multiplicities. [Disjoint original checks](reading-pivot-bits-from-five-received-row-parities.md) · [Bounded outer list lengths](enumerating-every-exterior-component-in-the-balanced-sat-reduction.md)

Every Boolean word violates at least one row in every sampled proof. With \(f\) its parity failure indicator, the violated fraction is at least \(1/K\). The same argument works for a consistent system of local probability distributions on subsets of at most \(3L\) named bits: restrict to each sampled proof, take expectations in its common marginal, and then apply the packing bound to the row marginals. Width one has no two-qubit square. An old sign pattern with a scalar full-parity word also has a refined word obtained by ignoring the new labels.

## Both microscopic masks

For each of a refined clause’s three path edges retain the printed signed row \((u,\neg v,\ell)\) with mask seven. Its parity gives \(u+v+\operatorname{truth}(\ell)=0\). Retain the first closing row with mask three, which gives \(v_0+v_3=1\). Adding these four equations gives exactly the old signed full parity; all intermediate vertices and the common anchor cancel. This uses four numbered equations in both printers and commutes with a permutation of positions, a change of variable names, and a signed gauge change of the equations. The other rows are still part of the sampling law. For the bare or decorated printer the length is at most \(4L\) and the corresponding packing cost is at most \(19K\) or \(25K\), by summing the four nonnegative test prices in each clause block and comparing with the uniform microscopic price. The same true Pauli table passes every specified product on either SAT promise. The signed-socket lift changes which named bits are shared by different stars; the present refutations use the complete sharing before that lift. [Microscopic rows and masks](../experiments/public_pauli_labels_on_folded_sat_stars.py)

The checker builds fifteen genuine folded conflicts, readdresses them at widths 2, 4, 12 and 35, and verifies the XOR of the named variables and the right sides. Five re-signed old instances give the expected even controls. It checks 30,740 ordinary and 245,920 microscopic row uses, 8,192 indexed microscopic addresses against complete enumeration, all 69,888 raw axis pairs at widths 2–4, the 720 two-qubit symplectic frames and 240 signed preimage pairs. The large-width examples read the actual indexed rows of the relevant old stars. [Literal replay](../experiments/check_short_parity_proofs_on_pauli_labelled_stars.py)
