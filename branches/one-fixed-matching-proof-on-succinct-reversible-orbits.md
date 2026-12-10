# One fixed matching proof on succinct reversible orbits

The stock verdict for one public protected refutation file per board size is PSPACE-complete on a succinct family. Every row has exactly two denied cells. Both cell names and the inverse permutation that generated the second name are computable in time polynomial in the source description. A true quantified formula yields a verified refutation. A false formula yields a satisfying assignment of the original HALF-CLIQUE print. The expansion and verification of an explicit file remain polynomial in the expanded side.

Balcázar, Lozano and Torán proved PSPACE-hardness of succinct perfect matching. Eppstein characterized computing specified powers of efficient bijections by \(\mathsf{FP}^{\mathsf{PSPACE}}\) under the reductions of his Theorem 3. Here the reduction needs two *named* clean states on the same cycle, a uniform entry writer, and one existing file on all inputs. [Balcázar–Lozano–Torán, Theorem 43](https://www.uni-ulm.de/fileadmin/website_uni_ulm/iui.inst.190/Mitarbeiter/toran/succinct.pdf#page=24) · [Eppstein, Theorem 3](https://arxiv.org/abs/2112.11607) · [Protected unlabelled-histogram file](one-protected-matching-proof-from-an-unlabelled-row-degree-histogram.md)

## Decision problem

The input supplies positive register widths \(c,b\) in unary and a Boolean circuit on a \(c\)-bit clock. Its output names one of identity, X, CNOT or Toffoli on the \(b\)-bit work register. Out-of-range or repeated wire indices denote identity. Malformed input syntax can be rejected directly. There is no semantic promise on the circuit. Write \(T=2^c\) and \(n=2^{c+b}\). On names \((j,z)\) let
\[
 f(j,z)=(j+1\bmod T,\ G(j)z).
\]
Every \(G(j)\) is self-inverse, so the inverse uses the gate at \(j-1\bmod T\). The clock increment excludes fixed points. The two distinguished names are \(s=(0,0)\) and \(t=(0,1)\), with the low work bit as the answer.

For each row \(v\ne s\) deny cells \(v\) and \(f(v)\). In row \(s\) deny \(t\) and \(f(t)\). A cell writer compares its column to those two names, using at most one evaluation of the clock circuit. Apply the usual numbered HALF-CLIQUE print on two shores and two isolates. The language asks whether the original forward checker with alternate pivot search accepts the published \(h=n\) histogram file. This file depends only on the side. It makes its prescribed public-body deletions and retains both switch spellings and every private pad. [Uniform row writer](../experiments/succinct_reversible_orbits_in_a_fixed_matching_proof.py) · [Original stock generator](../experiments/unlabelled_degree_histogram_in_one_matching_proof.py)

**Modified-row lemma.** For any fixed-point-free permutation \(f\) and distinct \(s,t\), the new board has matching rank \(n-1+\mathbf1_{\{t\in\mathrm{orb}(s)\}}\). The identity assignment on the rows other than \(s\) already has size \(n-1\). If the names share a cycle, assign row \(s\) to \(t\). Assign every row on the forward arc from \(t\) up to but excluding \(s\) to its successor. Assign the remaining rows to themselves. The arc shifts a consecutive interval of columns, using every column once. This also covers a 2-cycle. If the orbits differ, take \(C=\mathrm{orb}(t)\). The \(|C|+1\) rows \(C\cup\{s\}\) have exactly \(C\) as their neighbors. Together with all columns outside \(C\) these rows give an \(n+1\)-vertex clique in the original permitted graph. The original lift supplies the remaining SAT bits. The protected file accepts the first case by the exact two-per-row theorem and rejects the second by soundness. [Matching-file completeness and Hall passage](one-protected-matching-proof-from-an-unlabelled-row-degree-histogram.md)

Iterating from \(s\) for at most \(n\) steps decides the language using the circuit evaluation space and \(O(c+b)\) additional bits. This supplies the PSPACE upper bound on every input in the stated syntax. The side is exponential for the reduction below. Its physical board has \(n^2\) cross permissions, and the file itself contains \(n\binom n3\) positive triple clauses before the polynomial matching and counting construction is complete. A generator, checker or Hall-word reader applied after explicit expansion therefore has an exponential-size input or output on the growing family. This bound uses the ordinary explicit proof file and its existing generator.

## A clock whose clean orbit tests quantified truth

Start with a closed prenex QBF with \(d\) variables and CNF matrix \(A\). General Boolean matrices can be replaced by a gate-equivalence CNF with the gate-value variables existentially quantified at the end. This preserves every complete assignment's matrix value after those final quantifiers. Quantified Boolean truth is PSPACE-complete. [Stockmeyer–Meyer, Section 4](https://people.csail.mit.edu/meyer/meyer-stockmeyer-word-probs.pdf)

Use \(b=c=2d+1\). Reserve work bit zero for the answer and two scratch bits per quantifier depth. For any subtree, with its higher scratch clear, the reversible routine toggles its target by the subtree truth and returns all scratch to zero. At a leaf, the selected clock gate is X if \(A\) is true on the current assignment and identity otherwise. At an internal node use the following five consecutive segments.

1. Compute the false-variable child into the first scratch bit.
2. Compute the true-variable child into the second bit, reusing the cleared deeper scratch.
3. Toggle the current target by their AND for a universal node or by their OR for an existential node. Three slots suffice. AND uses two identity gates and a Toffoli. OR uses one CNOT from each bit and a Toffoli, by \(a\lor b=a\oplus b\oplus ab\).
4. Execute the second child backward.
5. Execute the first child backward.

The middle operation preserves both child bits. Neither child reads the parent's target. Reversing their gates therefore restores both child bits and every deeper bit even for an initially set target. Induction gives the asserted clean action.

Write \(L_h\) for the schedule length of a node with \(h\) remaining quantified variables. The integers \(L_0=1\), \(L_h=4L_{h-1}+3\) give \(L_d=2\cdot4^d-1\). Append one identity slot, obtaining a clock of period \(2^{2d+1}\). One specified gate is computed by descending at most \(d\) levels. From the clock index, compare with the two forward segments and the three middle slots. On a reverse segment, reflect the index in the full node schedule, then descend in the corresponding forward child. Keep the child's target name and the one choice of each ancestor variable. At a leaf evaluate \(A\) once. All index arithmetic uses \(O(d)\) bits. The loop and one matrix evaluation unroll to a uniformly constructible circuit of polynomial size in the original formula. The circuit never evaluates a quantified subformula to choose a gate. [Executable random-access clock](../experiments/succinct_reversible_orbits_in_a_fixed_matching_proof.py)

Every visit of the initial orbit to clock zero occurs after an integral number of laps. On the clean initial state, an entire lap restores scratch and XORs the answer with the quantified truth. For a false formula every lap returns to \(s\). For a true formula the first lap reaches \(t\), and the second returns to \(s\). This gives a polynomial-time many-one reduction to the original stock verdict with \(n=2^{4d+2}\).

Consequently a uniform bounded-error quantum algorithm running in time polynomial in this circuit description for the verdict on these images would put PSPACE in BQP. With the external premise \(P=BQP\) that extra algorithm would imply \(P=PSPACE\) and hence \(P=NP\). Its construction remains open. The local entry circuit and polynomial expanded check supply the reduction and its ground truth. [Bernstein–Vazirani, quantum space containment](https://epubs.siam.org/doi/10.1137/S0097539796300921) · [Prior coNP rectangle and the cost of a grouped input lookup](what-one-accepted-matching-mask-tells-us-about-a-sat-assignment.md)

## A one-bit work register and a computable power

With one work bit an arbitrary valid gate selector toggles the work register at exactly the clocks in a Boolean set \(C\). Each lap toggles by \(\bigoplus_j C(j)\). The verdict on this entire one-bit class is \(\oplus P\)-complete under polynomial many-one reductions. The lower bound writes each assignment of a circuit as a clock value and uses the circuit output as the toggle predicate. For membership, a nondeterministic machine guesses one clock and accepts exactly on a toggle. This gives a growing instance of the distinction even when all work gates are individual bit flips.

An explicit efficiently iterable subclass uses a supplied Boolean circuit \(p\) on the clock and a supplied bit \(a\). At tick \(j\) flip by \(p(j)\oplus p(j+1\bmod T)\oplus (a\,[j=T-1])\). For any binary step count \(k\), put \(j+k=qT+r\). The powered state is
\[
                  (r,\ z\oplus p(j)\oplus p(r)\oplus a(q\bmod2)).
\]
The endpoint calculation therefore takes two evaluations of \(p\) and ordinary binary arithmetic, and the exact stock verdict is \(a\). A uniform efficient evaluator of the *single named lap* on all the quantified images would already decide quantified truth. [Exact parity and power checks](../experiments/check_succinct_reversible_clocks_and_modified_matching_rows.py)

## Literal verification

The signed checker compared all 8,952 ordered distinct name pairs in fixed-point-free permutations at sides two through six with an independent augmenting-path rank computation. It obtained 6,168 matchings and 2,784 explicit Hall obstructions, including parallel edges from 2-cycles. A recursively materialized gate list agreed at all 226,372 indices checked across 242 quantified formulas. The audit covered 1,452 clean laps with both initial answer bits and 68,072 inverse checks including off-trajectory names. At depth 96 it evaluated 1,536 individual cells at side \(2^{386}\). The one-work-bit parity and power controls used 280 selectors and 4,320 exact powered states. [Clock and matching checker](../experiments/check_succinct_reversible_clocks_and_modified_matching_rows.py)

The side-four native replay used \(c=b=1\). The selector column below is the set of ticks at which the answer flips. The empty set and the first singleton are the literal depth-zero reductions of the false and true matrices. The other two inputs exercise a nontrivial last tick. The identical \(h=4\) proof has 229,305 operations, 16 positive triples, 64 public-body deletions and zero prefix, switch or pad deletions. Its SHA-256 is \(\texttt{44a5ef83dd9402dfbbbcd388326256ecd9476048ddaf76b13539116f26837223}\). The reader recovered every permission from the displayed DIMACS suffix. Each rejected file has a satisfying 455,175-bit original assignment that was checked on all 1,168,296 clauses. Matching columns use zero-based board names and Hall vertices use one-based original names.

| Toggle ticks | Received missing board | Stock verdict | Matching columns or Hall vertices |
| --- | ---: | --- | --- |
| none | 42410 | reject | Hall 1, 2, 4, 5, 7 |
| 0 | 42342 | accept | matching 1, 2, 0, 3 |
| 1 | 38570 | accept | matching 1, 3, 2, 0 |
| 0 and 1 | 38502 | reject | Hall 1, 2, 3, 5, 8 |

The gate checker uses standard Python. The native checker additionally takes the pinned, compiled stock source directory as its required \(\texttt{--upstream}\) argument. [Native inputs, proof and full-word checker](../experiments/check_clean_clock_stock_proofs_on_both_native_orbit_signs.py)

Lean 4.19 proves that the five-segment tree operation is an involution on arbitrary scratch, toggles the target by quantified truth on clean scratch, and reaches the opposite clean target on some lap exactly when the tree is true. The depth-indexed memory type allocates two scratch bits per level and passes the same deeper storage to both children. The Python gate-list comparison checks the time-index implementation separately. The four theorems passed at trust level zero and use only propositional extensionality. [Clean-lap formalization](../lean/CleanQuantifiedClockLaps.lean)
