# A fixed native SAT gap for each extra ternary table

There is a sharp boundary for **passing-word construction** on the direct split of a ternary edge CSP. When each restored variable occurs in at most two scopes and all tables belong to the 155 ternary delta-matroids, the signed input gives a perfect word in deterministic polynomial time. Adjoin **any single one** of the other hundred tables \(R\). For sufficiently large fixed repetition calibrated to the gap below, a uniform bounded-polynomial quantum producer of a strictly passing native word with probability at least \(2/3\) on every satisfiable print in that enlarged family exists if and only if SAT is in BQP. This uses the complete strict folded reduction at its genuine hard width. The source gap is independent of the input size and the direct parent is connected. An algorithm for the enlarged family remains open. [Constructive side and actual scores](many-retained-horn-heads-at-a-fixed-native-sat-cutoff.md) · [The 155 relations and their solver](choosing-signed-horn-heads-on-nonlinear-ternary-edge-constraints.md)

## A pointwise charge at the root-wire readout

Let \(F\) have \(m_0\) proper ternary clauses, \(n_0\) appearing variables and maximum occurrence degree \(\Delta\). Use the two-use fork program for \(R\). Triple every clause. For each original variable build two trees, rooted at the two opposite values of its numbered logical root wire. Each tree has one leaf per tripled occurrence of the variable. Every raw fork uses the identical table \(R\). In its normalized frame, input one forces both outputs one and input zero can extend with both zero. A ternary control tests the leaf associated with falsity of the literal and, if asserted, forces the corresponding blocker \(z=1\). Each tripled clause forbids 111 on its three blockers. Two ternary wire clauses in table form align the port bits of every wire with one common read \(w\). Print a signed ternary clause for each forbidden corner of every table. At each scope a given bit tuple violates either zero or one of these clauses. Call the resulting work formula \(W_R(F)\). [Complete sign-preserving compiler](what-one-extra-ternary-table-can-program-at-a-sat-root.md) · [Executable word maps](../experiments/received_ternary_forks_for_choosing_a_sat_root.py)

Given an arbitrary work word \(Y\), decode the original \(X\) from the \(n_0\) numbered root wires \(w_v\). Each false tripled clause has a failed local table on the union of its three propagation paths. Indeed for each false literal its root read has the blocking value. If all the wire tables and forks along that literal's path are satisfied, its blocking value reaches the control. If the control and its output wire are also satisfied, its blocker is one. With all three blockers one the clause's final table fails. This proves the covering statement even when the two port bits on a wire disagree.

Every table on a shared tree or on its root-side wire can occur in the paths for at most \(3\Delta\) tripled clauses, all using that variable. A terminal control, output wire or clause table occurs for a single tripled clause. Therefore
\[
                   L_F(X)\ \le\ \Delta\,L_{W_R(F)}(Y).
\]
In the other direction every \(X\) extends with loss exactly \(3L_F(X)\). Give each normalized tree the constant value dictated by its root, set every blocker to the literal's falsity, align both ends of every wire, and set every free wire auxiliary to zero. Exactly the final tables of the false tripled clauses then fail.

The coefficient \(\Delta\) at this readout is sharp for each \(R\). Use \(\Delta\) clauses \((v,a_i,b_i)\) with distinct private \(a_i,b_i\). Set every original read to zero. Retain the inactive normalized value zero throughout the tree that ought to block a positive occurrence of \(v\), including at the physical root port of that tree. Set its opposite tree as dictated by the zero read. Exactly one root-side wire table fails. The controls on \(v\) can all emit zero and all other tables extend correctly. The decoded original word fails every clause. The checker independently splices two full word lifts on their differing components outside the fixed old reads and obtains this one-defect control for all hundred possible extra masks.

## Loss through the two literal printers

Let \(h=8-|R|\), so \(3\le h\le6\). The program has \(9m_0\) controls and \(3m_0\) clause factors. Its two trees per variable have \(18m_0-2n_0\) forks in total. Their sum is \(30m_0-2n_0\) ternary nodes, with exactly three local ports each and two ports per logical wire. Each wire contributes two four-hole equality tables. The exact number of work clauses is
\[
                e=(18h+381)m_0-(2h+24)n_0\le489m_0 .
\]
A physical fork port appears in \(h+4\) clauses, a control port in six and a clause port in five. A wire's shared read and free auxiliary each occur eight times. Thus the maximum work occurrence degree is \(\max(8,h+4)\le10\).

Apply the exact-five splitter **directly** to \(W_R(F)\), giving \(S\) with \(10e\) clauses. On a split word \(Z\) round each logical work bit to the majority among its copies. Every mixed cycle pays at least one false padded implication row. Correcting a mixed cycle flips at most \(c=\max(4,\lfloor(h+4)/2\rfloor)\le5\) work coordinates. Each such coordinate is in only one work row. Thus for the rounded word \(Y\),
\[
             L_{W_R(F)}(Y)\le
             L_{\rm work}(Z)+c L_{\rm links}(Z)\le c L_S(Z).
\]
Consistent copies and zero pads extend every \(Y\) at exactly its old loss. Finally print the consistency ring \(\widehat S\) with \(200e\) rows. Its published pointwise decoder reads a split word with \(L_S(Z)\le2L_{\widehat S}(T)\) for any raw word \(T\), since this parent has exactly five occurrences per variable. Its constant-copy nomination extension preserves loss. All maps use polynomial time. [Exact-five split](../experiments/one_positive_seed_in_the_signed_sat_ring.py) · [Literal ring bounds](variable-consistency-rings-in-two-and-three-clause-scopes.md)

Consequently a source with loss fraction at least \(\alpha\) yields
\[
      \frac{\operatorname{OPT}(\widehat S)}{|\widehat S|}
         \ \ge\ \frac{\alpha m_0}{400c\Delta e}
         \ \ge\ \frac{\alpha}{978{,}000\Delta}.
\]
At exact original degree five, \(n_0=3m_0/5\). The ratio \(e/m_0=(84h+1833)/5\) is then at most \(2337/5\). This improves the uniform raw NO bound to \(\alpha/4{,}674{,}000\). On YES every optimal source assignment lifts to zero raw loss. The new split is connected via its pad cycle, regardless of how its original source components were arranged. Every work variable belongs to exactly two distinct ternary scopes. Changing the original SAT signs leaves the ordered unsigned work, split and ring scopes identical. A single positive trigger would allow a one-error inactive word, which is why this reduction uses the direct split.

## The quantitative singleton bound and the full-verifier implication

For any admissible raw singleton labels with \(D\) disagreeing sites, the assignment using the high bits everywhere violates at most \(D\) raw rows. Thus at a source NO with maximum degree \(\Delta\),
\[
 D\ \ge\ \frac{\alpha m_0}{2c\Delta},\qquad
 \epsilon=\frac{12D}{25\cdot 12|S|}\ \ge\
                         \frac{\alpha}{1{,}222{,}500\Delta}.
\]
Here \(\epsilon\) lower-bounds the single-coordinate loss of squared collision, since each disagreement has minority mass \(2/5\). At \(u\ge 9{,}780{,}000\Delta/\alpha\) the product collision is at most \(e^{-8}\). The printed singleton loss then exceeds \(0.0938508\) after all printing corrections, above \(3/32\). Joint singleton choices obey the same loss bound for \(u\ge64(1{,}222{,}500\Delta/\alpha)^2\) by the projection-game product bound. These explicit repetitions address the stated singleton strategies. [Collision norm and true pricing allowance](many-retained-horn-heads-at-a-fixed-native-sat-cutoff.md#the-original-native-loss)

For **arbitrary named words**, use the established five-occurrence gap-SAT promise and the published complete strict folded soundness theorem. A SAT input reduces to perfect satisfiability or to loss fraction at least the promise constant \(\alpha>0\). The pointwise maps above transfer that gap to the raw proper exact-five input. Instantiate the strict native reduction once at fixed parameters sufficient for \(\alpha/4{,}674{,}000\), including its hard Pauli width. Its YES completeness and NO soundness then apply to arbitrary native outputs. On YES, a producer for the enlarged direct family succeeds with its promised probability. On NO a direct literal score rejects an alleged pass on the sound print. For a randomized reduction use fresh reduction and producer draws with the established soundness probability and amplification. Conversely SAT in BQP enables amplified search for a complete passing assignment by fixing the bits of the explicit bounded verifier, or for a perfect assignment followed by the named lift on YES. A saved source word or a general predictor is not required as additional input to this equivalence. [Feige, JACM 1998, §2.1, Proposition 2](https://thibaut.horel.org/submodularity/papers/feige1998.pdf#page=7) · [Hard width and complete soundness](the-xor-of-repeated-strict-two-qubit-lines.md) · [Native lift](reading-the-original-sat-clauses-at-full-folded-repetition.md)

The archive verified all 800 old word lifts on two source clauses over the hundred extra masks, scoring 649,920 literal work rows in total. Each mask realized the sharp degree charge by one failed work table. An opposed pair on the same unsigned scopes used 3,804 work rows, 38,040 split rows and 760,800 raw rows. The composed signed NO control scored three raw failures on its honest lift, and five perturbation levels satisfied every pointwise inequality. The direct 155-table positive control has three separately scored named assignments. Under external \(P=\mathrm{BQP}\), constructing a passing word on every YES for even one of the enlarged families would imply \(P=NP\). The proven constructor covers the 155-table family. [Pointwise controls](../experiments/check_fixed_gap_through_the_signed_ternary_forks.py) · [Positive native witnesses](../experiments/many_horn_root_native_words.json)
