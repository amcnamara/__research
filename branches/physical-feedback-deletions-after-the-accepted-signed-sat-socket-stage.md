# Physical feedback deletions after the accepted signed SAT socket stage

November 30, 2026. Let \(D=3{,}571{,}320\) be the registered exterior degree. On the retained 32-frame base, one recovered exterior type suffices for a perfect pair of words on every accepted lift. With conditional probability at least \(1-\exp[-U/(20D)]\), any physical signed feedback vertex set has more than
\[
             \left(1-\frac{35}{4D}\right)\frac{8U}{D}
\]
sites. Deleting a whole cloud of size \(8U/D\) always suffices. Here \(U=tL\), where \(t\) repeats the same retained input frames and \(L\) is the constructor's common replication. There are \(1920U/D\) physical exterior sites. The lower bound is therefore within a factor \(1-35/(4D)\) of a \(1/240\) fraction of them. The degree and replication-power parameters can remain fixed while \(t\) and the accepted girth grow.

## Input and exact stage

Take the sixteen supported stars from the switched-clause, first-zero construction at seed 117, one old \(K_5\), two trap rounds and bank schedule \(000111\). Repeat each representative \(t\) times. The incidence base is connected. The actual connection and whole-star complementation routine returns \(32t\) frames, with the same 500 exterior types and no joining stars or additional weights. The exact signed socket constructor then calls its original sizing routine with \(m=32t\) and 1,000 signed groups. It gives each clone \(D/2\) positive and \(D/2\) negative sockets and shuffles each signed occurrence pool independently. This is the registered stage on explicitly specified retained weights. The earlier OLD-to-frame sampling distribution over its entire inventory is a separate input law. [Retained supported frames](../experiments/supported_signed_triangles_in_both_folded_sat_banks.py) · [Connection and complementation](../experiments/exact_exterior_sign_balance_on_the_complete_pivot_reduction.py) · [Registered socket construction](../experiments/repeated_star_parities_in_the_signed_socket_lift.py)

Write \(A,B,C\) for the three certified triangle types, numbered \(231,266,214\) on the base. Their clone counts are \(16U/D,8U/D,8U/D\). Every side of the triangle has \(4U\) actual pair rows. On the base, the equations for \(AC,BC,AB\) demand differences \(0,1,0\), respectively. Their sum is one. Within a side the simultaneous sign changes of both endpoints preserve this demand. The two signed occurrence pools of \(A\) each have size \(8U\), those of \(B\) and \(C\) each have size \(4U\). Both small types appear only on their respective two triangle sides. The base graph is inconsistent, and direct propagation becomes consistent after removing any one of the three types. These counts include every retained row and both whole-star signs. [Signed base and quota checks](../experiments/check_physical_deletion_density_in_registered_signed_sat_sockets.py)

Assign the propagated base bits to all surviving clones of their respective types. Deleting \(B\), for example, removes all equations that could violate that signing. This proves the deterministic upper bound for every socket placement and every legal repair. The signed Group Feedback Vertex Set theorem recognizes a physical deletion of size \(O(\log N)\) in polynomial time. On this family the lower bound below makes such a physical cap insufficient on almost every accepted growing lift. [Group FVS and the completion test](completing-received-sat-banks-after-signed-group-feedback-vertex-set.md)

## The allowed repairs

Let \(P=32U\) and \(H=\min(\lfloor 2^{-48}P\rfloor,\lfloor L/(16D)\rfloor)\). In a successful run the short-cycle edges induce a disjoint union of cycles on at most \(H\) vertices. The pivot-to-site incidence graph is simple and bipartite, so every such component has at least four vertices. The implementation chooses exactly one same-signed socket transposition per component. Thus its actual number of switches \(R\) satisfies \(R\le\lfloor H/4\rfloor\). For \(t=1\), \(H=\lfloor L/2^{43}\rfloor\), giving \(R\le\lfloor L/2^{45}\rfloor\). Each transposition changes at most two triangle-row comparisons, since each altered port belongs to a single pair. The quotas of every clone remain exact. An assignment with all surviving equations satisfied after the selected repairs had at most \(2R\le U/(32D)\) violated, undeleted triangle equations before the repairs.

The preceding signed-socket theorem bounds the probability of hitting the fair-bit shuffle cap by \(1/16\), failure of the two cycle tests by \(2/128\), and failure of the repeated-syndrome certificate by \(1/128\). Its hypotheses are the balanced signed pools, connected 60-distinct-type base and the stated sizing tests, all checked here. The certificate implies connectivity, and the implementation verifies it. The accepted branch therefore has probability at least \(117/128\). This structural estimate has no NO-source hypothesis. [Cycle selection, repair, rank and acceptance estimates](repeated-star-parities-rigidify-the-full-signed-socket-lift.md)

## A bound on all possible physical deletions at once

Put \(r=U/D\), \(\delta=35/(4D)\). A surviving frustration-free physical graph gives a three-symbol labeling of \(A,B,C\) by deleted, zero and one. If the entire deletion costs at most \((1-\delta)8r\), then the sum of the deleted fractions \(z_A+z_B+z_C\) is at most \(1-\delta\), because every one of the three clouds has at least \(8r\) sites. We need only count the restrictions to these \(32r\) labeled sites.

Fix a labeling. First draw one clone uniformly and independently from each of \(A,B,C\). The chance of retaining all three is \(\prod_i(1-z_i)\ge1-\sum_i z_i\ge\delta\). On that event the three bits cannot satisfy the three demands. Writing \(p_{ij}\) for the probability that the two independent endpoints of side \(ij\) are both retained and inconsistent, we obtain \(\sum_{ij}p_{ij}\ge\delta\).

Next use an independent draw of the three labels at every individual signed port, with the clone frequencies of its own cloud. Each signed pool in the real shuffle is obtained by conditioning these draws on its exact label histogram. Every clone contributes the same \(D/2\) slots to each sign. If a pool has \(s\) positions, its target histogram \(h\) has multinomial probabilities \(h_j/s\) and is a mode. Indeed moving one unit away from \(h\), or subsequently moving a unit from a coordinate at or below its target to one at or above target, has probability ratio at most one. Coordinates of zero probability stay empty. There are at most \((s+1)^2\) possible three-label histograms. The six inverse mode costs together are at most
\[
                     J=(8U+1)^4(4U+1)^8.
\]
Conditioning on the histograms gives exactly the required exchangeable label placements, including all the \(A\)-ports outside the triangle rows.

Let \(X\) count undeleted wrong triangle equations before repairs. Under the independent-port law the \(4U\) comparisons on each side use distinct ports. Consequently
\[
 \mathbb E[256^{-X}]
     =\prod_{ij}(1-255p_{ij}/256)^{4U}
     \le \exp[-(255/256)4U\delta].
\]
The real pre-repair probability of \(X\le U/(32D)\) is at most \(J\) times this bound times \(256^{U/(32D)}\). A bounded shuffle conditional on success is uniform. For the joint event of a successful shuffle and a bad accepted output, the unconditional uniform-shuffle upper bound suffices.

The number of labelings with at most \(8r\) deletions is bounded by \((2+2/3)^{32r}(2/3)^{-8r}\) by weighting a deletion by \(2/3\). Its logarithm is at most \((88\ln2-24\ln3)r\). Taking the union over labelings gives a joint failure bound \(J\exp[-\kappa r]\), with
\[
       \kappa=35(255/256)-88\ln2+24\ln3-(\ln2)/4>0.059.
\]
Any successful choice of repairs and any physical deletion of the proposed size would have furnished one such pre-repair labeling. The estimate therefore covers a deletion chosen after observing the repaired output. Dividing by \(117/128\) bounds the conditional probability on acceptance. All registered sizes have \(r\ge 2^{16}\). At \(U_0=2^{16}D\) a rational logarithm bound gives
\[
 (\kappa-1/20)\,2^{16}>12\ln(8U_0+1)+\ln(128/117).
\]
The right side divided by \(U_0\) decreases as \(U_0\) increases. This proves the stated conditional bound \(\exp[-U/(20D)]\). [Exact rate and registered budgets](../experiments/physical_deletion_density_in_registered_signed_sat_sockets.py)

At girth greater than six, a frustrated physical triangle would require three different pivots, since their sixty exterior sites are distinct at each pivot. These three pivots and the three sites would form an incidence six-cycle. The density bound thus continues after the short physical triangles in the earlier finite witness have disappeared. At fixed replication power four, \(L\ge(32t+1)^4\) eventually gives any fixed girth cutoff.

## How far the deterministic upper endpoint can move

The entire smaller cloud is an upper bound. Even on accepted sockets there is no general reason for its size to be the exact optimum. For a single \(B\)-clone let \(h=D/2\). Each of its sign pools has \(2U\) positions on \(AB\) and \(2U\) on \(BC\). The probability that all its sockets go only to \(A\) is
\[
            p_U=\left[\binom{2U}{h}/\binom{4U}{h}\right]^2 .
\]
For another clone, conditioning on this event replaces the numerator's population \(2U\) by \(2U-h\) and the denominator's \(4U\) by \(4U-h\). This only decreases the probability. The count of all-\(A\) clones has variance at most its mean, and the same holds for all-\(C\) clones. For fixed \(D\), \(p_U\to2^{-D}\), so with probability tending to one a \((2^{1-D}+o(1))\) fraction of the \(B\)-cloud sees only one neighboring type. The expected number of short-cycle vertices before repair is \(O_D(tL^{1/8})=o(U)\) by the same registered exploration bound. In a successful repair each switch can spoil at most two of the selected clones. Conditioning on acceptance, whose probability is bounded below, preserves both high-probability statements.

Start from the propagated solution outside \(B\). Every surviving single-neighbor \(B\)-clone can choose the bit demanded by that one neighboring type. Thus, asymptotically at fixed \(D\), a deletion of at most \((1-2^{1-D}+o(1))8U/D\) sites suffices with probability tending to one. This upper refinement can require \(U\) far larger than the finite schedules checked here.

## Numbered words

On an accepted run the checked repeated-syndrome space on the true length-\(L\) blocks is exactly the set of cloud-constant exterior labels. Its evaluation classes are precisely the true clouds. In the canonical socket output each occurrence of a given signed position retains the original sign after every allowed repair. The full-block reader therefore passes the pair, distinctness and literal-coherence tests at the true length. Its quotient is the \(32t\)-frame base up to renaming. A deletion of either small type hits at most one exterior site per pivot, leaving a whole untouched bank. Trying the received divisors, choosing a common active bank, filling each original private path and checking the displayed clauses thus returns a pair on **every** accepted print. No type ID, true divisor, random seed or agreement with the first successful divisor is required. On the fixed fallback all-zero pivots with constant complementary exteriors also give a perfect pair. A positive pivot literal there has opposite exterior signs. [Numbered divisor reader](../experiments/recovering_one_balancing_clone_class_from_numbered_sat_clauses.py)

The grouped checker obtains its bits from the numbered reader on the original 32-frame prints. In a registered lift it assigns each exterior clone its base bit, each pivot its frame bit, and each private address its original row's private bit. These assignments apply to every placement since changing the clone at a port preserves its bit. The immutable bit rule covers all \(30P\) raw rows and \(570P\) or \(750P\) native clauses, where \(P=32tL\). At degree 64 and \(L=32\), the program materializes both prints, separately runs the hidden-divisor reader on them, and independently scores every clause of both pairs. The first two physical pivots there share 58 sites, so this small layout fails the registered short-cycle test. For registered degree the counts and address checks use exact integers and the proof covers every layout on the accepted branch.

The checker evaluates all 46,656 triangle-labeling and signed-pool-placement combinations at reduced degree, with 279,936 quota-preserving transposition comparisons. On the actual repair code it counts components independently before each switch, checks the two sign quotas afterward and tests rejection of overlapping cycles. It counted 90 permitted switches, two rejected layouts, 28,000 registered sign-quota comparisons and 883,200 registered private-address comparisons. Across the fully materialized controls it rescored 12 complete words on 5,491,200 native clauses. Seven registered schedules include cutoff six, seven and fourteen at one retained base, and cutoff eight with growing repetitions at fixed power four. [Reproducer](../experiments/check_physical_deletion_density_in_registered_signed_sat_sockets.py)
