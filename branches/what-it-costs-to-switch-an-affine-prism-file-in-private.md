# What it costs to switch an affine prism file in private

## Decision transfer

A uniform circuit for one private operation in the [delayed prism interface](how-long-a-coherent-prism-can-delay-choosing-its-answer.md) would decide ordinary SAT. This remains true when the delay is fixed at **one sixteenth of the sign list**, the two file laws are uniform affine translates, and the only required continuation reads all signs once in public order.

Here are the precise equivalences, all for uniform polynomial clocks. The input to the compiler is the **written binary matrix and offset**, with no witness to the distance promise. The phase reader additionally receives a syndrome.

| Requirement on all promised inputs | Equivalent ordinary assertion |
|---|---|
| Deterministic polynomial time to read the promised offset phase bit | \(\mathsf P=\mathsf{NP}\) |
| Explicit exact quantum circuit for the deferred interface | \(\mathrm{SAT}\in\mathsf{EQP}\) |
| Explicit quantum circuit for that interface at full-interaction error at most \(1/10\) | \(\mathrm{SAT}\in\mathsf{BQP}\) |

The necessity direction uses just the indicated fixed continuation. Sufficiency supplies arbitrary continuations, including disclosure. The statements hold both for variable allowed delay and for the fixed fraction above on lengths divisible by sixteen. They require correctness on the stated promise only. The circuit used by the reduction is generated and run even on malformed promises.

Thus if \(\mathsf P=\mathsf{BQP}\) is taken as an external premise, a general bounded-error compiler would give \(\mathsf P=\mathsf{NP}\). Under that premise such a compiler exists exactly if \(\mathsf P=\mathsf{NP}\). No such general efficient operation or lower bound on it is proved here. A complete file can already be classified by ordinary linear elimination on all these instances.

## The charged operation

Use a public \(r\times B\) binary matrix \(H\), a vector \(y\) of length \(B\) outside its row space, and \(0\le t\le B\). Redundant rows are harmless. The two classes of files have signs
\[
              w=H^\top x+h y,\qquad h\in\{0,1\},
\]
for a uniform binary \(r\)-bit seed \(x\). The promise and the phase question are
\[
 d_y=\min\{\,|z|:Hz=0,\ y\cdot z=1\,\}>2t,\qquad
 \eta(\sigma)=y\cdot e\quad\text{for some } He=\sigma,\quad |e|\le t .
\]
All products in the constraints are binary. Phase evaluation is promised only where such an \(e\) exists. The minimum concerns one **offset**, allowing short nonzero codewords orthogonal to it. This difference from a global minimum-distance promise matters below.

Two representatives give the same bit by subtracting. Conversely a word witnessing \(d_y\le 2t\) splits into two lists of at most \(t\) sites with equal syndrome and opposite bit. This is the [LI-DEGREE obstruction](locally-indistinguishable-spin-rings.md#li-degree-exact-threshold-degree-and-table-query-cost) and [history Gram criterion](how-long-a-coherent-prism-can-delay-choosing-its-answer.md) in these coordinates. We grant these exact information bounds. The issue is computing the switch.

The simulated file answers XOR queries to its signs. Known routing and constant fields are public. There is one evolving private state, with no reset. Through \(t\) calls the simulator has no access to the class. After this prefix it gets an external bit \(h\). Each fixed choice must give the same interaction as sampling from that class once at the start, within the stated error in half trace norm on the caller's final state. The caller may save all phases. For necessity, allow it to make the prefix calls in superposition and then collect \(B\) fresh basis replies at indices \(1,\ldots,B\). Even for the last test its retained prefix register is part of the observable output.

The compiler is a deterministic polynomial-time uniform construction of explicit quantum circuits. For the lower direction it suffices to supply the common initialized prefix and the two circuits for the specified suffix. A suffix may read any private record carried across the cut. Measurements, classical control and discarded ancillas can be purified with polynomial overhead by keeping outcome copies and deferring discards. Independent suffix randomness starts in fresh registers. The common prefix is the same physical procedure for both classes, including its state preparation. Use a gate convention closed under controlled operations and inverses at polynomial overhead, for instance Hadamard, phase \(i\), \(T\), CNOT and reversible Boolean gates with clean ancillas. Controlled Hadamard follows by conjugating controlled \(Z\) by a \(Y\)-rotation of angle \(\pi/4\) on the target, available up to overall phase by Clifford conjugation of \(T\). Higher controls may first compute a conjunction. Exact quantum statements use the same convention for the ordinary decision circuit. Bounded-error operations can instead be synthesized to sufficiently small inverse polynomial error. All programs have a polynomial clock on every string, with no semantic requirement off the promise. Unknown private initial advice, an external channel supplied only as an irreversible black box, and a certificate of minimum distance as extra input are different models.

### From a phase reader to a compiler

In the Walsh basis of the seed start at \(|0^r\rangle\). In the Hadamard basis of a response bit, XOR the queried column of \(H\) into the seed when the response label is one. Inactive responses leave it unchanged. After \(t\) calls the branch of any particular history has label \(|He\rangle\), where \(e\) is the parity of its active addresses. To switch to class \(h\), apply
\[
                         |\sigma\rangle\mapsto (-1)^{h\eta(\sigma)}|\sigma\rangle.
\]
Every history then carries exactly the sign it would have acquired from the beginning. This holds linearly including collisions of histories. Inverse Walsh transform, then measure the seed and serve the corresponding file forever. Measuring is safe since further ideal queries preserve each seed. Before the cut, tracing out the seed already gives the correct prefix on either class. There is no hidden computation of a representative in this algorithm.

With no free classical record the exact minimum cut dimension from the history proof is the number of distinct reached syndromes. This implementation uses \(r\) qubits with ordinary binary labels. It makes no assumption that ranking just the reached syndromes is efficient. After eliminating redundant rows, every one of these registers is polynomial in the written input length. A direct controlled scan of the address and the \(B\) listed columns costs \(O(B(r+\log B))\) Boolean gates per query. A deterministic circuit of size \(S\) for the phase costs \(O(S)\) gates with workspace by computing, phasing and reversing. Computing the full final file takes \(O(Br)\) additional bit operations plus the offset and output.

For each syndrome, the assertion
\[
           \exists e:\quad |e|\le t,\quad He=\sigma,\quad y\cdot e=1
\]
has an explicit polynomial-size Boolean circuit verifier. On reached syndromes it is precisely the bit needed. Standard gate clauses, enforcing each predecessor relation and the output, give SAT with the same truth value. Thus ordinary deterministic or exact quantum SAT suffices. An exact quantum computation uses its deterministic output wire to phase and then reverses, so workspace and phases of the computing circuit cancel. If SAT is in BQP, reduce the verifier error to \(\delta\) by coherent independent repetition and majority. Compute, phase and uncompute. On each reached syndrome the vector error is at most \(2\sqrt\delta\), twice the norm of the wrong component. Keep a read-only copy of the syndrome as control so errors at different labels are orthogonal, also against an arbitrary entangled caller. A single switch with \(\delta\le1/400\) suffices for error \(1/10\), and arbitrary inverse polynomial precision is available. Contractivity after the cut makes the guarantee independent of continuation length.

### From any explicit compiler back to one sign

It is insufficient to argue that every implementation has a publicly accessible syndrome register. Instead we can compute the phase by interference between **two full disclosures run from the idle state**.

Let \(\phi_0\) be the purification of the entire prefix run with inactive responses. For analysis only, consider a representative \(e\) of the supplied syndrome and its run \(\phi_e\), with one active call at each of its sites and inactive padding. Use a fresh query register on each call. The tester prepares each prescribed basis address and Hadamard response, collects the answer and undoes its preparation on that register. Keep every such register even if a faulty implementation did not restore it. All other work in the purification is also retained. This puts the two pure states on common registers. A branch qubit can coherently select the two schedules and undo the query preparations on the corresponding branch. No part of the simulator sees this qubit directly.

For \(h=0,1\), let \(V_h\) be the known reversible implementation of the later readout on fresh registers, extended by identity on unused prefix registers. It includes all \(B\) queries and records the returned string \(w\). Define \(D_{\sigma,h}\) to multiply by \((-1)^{\sigma\cdot x}\) where \(H^\top x=w+h y\). Use any public deterministic linear solver and a fixed default on malformed outputs. The sign is independent of the solution for valid files because \(\sigma\) lies in the image of \(H\). Put
\[
                           U_h=V_h^\dagger D_{\sigma,h} V_h .
\]
These are unitaries on the complete registers including zero-initialized suffix ancillas. Pad the two circuits to common registers.

For an honest file, the relative phase of the two prefix branches is \((-1)^{e\cdot w}\). Multiplying the result of measuring \(X\) on the branch qubit by the sign from \(D_{\sigma,h}\) therefore gives \((-1)^{h\eta(\sigma)}\) with certainty. This is a test on caller outputs only. Its expectation on the purified implementation is \(\Re\langle\phi_e|U_h|\phi_0\rangle\), with fresh ancillas implicit. Half trace error \(\epsilon\) consequently gives
\[
          (-1)^{h\eta(\sigma)}
                 \Re\langle\phi_e|U_h|\phi_0\rangle\ \ge\ 1-2\epsilon .
\]
The same counterfactual \(\phi_e\) occurs for both choices. No purification of the reference laws has been identified with that of the simulator.

Now actually run only the idle prefix. Apply \(U_h\) controlled by an equal superposition of the class bit, and measure that bit in the \(X\) basis. The probability of the correct output is
\[
 \tfrac14\|U_0\phi_0+(-1)^{\eta(\sigma)}U_1\phi_0\|^2
           \ \ge\ (1-2\epsilon)^2
\]
for \(\epsilon\le1/2\), by taking its real overlap with \(\phi_e\). This is exact at zero error and at least \(0.64\) at error \(1/10\). It uses no representative, no prepared class-dependent initial state and no knowledge of the internal coordinates. The algorithm constructs and reverses its own circuits. It does not invert an unknown external device.

The logical query depth is \(t+2B\) stages plus the reversible solver. For an explicit gate count, if the initialized prefix costs \(A\) gates and the two complete readouts cost \(C_0,C_1\), implementing both controlled branches uses \(O(A+2C_0+2C_1+\mathrm{poly}(r+B+t))\) gates, including address preparation, solving and uncomputation. The full readout cost is charged. Repeating on independent fresh executions \(O(\log(1/\beta))\) times gives error \(\beta\) at the fixed accuracy above. The inverse and control overhead is paid on the description. A sampler alone need not supply that access.

## From one protected coordinate to ordinary SAT without isolation

[Sergei Kudria and Jason Luo, *Hardness of Unique Shortest Vectors and Bounded Distance Decoding*, November 2026 preprint v2](https://arxiv.org/abs/2611.09497v2) give a tensor construction for UniqueCircuitSAT. We use their [label selection, slice and encoded tensor arguments, Proposition 5.2, Lemma 5.3 and Theorem 6.2](https://arxiv.org/pdf/2611.09497v2#page=20). Their [Theorem 6.1](https://arxiv.org/pdf/2611.09497v2#page=23) concerns the global distance promise. We adapt the argument to a **single protected coordinate**. It is enough that no satisfying selection uses a particular label. Other labels can participate in arbitrarily many satisfying selections. We give the binary calculation so the scope and constants can be checked directly.

### Selection blocks and tensors

Represent a Boolean circuit by a block of two possible values for every input bit, and a block of the allowed local truth records at every gate. Require the final output to be one, for instance by an additional one-label block. Records prescribe values of named wires. Declare different records of the same block incompatible and records of different blocks incompatible if they disagree on a common wire. Remove locally inconsistent records. A choice of one label per block with all pairs compatible is precisely a satisfying evaluation. Empty blocks and circuits with no inputs can be handled directly. Let \(L\) be the total number of labels.

For \(d\ge1\) form a linear space \(S_d\) of symmetric order-\(d\) binary arrays on the labels. Require two conditions.

1. Entries involving any incompatible pair vanish.
2. In every one-index fiber, the sum over one block is independent of the choice of block. Equivalently all block sums in that fiber agree in \(\mathbb F_2\).

We also use the subspaces supported on a specified allowed set of labels in all coordinates, retaining all original block equations, including those with no allowed labels. Contracting the first coordinate by a linear form always gives a member of the analogous space of order one less for \(d\ge2\).

Write \(\mu(T)\) for the sum on a product of \(d\) blocks. Changing one block at a time shows that this is well-defined. On a repeated block only diagonal terms contribute. For any compatible selection with indicator \(a\), the power \(a^{\otimes d}\) is in \(S_d\) and has \(\mu=1\).

If a nonzero order-\(d\) tensor in these spaces has first-coordinate flattening of rank one and \(d\ge2\), it is \(a^{\otimes d}\) for a compatible selection. Indeed all nonzero first-mode columns equal one binary vector \(a\). Symmetry gives the same fact on every index. Hence the support is exactly \((\mathrm{supp}\,a)^d\), by changing entries within the support one at a time. No two ones of \(a\) can be from the same block, and every block must have one by the block equations in a nonzero column. The pair conditions finish the claim. Thus absence of a compatible selection on the allowed labels forces every nonzero such flattening to have rank at least two.

### A constant-order binary weight bound

Take a power of two \(64L\le Q<128L\). Map a binary vector to the polynomial with those \(L\) coefficients over \(\mathbb F_Q\) and degree less than \(L\). Evaluate at each field point and take all \(Q\) binary linear forms on each field value in a fixed basis. The resulting binary linear map \(E\) has length \(Q^2\). Every nonzero input has image weight in \([\Delta,U]\) with
\[
              U=Q^2/2,\qquad \Delta=63U/64 .
\]
At most \(L-1\) evaluations vanish, and exactly half the linear forms give one on every nonzero evaluation. In particular \(E\) has a computable linear left inverse \(F\). Field construction here can even enumerate binary polynomials of degree \(\log_2 Q\) and trial divide until finding an irreducible one, in polynomial time in \(L\).

If a specified allowed set has no selection, every nonzero \(T\) supported there has
\[
              |E^{\otimes d}T|\ \ge\ (3/2)^{d-1}\Delta^d .
\]
The case \(d=1\) is the distance bound of \(E\). For \(d\ge2\) the encoded flattening still has rank at least two by its left inverse. Take two independent columns. They and their sum are nonzero words in the image of \(E\). Their combined support has size at least \(3\Delta/2\), since each coordinate in that union contributes two to the sum of their three weights. Each such row gives a nonzero encoded slice of order \(d-1\). Its original array is a contraction, so induction applies. The slices are disjoint.

Now suppose just one label \(i\) is absent from every selection, and the **original** \(i\)-slice of some \(T\in S_4\) is nonzero. That slice is supported on labels compatible with \(i\), including \(i\) itself. No selection lives there, since its choice in the block of \(i\) would have to be \(i\). The slice encoded on its other three indices therefore has weight at least \((3/2)^2\Delta^3\). It is recovered by applying row \(i\) of \(F\) on the first index of \(E^{\otimes4}T\). Each nonzero position in the recovered slice identifies a distinct nonzero first-mode column of the fully encoded tensor, of weight at least \(\Delta\). Consequently
\[
       |E^{\otimes4}T|\ \ge\ (3/2)^2\Delta^4
           \ \ge\ (9/4)(63/64)^4 U^4\ >\ 2U^4 .                 \tag{1}
\]
In particular this conclusion uses no uniqueness of the other labels.

### The actual matrix, syndrome and offset

Set \(B=Q^8,\ t=U^4=B/16,\ W=E^{\otimes4}S_4\). Use \(H\) whose first rows form a full parity-check matrix for \(W\), followed by the functional \(\ell=\mu F^{\otimes4}\). Take \(\sigma\) zero on the first rows and one on the last row. For a designated input bit with labels \(i_0,i_1\), set the offset \(y\) to the binary row evaluating the entry \(T_{i_1 i_1 i_1 i_1}\) after \(F^{\otimes4}\). All matrices are written explicitly. Their dimensions are polynomial, including a possible quadratic number of bits in \(B\), since the tensor order is fixed. Use linear equations to obtain a basis of \(S_4\), apply the encoding to its members and eliminate to obtain the checks. No list of solutions is needed.

For a satisfying selection \(a\), the error word \(e=(Ea)^{\otimes4}\) has \(He=\sigma\), weight at most \(t\), and \(y\cdot e\) equal to its chosen input bit. On every \(T\in S_4\),
\[
       \mu(T)=T_{i_0 i_0 i_0 i_0}+T_{i_1 i_1 i_1 i_1}.
\]
If the designated bit is forced among satisfying selections, one of these labels is absent from every selection. Any \(z\in\ker H\) with \(y\cdot z=1\) decodes to a tensor with **both** displayed entries one, since \(\ell(z)=0\). Applying (1) at the absent label gives \(|z|>2t\). Thus either \(y\) lies in the row space, or the compiler promise holds and the phase is exactly the forced value.

If \(y=H^\top a'\), use \(a'\cdot\sigma\) by elimination. This bypass is valid for every reachable syndrome, including repeated rows. If the bit is flexible, there are two actual error words of weight at most \(t\) and opposite phase. Their difference violates the compiler promise. Arbitrary output at such a step is safe since **both choices extend**. If the circuit is unsatisfiable there is no need for the phase to answer anything.

### A total ordinary computation

On an input formula fix one remaining variable at a time. Use the residual circuit with the choices so far wired in. At each step perform the displayed construction and the row-space test. If necessary run the clocked phase reader or the extracted quantum circuit and take its bit. Handle invalid generated descriptions by a default bit. The algorithm never tests the distance promise. Finish by checking the complete assignment on the original formula.

On a satisfiable formula a forced step keeps an extension whenever answered correctly. A flexible step always keeps an extension, even if internal off-promise operations are wholly incorrect. For \(v\) variables, reduce the conditional error at each forced step to \(1/(4\max(1,v))\) by independent repetitions. The union bound applies to the first lost extension along the actual adaptive path. On an unsatisfiable formula final verification always rejects. Thus we have a polynomial-time ordinary quantum SAT decision with perfect rejection and success at least \(3/4\) on YES inputs. Exact implementations give certainty. The same argument with a deterministic phase reader gives a deterministic polynomial-time decision. Standard SAT completeness and the forward constructions now give all three equivalences.

The reduction also identifies the one-bit promise problem independently of SAT search. Given two polynomial-time witness predicates with exactly one side possessing any witness, make the designated bit select the side and use the same construction. Every promised instance is a forced step. The phase bit is itself in this two-witness promise class, by checking \(He=\sigma\), the weight bound and either parity. For a many-one reduction in the row-space bypass case output a fixed promised instance with known bit. For example take \(B=16,t=1\), first three columns \(10,01,11\), the rest zero, \(y\) supported at column three, and syndrome zero or \(11\). Then \(d_y=3\). This is a promise completeness statement. The **adaptive** use at flexible bits above is what reaches unrestricted ordinary SAT.

## Comparison under a stronger promise

If the compiler is granted only for \(d(\ker H)>2t\), with the zero code assigned infinite distance, every coordinate of a small error can still be recovered with the phase decoder by taking \(y\) to be its unit vector, using row-space elimination where applicable. Under this promise a small error is unique. On an absent syndrome the proposed bit string is explicitly checked, so a false positive is impossible. Repeat for accuracy \(O(1/B)\) per coordinate before checking.

For arbitrary admissible \(t\), [Kudria–Luo, Theorem 6.1](https://arxiv.org/pdf/2611.09497v2#page=23) supplies a deterministic reduction from circuits with at most one accepting input to this decision problem over the binary field. For the fixed fraction here the same global distance in the unique case follows already from (1). A nonzero kernel tensor cannot be supported entirely on the unique selection. The block equations there force every entry on that product to be the same, so the only nonzero possibility has \(\mu=1\). In the unsatisfiable case apply the no-selection estimate at order four. Thus both promises have global minimum distance greater than \(2t\), and the prescribed syndrome is attainable within \(t\) exactly when a selection exists.

The [Valiant–Vazirani isolation reduction](https://ics.uci.edu/~vazirani/ValVaz.pdf) therefore gives a randomized route under this stronger distance requirement. For clarity, hash \(v\)-bit satisfying inputs by a random affine binary map to \(j\) bits and ask for hash zero. For a nonempty set of size \(s\), some \(j\in\{1,\ldots,v+1\}\) gives \(1/4\le s/2^j\le1/2\). The probability of exactly one survivor is at least \(s/2^j-s(s-1)/4^j\) by pairwise independence. Try every such length with fresh maps and repeat. An empty set stays empty for every map. Circuits with many survivors need no guarantee. This fallback uses random isolation even with an exact phase oracle. The single-offset transfer above avoids that loss, with no assertion of a global distance guarantee on multi-solution circuits.

## Two finite tests of the tensor premise

The [explicit control](../experiments/reading_a_forced_bit_in_the_phase_of_an_affine_sat_file.py) and [checker](../experiments/check_protected_offset_phases_of_fourth_order_sat_tensors.py) separate three issues.

1. For two binary blocks exhaust all sixteen allowed pair relations. With only four labels we can use all sixteen binary linear forms for \(E\). Then \(U=\Delta=8\) and all \(B=65,536\) entries can actually be written. Use the four unit coordinates as left inverse. The syndrome stores the residue after eliminating the basis of \(W\), followed by the block sum. This implements an explicit linear parity check, allowing zero rows. The 81 encoded words over the sixteen spaces gave 32 small representatives and 8,192 individual checks of decoded entries on basis tensors. One relation has no attainable syndrome, three force zero, three force one and nine permit both. The forced examples here allow the row-space bypass.
2. A separate example prevents that bypass. Use a selector, an independent free bit and five vertex blocks. When the selector is zero only a single dummy label per vertex is allowed. When it is one each vertex of \(K_5\) must assign four elements of \(\mathbb F_3\) to its incident ends, with prescribed sum at that vertex. Use charges \(1,0,0,0,0\) and require opposite values on the two ends of every edge. All constraints are record incompatibilities. There are 27 active records per vertex. The active selection is impossible by summing the charges. Thus two true selections exist and both choose zero. The binary indicator tensor of **local** compatibility on the active branch with the free bit fixed to zero nevertheless lies in \(S_4\). Every incompatible triple gives the zero fiber. A compatible triple touching \(s\le3\) distinct vertex blocks can extend to any untouched vertex in \(3^{3-s}\) ways, an odd number. In a touched block or one of the two fixed bit blocks there is one choice. All fiber equations hold. This tensor has \(\mu=1\) and the false selector value. Add its encoding to a true tensor's encoding to obtain a kernel word with odd offset. By (1) it is long. Adding the two true tensors gives a **nonzero short** kernel word with even offset. Here \(y\) is outside the row space and the global distance condition fails, yet the single-offset promise holds. Exchanging the selector names gives the other orientation.
3. The latter test checked both orientations, all 90,053 nonzero triple fibers and 975,931 supported entries per orientation. With \(L=144,Q=16,384\) the signs number \(2^{112}\). This last size and weight comparison use the symbolic encoder bound. The full file was not materialized.

## A growing family where the phase is easy

The [tagged ring implementation](../experiments/tagged_rings_for_exact_affine_prism_switches.py) has one column for every layer \(i\) on a cycle of length \(l=2t+1\ge3\) and every tag in a common list of distinct binary vectors including zero and at least one other tag. Each column is the incidence vector of the edge from vertex \(i\) to \(i+1\) with vertex zero omitted, followed by the tag. The offset marks all columns at layer zero. There are \(B=l\) times the number of tags signs in tag-major order.

For a history let \(p_i\) be the parity of the number of its columns in layer \(i\). The first \(l-1\) syndrome bits give \(p_{i-1}+p_i\) at vertices \(i=1,\ldots,l-1\). Start with \(p_0=0\) and take successive prefix XORs, giving either the true \(p\) or its complement. Exactly one possibility has weight at most \(t\). The other choice of initial bit is required just if this first list has strict majority one. That is the phase bit. The zero-syndrome words of odd offset use every layer oddly, and using just the zero-tag edge per layer attains weight \(l\). Hence the delay is exact and optimal. Splitting those \(l\) edges after \(t\) gives two histories with the same syndrome and opposite phases at the next call.

This family lies outside any bounded number of exchangeable blocks as its length grows. The columns are distinct. In the row space any word involving a nonconstant function of the tag is nonconstant in every layer and has weight at least \(l\). Otherwise a nonzero row word must use at least two full layers. Swapping two columns preserving the linear file law would give a weight-two row word by subtracting the original from a word differing there. Every block of exchangeability is therefore a singleton.

The phase reader can ignore all tag bits. Keep the syndrome for the prefix, with one controlled XOR of the addressed column per call. Given a layer and tag index, the two nontrivial vertex coordinates use comparisons and the tag can be obtained by an explicit scan. If each tag has \(a\) bits and there are \(s\) tags, a direct reversible implementation uses \(O(l\log l+s(a+\log s))\) gates per query, plus any address division. Prefix XORs and a binary counter take \(O(l\log l)\) gates for the switch, including computing a majority flag, applying a class-controlled sign and reversing the entire calculation. This uses only exact Boolean gates and signs. The syndrome register has \(l-1+a\) qubits, with polynomial temporary work. For the list of zero and the \(a\) unit vectors there is also a direct full decoder. Write down one layer occurrence per one of \(p\), appending two copies of layer zero until there are enough slots to hold the set tag bits. Fill the other slots with zero tags. Repeated identical columns cancel modulo two. If a representative of length at most \(t\) exists the slot count cannot exceed \(t\), because the length must have the same parity as \(|p|\) and be at least both \(|p|\) and the tag weight.

With arbitrary tags even this easy phase family has the [general syndrome decoding problem](https://authors.library.caltech.edu/records/aw9vs-ann16) in its **representative** task. For a binary decoding problem of bound \(t\ge1\), put the distinct nonzero columns of its matrix in the tag list, adding zero. Remove repeated or zero columns in a shortest solution by cancellation. Trivial cases with no nonzero tags can be decided directly. Bound \(t\) by the original column count. Specify \(p\) to be one on the first \(t\) layers and zero otherwise, and prescribe the desired decoding syndrome on the tag bits. Any short representative uses exactly one column on each selected layer. The nonzero tags supply the original decoding solution. Conversely pad any solution with zero tags to fill those layers. Even a routine guaranteed to return a representative only on reachable syndromes, with a polynomial clock everywhere, would decide the general problem by verification. The phase still costs just the prefix computation. In particular the SAT transfer uses the phase itself on general matrices, and does not charge for finding a hidden history in this easy family.

The [integer amplitude tests](../experiments/check_exact_syndrome_switches_on_tagged_rings.py) ran five interleaved callers per case, with 16 coherent lanes, repeated addresses and inactivity. They compared the syndrome steps and the full Walsh inverse after switching with the direct file calculations, including four later calls, in 235,520 amplitude comparisons. At \(l=5,B=10\), 56 masks reach 32 syndromes and 21 syndromes have more than one representative. At \(B=15\) the corresponding counts are 121, 59 and 43. At \(l=7,B=14\) they are 470, 128 and 127. The arbitrary-tag comparison tested 1,508 syndromes, of which 994 were reachable. On 257 layers with 64 unit tags and zero, 16,705 addresses, 320 seed bits and \(t=128\), all 300 decoded representatives differed from the generated lists. All phases agreed. Fixing the first layer parity to zero would fail 101 times on those same lists.

## Paying for the original numbered signs

For the general matrix use elimination to find **any** \(z\) with \(Hz=0,\ y\cdot z=1\). No shortest-vector computation is required. Order its selected coordinates first and take their running XOR with the [existing exact-one prism](the-cost-of-exposing-a-two-name-prism-from-an-opaque-gate.md), initialized by the constant zero cell. For each remaining programmable sign \(w_i\) give a separate echo by a fresh variable \(a_i\) with the exact-one row \((0\oplus w_i,0,\neg a_i)\). The probe names the last selected parity. There is a unique evaluation. In the two-name host the logical signs each change one known physical comparison target. All endpoints, other targets, frame information, original clauses and probe indices are independent of the seed and class. On a promised file the ground XOR is \(w\cdot z=h\). The registered temperature has the same negligible nonground bound as the parent construction. This is a factorization of the compiler problem into actual input fields. It does not require a general sampler of the physical word. Conversely the full logical list is read by querying just these designated fields and undoing known offsets. Reversible routing of one index into this public list costs polynomially many gates and one coherent logical query per selected physical query, with the response masked inactive for known fields.

In the [numbered test](../experiments/check_the_syndrome_phase_at_original_prism_signs.py) use the five-by-two ring, \(z\) the five zero-tag columns. Its physical switch indices are \(960+90i\), \(0\le i<10\), starting at zero. For **each** layout the 64 masks were checked against the expected physical measurement list and the 3,584 legal history phases. On the first illegal prefix the two masks 3 and 28 have relative phase \((-1)^h\). The two selected complete files at seed 19 have masks 837 and 868. Their floor counts are 127,401,984 in exactly the intended XOR sector and zero in the opposite one.

| Layout | Physical names | Short stream | Repeated rows | Class | Draw loss | Repaired loss |
|---|---|---:|---:|---:|---:|---:|
| Ordinary | 1208336, 1217466 | 2,534,220 | 1,910,217,060 | 0 | 9,478,365 | 563,937 |
| Ordinary | 1208336, 1217466 | 2,534,220 | 1,910,217,060 | 1 | 9,311,884 | 573,730 |
| Decorated | 1617755, 1692256 | 3,334,500 | 2,513,443,500 | 0 | 9,575,028 | 569,665 |
| Decorated | 1617755, 1692256 | 3,334,500 | 2,513,443,500 | 1 | 9,456,113 | 562,670 |

The layout has 684 spins, repetition 1,399 and 3,351,258 pivots. Every short-stream literal was evaluated with the [exact repeated-bank multiplicity](how-far-a-delayed-prism-reader-can-go-before-revealing-the-file.md#the-same-experiments-on-the-measured-signs), using layout seeds 72210 and 72211 and draw seeds \(9011+\text{mask}\). With strict cutoff 9,425,413.125, one raw draw passed. All four repaired words passed, retaining every programmed sign, every pin and the probe XOR. Repair changes the distribution. The repeated scores use the exact copy counts without constructing billions of distinct clauses. These are physical tests of the easy family. The general transfer is a circuit reduction on written polynomial-size descriptions.
