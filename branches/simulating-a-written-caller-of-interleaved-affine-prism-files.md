# Simulating a written caller of interleaved affine prism files

## Two different operations

A polynomial-time quantum caller can open polynomially many independent deferred affine files, use them in coherent superposition, choose their classes adaptively and keep their answers. **For any fixed bound on the number of simultaneously unresolved files, the final channel of the written caller has an exact uniform polynomial circuit.** Even a single live private processor for arbitrary callers at error \(1/10\) would give [ordinary SAT in BQP](what-it-costs-to-switch-an-affine-prism-file-in-private.md). The construction below reverses gates of the caller itself and supplies its output after all the reversals.

We grant the [history Gram criterion](how-long-a-coherent-prism-can-delay-choosing-its-answer.md) and the initialized-subspace rewinding argument of [Watrous, *Zero-knowledge against quantum attacks*, preliminary arXiv version 1, pp. 10–11, Lemma 2](https://arxiv.org/pdf/quant-ph/0511020v1#page=10), including the half-success calculation. The additional step is the exact success operator at *every* cut of a recursively simulated schedule. A check confined to the initial input could fail inside its parent. The earlier [clause-prefix test](rewinding-clause-prefixes.md) also distinguishes global probability from behavior on individual input sectors.

## Interface

One file has \(B\) signs, \(w=H^\top x+h y\) over the binary field, a fresh uniform seed \(x\) of length equal to the number of rows, and class \(h\in\{0,1\}\). All arrays are explicit. Before choosing the class the caller can make up to \(t\) coherent XOR calls. The signed switch fields and their two-name SAT interpretation are those of the [affine construction](what-it-costs-to-switch-an-affine-prism-file-in-private.md). The promise on every available descriptor is

\[
 y\notin\operatorname{row}(H),\qquad
 \min_{Hz=0,\ y\cdot z=1}|z|>2t.
\]

At the choice the caller supplies a classical bit. We may disclose the whole file then, hiding it from the caller if its instructions request only selected later reads. Keep the same file for all later calls. Such stored data count toward the ordinary gate and memory cost. They no longer consume unresolved slots. One can append a default choice and trace out the file if no actual disclosure is wanted.

The input includes the written circuit and a padded time bound \(T\), with at most \(W\) open, unresolved slots on every branch. Opening a slot receives an independent file from a public menu. The schedule, menu selection, choice events and slot allocation are classical, possibly controlled by previous measurements and disclosures. Quantum gates, call addresses and answer registers can retain arbitrary entanglement. Superpositions of calls across live slots can be routed by controlled calls with the budgets charged on every queried file. The no-call branch is legal. Choice in superposition is outside this statement. Split events so a single time step cannot both open and close a new file. Give each opening its own identity, for instance the time index.

Use a polynomial clock on all syntactic branches, counting matrix selection, seed generation, gates, ancillas, output and all file reads. Classical instructions guard slot counts and query budgets even on inconsistent replies. Impose a fixed inert continuation on malformed instructions. We require the menu promise on all available entries, including counterfactual paths. We do not test this promise. Ordinary clocks also bound circuit generation on invalid instances. Measurements and discards are implemented by retaining private records. Fresh copies in the computational basis dephase all declared classical outputs. Keep the records isolated until any required reversal. The construction uses the given purified gates and inverses, reversible binary arithmetic, Hadamard and the phase \(i\). It supplies the caller's final quantum output and requested classical records, correctly correlated with an arbitrary untouched reference.

## Why testing an eventual class gives the right branch

In a fixed prefix, a path with query parity \(e\) has history character \((-1)^{e\cdot w}\) with \(|e|\le t\), including a zero path for idling. The pairwise products on averaging are independent of \(h\) by the promise. The two lists of private history vectors thus have identical Gram matrices. Choosing the appropriate isometry at class selection gives precisely the joint state for a file of that class drawn at opening, including all prior query phases. This is an existence argument, with no assumption that the isometry can be synthesized efficiently.

For a particular classical branch, expand a fresh opening by summing over both classes with **unit weight per class** and averaging over the new seed within the class. Keep a term only if its class is the eventual choice on that branch. This computes the full output instrument. Indeed, for a fixed choice outcome the matching fixed-class branch has the same probabilities and conditional state, by moving that file's history isometry through operations on the other registers. This holds simultaneously for independent files by tensoring their private spaces. Keep coherent address paths together inside each branch. This also proves normalization under any causal classical choice rule, including a rule privately overriding a requested class while preserving that request in the transcript.

## Exact success at a time cut

Specify the channel of an interval on arbitrary incoming registers.

* Already open files enter as concrete classical data, hidden until the caller asks to disclose them. Obey the written instructions even if the file does not match its eventual class. An ancestor will check that match. **Never check it in this interval.**
* Resolve files opened here by the caller's choices within the interval. For a fresh file still alive at the end, use the supplied terminal class for its slot and retain the concrete file privately. Use fixed terminal classes for this recursion.
* Keep classical birth indices, public requests and slot records needed by the parent. A child need only expose these to the simulator.

The channel preserves trace even on arbitrary incoming classical assignments and arbitrary caller states by the preceding argument. We can dephase declared classical inputs, so the assertion extends to all inputs of the compiled circuit. A leaf is an ordinary gate, query, opening with its supplied class, or choice on incoming data. In particular its implementation needs no private isometry.

Bisect a nonleaf interval in time. Prepare \(W\) fair guess bits \(g\) coherently with a classical log. Invoke the compiled left child with terminal classes \(g\). Pass its concrete slots to the compiled right child with the parent's terminal classes. A slot is *used* if at the midpoint it holds a file opened in the left child. For each used slot test its guess against the first choice of **that file** in the right child, or the parent's terminal class if it survives. Ignore later replacements. For every unused slot require the guess to be zero. In particular, an old incoming file still present at the midpoint does not activate its slot for this test.

Every surviving branch of the target sum has exactly one successful guess. The concrete files and all gate products then agree. Conversely, every successful term appears in that target sum. The private guess is inaccessible during the computation except through the prescribed file operation. If \(\mathcal E\) is the target channel, the accepting instrument on the retained outputs is therefore

\[
                    2^{-W}\mathcal E.
\]

This equality also holds with an untouched reference. For a purification \(U\) of the attempted computation, acceptance projector \(\Pi\), and projection \(\Delta\) onto zero on the *new workspace alone*, taking traces and polarizing yields

\[
                \Delta U^\dagger\Pi U\Delta=2^{-W}\Delta.
\]

There is no reflection about the caller's unknown input. Each child may retain arbitrary purification garbage since its parent uses only its specified channel and reverses the whole written circuit when needed.

In fact every fixed mismatch vector has the same scalar weight. For a used slot flip the actual class delivered by the corresponding mismatch bit at the time of choice, leaving the request recorded. For an unused slot set the otherwise irrelevant guess to the prescribed mismatch bit. The status of a crossing file is known by the midpoint. These are causal overrides of the preceding branch argument, with the same clock and legality guards. Thus any initial subset of guess checks has success \(2^{-k}\) for \(k\) tested bits. For a fixed known schedule, an arc already assigned a class by an ancestor may instead carry that class down to its opening. Only arcs with an opening in the left and a choice in the right need new bits.

## Exact normalization and cost

Write \(p=2^{-k}\) for the success scalar of an attempt and \(Q=U\Delta U^\dagger\). On \(v=U\Delta v_0\) we have \(Qv=v\), \(Q\Pi v=pv\). The following operations turn the good component into the full output up to a constant phase.

* For \(k=0\) do nothing further. For \(k=1\) apply phase \(i\) to the good subspace followed by phase \(i\) on \(Q\). The bad coefficient is \(1+(i-1)(1+(i-1)/2)=0\).
* For \(k=2\), apply \((I-2Q)(I-2\Pi)\). This returns exactly \(-2\Pi v\). The [Lean identity](../lean/CrossingSlotWeights.lean) checks this vector equation from additivity, the additive cancellation laws and those projection identities. It does not assume a pure known input. Build in lean/ with the pinned Lean 4.19.0 using `lean --trust=0 -DwarningAsError=true CrossingSlotWeights.lean`. The axiom report for CrossingSlotWeights.quarter_reflections is empty. The branch calculation is separate.
* Each of these two nontrivial cases uses three total invocations of \(U\) or \(U^\dagger\). Grouping bits in pairs and optionally one singleton therefore uses \(3^{\lceil k/2\rceil}\) invocations. The mismatch calculation proves the conditional scalar needed at every stage. This already suffices for constant width.

A sharper exact bound is \(O(2^{k/2})\) even when only the whole event has a known scalar. Take \(\theta=\arcsin\sqrt p\). After \(j\) ordinary reflection rounds the good vector has relative multiplier \(r_j=\sin((2j+1)\theta)/\sin\theta\), using the opposite global sign for the second reflection. This follows directly from the two projection identities above by following the good and bad coefficients. Compute the first \(j\) with \(a=p r_j^2\ge1/2\) by

\[
  r_{-1}=-1,\quad r_0=1,\quad r_{j+1}=(2-4p)r_j-r_{j-1}.
\]

For \(k\ge3\) the first crossing takes \(O(2^{k/2})\) rounds and has positive multiplier. Put \(d=2^k\). Use a binary coin register with branch weights

\[
       u=\lfloor d/a\rfloor/(4d),\qquad
       v'=d(1/4-u a),\qquad 1-u-v'.
\]

All three are nonnegative dyadics, \(u\le1/2\) and \(v'\le1/4\). Run the amplified trial in the first branch, the original trial in the second, and declare failure in the remainder. The success scalar is exactly \(u a+v'p=1/4\). The two passing vectors are fixed multiples of the same good vector, so the additional coin separates from it. One outer two-reflection update now suffices. There are \(3(2j+1)\) uses of \(U\) or \(U^\dagger\). A conditional reflection on \(Q\) needs only a controlled initialized-work phase between unconditional inverse and forward circuits. The dyadics use \(O((1+j)k)\) bits and polynomial arithmetic in that length. Controlled zero tests and coin comparisons use linear-size reversible Boolean circuits with reusable clean scratch.

Along a balanced path let \(K\) be the sum of the numbers of guessed bits. The total description and implementation costs are bounded by a polynomial in the written size and \(T\), times \(2^{O(\max K)}\). In this accounting a forward and reversed occurrence can reuse the same child workspace, zero tests are linear in that workspace, and the local dyadic scratch is charged at every node. In particular \(\max K\le W\lceil\log_2 T\rceil\). With two slots and a power of two number \(T\) of elementary events the padded construction calls leaf circuits \(T^{\log_2 6}\) times. This is a polynomial for arbitrarily many files. A uniformly bounded time for generating the original caller, a total valid family and a decision gap on all inputs suffice for a BQP language. Under the external premise P = BQP this would be an ordinary polynomial-time language. The argument gives no such caller for SAT.

## When many simultaneous choices need only one later bit

Here is a distinct control with \(n\) simultaneous unresolved files. Each file has a local initial block ending in a public bit \(p_i\) obtained from its allowed query prefix. No further use of that file is needed until a common bit \(r\) is measured later. The subsequent choices are \(h_i=p_i\oplus r\). Earlier measurements may change the qubit used for the later measurement. Every choice vector may occur, yet only two completions need be considered after observing the prefix.

Guess \(r\) once. Within each block guess its class, run the prefix and compare with \(p_i\oplus r\). This local comparison is a half-success event on every input for either guessed \(r\), by the fixed-branch calculation. Normalize it immediately and hide its retained file. After the last block run the actual measurement of \(r\), compare the global guess, then carry out the releases. The outer success instrument is again half the desired one because precisely one guessed bit matches each branch. Three uses of the outer trial, each with three uses of each local attempt, give \(9n\) local attempts. One can charge a short list index in the same way when each index specifies a causal class rule, every actual transcript has a unique matching index and the final comparison rejects all other indices. The ability to list the choices only *after* observing an entire history does not itself provide a local rule to use inside the blocks.

## Replays and failure controls

All files below run with Python 3 using only the standard library.

* [Exact interval simulation](../experiments/rewinding_a_known_caller_with_live_affine_prism_slots.py) and [branch comparison](../experiments/check_entangled_interleaved_affine_prism_callers.py) compare complete qubit Kraus operators and classical outputs against independent expansion before tracing any reference. Three files open in a chain with slot reuse. A measurement may change the disclosure order or remove an opening, and later gates use earlier replies. The adaptive ten-sign [tagged ring](../experiments/tagged_rings_for_exact_affine_prism_switches.py) followed by two parity files gave 7,936 nonzero paths, including 512 retaining Schmidt rank two on a Bell pair, three release orders and 61,449 interval effect checks. The fixed and adaptive parity-only controls gave 1,344 and 992 paths. Four terminal default vectors and 128 concrete incoming configurations passed. The tests enumerate branch instruments and apply the exact update, without constructing the full reversible circuit matrices.
* Conditioning only on the guesses of occupied slots is unsound. When a Hadamard measurement decides whether one file opens, this shortcut has success operator \(\left(\begin{smallmatrix}3&1\\1&3\end{smallmatrix}\right)/4\). Padded two-bit testing gives \(I/4\). A separate budget failure uses two probes on three-bit parity. The first recovers the parity of the first pair, the second the last bit. Matching the measured parity or its opposite then succeeds on eight or zero of the eight files.
* [Exact dyadic checks](../experiments/check_exact_dyadic_rewinds_at_the_affine_slot_boundary.py) directly iterate the signed two-axis reflections through width twenty. At width twenty the construction uses 402 inner rounds, 14,493 coin bits and 2,415 invocations. For the schedule A opens, B opens, A is chosen, C opens, B is chosen and so on, 64 files cost 34,992 leaf invocations with known arcs or 279,936 with two padded slots. For 2,048 files these counts are 242,809,488 and 2,176,782,336. They are recurrences, not experimental gate timings. Guessing all classes at once succeeds with probability \(2^{-n}\) on this schedule before any amplification.
* [Correlated-choice comparison](../experiments/check_transcript_lists_of_interleaved_affine_choices.py) uses one coherent two-lane phase call on each three-bit parity file. The recorded bit is the XOR of lanes zero and one. The qubit undergoes a Hadamard and a phase controlled by that bit. A fair branch either measures the resulting qubit or draws a fresh bit. All files are retained and their last signs are read in reverse order after the global comparison. At five files all 32 choice vectors occur. Every observed prefix permits exactly two vectors. All 4,096 full branch operators and the success effect agree.

The comparison relies on explicit, reversible descriptions, independent hidden seeds, classical choices and exact prefix privacy. It does not cover a live service for an opaque caller. In particular these circuits provide no reusable private disclosure operation on the common idle state of the SAT transfer.
