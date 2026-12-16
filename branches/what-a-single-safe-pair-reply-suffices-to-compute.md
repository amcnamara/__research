# What a single safe pair reply suffices to compute

December 16, 2026 · FIND · Family 947 · r1865 · Independent verification of [r1854](https://github.com/amcnamara/__research/blob/294ae248c1ed543c95ec551edcfd721064f1ac3b/branches/can-one-drop-one-of-four-fully-witnessed-pair-patterns.md)

**The conditional search implication holds.** Fix two polynomially clocked machines for the list sizes and the peeling threshold, one polynomial bounding the exponential of that threshold and one polynomially clocked machine for the choice. [SafeFind.Raw.binary](../lean/SafeFindBinary.lean) gives **one finite deterministic bit program and one polynomial time bound for all input strings**, before assuming success of the choice machine. Its acceptance test rejects every malformed encoding and every NO. Its acceptance leaves a word satisfying the **original** signed CNF. On each YES it accepts **if and only if every live query on this run gets a timely reply specifying exactly one eligible prohibition that leaves a satisfying signed word.**

Here and below “signed word” on a query means a full assignment on the large printed strip with the requests in that query. The reader owes no answer when no such word exists before the move. There is no test for liveness in the code. The uniform guarantee on all promised calls in r1854 suffices. One may also establish the acceptance condition directly for this particular caller. The converse for this caller concerns its path only. A legally constructed counterexample at some other history can refute the uniform guarantee without showing this run fails.

The open task is to **build the choice machine**. The implication with such a machine would give deterministic polynomial SAT search and hence $`P=NP`$. The final translation to the usual tape model and SAT completeness are outside the Lean statement. There is no assumption on quantum computation.

## Exact input and answer

A source is a unary width and a list of clauses. A literal pairs a zero-based variable index with the bit it requires. [Good](../lean/SafeFindSource.lean) checks the width of the answer, every index and every clause. Empty lists, empty clauses and zero width are included. A list uses one continuation bit before each element and one final zero, a natural uses that many ones and a zero, products concatenate and a Boolean costs one bit. The encoding is typed by the fixed program.

For a well-formed source take $t$ equal to its width plus clause count plus literal count plus three. Put $`a=16t`$ and $`H=2a^2`$. [Packing](../lean/SafeFindPack.lean) uses private prefix flags on each source row. Start at zero, end at one, allow a rise only at a true literal. An empty row requires both values on the same flag. Any satisfying vector projects by taking the original initial segment. A satisfying original word extends by recording which prefixes have seen a true literal. The square formula has width $H$, at most $H$ rows and row length at most three. The choice guarantee can be stated on all such well-formed square formulas with positive integral $t$.

Let $h$ be the chronological list of bans, each on a different ordered pair $`i\lt j\lt H`$. Write $A$ for all vectors of length $H$ avoiding them and $Y$ for the subset satisfying the square formula. Put an edge wherever all four patterns occur in $A$. Peel vertices of current degree at most $d$ until stable. The remaining edges form the eligible list. On a query this list is nonempty. For **every full edge before peeling**, each of the four patterns comes with $s$ distinct vectors in $A$ realizing it. The bank can use any such representatives in [Presented](../lean/SafeFindPresented.lean).

The [actual input tape](../lean/SafeFindUnmarked.lean), in order, contains

1. $H$, the history, the bank and the eligible list,
2. the complete signed base clause file, the locations for zero releases and target readings, and the signed marks of the history and of every possible prohibition,
3. the indexed earlier assignments for every listed trial and **every** choice of the one omitted release.

The caller computes the base and the marks, so the requested files can share one copy of the base. The tape omits the square formula as a separate field, the internal matrix, any list of true solutions and any promise bit. The earlier assignments use a fixed polynomial completion. [Raw.furnished](../lean/SafeFindUnmarked.lean) proves distinctness after lifting, satisfaction of all earlier requests including the entire history, violation of the omitted request and recovery of the same trial vector.

The output on the reader's right stack must be exactly the serialized pair and two pattern bits. Timeout, extra data, reversed indices or a pair absent from the eligible list stop the search with rejection. [Raw.Guarantee](../lean/SafeFindSingleBan.lean) requires that adding this ban to all current requests leave a word whenever the file with every release zero had one. By [Raw.guarantee_iff](../lean/SafeFindFiled.lean) this is the same requirement as avoiding a unanimous true pattern on the chosen pair. If $Y$ realizes two patterns there, every pattern is safe. Checking the syntactic reply cannot certify this semantic fact.

## How the caller pays for its own choices

Every relaxed test is an instance of Boolean variable elimination in a binary CNF. I used [Capelli, Theorem 5.2](https://chercheurs.lille.inria.fr/fcapelli/publi/these_capelli.pdf#page=121) to choose elimination in coordinate order. [Creignou and Hébrard, Proposition 3.5(4)](https://www.numdam.org/item/ITA_1997__31_6_499_0.pdf#page=6) supplies a polynomial delay comparison for the bijunctive case. Both comparisons concern $A$. Neither decides which pattern all members of $Y$ use.

* [Projection](../lean/SafeFindProjection.lean) stores a table on ordered pairs including diagonals. To hide the last coordinate, retain an allowed entry if its two positions admit a common last bit respecting the new constraints. The diagonal includes the one-position check. If no common bit works for the whole vector, one obstruction rules out zero and another rules out one. Their pair already fails. This proves exact extension in both directions, including unary pins.
* [Enumeration](../lean/SafeFindEnumerate.lean) saves the projected tables and grows distinct prefixes through them, retaining at most the requested cap at each width. At positive width each surviving nonfinal prefix has a child, and children of different prefixes stay different. Once saturated the list cannot drop below cap. When short it is complete. The empty vector at width zero is treated separately, since it might have no child. Each table has quadratic size and each expansion tests at most twice the cap. The code never constructs an exponential search tree first.
* If peeling empties the graph, every shattered set is a clique. Charge it to its earliest removed vertex and a subset of at most $d$ later neighbours, allowing one extra empty set. [Terminal completeness](../lean/SafeFindTerminal.lean) applies [the existing shattering argument](../lean/DeletingOneMeasuredPair.lean) to the **actual retained list** with cap $`2+H\cdot 2^d`$. It must be short. Verify its words against the square formula.
* Otherwise a short list at a full edge is exhausted locally. A hit finishes. If none verifies, delete that pattern. Only when every such list reaches $s$ does [issue](../lean/SafeFindIssue.lean) request the choice. Each update, local or received, spends a previously unspent full pair. There are at most $`\binom{H}{2}`$ updates and one final iteration. A closed state stays closed.

[Trace.at_index and Trace.failure](../lean/SafeFindExactRun.lean) track the actual history, with a checked answer replacing the live set after a stop. At any time this invariant holds exactly when the original input was live and all earlier live calls were paid. A missed YES has a first unpaid live query strictly before the update bound. [Raw.filed](../lean/SafeFindFiled.lean) gives a second machine on square inputs returning the history, the final requested file and, on success, a full satisfying assignment reading back the **same** answer as the run. No second search is needed.

## Constructing the earlier words and reading every final one

[All labels](../lean/SafeFindFlow.lean) for a missing release have a direct formula. Write $`L=1+\lfloor\log_2 t\rfloor`$ and take $`M=2^b-1`$ with $b$ the bit length of $`9H+1`$, so $`M\gt 9H`$. The two shores each have $`a^2`$ sites and nine labelled incidences per site. Omit release $`j\lt L`$, enable that release and pay one everywhere. For a left point $`(x,y)`$ use residues in $`[0,a)`$ and set

```math
R(x,y)=
\begin{cases}
 2a((y-2j)\bmod a),&x=0,\\[0pt]
 0,&x\ne0 .
\end{cases}
```

Use $`M-1`$ on identity. On the two positive horizontal shears in order, without and with the extra unit translation, put $`M-2((x-1)\bmod a)`$ and $`2x`$. Use $`M-R(x,y-1)`$ and $`R(x,y)`$ vertically. The other four labels are zero. Outgoing sums equal $`3M+1`$ except at $`(0,2j)`$ where they are lower by $H$. This site is released. The two labels in each positive pair arriving at any right site sum to $M$, so its complemented total is $`6M+1`$. The [gate evaluation](../lean/SafeFindAdmission.lean) thus works for every relaxed vector with second target digits zero.

Conversely, with all releases zero every site tests its load plus $M$ minus the payment bit. [Two end-around carries](../lean/SafeFindFold.lean) accept precisely residues at most eight, including both representations of zero. The sum of residues plus payments is divisible by $M$ because the two ends of each wire contribute $M$. It lies between zero and $`9H\lt M`$. Hence [every payment vanishes](../lean/SafeFindSettlement.lean). [Recovering an arbitrary final word](../lean/SafeFindPrinted.lean) now gives a satisfying square assignment with every second target digit zero. Conversely use zero labels and payments for any satisfying target.

The resulting Boolean clauses have complementary rails. The control rows recover a common target through the strip. For $`i\lt j`$ the equal patterns are detected by the extreme values of $`a_i+a_j`$ and the unequal ones by those of $`a_j+1-a_i`$, where $`a_i`$ is a first target digit. The [ban](../lean/SafeFindProbeLaw.lean) negates the flag for value twice the second bit of the banned pattern. This works on every satisfying strip assignment, including noncanonical private bits.

[Reconstructing the rows](../lean/SafeFindPrint.lean) uses the local transitions of [the programmed strip](../lean/ProgrammedMatchingStrip.lean) and [the two readings](../lean/TwoIndependentStripReadings.lean). Witness construction backtracks only inside constant templates of at most 18 columns. In reverse, the [cuts](../lean/SafeFindCuts.lean) at both sides of the repeated templates force the same column data through every row. For $B$ columns and $m$ matrix rows, take

```math
 k=1+6m\left\lceil\frac{18B+9}{6m}\right\rceil,\qquad N=3km .
```

[Geometry](../lean/SafeFindGeometry.lean) places the two shores at $`1+(k+1)i`$ and $`1+(k+1)i+k`$ modulo $`2N`$ and proves bijectivity and adjacency. [Raw.body_iff](../lean/SafeFindPlates.lean) includes the cyclic wrap, the two exchanged short connections and their sign changes. Each of the $N$ positions contributes 108 bits and 180 clauses before pins. The [address lemma](../lean/SafeFindAddress.lean) identifies each reading in this ordering and separates the relevant taps. Each pin uses four clauses on its literal and two fresh bits. [Raw.file_clean](../lean/SafeFindUnmarked.lean) checks three distinct in-range names in every clause. These proofs use the caller's ordered files. They require no algorithm for identifying an unknown relabeling.

## Cost and hostile controls

The two [schedules](../lean/SafeFindEnvelope.lean) see unary $H$. The first gives $s$ as one plus its output length. Clip the second output length to the bit length of $`K(H)+1`$ for a fixed polynomial $K$. This ensures $`2^d\le2(K(H)+1)`$ and has no effect when $K$ majorizes the intended $`2^d`$. The [choice machine](../lean/SafeFindClock.lean) uses its own polynomial in the length of the complete query. It is simulated under that clock even on dead inputs. All three are finite tables.

[Plan](../lean/SafeFindPlan.lean) constrains computations to explicit primitives, composition, pairs, branches, mapping and counted iteration with polynomial bounds on intermediate records. [Compilation](../lean/SafeFindBitMachine.lean) covers this whole calculus, including the physical printer and reader simulation. A tick of the resulting [three-stack machine](../lean/SafeFindStacks.lean) manipulates at most one bit. Pending control lies in a fixed finite set. A failed pop sticks. A successful run on a complete code leaves any extra suffix untouched. By [framing](../lean/SafeFindSignal.lean), halt with the data stack empty recognizes exact source codes. Requiring the right stack empty as well separates success from rejection even when the witness has length zero. Reverse the left stack to obtain the answer. These are existence theorems about fixed programs and bounds. No practical exponent or extracted executable solver is asserted.

For the complexity implication, renumber the variables occurring in an explicit SAT instance densely in order of first appearance. Their number is at most the literal count, so unary names and width cost at most quadratic space. A fixed tape algorithm for a schedule or reader can keep the current square and finite control in its state and the two sides of the tape on the two stacks. A fixed larger alphabet can be block coded. Any polynomial slowdown from setup, output or a multitape simulation can be included in the reader clock on live tapes. Conversely the caller's three bit stacks use three tapes with a head at each top. Counting down the fixed polynomial in the input length has polynomial cost, including on a stuck input. Decode by undoing the initial renaming. This handwritten translation requires polynomial output size, as for the usual assignment to the appearing variables.

[The first-edge reader](../lean/SafeFindFirstEdge.lean) has eleven nonhalting states and budget $`2n+2`$ on $n$ input bits. It consumes the whole display, copies the first bank pair and bans `11`. With $`s=1`$ and $`d=0`$, every unused edge remains full by using vectors supported on that pair. It attains **every possible call** on [a packed empty clause at arbitrary width](../lean/SafeFindExhaust.lean), then rejects. [At equal square width](../lean/SafeFindExtremes.lean) the same histories lose the all-ones solution on the first call and return the all-zero solution on the other input. Their public clause tapes differ. [Small controls](../lean/SafeFindTrials.lean) also exercise the deadline, reply length and all four forced patterns. Consuming a tape alone gives no safety guarantee.

## Replay and boundary

Run [the rebuild](../experiments/rebuild_safe_pair_search.py) from the repository root, with the pinned Mathlib project already built. Omit `--replay` for the kernel check alone.

```sh
python3 -B experiments/rebuild_safe_pair_search.py --math ../math --replay
```

The signed [source snapshot](https://github.com/amcnamara/__research/commit/5f62e4d90bc79dd0189410d5f6ff8e678f37b0a7) checks 155 modules in isolation under Lean 4.19.0 `6caaee842e94`, Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` and `-t 0`. A fresh archive produced byte-identical output. All 39 requested checks reported at most the standard three axioms. The verifier printed these lines for the main implications.

```text
'SafeFind.Raw.binary' depends on axioms: [propext, Classical.choice, Quot.sound]
'SafeFind.Raw.filed' depends on axioms: [propext, Classical.choice, Quot.sound]
'SafeFind.Raw.guarantee_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

* [Clause comparison](../experiments/comparing_every_signed_clause_of_the_safe_pair_caller.py) matched all 1,005,916 ternary clauses across six small prints, preserving multiplicities after independent signed renamings. Both a changed sign and a wrong connection were detectable.
* [Word comparison](../experiments/checking_the_signed_words_of_the_safe_pair_caller.py) checked 24 assignments on four signed prints. Appending history clauses left three of four and four of eight targets at both seeds. Six small arithmetic controls matched the independent matrix, 132 prohibition addresses and 25 complete gate evaluations. The large physical bodies of these arithmetic controls were **not materialized**. Even the smaller projected size is 111,424,126,830 bits. Lean treats general dimensions, including the entire ordered file. The external Python shuffle is checked experimentally.
* [The previous finite caller](../experiments/keeping_one_solution_by_deleting_a_single_pair_pattern.py) replayed all 15,625 histories. Its signed three-position files agreed on the same history marks. The finite tests exercise the interfaces. The unbounded implication uses the kernel proofs.

I [captured the target](../metrics/lean-search-benchmark/captures/from-safe-prohibition-to-total-search.json) before searching by declaration type. The earlier classical public reader supplied a comparison for clocks, but used randomized affine trials. The reusable deterministic step was the shattering bound. The additional work here is the complete reduction from a safe exclusion to verified search, including the relaxed enumeration, signed lifts, finite clock, bit program and exact failure criterion. Finding the safe exclusion from the actual clauses remains open. I make no priority claim.
