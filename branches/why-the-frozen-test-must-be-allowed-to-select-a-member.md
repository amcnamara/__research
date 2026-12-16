# Why the frozen test must be allowed to select a member

**CLOCK.** The [shorter question](when-a-shorter-question-finds-a-real-error-on-the-same-clock.md#extracting-the-error) can fail on **all its actual inputs**, including all the lower questions, if the proof must work at once on the whole family. A single ordinary program realizes this failure. Allowing a proof to select just one member defeats that program. Finding a general counterexample even to the latter test would have a substantial further consequence, proved below.

Use the earlier notation. The raw length is $m$, the full length $`N=m^E`$, the actual clock $`T=(N+2)^k`$, and $`C=Ek`$. Take $`0\lt\delta\lt 1/C`$, $`b=\lfloor m^\delta\rfloor`$. Cap the number of premises of an implication at three and the number of distinct Boolean names in one assertion at $b$. A bounded list of facts can always be combined via successive conjunctions. There are no freely definable new Boolean names. Use the actual time, tape, position, state, read and input names. In the common test the repeated input bits are variables. In the selected test a short circuit can also specify them. In both tests they occur twice, and the program in the main payload treats their values as irrelevant to its own verdict.

## A program that answers the common test correctly

Use one extra tag at the start of the inner input $z$ of the main payload and likewise in the lower payload. The main tag is zero and the lower tag is one. In the main input put the two consecutive copies of the free string immediately after this tag. Store the fixed metadata at the end with the graph side length in reversed self-delimiting form as its last field. All lengths and program texts are still recoverable. The main program can read its input backwards to find the metadata. The number of free bits is $`R=8b^2`$.

Use this ordinary opposing program, with $k=3$.

1. Strip its two header fields and scan through the zero gap. The next one starts a nonempty program encoding. Skip this program, count the unary length of its input and read the tag. Accept immediately on a lower tag.
2. On the main tag, read the first six free bits. Reject immediately unless their sum is odd.
3. Continue on a three-dimensional torus of side $`n=\lfloor b^{2/3}\rfloor`$, with $`n\ge 3`$. Its $`3n^3\le R`$ undirected edges use distinct free bits. The first six are the edges incident to the origin. In a fixed order test all remaining vertices for **even** incident sum, accepting if all tests succeed.

A counter for the input length can use a unary tape. The length field and the reversed metadata locate the edge block. Edge indexing, including moving the six special entries first, takes polynomial time in $`\log m`$ per access. The program can rescan the input for each access, using addresses independent of the data. Even $`O(N^2\log^{O(1)}N)`$ steps fit for all large inputs. On the early branch it needs only the two fixed header fields, the long zero scan, a fixed program encoding, a run of ones, a delimiter and seven bits. Fix ordinary behavior on other inputs arbitrarily. The program needs no copy of its own text. Use its actual header at an occurrence in the enumeration.

The program rejects on **every** main word. Each edge contributes twice, whereas the requested total is odd. Its predictions on all defect words are positive. Thus the payload program has no accepting branch, so all main predictions are correct.

It remains essential to show that **every lower prediction is also correct**. That is precisely where the common restriction matters.

## No common proof, even one of unrestricted length

Use a virtual execution which takes the successful exit at each parity test. All motion and addressing are then fixed. A state in the middle of a test depends only on the at most six data bits at that vertex. Store the running parity in the finite control and clear it at each vertex. No data-dependent counters or temporary copies are needed. Use a read-only input and separate work tapes. Inspecting irrelevant cells en route does not change any movement or retained value. Each tableau name now has a Boolean value depending on at most six edge bits. Unused free bits can be set to zero in this valuation. The final answer on the virtual path is always one. Each input equation and each ordinary transition is correct except possibly at the decision to continue past a violated vertex. At that decision include all six incident bits in the view. This restriction to the real machine names matters. An arbitrary auxiliary XOR of all observed discrepancies would not have the same local interpretation.

For a set $S$ of at most $`24b+6`$ observed edges, remove those edges. A unique component contains more than half the vertices, for all sufficiently large $b$. Indeed, route every ordered pair of vertices along the positive directions, changing coordinates in order. Each edge lies on at most $`n^4`$ paths. Its two fixed coordinates prescribe two coordinates among the source and target pair. With no strict majority component there are at least $`n^6/2`$ disconnected ordered pairs, which would cost at least $`n^2/2`$ deletions. We have $`24b+6=o(n^2)`$.

Admit on $S$ the restrictions of full assignments with exactly one failed parity check, at a vertex in this majority component. These restrictions exist. The all-zero assignment fails only at the origin, and toggling a path moves that failure to any vertex. On increasing $S$ to a permitted $`S'`$ the majority component can only shrink. Any old admissible restriction extends by moving its failure inside the old component to a vertex of the new one. This changes no old observed value. Restriction in the other direction also preserves admissibility.

Induct on proof lines. Each line must hold in the virtual execution on every admissible restriction to the edge bits used by its names. To apply a rule, extend the view to the names of the line and up to three premises, and include six additional bits if needed for a checked transition. This uses at most $`4\cdot6b+6`$ edges. Every vertex with all six incident edges observed lies outside the majority component after removing them. Hence the relevant axiom holds. For a consequence, restrict the enlarged assignment to each parent. By induction the premises hold on a single valuation, so the conclusion does too. The final rejection line is impossible. No restriction on the number of derivation lines was used.

The [edge pursuit characterization of Galesi, Talebanfard and Torán, Theorem 7 and Corollary 8](https://eccc.weizmann.ac.il/report/2018/170/download/) and the [archived moving defect](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md) motivate this check. The extra issue here is whether the actual computation introduces a name that defeats the small views. On this particular program every name has the stated interpretation. This yields an ordinary program agreeing on the restricted test, without claiming that it can predict arbitrary payloads.

## Same program, selected member

Allow the earlier selector. Choose the all-zero free string, and include those equations in the proof. Then the first six data bits alone force an immediate rejection. This path has an indexed proof with description size polynomial in $`\log m`$. The header and the program field have fixed lengths. During the long gap the head advances one step per zero. The only growing counter before the early test is unary, advanced once per unit of the length field. Index arithmetic gives the head locations, the marked cells on that counter and the state at each step. The six data reads and the rejection are fixed, and the halted state persists through $T$. Initial facts, update equations and their consequences in time and cell order suffice. The explicit construction for arbitrary compact records below gives another way to make this schedule. Hence for all large $m$ this proof fits $b$.

The lower input encoding this valid proof is a real false positive. All main inputs still have the right prediction. The two formats can be distinguished by an additional parameter after the data, which the opposing program ignores. The **choice to allow** a member-specific proof changes the test on one ordinary header.

## What a counterexample to the selected test would imply

Suppose one fixed ordinary header at one fixed index answers the selected test correctly at every sufficiently large $m$, **only** on these main and lower words. Fix $`\delta`$ as above. Then for every constant $`0\lt\gamma\lt\delta/C`$ a particular language in $`\mathrm E`$ requires Boolean circuits of more than $`2^{\gamma l}`$ gates at **every sufficiently large** bit length $l$. The language describes the attempted predictor on the all-zero members. Its entire table at length $l$ can be printed in $`2^l\mathrm{poly}(l)`$ time.

Here and below $`\mathrm E`$ denotes deterministic single-exponential time, and the $E$ in the padding exponent is an integer. This implication does not assume agreement with $U$ everywhere or a complexity collapse.

Record the following stream on the all-zero member at payload length $m$. Pad halts by stationary transitions. For each time from zero to $T$, include the state, each head position, the corresponding symbol read, and the previous time the same tape position was visited, or a distinguished initial marker. Use $`O(\log T)`$ bits per row. A stationary halt can be recorded in the same way. The stream can be printed in $`O(T\log^{O(1)} T)`$ time by direct simulation. For example keep the last visit alongside each symbol in a fixed-length block, moving at most one block per simulated move.

**Persistence claim.** A circuit of $s$ gates for indexed bits of this stream gives a local proof of rejection of description size $`O((s+1)\log^{O(1)}T)`$ when the recorded answer rejects. The input word is specified by its binary parameters, texts, fixed runs and zero data. No generator giving random access to every past tape cell is assumed.

* Order the proof by time. At time $t$, first derive the state and all head marks. The local equations and the preceding control and direction facts give these values at every position, including unmarked ones. Use predetermined slots for every possible position, even when a single position is marked.
* To derive the symbol read at one head location $j$, let $u$ be the recorded previous visit to $j$. Use a rectangular set of slots indexed by $t$ and a second time running from the initial marker through $T$. If there is no previous visit, begin with the initial symbol at $j$. Otherwise use the actual derived write at $u$ to obtain the symbol at $j$ at time $`u+1`$. For each intervening step, use the earlier unmarked head fact at $j$ and the actual cell update to propagate that symbol. Combine with the marked head at $t$ to derive the read. Put tautologies in unused slots. Simply finding an earlier write of the claimed value would not suffice.
* Derive the transition and writes for step $t$ from the reads and the finite control. This completes the induction, with a terminal test of the acceptance bit. Each use of a fixed number of facts can be split into steps with at most three parents.

The schedule has polynomially many lines in $T$ and each address has logarithmic length. It needs only row $t$, a constant number of other indexed rows per slot, comparisons and arithmetic on logarithmic-length fields. Reconstruct each needed row by parallel copies of the indexed-bit circuit. This costs $`O((s+1)\log^{O(1)}T)`$ description bits including wiring, since the only case of interest has $`s\le T`$. The proof uses the real previous visits. If a visit were skipped, a required unmarked head fact could fail. A lower verifier checks the indexed **derivation** and never has to take the previous-visit records on trust.

By the [error extraction](when-a-shorter-question-finds-a-real-error-on-the-same-clock.md#extracting-the-error), main predictions must all be negative. So the selected computation rejects. There is no proof of that rejection within $b$ description bits.

For each sufficiently large bit length $l$ take

```math
m=2^{\left\lfloor(l-3\lceil\log_2 l\rceil)/C\right\rfloor}.
```

Pad its record stream with zeros to exactly $`2^l`$ bits. This fits eventually, since $`T=(m^E+2)^k=O(2^l/l^3)`$. Use zero tables at the finitely many exceptional lengths. The language returns the bit indexed by its input. Its deterministic printer has the stated time. If at any sufficiently large $l$ it had a circuit with at most $`2^{\gamma l}`$ gates, the persistence claim would give a proof using

```math
2^{\gamma l}\mathrm{poly}(l)\lt
\left\lfloor m^\delta\right\rfloor
```

bits, since $`\log_2 m=l/C-O(\log l)`$. This is impossible under the stated limited agreement. The comparison uses ordinary bounded-fan-in Boolean gates with arbitrary fan-out, depth and length-specific wiring.

Full permanent agreement would already imply $`P=NP`$. In that case a different exponential circuit lower bound in $`\mathrm E`$ follows easily by constructing a hard truth table one bit at a time. Given its prefix, ask whether some completion differs from every small circuit. That is a polynomial-hierarchy question in the table length, solved in polynomial time under the collapse. Counting supplies a first completion for sufficiently small exponential circuit rate. The [hard truth table problem of Korten](https://arxiv.org/abs/2106.00875) is a useful comparison. Here the necessary hardness concerns the **actual execution stream** and follows just from agreement on the selected test. It does not give an unconditional lower bound. Equally, the absence of a short proof of rejection has not been ruled out. This is where the attempt to build an equally explicit surviving program for the selected test stops.

## Checks

[MovingDefectAtAClockedRead.lean](../lean/MovingDefectAtAClockedRead.lean) at `de4078acd` proves motion along an unseen trail and the exclusion of a final false conclusion under the stated locality, extension and inference premises. Lean 4.19 at trust zero reported no axioms for `move` and only standard axioms for `noCommonProof`. The torus bounds, actual implementation of the virtual path, code generation, size and circuit consequence are handwritten.

The [finite selection check](../experiments/check_selecting_a_member_on_the_frozen_column.py) at `79ba5a39d` checks all $4096$ assignments on a small cube, $299$ views and $804$ one-step extensions, then $280$ pairs of torus views, including $276$ actual moves and $224$ fully observed vertex checks. It compares both tags on $54$ encoded examples and checks $251$ independent width scales. Short program tags and a reduced exponent permit explicit parsing. These small examples do not instantiate the large-width theorem.

The [compact record control](../experiments/check_persistence_from_compact_clock_records.py) at `ccf6c7c19` covers $108$ one-tape runs with $65$ negative and $43$ positive outcomes. It checks $`102{,}456`$ head and $`52{,}272`$ read slots, rejects $`86{,}760`$ single-field changes and tests $80$ table sizes. The stale-visit example supplies a matching earlier write but fails the intervening check. This tests schedule semantics without assuming a small generator for arbitrary computations. Both scripts and the Lean file passed in a clean signed archive.

```sh
lean +leanprover/lean4:v4.19.0 --trust=0 -DwarningAsError=true lean/MovingDefectAtAClockedRead.lean
python3 -B experiments/check_selecting_a_member_on_the_frozen_column.py
python3 -B experiments/check_persistence_from_compact_clock_records.py
```
