# Crossing the last tape writes on a frozen column

**CLOCK.** Suppose the proposed predictor survives the [fixed verifier](one-fixed-verifier-that-waits-for-an-actual-error.md#exactly-where-progress-could-stop). Consider the actual run on one of the ordinary inputs constructed below. It must reject. Split its time line into $H$ nonempty consecutive blocks, with the cuts anywhere. Allow a different $s$-bit circuit to generate its records on each block. Write $L$ for the arbitrary data bits in this input. A sufficient condition for a real discrepancy, with a fixed positive power to spare, is

```math
H s^C + L s^{C-1} \le m^{1-\epsilon}.
```

Here $m$ is the raw payload size, $`N=m^E`$ is the **whole** input length, $`T=(N+2)^k`$ and $`C=Ek`$, with $`E=i+8`$ on the frozen interval of index $i$. Use $`s\ge\lceil\log_2(T+2)\rceil`$. Circuits output the state, head positions, symbols read and times of the previous visits, at a supplied time. All these are the ordinary computation on the original tape contents. The last transition determines the output, with stationary halts and timeout rejection. For each fixed column and each of the modes below there is one payload program for all sizes. The assertion holds for every fixed choice of  For each fixed column and each of the modes below there is one payload program for all sizes. The assertion holds for every fixed 0\lt\epsilon\lt1`$ at all sufficiently large $m$ and for any circuits satisfying the condition on the indicated actual run. A discrepancy can occur at the main input or one of its shorter tests.

There is no assumption about finding the cuts or the circuits. The verifier guesses them, and a correct guess works even if the proposed predictor is unreliable on the smaller inputs. I do **not** know how to prove the inequality for a general program. Below, the consequence for an approximate description is substantially stronger than the bound obtained by [storing all corrections together](why-the-frozen-test-must-be-allowed-to-select-a-member.md#what-a-counterexample-to-the-selected-test-would-imply).

## Two blocks at a time

Grant the use of time blocks and previous tape contents in simulations, as in [Williams, Section 3.1, Theorem 3.2 and the computation graph](https://people.csail.mit.edu/rrw/time-vs-space.pdf#page=6). There the simpler graph uses an oblivious simulation. We need the description cost of the **given** machine on this input. Changing its implementation or its time cuts could change that cost.

Use one head per tape, moving by at most one. There is a fixed number of tapes. Consider the positions touched during a block on just one tape. They constitute an integer interval. For each position keep the number of the most recent block that touched it, or zero if still initial. This auxiliary map has a short description, although the individual tape symbols might be complicated.

* Start with a constant map over all possible positions. A common offset accommodates negative addresses.
* For a block visiting $`[l,r]`$, report every intersection of this interval with an old constant run of the map. Each report gives a range and the source block number. Overwrite the interval by the new block number.
* One intersection report will require one smaller question involving this block, and at most the one reported earlier block.

Over all $H$ blocks this costs at most $`3H-2`$ reports. In one overwrite let $d$ be the number of old boundaries internal to the interval, accounting for $`1+d`$ reports. They all disappear. At most two new boundaries are inserted, one at each end. Since the last insertion is never needed, summing gives the bound. If the initial map has $B$ extra boundaries to distinguish data segments, add just $B$. This is a bound on the sum. With center at zero, take intervals of radii $`H-1,H-2,\ldots,1,H`$ in order. Every block can walk from the center to both ends and back. The last block costs $`2H-1`$ reports and the sum is $`3H-2`$.

Guess the interval endpoints per block and tape. Check that the head stays in the interval, and require witnesses to both endpoints there. Correct local motion verifies that the intermediate positions were also reached. Other tests check initial state and heads, legal fields, adjacent transitions including the seams between blocks, and final rejection. For these control checks each transition uses the purported read symbols in its own record.

For a report about a spatial range, consider every time $t$ in the current block whose head is in the range. Use these rules for the previous-visit field of that tape.

1. A claimed earlier time $u$ in the **current** block must have the same position, with no later visit before $t$.
2. Otherwise, $t$ must be the first visit there in the current block. On an initial report the field must say initial. On a noninitial report the field must give a visit $u$ at the same position in the **reported** block, with no later visit there in that block.
3. The read symbol must be the initial content or the symbol written at $u$, accordingly. The latter is given by the ordinary transition function applied to the record at $u$.

The sweep rules out a visit in any intervening block. Indeed each earlier block containing the position has number at most that of the reported source. This proves the global previous-visit test. By induction on time, every read is then the genuine one and all predicted transitions are genuine. Checking that *some* older block wrote the claimed value would admit the false acceptance in the replay below.

A defect at a report can be witnessed by the time affected and at most one skipped visit. The same bounded number of time indices suffices to witness a control failure. A check needs at most two block descriptions. It does not need a circuit computing random access to the tape contents after each block. Attaching the correct earlier block is essential. In a memory with arbitrary jumps, an earlier interval may include holes. In that model an intervening block touching just cells zero and two could hide the old source for cell one.

## Payment and the actual error

The main inputs use the [ordinary self description](when-a-shorter-question-finds-a-real-error-on-the-same-clock.md#what-has-to-fit). A fixed program $G$ receives its own text, the binary parameters and $L$ data bits, with the balance of the length $m$ in unary time. In particular the full word has the original header, then the entire required zero gap. Single data bits for optional modes are included in $L$. For $`L=0`$ this gives a single specified word at each $m$. More generally the test below concerns each actual choice of the data, which can enter the computation through their own input cells.

The initial tape has a fixed number of simple regions determined by the texts, padding and parameters. Divide the arbitrary data region into chunks of at most $s$ bits, including their addresses. Distinguish these chunks in the initial map. An initial report can now test one initial read by using the supplied chunk or by simple index arithmetic. The total number of report and control questions is $`O(H+1+L/s)`$. All time, position and size fields fit $`O(\log(T+2))`$ bits.

The program guesses the sizes, partition, endpoints and circuits. It first checks the format and the coverage of all times. The sweep itself is inexpensive. For example on a random access machine retain a sorted tree of interval starts, cutting twice and deleting the reported old runs before a single insertion. Keys and record indices have logarithmic length. The total number of dictionary operations is linear in the number of blocks and reports plus the initial pieces. One implementation uses a binary trie on the position bits with parent links. A predecessor or successor search, insertion or deletion visits logarithmically many nodes. Use sequential labels for newly allocated nodes. On fixed tapes guess the transcript of the memory accesses, check the program steps in order, and sort the reads and writes by address and time to enforce every initial value and subsequent read. A logarithmic number of merge passes adds only logarithmic factors. The same method pays for copying the requested circuits and chunks to the outgoing questions. Only a branch with a correct transcript may accept. The main text and data are checked by ordinary scans. These costs are bounded by $`(Hs+L)\log^{O(1)}(T+2)`$. This charge concerns preparation, with the simulations below paid separately.

For each report or control, ask about a defect by running the very same predictor $p$ on a smaller universal word. The payload code only needs to guess indices, evaluate a constant number of explicit circuit descriptions and check the failed rule. As in the [local circuit check](when-a-shorter-question-finds-a-real-error-on-the-same-clock.md#local-proofs-on-the-actual-input), guess gate values and sort wire references. Take a common sufficiently large raw size $`r=s\log^{O(1)}(T+2)`$ including the input and unary time for this nondeterministic computation. The full size of the question is $`r^E`$. Each call costs $`O((r^E+2)^k\log(T+2))`$, including tape construction, counting time and clearing work tapes between calls. Accept if all predictions are negative. Require $`r\lt m`$ and $`r\ge\log_2(T+2)`$ on every completing branch, even for guesses with no intended interpretation. Use the real clock for all calls.

The total cost for honest descriptions is

```math
O\big((H s^C+L s^{C-1})\log^{O(1)}(T+2)\big).
```

Under the displayed hypothesis this is $`o(m)`$. Also $`L=o(m)`$, so the main program receives $`m-o(m)`$ steps. Either limit on $r$ can be enforced without losing the claimed cases. For all sufficiently large $m$ even the shorter words lie beyond the start of the proposed permanent interval. The outer verifier continues to use its fixed exponent six. All proposals run within its unary allowance or are cut off.

If the predictor agrees on all these auxiliary words, the main program accepts only on a proved rejection. Conversely if the prediction at this main word is negative and the stated block descriptions exist, they make the main program accept. Either sign is therefore incompatible with agreement. More explicitly, on a rejecting run with these descriptions, prepare its true reports. A positive prediction at one of those reports is a false positive there. If they are all negative, the main prediction is a false negative. A positive main prediction is either a direct error or admits a completing branch. In the latter case some report on that branch must be faulty and was wrongly called negative. No semantic oracle is being paid for by a short equation. A private oracle value has no ordinary transition check here.

As a control on the role of the pointers, allow $G$ a mode using records with just state, head positions and read symbols. Keep the endpoint witnesses. A failed read now has an existential choice of $t$ and proposed last visit (or initial), a wrong symbol there, and **absence** of an intervening visit in the one or two relevant time ranges. The defect machine itself can run $p$ on one further smaller word asking for such an intervening visit. Include the exclusion of any earlier visit in the current block when the proposed source is external. For a proposed initial read the report must be initial. The exact bands ensure the reported prior block really contains the position when required. The raw size of the innermost question is $r$, and that of the middle question is $`r^C\log^{O(1)}(T+2)`$ with sufficient unary time. Ensure strict decreases and growing minimum size as before. The bound at the top now uses $`C^2`$ in place of $C$. If there is agreement on both lower sets, the same implications hold. An incorrect prediction at either lower level is itself an actual discrepancy.

## How many wrong rows can a circuit hide?

Take $`L=0`$ and the mode with previous visits. Suppose a single $s$-bit circuit gets every record right except at $e$ arbitrary time indices. Increase $s$ to at least a suitable constant times $`\log_2(T+2)`$ if needed. Divide into consecutive blocks so each contains at most $`\lfloor s/\log_2(T+2)\rfloor`$ errors. On each block, store a list of exceptional indices and the corrected records. A multiplexer for these entries added to the old circuit costs $`O(s\log(T+2))`$ bits including wires. The number of blocks is $`O(1+e\log(T+2)/s)`$. Thus

```math
s^C+e s^{C-1}\le m^{1-\epsilon}
```

suffices for a discrepancy. For example, take $`s\le m^{1/(2C)}`$ and $`e\le m^{1/2}`$, up to logarithms. The larger exponent on the left is $`1-1/(2C)`$. Storing $`m^{1/2}`$ arbitrary corrected records in a **single** lower call instead would already exceed that call's safe size. This comparison is about the literal patch list. An alternative small circuit for the corrected history could bypass it.

Consequently the [printed record language](why-the-frozen-test-must-be-allowed-to-select-a-member.md#what-a-counterexample-to-the-selected-test-would-imply), now made from the no-data words of this new program, would have the following property under eventual agreement just on these tests. At every sufficiently large bit length $l$, every Boolean circuit with at most $`2^{\alpha l}`$ bounded-fan-in gates errs on **more** than $`2^{\beta l}`$ addresses, provided

```math
\alpha,\beta\ge0,\qquad
C\alpha\lt 1/C,\qquad
\beta+(C-1)\alpha\lt 1/C.
```

Indeed choose $`m=2^{\lfloor(l-3\lceil\log_2 l\rceil)/C\rfloor}`$ and pad the record stream with zeros to $`2^l`$ bits. The table still prints in $`2^l\mathrm{poly}(l)`$ time. A putative circuit with that many gates and at most that many errors gives the row generator by copying it for each of the logarithmically many row bits. Each bad row costs at least one wrong bit. The description fits $`2^{\alpha l}\mathrm{poly}(l)`$, so the two strict inequalities give the required slack in $m$. This is a small fraction of the whole table. It is conditional and gives no general hardness result for the class.

One ordinary example tests the charge for data which do not have a known short selector. Use the [one-pass parity machine](when-a-shorter-question-finds-a-real-error-on-the-same-clock.md#a-live-accumulator-on-which-giving-the-values-costs-more), now with a **single** free string of length $`\lfloor\sqrt m\rfloor`$ and a correcting bit to make the full parity even. Its exact records consist of a few simple intervals and one data interval with completely arbitrary prefix parities. Even using singleton blocks on that interval gives $`H=O(\sqrt m)`$ and $`s=\log^{O(1)}m`$. The bound applies to every such word. In contrast, put $`b=\lfloor m^{1/(2C)}\rfloor`$. For any fixed generator with $b$ advice bits and at most $b$ probes to the actual input per requested prefix, the earlier block-parity argument on the first $`8b^2`$ free bits bounds the successful fraction by $`2^{1-\lceil b/2\rceil}`$. Fix the remaining data first. The extra factor of two grants the correcting bit even before probing. This comparison does not make parity a viable SAT algorithm. The elementary special case with zero data would suffice to defeat this machine if the observer chose only one input.

## Evidence and limit

[LastWriteAcrossClockBlocks.lean](../lean/LastWriteAcrossClockBlocks.lean), signed at `8f6352f49`, proves the label bound, the no-skipped-visit inference and the sharp upper count. The three declarations passed Lean 4.19 at trust zero with standard axioms. The finite machine, dictionary costs, circuit and class consequences above remain mathematical arguments.

The [block checker](../experiments/check_clock_blocks_on_original_reads.py), signed at `eb28384ba`, compares $`111{,}110`$ interval maps with a literal array. The nested example costs $190$ reports on $64$ blocks, with $127$ on the last one. It checks $`2{,}304`$ true and $`2{,}304`$ false outcomes over all subdivisions of eighteen eight-step runs in both pointer modes. Its altered-input checks include $`21{,}504`$ pointer edits and $`1{,}184`$ narrowed bands. The three-step stale-source forgery flips the final bit under a rule allowing any earlier source. The actual test rejects the forgery across all eight cuts and modes. The harness also tests $`24{,}570`$ patch divisions and $89$ exponent examples before logarithmic factors. It operates on explicit rows and enumerates the bounded indices. No simulation on astronomically long padded tapes was attempted. Both checks passed in a clean signed archive.

```sh
lean +leanprover/lean4:v4.19.0 --trust=0 -DwarningAsError=true lean/LastWriteAcrossClockBlocks.lean
python3 -B experiments/check_clock_blocks_on_original_reads.py
```

A trial using a much **longer** question asking whether the program accepts any member of a family would help if one could certify rejection of that longer question. Its own clock has grown. This merely moves the unsupported premise. The direct test above instead requires only a subdivision of the actual run. Even with arbitrary cuts, I have no proof that a cheap subdivision or any other short proof must exist.
