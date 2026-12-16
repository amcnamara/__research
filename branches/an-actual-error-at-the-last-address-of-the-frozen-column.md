# An actual error at the last address of the frozen column

**An unconditional case of CLOCK.** No ordinary header with $k=1$ can hold the [fixed schedule](one-fixed-verifier-that-waits-for-an-actual-error.md#exactly-where-progress-could-stop) forever. For every such program, every occurrence and every proposed start there is a discrepancy on an actual tested word of that interval if the index is retained. There are arbitrarily large examples. The discrepancy can be located in deterministic polynomial time for each fixed program with the explicit list coding below. It calls for no short computation records.

The distinction between a budget of $N+2$ and a **constant multiple** of $N$ matters. The extra time needed on the family here is of order the raw payload size $m$, which is much smaller than $N$. In particular every larger integer clock exponent permits a uniform ordinary program which passes **all these table tests** at large sizes. Nothing here rules out a permanent interval with $k\ge2$.

## The actual words

Use the same column, header $h$ and padding exponent $E=i+8$. For an address length $l$ take $d=2^l$. For each table $`f\in\{0,1\}^d`$, use as the inner program $`e_f`$ a deterministic binary decision tree which on $`z\in\{0,1\}^l`$ enters the accept or reject state according to $`f[z]`$ after reading the address in $l$ moves. For the moment take $t=l$. Use

```math
y_{f,z}=\widehat{e_f}\,\widehat z\,1^t,\qquad
m=|y_{f,z}|,\qquad N=m^E,\qquad
X_{f,z}=h\,0^{N-|h|-m}\,y_{f,z}.
```

The hats are the [original unary-length encodings](one-verifier-against-every-padded-polynomial-clock.md#accounting-for-the-input). For each $f$ the value of $N$ is independent of $z$. The universal truth on this word is precisely $`f[z]`$. There are no extra verifier instructions. For large $l$, even just the address length guarantees the header room and the lower size bound at the proposed start. The earlier observer will eventually see a fixed error if the interval persists.

The model has a fixed finite control and tape alphabet for the opposing program $p$. A local step reads the scanned symbols, can overwrite them and moves each head at most one position. The input begins at the initial head. There is one head per tape and no direct operation on an unscanned cell. The budget for $k=1$ is exactly $N+2$ transitions, with timeout rejection. Pad halting states by holding them fixed.

## How the clock supplies a cut

After $`N-l-t`$ transitions the program cannot yet have **read** any bit of the address. The first address bit is at zero-based position $`N-l-t`$. Even a head that moves right at every step is only now at that cell. Thus for one table the state and tapes at this cut are independent of the address except for the original address cells themselves.

There are $`r=l+t+2`$ transitions left. Send the state and the centered tape windows of radius $r$, with an extra symbol marking each of the still unspecified address cells in view. Include the offset of the first address cell relative to the input head if in range. This offset is nonnegative, so if out of range no address bit is needed. Walls can be marked in the same windows. The description takes $`O_p(r)`$ bits. It determines the final answer for **every** choice of $z$. Fill the indicated cells and simulate $r$ transitions. Writes are harmless since every future read occurs inside a window. This works even if the underlying code lengths vary with $f$. The remaining time is the same and the machine has no absolute-position operation.

This gives $`2^{O_p(l)}`$ response tables for $`2^d`$ different required tables. Hence some actual word is wrong. More quantitatively, if there are at most $`2^b`$ possible responses, the fraction of $f$ whose error count differs from $`d/2`$ by at least $a$ is at most

```math
2^{b+1}\exp(-2a^2/d).
```

For each fixed response the mismatch bits are independent fair bits under uniform $f$. Apply the binomial tail estimate and take a union over all responses **before** selecting the one reached by $p$. For $`b=O_p(l)`$ one may take $`a=O_p(\sqrt{d\log d})`$ with a large enough constant to make the exception vanish. The conclusion is on the table subfamily. No density in all strings of length $N$ is claimed.

Grant the suffix-equivalence bound of [Loff, Moreira and Reis, Theorem 25, citing the method of Rosenberg](https://arxiv.org/pdf/1902.08272#page=33). It uses a time allowance per online input symbol. Here the opponent can spend time as it likes on the **full** padded word. The position of the address and the absolute timeout give the small view. Also grant the random access encoding bound of [Nayak, Theorem 2.3](https://arxiv.org/pdf/quant-ph/9904093#page=2) and the [local information comparison](sending-one-quantum-state-about-the-count-before-a-public-hash.md). Our count below allows many decisions to be withheld in a way selected by the table.

To construct a table, enumerate the centered descriptions, using any fixed answer on ill-formed cases. This costs polynomial time in $d$ for the fixed header because $`r=O(\log d)`$. Compute their response tables. Choose a tail threshold with the sum of the two-sided bad probabilities strictly below one. This can be done with integer binomial sums. Fix the table bits in order. At each step choose the bit that leaves the smaller sum of conditional bad probabilities. Their average is the preceding sum. At the end the sum is a nonnegative integer below one. Print this table's program and try the addresses against the actual clock. The procedure takes polynomial time in the produced length for the coding below. Its exponent can depend on $p$. It is an external method of finding a mistake. Its search is never inserted in the verifier.

## Fitting a linear number of table bits

The preceding impossibility only needs explicit finite programs with the stated response time. For the size and density refinements, here are details for one of the permitted fixed explicit transition-list conventions. The deterministic subset has the unary one-tape count, unary state-field width $`w=l+4`$, then fixed-width rows with source and target of $w$ bits each, and two bits each for read, write and direction. Unused state identifiers are allowed. The outside program encoding gives the total length. This is just a subset of the allowed machine lists.

A naive tree uses $`O(dl)`$ bits. Instead let $`b_0=\max(0,\lfloor\log_2 l\rfloor-1)`$. Keep the top tree down to the last $`b_0`$ address bits. At that depth point directly to a shared automaton containing every remaining Boolean subfunction. A state naming a table on $j$ bits goes on the next bit to the state for the indicated half of the table on $`j-1`$ bits. The two zero-bit cases are the terminal states. Thus the number of nonterminal states is

```math
2^{l-b_0}-1+\sum_{j=1}^{b_0} 2^{2^j}
=\Theta(d/l).
```

Indeed $`2^{b_0}`$ is of order $l$ and at most $l/2$ for large $l$, so the sum is $`O(\sqrt d\log l)`$. With two rows per such state the list takes $`\Theta(d)`$ bits independent of $f$. This is the usual sharing of residual truth tables. It leaves the number of transitions at $l$.

In this convention every sufficiently large raw size $m$ can be used. Choose $l$ with the minimum size of the above format at $l$ at most $m$ and the next minimum larger. Such a crossing exists by unbounded growth, and $`d=\Theta(m)`$. Add unreachable single-row states while the length fits, then increase $t$ by the remainder. One row changes the raw length by $`2(2w+6)`$. The number of filler rows is $`O(d/l)`$, well within the unused identifiers for large $l$. The adjusted $`t=O(l)`$ preserves the window estimate. This last all-sizes refinement depends on the list convention. The global deadline argument without the refinement does not.

## What remains true with a much longer clock

Keep the dense family. At any fixed $k$ cut the run immediately before the **first** address read, or report the constant verdict if the program finishes without any such read. This cut still depends only on $f$. There may be almost the entire clock left. Include its remaining count, at cost $`O_{p,E,k}(\log m)`$ bits. For the rest of the argument count distances relative to each head at this cut.

For integers $`R\ge W\ge1`$ keep each centered window out to radius $R$, with a second limit. On each side of each head retain just the first $W$ initially nonblank cells and mark the location of the next one, if within the radius. Here “initially” means **at the cut**. Treat the address cells separately, since the decoder gets $z$ and the input head is at its first bit. Also give the scanned symbols, any needed walls, and the control state. Encode the sparse positions by their subset indices and the symbols by fixed-width fields. For a suitable constant $K$ depending on the header and index, the description size in bits is bounded by

```math
B=K\big(\log_2(m+2)+W\log_2(1+R/W)\big).
```

We may cap $R$ at the clock. The location of the first omitted cell and any walls then cost $`O_{p,E,k}(\log m)`$. For the other positions use the sum of binomial coefficients through $W$, or the full window when $`W\ge R/2`$. The number of tapes is fixed.

Decode on every address, suppressing the answer if a read would exceed the radius or reach a marked omission. Otherwise all pre-cut symbols the computation needs are available. A head cannot reach a cell beyond an omission without scanning the omitted cell. Subsequent writes cannot create a new need for hidden symbols. The resulting partial table therefore has the genuine predictions at its unsuppressed addresses. It returns a prediction whenever the rest of the run stays within radius $R$ and scans at most $W$ distinct pre-existing nonblanks per side per tape, excluding the address. These statements also hold for a timeout.

Among tables answered entirely correctly, the fraction **of all** $`2^d`$ tables for which at least $q$ predictions are returned is at most $`2^{B-q}`$, rounding $B$ up. In fact any one partial table with at least $q$ answers admits at most $`2^{d-q}`$ compatible full tables. A union over the descriptions gives the bound even when the unsuppressed addresses depend arbitrarily on the prefix.

Thus at a permanent interval, for each fixed $`0\lt\eta\lt1`$, on all but an exponentially small fraction of tables, all but at most an $`\eta`$ fraction of addresses must incur large work after the first address read.

* Taking $`W=R`$ and $`R=c d`$ with $c$ sufficiently small forces travel of order $d$ on some tape.
* Taking $R$ to be the whole clock and $`W=c d/\log_2(d+2)`$ forces at least that many distinct pre-existing nonblanks to be scanned on a side of some tape.
* In both cases round the budgets down, choose $c$ so $`B\le \eta d/2`$ eventually, and apply the count with $`q=\lceil\eta d\rceil`$. The two conclusions can be imposed together by halving $`\eta`$ first. Merely walking over independent blank padding cannot supply the second requirement.

## Why this misses a higher exponent

There is a fixed ordinary strategy on this very family. Read the column header and zero gap. The first one of the nonempty inner program field identifies its start. Read the list and the unary part of the address encoding, stopping at its delimiter. The address has still not been touched. Before moving onto it, simulate the deterministic list on all $d$ addresses for $l$ steps each. The stipulated programs have already halted by that time. Even repeated scans and simple counters on a fixed number of tapes cost less than $`O(m^6)`$ altogether for these lists. Prepare a tape with the table in order. After the first address read, the desired entry is reached by a linear scan, using a binary counter with amortized constant cost per decrement. This costs $`O(d)`$ further steps.

There is also a sparse implementation. Group the answers in blocks of $u$ bits, $`1\le u\le l`$. In order, leave as many blank cells as the value of the next block, then one nonblank marker. Pad the last block with zeros. There are $`\lceil d/u\rceil`$ markers within distance $`O(2^u\lceil d/u\rceil)`$. Locate a block by counting the marks and decode the distance from its predecessor, taking the start as position zero. Keep the preprocessing tapes at rest over blank cells and use fresh work tapes. The suffix of the input contributes only $`O(l)`$ nonblanks. The counters need only logarithmically many cells. With $u=l$ this attains the second order of growth using at most $`O(d^2\log^{O(1)}d)`$ further steps. Omitting offsets from the charge would be false. All the tables at a fixed size can use the very same sequence of nonblank symbols.

Both implementations fit $`N+O(m^6)`$ moves on the indicated inputs, using $`E\ge8`$. Each can be used as a program with any $`k\ge2`$ at its own header. They need not decide other payloads correctly. Even for the first implementation the exact $N+2$ cutoff would be too soon. This is a limitation of the late-address attack, independently of the [separate obstruction from compressible computations](crossing-the-last-tape-writes-on-a-frozen-column.md).

An oracle can also defeat the last-window argument by keeping the entire prefix available to a single instruction. For the table family let the oracle on a full word parse the header, skip zeros, parse the indicated inner program and return its ordinary timed answer. Copy the input to the query tape as it arrives, one bit per step. On the blank issue the query and use the answer to halt within the two spare steps in the usual simultaneous-write query model. Writing the address has been fully paid for. The query operation is precisely the step that can depend on distant old cells. This illustrates the obstruction on these inputs without giving the oracle a solution to its own general relative problem.

## Evidence

[FrozenAddressWindows.lean](../lean/FrozenAddressWindows.lean), signed at `9ea72a9e0`, proves preservation of the final state from the accessed cells alone, the centered radius bound with writes and the capacity of a list of partial binary responses. The three declarations passed Lean 4.19 at trust zero with only standard axioms. The coding, window descriptions, probability estimates and timing arguments are handwritten.

[The finite check](../experiments/check_frozen_column_after_last_address.py), signed at `e681f500d`, parses $256$ different deterministic programs at raw size $591$. The parity program at its own header gets $`1{,}024`$ of $`2{,}048`$ answers wrong. All rows have the same response pattern because the two alternative target identifiers have equal parity in that small code. The replay skips the zero gap by verifying the corresponding state loop. It uses the illustrative exponent $E=8$. The loop works for every $E$ and the experiment does not assign that header to index zero. It also checks $`24{,}528`$ larger lookups with and without filler. On $512$ affine patterns over eight address bits the conditional-expectation table leaves between $110$ and $146$ errors per pattern, including $132$ against the actual parity program. This finite bank is a selection control. General programs need not have affine patterns.

The same archived replay checks all $`6{,}561`$ partial answer masks with values at eight positions, $`6{,}280`$ spacing lookups and $`61{,}440`$ retained decisions under truncation with $`102{,}400`$ suppressed. Both the proof file and the Python control passed from a clean signed archive.

```sh
lean +leanprover/lean4:v4.19.0 --trust=0 -DwarningAsError=true lean/FrozenAddressWindows.lean
python3 -B experiments/check_frozen_column_after_last_address.py
```
