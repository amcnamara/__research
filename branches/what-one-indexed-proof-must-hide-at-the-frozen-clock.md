# What one indexed proof must hide at the frozen clock

**CLOCK, r1868.** The reversed lists from the [order test](where-order-is-lost-in-a-replay-of-the-frozen-clock.md#why-more-forward-segments-still-lose) can have short proofs of rejection. Compare corresponding steps of the two workers, even when there is no affordable way to give their answers individually. This uses the earlier [indexed line test](when-a-shorter-question-finds-a-real-error-on-the-same-clock.md#local-proofs-on-the-actual-input). For an arbitrary rejecting computation even the existence of a short indexed proof is open.

There is a converse for these tests together. We can remove the padding, header, self-description, timekeeping, list layout and all auxiliary questions from an obstruction to this approach. The remaining issue is a lower bound on the descriptions of proofs about **one uniform circuit family with no inputs**. A large gate count or a hard table of gate values alone would not prove that lower bound. In the reverse direction we must prevent a proof from ignoring the hard computation. We do this by giving it an early accepting exit.

## The comparison

Use these two conditions.

* **Hard false output.** A fixed polynomial-time algorithm on $`(1^n,j)`$ gives the gate at the $n$-bit index $j$ of a Boolean circuit $`A_n`$ with exactly $`2^n`$ gates. Each gate is a constant or a truth table on one or two earlier gates. There are no external inputs. The output at the last gate is zero at every sufficiently large $n$. For some real $`\gamma\gt0`$, at every sufficiently large $n$ there is **no** indexed proof of output zero of description length at most $`2^{\gamma n}`$ bits.
* **Survival.** Some ordinary program at a fixed header occurrence, with exponent $`k\ge2`$, is correct at every sufficiently large raw length $m$ on the one main word below **and every auxiliary word reached by any branch** there. Also require the original [binary tree lookups](an-actual-error-at-the-last-address-of-the-frozen-column.md#the-actual-words) at their sufficiently large sizes. We distinguish survival with and without the optional [sampler](when-a-noisy-sampler-gives-away-a-padded-rejection.md).

**Claim.** Hard false output is equivalent to survival without the sampler. Survival with the sampler implies hard false output. The converse including the sampler holds if $`\mathrm{SAT}\in\mathrm P/\mathrm{poly}`$. A [tagged inversion argument](how-a-tagged-inverse-pays-for-an-indexed-clock-proof.md#the-sparse-sequence) also proves the latter converse under absence of infinitely-often auxiliary-input one-way functions secure against nonuniform circuits. In both constructions of a survivor, $k=2$ suffices. In each direction the size of the header is a constant and the exponent in the universal bounded acceptance verifier stays six.

For the forward use it would suffice that every such eventually false family, for each positive exponent, has proofs within that exponential budget at infinitely many indices. There is no requirement to find those proofs deterministically. This is the negation of hard false output and would be enough for [the clock argument](one-fixed-verifier-that-waits-for-an-actual-error.md#advance-only-after-finding-a-real-disagreement). A permanent correct frozen column would supply survival and hence hard false output. The exact linear clock is already excluded. Conversely, building a survivor of these tests does **not** give a permanent correct column. Our survivor answers one even on many smaller inner programs which plainly reject. Neither hard false output nor its negation is proved here.

## What an indexed proof says

The variables are the individual gate bits. A leaf asserts a gate equation or a Boolean tautology. An inference asserts any Boolean consequence of at most three earlier assertions, under **all** valuations of the bits named in the implication. Assertions are Boolean circuits. The last assertion says the output bit is zero. Induction using the genuine evaluation gives soundness.

A bounded fan-in Boolean circuit on the binary line index emits the whole assertion, rule, axiom index or earlier pointers, with a fixed length output and checked syntax. Count the netlist in bits, the output fields, declared widths, last index and any other parameters. The index width and length of one line are each charged at least their length. In particular $b$ bits allow at most $`2^b`$ lines. Ignore unused slots. A consequence of one gate equation costs at most two lines. We can reserve two slots per line, using a tautology for padding. A conjunction of a constant number of premises can be built by steps of two.

The line generator and backward pointers follow [Krajíček, Definition 1.1](https://www1.karlin.mff.cuni.cz/~krajicek/implicit.pdf#page=4). Implicit Extended Frege there also requires a proof of correctness. Here our question is whether there exists a generator with **no local failure**, using semantic implications and the given gate names. A failed implication is witnessed by a line index and an assignment. We claim no lower bound for that earlier proof system.

### One actual input

Use the [printed comparisons](where-order-is-lost-in-a-replay-of-the-frozen-clock.md#what-is-given-to-the-program), with a further option in the nondeterministic program $G$. For clarity keep

```math
E=i+8,\quad C=Ek,\quad N=m^E,\quad T=(N+2)^k,\quad
\ell=\lceil\log_2(T+2)\rceil,\quad X(y)=h0^{|y|^E-|h|-|y|}y.
```

Use their genuine self-descriptions in $`y_m`$, with true texts for the enlarged test, including the format with or without sampler, and no proposal in the input. The main word is $`X(y_m)`$. The earlier options are a direct regular proof on forward segments and a smaller query about separate stacks with a common observer. The optional sampler also uses a smaller query. The new option guesses an indexed proof about the whole clocked run of $p$ on **this same main word**. Use the integer sizes

```math
u=\lceil\ell^{3/4}\rceil,\qquad
s=\left\lfloor m^{1/C}2^{-3u}\right\rfloor,\qquad
r=s\,2^u .
```

Allow $s$ bits for its description. Ask the actual $p$ on $X(v)$ if this proof has a defect. Use the earlier shorter-question format at raw length $r$, with two or more inner tapes and ignored data ending in $1110$. A guessed line, at most three parents, syntax and either a bad axiom, bad last assertion or falsifying assignment suffice. Verify netlists and common names by the [sorted wire checks](when-a-shorter-question-finds-a-real-error-on-the-same-clock.md#local-proofs-on-the-actual-input). With the gate lookup below this costs $`(s+\ell)\ell^{O(1)}=o(r)`$, including the description and the data needed to address the main word. Only well-formed outer proposals enter a query. There is no need to test line correctness in $G$. Accept on rejection by $p$, including a timeout. The entire shorter call with the actual zero gap and a counter costs

```math
O_p((r^E+2)^k\log(m+2))=o(m).
```

The other options keep their prices. The unary allowance is $`m-o(m)`$. The main and auxiliary lengths are both eventually on the frozen side of the starting length.

If all reached smaller predictions are correct, each accepting branch implies rejection of the main word by $p$. In particular a correct main prediction must be zero. Any valid indexed proof forces an actual discrepancy. Either the defect question is answered incorrectly or the proof supplies an accepting branch against rejection. No uniform procedure producing the proof is assumed.

### Both unary allowances with rounding

Here is an explicit common cutoff, deliberately loose. Put $`j=\lceil\ell^{1/4}\rceil`$, $`d=\lceil\sqrt\ell\rceil`$ and $`q=2^{d+32j}`$. For any fixed nonnegative integer $A$ and positive integer $B$, use

```math
\begin{aligned}
M &= C^2+k+A+B+5,\qquad m\ge 2^{(1024M)^4},\\[0pt]
P &= \bigl(s\,2^{\lfloor u/2\rfloor}+\ell\bigr)q^A,\\[0pt]
H &= (r^E+2)^k(\ell+1).
\end{aligned}
```

The [integer bounds](../lean/FrozenUnaryBudgets.lean) give

```math
B\lt s\le r,\qquad BP\le r,\qquad B(P+H)\le m,\qquad Br\le m.
```

Indeed the threshold implies $`j\ge1024M`$, $`128Mj^2\le u`$ and $`64Mu\le\ell-1`$. The lower log endpoint and $`(m^E+2)^k+2\le m^{3C}`$ give $`2^{4uC}\le m`$. So even after rounding down, $`s\ge2^u`$. Now $`\ell+1\le2^{4j}`$ and $`d\le j^2`$. These bounds absorb the factors of $P$ within $r$. For the padded call, $`H\le r^C 2^{2k+4j}`$, while the rounded cap guarantees $`r^C 2^{2uC}\le m`$. This pays even for $`B(r+H)`$.

The extra factor on $s$ covers the [larger indexed limit](how-a-tagged-inverse-pays-for-an-indexed-clock-proof.md#a-same-input-consequence) as well. The ordinary construction fits a fixed polynomial overhead in $q$, since $`\ell+1\le q`$. We have $`m+2\le2^\ell`$ for the step counter. Choose $B$ larger than the frozen start and as large as needed for fixed implementation constants and any prescribed spare fraction. Thus the inner data and checking time together are $`o(r)`$. The main data, including the separate lookup field of length $`O(\sqrt m)`$, and execution time are $`o(m)`$. The smaller question grows past the start of the interval. These are time and description costs outside the unary fills.

At `bc12655fa`, `FrozenUnaryBudgets.existsGrid` gives the rounded integer parameters for every raw length and all positive $E$ and $k$. The declaration `both` proves the four bounds at the displayed threshold, and `lengths` proves the two logarithmic estimates. Lean 4.19.0 at trust zero with mathlib `c44e0c8ee` reports only `propext`, `Classical.choice` and `Quot.sound`. Charging the actual programs to these expressions is a separate handwritten step.

### The particular gates

Expand the run as a ground circuit. Use state and head flags, cell symbols and read symbols as in the earlier line test. Name the elementary Boolean gates as well. Bound the cells from $`-T-2`$ through $`N+T+2`$. Initially the input is in place, the rest blank. At each time and for each tape use a running multiplexer, scanning positions $j$ in increasing order. On one symbol bit, with a default bit at the left, the rule is

```math
R_j=\begin{cases}S_j& H_j=1,\\[0pt]R_{j-1}&H_j=0.\end{cases}
```

Use the last result in the finite control. The move for each tape is common to that tape, and writes at the head and local updates for the flags give the next configuration. Fix Boolean implementations with fan-in at most two and total defaults for invalid finite codes. A halt persists. The last gate reports acceptance by the deadline. Use rectangular ranges of names in topological order, padding subcircuits by constants. There are $`O_p((T+N)^2)`$ gates. From a gate number we recover its equation in polynomial time in $`\ell`$. The printed input has the fixed code fields, the length parameters and polynomially many runs whose endpoints are computable within this bound.

This choice adds gates. It retains the earlier guarded-read equations at small indexing cost. Initially prove pairwise exclusion of distinct head flags from the input constants. At the next step two distinct heads would have come from two distinct old heads by the same move. Conjoin the at most three old exclusions for the possible moves with the two local updates, then infer the new exclusion. Inductively, for each marked site $j$ derive $`H_j\Rightarrow R_j=S_j`$, then propagate this to all later positions in the scan using the exclusions and the multiplexer equations. The other old local equations follow from constant-size gate blocks. Times, tapes, pairs of sites and a constant number of slots index this proof. Padding unused slots by tautologies makes all pointers computable in polynomial time in $`\ell`$. This is a simulation in the indicated direction. We do not need an elimination of the new names.

## Why the old rule can beat the reversed lists

Use the opposed zone orders of the [previous example](where-order-is-lost-in-a-replay-of-the-frozen-clock.md#the-printed-decisions). It writes distinct blocks $`x\,W(x)`$ in each zone, checks them by recomputing and erases them. Here choose an implementation with the following precise timing. Let $W$ be any language decidable on $n$ bits in $`2^{d_0 n}`$ time. Increase the fixed integer $d$ in the example if needed. Use a binary counter for $N$ and the parameters

```math
n=\left\lfloor \frac{\lfloor\log_2 N\rfloor}{d+8}\right\rfloor,
\qquad B=2^n.
```

Keep $B$ zones and $B$ blocks per zone. For each block run a fresh worker with identical timing at every use. The worker has its own clean scratch tracks. Simulate the machine for $W$ on an array with end markers by repeated full sweeps for a fixed number of rounds. A sweep gathers the marked reads, a return sweep applies the updates, with an extra full sweep if needed for the head marks. Simulated halts persist. Use a fixed array length and round count each at most $`2^{(d_0+2)n}`$. Doubling a tally or scanning an $n$-bit counter completely at every increment gives clocks with known lengths. Use fixed-width codes on the physical tapes. Reset the arrays by sweeps. The physical movements depend only on sweep counters. The simulated states and directions are data. For $d$ sufficiently large one block costs at most $`2^{dn}`$ steps for large $n$. This fits the earlier budget, including the work in both orders. The negative lists retain the same rewinds and the mismatch latch has no effect on timing. Large time indices can be decoded into zone, block, sweep, position and constant substep by arithmetic on $`O_p(\ell)`$ bits. For tally doubling one may inspect each of $`O_p(\ell)`$ passes to locate the active pass.

Here is an indexed proof, without a table of the answers of $W$.

1. Prove the schedule facts in time order. The unchanged input and suffix scan, the timers, loop indices, physical head positions, block names and scratch resets have known values. Keep the mismatch flag and the worker data out of this calculation. In a finite-control field containing both data and a schedule tag, prove the tag only. For each stored bit prove that it is nonblank, from the write of a binary symbol. This suffices for the rewind. Use the guarded-read equations just derived. In each transition the finite-control facts needed for this projection are consequences of the local equations with the established tags and counters, for **both** choices of a data bit. A fixed number of tracks suffices. No computational instruction of the worker may branch the physical schedule.
2. Match the two worker intervals for each particular block in its particular zone. They have equal initial data and read the same block name. Prove equality of corresponding scratch cells and worker registers at each successive local step. The scan of a known physical cell brings in equal values, and equal data passed to the same finite rule give equal updates. Cells away from the head retain equality. For a two-input gate, use its left equation and the two parent equalities to replace both arguments by the right ones. Its right equation gives the result in the next line. Use the same finite expansion for each local function. This proves equality of the designated outputs.
3. For every list bit propagate equality to the value at its write up to its comparison, using the proved head path and the copy equations, including unchanged cells during rewind. Use the matched outputs to prove that each comparison preserves the clear latch. The actual exit rejects.

For implementation of the first step, count $N$ with a logarithmic counter on a separate pass. Repeated increments starting at the low bit use a constant number of moves plus two per trailing one, apart from a fixed setup and finish. The sum of the trailing-one counts for $0$ through $`j-1`$ is $j$ minus the number of ones in the binary expansion of $j$. Binary search locates a pass position. A simple constant number of extra moves when the counter grows is also priced by the bit length. One may instead use full counter scans after obtaining that length. Fixed register operations for the parameters use polynomially many steps in $`\ell`$. The other sweeps and loops above have lengths computable from their indices. Allocation and initialization use the same kind of passes.

Reserve rectangular ranges of lines for the local facts in these three steps, with padding. For example the copy fact at time $t$ for a bit written at $a$ points to its predecessor at $`t-1`$ and the local update at that cell. Worker equality uses the two starting times calculated from the opposite zone orders and the same local offset in each. The known control schedule supplies the addresses, without evaluating the data. The number of lines is polynomial in $T$ and the circuit emitting a line has description length polynomial in $`\ell`$. This fits $s$. The two order arguments still apply to this implementation. If the optional hardness premise for $W$ holds, choose the occurrence late enough for the increased $d$. The previous individual sampler exclusion also still applies. Thus proof by equality genuinely changes the test of these runs.

## From survival to a hard false output

Fix a surviving program, with either selection of options. For a large fixed integer $a$ set $`m=2^{\lfloor n/a\rfloor}`$. Print by random access the gate circuit for its actual frozen run just described. Choose $`a\gt 2C+2`$, so its gates fit strictly below $`2^n`$ eventually. Add constants and a last copy of its answer. Finitely many small circuits can be all zero. All header parameters and printed texts are fixed, so this is a polynomial-time gate lookup in $n$. The actual last answer is zero by survival.

If a proof for this new circuit has description length $b$, replace every padding gate by its constant and the last copy by the actual answer gate. Added equations become tautologies and all local implications remain valid. The last line says the required rejection. This costs polynomial in $`b+n`$ in description, since each named gate in a generated line can be readdressed directly, padding fields as needed. There is no expansion by the number of lines. For sufficiently small fixed $`\gamma\gt0`$, $`b\le2^{\gamma n}`$ would give a proof within

```math
s=2^{n/(aC)-o(n)}.
```

That proof would force a discrepancy. Consequently every sufficiently large $n$ meets the required lower bound, including indices between successive multiples of $a$.

## Embedding the hard decision as an early exit

Suppose instead that a family $`A_n`$ witnesses hard false output. Use $k=2$ and the previous [tag and lookup pass](where-order-is-lost-in-a-replay-of-the-frozen-clock.md#the-printed-decisions). Solve the one-tape lookups as there. Predict one on every smaller tag. On the main tag compute

```math
n=\left\lfloor\frac{\lfloor\log_2 N\rfloor}{8}\right\rfloor,\qquad D=2^n .
```

Evaluate all $D$ gates in order. Accept **immediately** if the last answer is one. Otherwise clear the workspace and continue with the reversed lists using an easy worker, for example a parity bit. The actual answer is eventually zero. No program needs its own occurrence index.

The earlier proof defeats the easy worker alone. It must now also prevent the early exit. Neither of the order arguments is changed by the prefix. They exchange blocks strictly after this new work, never changing a prefix cell. At the overlaid product instants the additional computation, if still active in some segments, uses no negative list cells or other tracks at those negative coordinates. Thus every separate stack question is true and no regular proof passes, even with the early exit present.

### The local implementation

An arbitrary efficient evaluation routine is insufficient for the reduction. Use this one.

* After the input and length passes use $D$ slots of a common polynomially addressable duration. Each computes the gate description from $`(1^n,j)`$ on fresh or reset scratch. This is the fixed uniform algorithm, independent of all stored values. A polynomial clock in $n$ pads it to a fixed number of steps per slot. Its entire local computation can be redone in polynomial time in $n$ to answer an indexing question.
* A separate nonnegative array holds one bit per gate at fixed positions. Scan all $D$ positions and return, on a fixed schedule, to gather the two named operands. Give missing arguments a fixed default. Compute the new bit in a register, then use another full pass to write it at its own place. Keep a designated control bit for this gate value at a known step of the slot, including the last one. Clear operand registers between slots. Counters for fixed passes can use full scans of $`O(n+1)`$ cells per position. Pads can be implemented using a separate timer, with reset and initialization included in the slot. All counters, offsets and head positions at a given time are computable in polynomial time in $`\ell`$ by the arithmetic above. All branching on data up to the last tested bit is internal to a fixed finite operation with data-independent movement and duration.
* The accepting state holds the configuration unchanged, including the heads. At this exit the program runs no instructions of the suffix procedure. Use separate nonnegative workspace before the reversed lists. The cost is $`O(N\log^{O(1)}N + D^2(n+1)^{O(1)})`$ in addition to the earlier list cost. Hence the whole path fits $`(N+2)^2`$ for all large $N$.

### A substitution for every valuation

Let $O$ denote the source variable for the last gate of $`A_n`$. It has actual value zero. For **arbitrary** valuations of the source gates, define a substitution $`\sigma`$ of expressions for the target bits of the clocked run on the hypothesis $`O=1`$. Do not require the source equations to hold globally.

* Before evaluation use the actual fixed input, scan and counters. On a work-array cell already written use the variable for its gate, regardless of the values of its predecessors. During one slot use the named operand variables for those collected, and evaluate the finite control on them. Scratch for generating the indices depends only on constants. An array symbol under the moving scan may be one further source variable. A partial read multiplexer returns the default or the symbol at the known marked site. This gives each elementary wire a constant-size data expression after computing the addresses.
* Exactly at the write of gate $j$ replace the computed value in the new cell by the formal gate variable. This is where the source equation for $j$ is used. A retained result can be replaced by that variable at the same boundary. Each changed local wire equation follows from that single axiom. Arrange the circuit expansion so ordinary gates inside the step still use the computed expressions, with the replacement at the output wires only.
* Branch to acceptance under $`O=1`$. Use the resulting stationary state and array at all later times. Those equations need at most the guard. In particular nothing about the data, order or timing of the list comparison has to be certified by this substitution.

Consequently for every target axiom $e$ there is a source axiom $`a(e)`$ with

```math
a(e)\ \Longrightarrow\ (O\ \Longrightarrow\ e[\sigma]).
```

A fixed dummy choice of an existing source equation suffices when only the guard is needed. The substituted answer is one under the guard. Given a name, computing the expression and the axiom index takes polynomial time in $`\ell`$. This last condition is why the uniform slot procedure, the full length passes and the read multiplexers matter.

Replace each line $L$ of a proposed target proof by $`O\Rightarrow L[\sigma]`$. Use the last display at leaves, and the same parent indices for implications after converting to two slots per line. Under the guard the old implication applies at the substituted valuation. Off the guard every new assertion is true. The last assertion implies $`\neg O`$. Append that conclusion. This argument does not evaluate the original proof in sequence. The new line circuit evaluates the old line circuit once, rewrites each explicitly named wire, and adjusts pointers. Thus a target description of length at most $s$ costs at most

```math
(s+\ell)^{O(1)}=N^{O(1)/(E^2k)+o(1)}
```

bits in the source system. The polynomial exponent can be fixed independently of the header occurrence $i$. The occurrence and the printed code constants affect coefficients. Powers for binary length arithmetic have fixed algorithms, and the source gate procedure is fixed before choosing $i$.

Take the occurrence sufficiently late that this is below $`2^{\gamma n}`$ for all sufficiently large lengths. The header enumeration repeats every header infinitely often. No eligible indexed proof can pass. Every reached defect question of this type is therefore true. Since all smaller predictions are one and no direct regular proof passes, the main truth is zero, as predicted. This proves survival without the sampler.

## Why the additional sampler needs a qualification here

A small **deterministic** circuit giving every gate value yields a small indexed proof. Emit the equation and the true unit fact at each gate, using that equation and the units for at most two earlier operands. The generator can produce the facts without running the whole circuit for $`A_n`$, by evaluating the value circuit at the requested gate. Its description length is polynomial in the size of the value circuit and $n$.

Any passing proposal for the sampler test on the enlarged program supplies [single-valued nondeterministic circuits](where-order-is-lost-in-a-replay-of-the-frozen-clock.md#what-is-given-to-the-program) for every actual record, even when the proposal was not obtained honestly. Query the designated register at the known slot for each gate. This gives the values at nondeterministic circuit size $`N^{1/(E^2 k)+o(1)}`$. Every index has a flagged guess and every flagged guess agrees with its true value. The time of each slot, its register and the appropriate row field have direct arithmetic addresses. One may hardwire $N$ at each size.

Assume $`\mathrm{SAT}\in\mathrm P/\mathrm{poly}`$. Encode the existence of a flagged guess giving **one** by the Boolean constraints for the nondeterministic circuit on the requested index. Each gate needs only a constant number of clauses. Fix the description and use the input index bits to specialize the input constraints, in a common format and length. The resulting decision circuit for the values has polynomial overhead. The unit proof now contradicts hard false output for a sufficiently late occurrence, just as in the indexed reduction. There are finitely many polynomial exponents to accommodate. Thus all sampler defect questions are true as well. This proves the conditional converse. In particular the extra hypothesis holds if a column is permanently correct, which would imply $`\mathrm P=\mathrm{NP}`$.

This reasoning does not give the unconditional converse with the sampler. The missing operation there is to exclude a **passing** proposal, or to handle its defect bit correctly. Extracting single-valued circuits does not itself give the parent values for the deterministic unit-proof generator. In the other direction, hard individual values need not preclude proofs that only compare related values, as in the repeated workers.

## Checks and limits

The [guarded substitution lemmas](../lean/FrozenEarlyAccept.lean) at `cb706d5fe` prove `sound`, `pullback` and `denies` in Lean 4.19.0, trust zero, with no axioms. Their hypotheses include the local axiom map and the guarded output.

The extension at `719317f95` proves those hypotheses for a concrete ordered scan. Each gate reads two earlier arguments or defaults by separate running multiplexers. Each slot writes its result and keeps every other register. A suffix of arbitrary length makes addressed binary updates. On early acceptance even its unused arithmetic equations are enforced, while the registers hold. The control schedule and addresses here are public. The following checks use trust zero with only propositional extensionality and quotient soundness.

* `Scan.frozen` shows that after the early decision each suffix register in the substitution is just an initial bit. Substitution therefore needs no evaluation of a long suffix.
* `Scan.transfer` takes any local rejection proof to a local proof implying source rejection. The designated source gate is needed only when the arithmetic result is replaced by the formal variable. This uses no global source consistency.
* `Scan.verdict` builds a satisfying evaluation from the ordered gates alone and forces the same final output in **every** model, including the case in which the suffix really runs.

The finite scan abstracts away the head motion, code generation, physical encoding and clocks. The simulation of those instructions, proof indexing, size estimates and equivalence above are handwritten.

The [finite gate check](../experiments/check_the_early_gate_pullback_on_a_clocked_scan.py) at `0aad1b269` uses $16$ ground circuits, each with ten gate names. A $795$-gate evaluation with full read multiplexers, an early decision and five zones of paired workers has a $1570$-line rejection proof. It compares the workers without using units for their outputs. The replay checks $`120{,}960`$ local valuations and $`25{,}722{,}880`$ line valuations after substitution, including illegal source assignments. Removing the guard would make the imposed early choice fail on every valuation with source output zero. All $160$ flipped write substitutions fail at the changed leaf. All $320$ active changes to one comparison make the output positive and defeat the paired proof. This is a gate-level check. It does not instantiate the asymptotic machine or give evidence of an exponential lower bound.

```sh
lean +leanprover/lean4:v4.19.0 --trust=0 -DwarningAsError=true lean/FrozenEarlyAccept.lean
lake env lean --trust=0 -DwarningAsError=true lean/FrozenUnaryBudgets.lean
python3 -B experiments/check_the_early_gate_pullback_on_a_clocked_scan.py
```

The comparison uses ordinary gates with a locally known truth table. A [recursive summary query](why-fixing-the-payload-growth-in-advance-can-fail.md#the-query-interface) need not have any such local implementation at the stated price. Indeed the [direct-query control](how-many-direct-oracle-switches-a-frozen-discrepancy-needs.md#where-this-stops) answers all compact main questions and a wide class of dense auxiliary ones on that oracle. The question for arbitrary ordinary clocks remains whether one can force a discrepancy even when all these selected tests are passed. No priority result or complexity class separation is claimed.
