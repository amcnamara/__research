# What it costs to replay an accepted proof on its own case

**CLOCK.** Try to prove rejection by assuming that the prediction is correct, then deriving a contradiction on every possible accepting branch. This seems to give a short proof of each required rejection. Below is a version with all ordinary computations paid for. Its crucial change of budget cannot in general be removed.

* At **the original budget**, a proof passing all checks forces a genuine discrepancy. A fixed ordinary program with exponent three nevertheless passes every main input and every shorter input in this test for all sufficiently large lengths. It still passes when the proof can cite **all** the accepting computations of the local proof checker in the hypothetical branch.
* With **the original axioms held fixed**, there is a uniform proof for every opponent if we increase the number of address bits from $a$ to $`a+O(a^{1/4})`$ and the row generation time from $s$ to $`s\,a^{O(1)}`$. Here $`s=2^{\Theta(a^{1/4})}`$. The program code budget, case list, width of assertions and number of premises are unchanged.

In particular an arbitrarily small relative loss in these two exponents can separate the tests. This statement concerns the joint change. It gives no sharp individual threshold. The example uses common proofs on a free family of data. Selecting one member still defeats the example. The unrestricted discrepancy question is open.

## The proposal and its local check

Use the [same clock](when-a-shorter-question-finds-a-real-error-on-the-same-clock.md#what-has-to-fit) at a fixed index $i$. Write $`E=i+8`$, $`C=Ek`$, $`N=m^E`$ and $`X(y)=h\,0^{N-|h|-m}y`$ at raw length $m$. The opposing output $D$ includes the timeout after $`(N+2)^k`$ steps. For large $m$ put

```math
l=\lceil\log_2 m\rceil,\quad a=l^2,\quad s=2^{\lceil\sqrt l\rceil},\quad
I=\{0,\ldots,2^a-1\},\quad Q=\{0,1\}^a.
```

The main word uses the [torus layout](why-the-frozen-test-must-be-allowed-to-select-a-member.md#a-program-that-answers-the-common-test-correctly) with duplicated free bits $`\rho`$ of length $`8l^2`$ and side $`\lfloor l^{2/3}\rfloor`$. The zero main tag and one shorter tag are unchanged. The actual inner program $G$ and metadata change to implement the following rule. It checks equality of the copies and uses **no** values of $`\rho`$ in constructing a question. The main payload has unary time $`m-o(m)`$.

A proposal $`c\in Q`$ is padded code for a deterministic two-tape row writer. On a common parameter record, a case $`d\in Q`$ and a row address $`j\in I`$ it must output one row within $s$ steps. Syntax including the program, timeout and output format is checked. Use a fixed alphabet with explicit transition lists. The row names an assertion, its justification and up to three earlier rows. Assertions are truth tables on at most a fixed number of named bits, say eight. Use binary gates in all computation diagrams. Gate equations, constant inputs, a required output value, tautologies and Boolean implications from displayed parents suffice. There are no extension variables supplied by a proposal. The last row must assert false.

Here is the additional information allowed in **case** $d$.

1. Take the ordinary gate equations of the opposing run on the main word, with the two copies of the data sharing their input names. Assume it accepts.
2. For every $`e\in Q`$ and $`j\in I`$ allow the ordinary gate equations of the deterministic computation $`V(d,e,j)`$ defined below, **and** the equation that its output is one. There are no input variables in these computations. They depend only on the fixed parameters and the displayed strings and address.

The bit $`V(c,d,j)`$ checks the local row supplied by $c$ in case $d$. In particular, a claim to use a gate of $`V(d,e,j')`$ is checked by its **address and fixed local rule**. Checking a required output equal to one uses the name of the output gate. There is no recursive call to see if that gate is in fact one. A parent is read at its given earlier index to get its assertion, without checking its own justification. Parse an invalid assertion as false and count that row as a failure. Normalize the assertion at the final index to false and report failure there if the writer did not supply it. Parent pointers outside the earlier range fail. The consequence check enumerates only constantly many bits.

### Implementing the apparent self-reference

Fix an ordinary multitape interpreter and put the explicit checking program in its input. The program receives its own text in the parameters. Thus it can specify the initial cells of another copy of the checker by address. The local transition equations use just the interpreter, whose finite table can be compiled in the checking program. Applying a gate rule is independent of the truth of the assertions. In particular there is no test that calls itself in order to generate its own code.

The fixed texts of the main and auxiliary programs can likewise be supplied when constructing the inputs, with a single copy of the parameter record reproduced at required addresses. All code lengths other than the proposals are constants depending on the header. Together with fixed-width binary size fields this costs $`\log^{O(1)}m`$ bits. The clock parameter for every checker diagram is $`s^2`$, with stationary halts. This parameter is written in binary. It is never obtained by simulating a nested checker.

The actual local check finishes within $`s\log^{O(1)}m`$ steps, eventually less than $`s^2`$. There are a constant number of bounded writer runs. A fixed interpreter can scan a proposal's transition list at every step, using a work tape for each of the two simulated tapes and counters. The proposal has $a$ bits. Parsing, regenerating an axiom, and checking the displayed assertions take polynomial time in $l$ beyond these runs. No large diagram is read in full. Throughout, a time, position or case index uses $`O(a)`$ bits.

## Why passing within budget would settle this column

Call $c$ valid when $`V(c,d,j)=1`$ at every case and row. The shorter word $`L(c)=X(v_c)`$ asks if there is **any** failing pair. Use the fixed auxiliary program to guess $d$ and $j$ and run the deterministic check. A common raw length $`r=s^2`$ suffices for all large sizes, including the code and unary time. All strings $`L(c)`$ are beyond the start of the alleged permanent interval eventually.

The main program guesses $c$ and accepts exactly on $`D(L(c))=0`$. This time the full cost with the shorter padding is

```math
O\big((r^E+2)^k\log(m+2)\big)=2^{O_C(\sqrt l)}=m^{o(1)}.
```

It fits on the actual input. The fixed verifier for the schedule has not changed.

Suppose $c$ is valid. In **case** $`d=c`$ every additional acceptance hypothesis is true. The ordinary checker diagrams have genuine valuations independent of $`\rho`$. If the opponent accepts on any main member, use its actual computation for the first diagram. All axioms of case $c$ would hold. Induction on the rows of $c$ in that case leads to false. Therefore every main prediction is negative.

Now test $`L(c)`$. If it is predicted positive we have a real false positive on that shorter input. Otherwise the main program accepts, and every main member gives a false negative. This argument did not use global accuracy as a premise. Conversely, if the predictor is accurate and a main prediction is positive, then the main truth has a guess with a negative shorter prediction. Accuracy makes that guess valid, which is impossible. Perfect agreement therefore requires all main predictions to be zero and all proposals to have defects.

## The almost fitting replay

Hold all diagrams and axiom sets fixed, including the **old** checker and the old program and address limits inside its input. Allow only the proposing writer more address bits and generation time. Its goal in case $d$ is still a literal contradiction from the axioms of case $d$.

Use a block for each $`j\in I`$. The block must end with the normalized assertion supplied by $d$ in **its own** case $d$ at $j$. In particular the last block ends in false. Run $`V(d,d,j)`$.

* If the check passes, give the original row at the block end with pointers translated to the ends of the corresponding earlier blocks. Fill the other slots by tautologies. The asserted formulas in the previous blocks are exactly the ones the local rule requires. No test of whether all those earlier checks passed is needed.
* If the check fails, derive the actual computation of this one failed test, getting an output of zero. The gate equations are available among the additional diagrams with $`e=d`$. The output-one requirement gives a contradiction. By implication from false derive the normalized assertion wanted at this block end. This works also on an unreadable row or a bad last assertion.

There is a fixed block size which works even for adversarial programs running up to their whole clock. A deterministic multitape computation through $`s^2`$ steps has a polynomial number of ordinary gates in $s$. Include all visited ranges, head flags, partial read scans and stationary continuations. Use a topological order by time and phase, then tape, cell and gate, with holes for unused entries. At each gate write its equation and derive the value from the equation and at most two earlier values. Reserve slots to clash with the required final answer and conclude the requested assertion. Round the common block length up to a power of two $B$. Its exponent is $`O(\log s)=O(a^{1/4})`$. The larger list has exactly $`2^a B`$ rows.

Crucially, **one specified row** of that larger proof can be written quickly. For a failed check run the actual checker until it halts, keeping head positions and the requested cell or the values at a requested time. A stationary continuation needs no further simulation. For a partial read scan, compare the scan position with the actual head position and use the actual scanned bit when reached. This yields intermediate values as well as completed reads. One may use a constant number of simulations for one output row. There is no loop over all substeps of the block. Fixed binary arithmetic and extra tapes for positions or a requested symbol cost at most logarithmic factors per simulated step. This takes $`s\,a^{O(1)}`$ time. The [two-tape simulation of Hennie and Stearns, Theorem 1](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/HennieStearns66.pdf) absorbs the fixed scratch tapes at a further logarithmic cost. A fixed output alphabet can be block-encoded at constant cost. The resulting fixed writer fits $a$ description bits for large sizes. Its output row addresses have grown by $`\log_2 B`$, and its assertion width and number of parents have not increased.

This construction is uniform in the hypothetical witness $d$. It does not find the first failed check or assume there is one. In particular, an early failed row followed by a locally valid inference is handled by restoring that failed row's assertion, rather than giving the rest of the list invalid pointers.

## Why the original bound still matters

Use the actual [cubic-clock program with the odd torus](why-the-frozen-test-must-be-allowed-to-select-a-member.md#a-program-that-answers-the-common-test-correctly) at its own header. With the stated layout it always returns zero on a main word and one on a shorter word. Every main truth is zero. Suppose some original proposal $c$ were valid. Take case $c$ and evaluate **every** extra checker name by its actual value. These values are independent of the free bits. In particular, the required final values are all one. The additional names cost zero observed edges in the [moving-defect proof](why-the-frozen-test-must-be-allowed-to-select-a-member.md#no-common-proof-even-one-of-unrestricted-length).

Use the virtual accepting run on the main diagram. Each of its names depends on at most six edges. For a row and its at most three parents, including one possible parity check, at most $`4\cdot 8\cdot 6+6`$ edges are observed. This is eventually below half the square of the side. The majority-component extension applies and every assertion holds on the permitted views. This contradicts the last assertion. Thus there is no valid original proposal. **Every** shorter question really has a defect witness. This verifies all the claimed agreements on ordinary words.

Why can the larger proof exist in this example? No original case has all the required accepting checker computations. The replay exploits exactly those failed computations. If one changes the checker's cap as well, the acceptance hypotheses become different equations. One cannot insert the larger proof into the old shorter question, and restarting the argument at a larger cap faces the same diagonal case. In particular even this use of the *complete* checking histories, rather than just the final predictions, does not justify suppressing the overhead.

The purely syntactic replay could also be run with uninterpreted external bits. It cannot by itself avoid the [relativized comparison](why-fixing-the-payload-growth-in-advance-can-fail.md). The ordinary example relies on an actual opponent with a local virtual execution and genuine predictions on **both** kinds of words. The shared variables are essential in the lower bound. Selecting the all-zero edge member gives a short indexed early-rejection proof on this very program, as before. No fixed input with unconditionally hard rejection history is claimed.

## Prior and evidence

Compare finite consistency and bounded reflection in [Pudlák, Theorem 3.1](https://users.math.cas.cz/~pudlak/inco.pdf#page=11) and the indexed circuits and separate correctness proofs of [Krajíček, Definition 1.1](https://www2.karlin.mff.cuni.cz/~krajicek/implicit.pdf). The former bounds lengths of ordinary arithmetic proofs for the theories specified there. The latter requires an explicit correctness proof in the underlying system. Here the measured objects are conditional diagrams for all possible accepting guesses and a **clocked local writer** whose checks go to the same opponent. These comparisons prompted the separation of the old acceptance premises from the enlarged row budget. They give no automatic same-budget replay. Priority beyond them is open.

[Lean at 433537f8d](../lean/FrozenDiagonalCases.lean) verifies the diagonal application given sound local steps, the moving-view reduction, the replay schedule under the stated local block hypotheses, its last assertion and its exact length. The machine, construction of a failed block, time, graph and self-description arguments are by hand. In a clean signed archive with Lean 4.19.0, trust zero and warnings as errors, `diagonal`, `noValid` and `Blocks.replay` used `propext` and `Quot.sound`, `Blocks.finish` used `propext`, and `Blocks.length` used no axioms. Build `MovingDefectAtAClockedRead` first.

The [finite word-machine replay](../experiments/check_replaying_the_validating_case_of_a_frozen_proof.py) at `963cdb123` uses a public 512-instruction table. It checks single operations of its own table using the original proof bank for cited computations. Of 512 rows on eight proposals and eight cases, 392 passed individually. The eight diagonal blocks had one failure each except for one with eight failures. Every one of the 32,960 expanded rows passed with the original bank, and 45 edits to inputs, acceptance claims and parent pointers were detected. The cases include a failed parent followed by a valid clash and a bad last assertion. The finite model has a small rule vocabulary, direct memory access and explicit proof tables. It checks the distinction between the input to the checker and the proof currently being verified, independently of the asymptotic machine timings.
