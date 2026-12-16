# Where order is lost in a replay of the frozen clock

**CLOCK, r1868.** On a selected ordinary input we can sometimes force a discrepancy without sampling the computation. Run guessed segments of the purported decision side by side, from arbitrary starting tapes. Keep the starting tapes. If they all match the preceding ends at the finish, we have replayed the actual decision. A regular inductive invariant excluding this match with acceptance can be checked cheaply even on a very long padded input.

The operation makes a difference on two identical computations performed at separate times. Four segments suffice where the single-configuration test can require exponentially many states in the bit length of a list index. The lists can carry a separate result of an exponential-time computation at every index. Every result enters the final comparison.

There is also a limit. A fixed quadratic-clock program can write many separate lists in increasing order, consume them in decreasing order, and pass **all** the following tests at sufficiently large sizes.

* It answers the [late table lookups](an-actual-error-at-the-last-address-of-the-frozen-column.md#the-actual-words) and all comparisons using the two order tests below. This part is unconditional.
* Under a stated circuit hardness assumption it also passes the [whole-history sampler test](when-a-noisy-sampler-gives-away-a-padded-rejection.md#the-discrepancy-test) alongside those tests on **one main input**, including every corresponding smaller question. The assumption would follow, in particular, from a permanently correct frozen column. We do not establish it.

These are restricted tests of the [same verifier](one-fixed-verifier-that-waits-for-an-actual-error.md#local-acceptance-on-a-frozen-interval). The program is easy to defeat on other words. Whether every ordinary higher clock can be forced to err remains open.

## What is given to the program

Keep the header $h$, occurrence $i$, clock exponent $k$, ordinary program $p$, target raw length $m$ and prediction $D$ of the [coded test](when-a-noisy-sampler-gives-away-a-padded-rejection.md#the-clocks-and-the-selected-path). In particular

```math
E=i+8,\quad C=Ek,\quad N=m^E,\quad T=(N+2)^k,\quad
X(y)=h0^{|y|^E-|h|-|y|}y,\quad \ell=\lceil\log_2(T+2)\rceil.
```

Take $`q=2^{\lceil\sqrt{\ell}\rceil+32\lceil\ell^{1/4}\rceil}`$, the same sampler size $s$ and raw auxiliary length $r$ as there. Thus $`q=T^{o(1)}`$, $`s=N^{1/(E^2k)-o(1)}`$ and $`r^C\log m=o(m)`$. Every fixed polynomial in $q$ and $`\ell`$ is $`o(r)`$.

Use $`y_m=\widehat G\,\widehat z\,1^{m-|\widehat G|-|\widehat z|}`$. The data contain the genuine codes, including the code of $G$ itself, the binary parameters specifying the main word and the same ignored lookup table and address as in the coded test. In particular the suffix of $z$ is $010$ for all large $m$. The data of the smaller programs end with either $1110$ or $0110$. All these programs have at least two tapes. Spare tapes are permitted. The old inner binary lookup trees use one tape. The full main input has only polynomially many constant runs in $`\ell`$, including the true zero gap, and their lengths are computable in polynomial time in $`\ell`$.

In the enlarged $G$, after the main word is fixed, a branch can do any of the following.

1. Guess and check a regular proof directly, accepting if it passes.
2. Guess a finite observer and marks. Accept if $p$ **rejects** the smaller word asking whether the separate stack histories below can all report acceptance.
3. Optionally include the previous sampler modes exactly as before, with their records referring to this main word.

We consider the version with the first two options and the version with all three. Each version uses its own true printed code. No choice of proof, monitor, marks or sampler occurs in its main word. Ignore format failures by rejecting those branches before any query.

For each option, if all reached smaller predictions are correct, a successful branch implies $`D(X(y_m))=0`$. Thus a positive main prediction forces an actual error. A direct regular proof forces an error regardless of any auxiliary answers. An impossible stack report or a qualifying sampler also forces an error, since the particular auxiliary question either gets a false positive or supplies an accepting main branch. These statements concern the actual inputs, with mistakes at the smaller scale counted. No program for finding a good proposal is assumed.

## Matching forward segments

Guess $K$ positive segment lengths in binary, summing to $T$, with $`1\le K\le\lfloor\log_2 q\rfloor`$. Include all stationary steps after halting. For every segment keep its starting configuration and one current configuration, both initially equal. The first start is the actual start. The other starts are **arbitrary** legal configurations. In one product step each unfinished segment takes one transition. A finished segment waits. A bad final state has every current configuration equal to the next start where there is one, and the last current configuration accepting. A real acceptance gives a path to a bad final state by choosing the actual cuts. Conversely the joins concatenate into the deterministic run.

A proposed proof is a deterministic finite automaton with at most $q$ states. Its language on well-formed products must contain all initial products, be closed under product steps and exclude all bad final states. These three requirements are sufficient by induction. Here are the exact layout and price.

* Use cells from $`-T-2`$ through $`N+T+2`$ in increasing order. Store the finite controls in a prefix and read all tape symbols and head bits of every copy at each physical coordinate together. Each head occurs once. Monitor the fixed origin, endpoints and a read-only **reference** copy of the initial input, with blanks outside. The mutable tapes have their usual semantics. For an attempted exit across the box boundary one may enter a rejecting sink. An actual path from the prescribed first start cannot run out of space.
* Each segment has a unit-speed marker running from zero to its length, or the reverse, on the nonnegative coordinates. Its finish is absorbing. The choice of direction is fixed at proposal time. Place fixed flags at the marker bounds. Thus there is no need to compare a binary time field to a unary position inside the automaton. There are no address labels on the negative cells apart from the endpoint. A state of the proof is charged even if it is used solely for remembering a position.
* Checking a step is a synchronous regular relation. For each tape one may guess the scanned symbol and check it at its head, verify the corresponding transition and writes, and compare the shifted head flags with a one-cell delay. Require the proper holds and marker moves. Each individual copy needs only constantly many states depending on $p$. Checking shapes, starts, joins or a step in parallel therefore needs $`2^{O_p(K)}`$ states. Failure of an invariant condition uses at most two copies of the proposed deterministic automaton, complementing by its final states when needed. The product alphabet and explicit transition tables also cost polynomial in $q$.
* To check emptiness at **this** length with the specified fixed flags and reference tape, existentially range over the remaining letters at each cell. Multiply Boolean transition matrices, powering on each constant stretch of the fixed data. There are polynomially many stretches in $`K+\ell`$, including the long stretches with no input. This pays polynomial in $q$ and $`\ell`$ for all three checks, on an ordinary multitape verifier too. No part of the input supplied to $p$ is shortened.

Regular inductive invariants are standard. See [Chen, Hong, Lin and Rümmer, FMCAD 2017, introduction](https://anthonywlin.github.io/papers/fmcad17_full.pdf#page=1). Here the proof is guessed, its exact-length check is charged to $G$, and the question is what even the best choice of these cuts and this invariant can prove about the selected decision.

## What separate tape histories can certify

This second test keeps long single-tape dependencies without requiring a regular invariant. Give the complete transition name, including all scans, moves, writes and the control. Guess a deterministic observer on these names with at most $q$ states. One may also choose up to $q$ absolute times, splitting the clock into intervals and singleton steps. Include the entering observer state and the interval identifier in the letter counted for a step.

Make a separate accepting history for each work tape and each orientation. In one such history keep the current symbol and a stack of the cells on the chosen side in order. Initially the symbol is blank and the stack empty. A stationary write determines the next symbol. A move away from the retained side pushes the written symbol and can guess any symbol at the new head. A move toward that side pops the new symbol, using blank if empty. The unused half is forgotten. This is sound for a true run, since an empty pop visits a fresh extreme. Other work tapes can be guessed. Use a history with no tracked work tape if there are none.

All histories start with the real input. Enforce it through the initial rightward scan, allowing stays and recording overwrites at the current input cell. After the first left move one may guess subsequent input symbols. Use the real finite control, full deadline and stationary halts in every history. Require the same final observer state and the **same counts of every decorated letter** in every history. In particular the marked steps agree. Any real acceptance passes. The histories need not be in the same order elsewhere.

**Small question.** This existence test has a nondeterministic check of length and time polynomial in $q$ and $`\ell`$. Intersect each stack machine with the observer and the finite controls for the ordered clock intervals and ordered constant input runs. For the input, output a run label at the first visit to each new cell. Use an unbounded blank tail after the last cell, and permit unused suffix cells to be reported in order after the scan is abandoned or the simulation halts. Keep that suffix separate from time steps. Require the exact counts for the original input runs and for the clock intervals. One can charge the first visit on requesting a scan symbol, so a final move need not consume another input cell. These conventions also allow accepting early and holding through the rest of the clock.

The resulting pushdown automata have polynomially many states and transitions. Convert to context-free grammars by using start state, popped symbol and end state for each stack subcomputation. A final drain may empty the stack. Guess production counts. Check one start, balance at every nonterminal, the requested terminal counts and reachability of the used rules from the start in the positive support. This is the production-count construction of [Verma, Seidl and Schwentick, Theorems 3 and 4](https://www2.in.tum.de/bib/files/Verma05Complexity.pdf#page=7). Alternatively remove empty and unit rules and use binary normal form with a separate empty case. The counts then use only $`O(\ell)`$ bits since there are $`O(T+N)`$ terminal occurrences. Reachability matters because disconnected positive cycles cannot be counted freely.

For comparison [Esparza, Ganty and Majumdar, Lemma 4 and Proposition 2](https://arxiv.org/pdf/1201.3194#page=5) use counts of ordered bounded expressions. That comparison is exact on the bounded words, as here for the constant input runs. The full transition stream is unrestricted. Equality of its counts, even after taking the observer product, has no corresponding exactness guarantee.

The smaller program checks this joint claim within the old raw length $r$, including its own text, the observer, the marks, the parameters for generating the fixed runs and its unary time. Executing $p$ on that whole smaller input including padding costs $`O_p((r^E+2)^k\log(m+2))=o(m)`$. There is just one such execution per branch. The verifier for $U$, its exponent six and the outer waiting construction are unchanged.

## Why coding the complete run can ask for too much

A useful converse to the [sampler soundness proof](when-a-noisy-sampler-gives-away-a-padded-rejection.md#how-a-proposed-decoding-can-be-checked) applies even to a passing proposal that is far from the graph.

**Extraction.** At a particular time, at most a $`1/32`$ fraction of full tapes have no offer. The exact clipped draws were available except on this fraction. Fewer than $`1/8`$ of ordered tape pairs allow any bad pair of offers, including on the diagonal of times. There is a nonempty tape against which fewer than $`2/15`$ of partners can violate the diagonal test. Otherwise the violation fraction is at least

```math
\frac{31}{32}\cdot\frac{2}{15}\gt\frac18.
```

Pick one value on that tape. Except on a fraction below $`1/32+2/15\lt1/6`$, every tape offers **exactly the singleton consisting of that value**. For any two times the chosen values obey their test since $`1/6+1/6+1/8\lt1`$. Hence the values are the real records.

Fix $`4\ell`$ common tapes so that a strict majority are good simultaneously for every time. Random independent tapes fail somewhere with probability at most

```math
2^\ell\,2^{4\ell}\,6^{-2\ell}=(8/9)^\ell.
```

A circuit guesses witnesses for a strict majority of these tapes offering the same complete record. It raises its valid flag only on success and returns the requested bit. There is a successful guess at every time and every successful guess gives the right bit. This is a **single-valued nondeterministic circuit**. Its size is $`(s+\ell)q^{O(1)}`$. Use direct gate evaluation of the guessed sampler now fixed in the circuit. Each checked list of seeds, comparison, field calculation and offer uses only polynomially many such evaluations and extra operations in $q$. No deterministic inversion assertion is needed.

**Hardness premise only for the whole-history option.** Suppose a fixed language $`W\in\mathrm E`$ requires at least $`2^{\epsilon n}`$ gates in this single-valued model on every sufficiently large length $n$, for a constant $`\epsilon\gt0`$. This is the premise of [Miltersen and Vinodchandran, Theorem 1.6, 2005](https://d-nb.info/1238577385/34#page=6). We use no derandomization conclusion. The premise is open. It would follow from $`\mathrm P=\mathrm{NP}`$. Indeed, at table length $`M=2^n`$, ask whether a given prefix extends to a table disagreeing with every such circuit of size at most $`M^{1/3}`$. Guess the completion. For each circuit there must be an input on which either every guess has flag zero or some flagged guess gives a wrong bit. Guess wires can be renumbered. This is a fixed polynomial-hierarchy question in $M$ with padding to length polynomial in $M$. Under the collapse it is decidable in polynomial time in $M$. Counting circuit descriptions supplies a first completion and prefix queries construct one in time polynomial in $M$.

Take a fixed integer $d$ large enough that computing $`W(x)`$ at length $n$ takes at most $`2^{dn}`$ steps for large $n$. Use

```math
n=\left\lfloor\frac{\lfloor\log_2 N\rfloor}{d+8}\right\rfloor,
\qquad B=2^n.
```

One list consists of all $B$ distinct blocks $`x\,W(x)`$ in increasing order of the $n$-bit words $x$. An ordinary machine can place each bit $`W(x)`$ in a designated control bit at a known slot of the generation. Use a slot duration $`O(2^{(d+3)n})`$, common to all $x$ of this length. A unary timer of that length can be built by repeated doubling on spare tapes. Compute, clean scratch and prepare the next index inside one pass, waiting for the endpoint for the designated output step. Allow a fixed return pass. Include a fixed number of endpoint steps and the same number of steps for writing each index. All work sites except the output lists can use nonnegative cells. This gives a regular slot schedule without any bound on how the answer itself depends on $x$.

For the first occurrence of this list a nonuniform circuit can hardwire the first slot time and stride. It addresses the state bit for $x$ by ordinary multiplication and addition on $`O(\ell)`$ bits. Thus a passing sampler proposal would compute $W$ at length $n$ with circuit size

```math
N^{1/(E^2 k)+o(1)}.
```

Take $k=2$ and a sufficiently late occurrence with $`1/(E^2 k)\lt\epsilon/(d+8)`$. There are arbitrarily many syntactically distinct programs with the behavior below, by unused states, so unbounded occurrence indices are available. No machine has to know its occurrence. For these headers no sampler proposal can pass at any sufficiently large $m$. All genuine smaller questions of this type therefore have positive truth. The argument uses **every passing proposal**, since merely excluding good generators would leave the truth of the smaller questions undetermined.

For the unconditional controls one can use any easy bit in place of $`W(x)`$.

## The printed decisions

All opponents below make the same initial pass. They skip the two hat fields of their own header and the zero gap, then distinguish a one-tape inner program by its tape count after the inner unary length. This is possible in one rightward scan. Use a spare unary stack for each header length, pushing on the length bits and popping on the body with the delimiter handling the turn. A bottom marker or a distinguished first tally symbol detects the last pop. A fixed binary tape alphabet suffices. For the actual headers and inner texts in these comparisons the parsed lengths are constants. The one-tape case can be revisited and simulated on the deterministic lookup family in $`O(N\log N+m^6)`$ steps. No general solution of arbitrary inner programs is required.

On the other inputs remember the last three bits through the most recent zero. At the right blank their first bit distinguishes the main tag zero from the two smaller tags one. Return one on the smaller tags. On the main tag run the chosen list comparison and accept just on a mismatch. A mismatch flag is sticky and does not affect any movement or duration. The real copies always agree.

We use initially blank output tapes, writing towards negative positions. A list occupies a contiguous block of nonblank symbols between blanks. Rewinding means crossing those symbols in reverse without changing them, reaching the blank and stepping back to the first symbol. A comparison can erase as it advances. All computations below fit $`(N+2)^2`$ including the initial scan. The ordinary timeout and decision semantics are unchanged.

### One joint write and two separate writes

One version writes two copies together on distinct output tapes and rewinds them separately before comparing. A constant-state invariant suffices. During generation the outputs have equal contents and aligned heads at the free end. During the first rewind the second head stays at that end, and during the second the first waits at the beginning. Both compare from the beginning in lockstep. Equality, the shape of the contiguous words and these head locations are regular column conditions. Empty output can reject immediately.

The initial scan itself has a regular safety proof on the main word. Compare the unchanged input to the reference. For the fixed hat fields a finite control can check the constant-size counter contents and prefix progress, loop through the gap, and recognize the correct running suffix state by scanning up to the head. The marker at the initial origin fixes the start. Consequently the old table branch and the positive smaller tag are unreachable. The generation routine can be treated as making arbitrary equal writes. Give it no other accepting exit.

Here is a serial version for which a **single** configuration invariant fails, but a matched product works. During the first scan write two identical unary timers, one mark per input cell. From the right blank, leave both timer heads at the last mark. The next two segments each take $`N+1`$ steps. On each of the $N$ marks advance a deterministic worker by one step, moving its timer head back. On the blank finish the segment. Use disjoint fresh copies of the same worker, started in the same state, ignoring the inactive copy. Each carries out an unbounded enumeration of the lists above in increasing index length, writing a contiguous output prefix. At a timer stop keep exactly that prefix. The two outputs agree even if a timer interrupts a computation. The list at length $n$ completes well before $N$ since the total enumeration through $n$ costs $`O(2^{(d+4)n})`$. It has the designated slots. The final segment rewinds and compares, then holds its decision until the deadline.

Use four lengths

```math
N+1,\qquad N+1,\qquad N+1,\qquad T-3(N+1).
```

Here are details ensuring the regular proof works for **arbitrary guesses** at the starts.

1. In the scanner segment use an increasing time marker and align the input head with it until the right blank. The two timers mark exactly the scanned prefix. Thus at termination the first worker can start with both timers and fresh worker tapes. The fixed reference and the static end flag at $`N+1`$ suffice to check the alignment at the blank.
2. In both worker segments use decreasing markers. While the marker is above one, the relevant timer head is two coordinates to its left. At one it scans the left blank. The last step hands over control. Conditional on the first worker's proper entry, the second copy and its timer remain ready throughout. These assertions are regular and imply the second worker's proper entry at a matched join.
3. Conditional on both frozen entries being ready, the workers have the same progress marker and identical active states, tapes, output and head locations in their respective copies. Include the equality of their timers. It is preserved at every simultaneous step. At the exits compare the completed outputs, with equal heads and the common contiguous shape. The second worker also preserves the inactive first output from its own frozen entry. Hence matching the two joins transfers actual equality of both output tapes to the last start.
4. Conditional on equal output tapes in the comparison entry shape, use the separate rewind and joint comparison invariant of the preceding version.

These implications on frozen starts and current rows are a single regular invariant. Failed entry conditions are harmless since a bad final state requires **all** joins. Neither timer values in binary nor arbitrary contents of an earlier guessed computation have to be evaluated by the proof. The optional list bit assumption is unnecessary for this discrepancy.

In contrast, after the first worker and before the second, the negative cells contain the first output with the second still blank. The scratch tapes have no data there. In a one-segment proof, find three boundaries with the same automaton state in the completed list for length $n$. Avoid the edge blocks. Interchange the two successive strings of whole blocks. They are distinct by their first blocks, also when scanned backwards. This preserves the automaton result. The altered real continuation produces a mismatch when the second copy is generated and compared. Closure and exclusion are impossible. This argument applies to a single forward segment with its frozen time-zero start, which is also blank there. Thus the comparison really changes what one can certify on the same selected word.

## Reverse order on one physical tape

Use $B$ zones in sequence. Write the same list for length $n$ separately in each, from the origin outwards, leaving a blank separator. Then take the zones in reverse order. In each, rewind and regenerate the expected list with a fresh worker, comparing to the earlier symbols and erasing as they are read. Travel across the cleared cells to the next separator. The generator and its timing ignore the latch and stored data. During a rewind the control and all other scanned symbols are constant in the interior. Counters are unnecessary there. Outside work uses only nonnegative positions. In particular no other tape has a second copy aligned with the negative cells. Crossing a zone a second time after clearing it reads blanks.

The program can use $`O(N\log N)`$ preliminary work to count $N$ and set the parameters. The list work costs $`O(2^{(d+5)n})=o(N)`$, including all erasures, checks and motions. The final decision reads the sticky flag. A changed bit of **any** list at the end of its write would force acceptance. No timeout argument is needed. Every used zone is at distance less than $T$.

### An accepting report at every observer

In positive work coordinates the generator has no instructions that look back at the order of a stored zone. For one zone let $x$ now denote the **whole** written list. Consider a purported acceptance in which a different list $y$ is read at comparison. Write $x$ for real, leave the other data unchanged and use the latch set by the altered comparison.

* Keeping the written side as the stack at the original write, report the actual rewind of $x$. The comparison returns over discarded cells and can report $y$.
* Keeping the opposite side, report the rewind as $y$ as well. The original writes were discarded. The comparison pops precisely the saved symbols of $y$.

Keep the two end blocks fixed. In particular the first symbol on returning from the blank is compatible with all stays. The comparison erases both reported strings identically. All other tapes, including registers used by the generator, can follow their genuine rules in both histories. They can use the first history when they are themselves tracked. The input is unchanged. Only the interior rewind transitions differ **between these two histories**.

To make every count match, mark the observer states at whole-block boundaries of the actual rewind. Among the boundaries inside a single interval away from the marked steps there are three with the same state, since $B$ grows as a positive power of $N$ and only $`O(q^2)`$ boundaries can be covered otherwise. Exchange the two adjacent loops between these three cuts. Each loop begins at precisely the same state as before. The complete multiset of decorated transitions and the state on leaving the interval are preserved. The strings differ since the equal-length blocks have distinct names. Use the resulting order in reverse as $y$. The common continuation may depend on $y$ since the observer was already synchronized before that continuation.

This also explains the use of a **single** observer chosen before asking for the histories. A collection of observers works by the same argument when its product state count obeys the bound. It would be a different condition to require one fixed pair of histories passing every observer.

### Why more forward segments still lose

Fix any cut schedule and any proposed invariant. We show that even allowing $`K\le q`$ in this lower bound is harmless. For each zone take the time interval of its write and the time interval from the start of its rewind to the completion of consumption and erasure. Use closed intervals at configuration times, including the pre and post configurations. Leave at least one spacer step between operations. No cut is charged to two writes or to two consumptions.

At most $`2K`$ zones have a cut touching either operation. In any remaining zone each operation lies wholly in a segment. Use **local** times from the start of those segments in the forward product. For each ordered pair of segments, at most one such zone can have overlapping local write and consumption intervals. Indeed for any two zones the writes are strictly ordered in one direction and the consumptions in the other. Overlap in both would contradict these inequalities. Therefore

```math
B\gt 2K+K^2
```

suffices for a zone with strictly separated operations in the product. This includes pairs in the same segment. The disjoint-zone construction ensures that while another operation is active elsewhere its data do not occupy this zone.

**Guessed starts.** Use the true configurations at segment starts before this zone is consumed. At starts after consumption use the true continuation with the latch set. No cut crosses the consumption. The post-consumption continuation is identical for every nontrivial permutation of the chosen list since the list was erased, the comparison does not steer the generator and no other data remember the mismatch. Thus these guessed starts can be fixed **before** choosing the permutation. The first start is genuine. The later starts need only be legal. The bet is that they will join at the end.

At any product time used below the zone is either blank in a copy or carries an entire list. Exchange two adjacent strings of blocks in **all** copies where the list is present, including frozen starts. Only the one tape in that negative range changes. Use interior blocks clear of head flags. The nonnegative progress markers cause no labels there. More generally discard every block touching a head flag and stay inside a single remaining stretch. Only $`O_p(K)`$ blocks are discarded. By $`B\gg_p (K+1)(q^2+1)`$ there is room for three equal states even when a pair of states is used. The exchange acts on the complete product columns and preserves membership in the proposed invariant. The automaton reads a single spatial word including all copies.

**Write first in product time.** Follow ordinary product steps to the end of the write. The consumption has not begun. Exchange the blocks once. Now each segment can continue as on a trajectory with the single changed list. The producer delivers the changed contents, every intervening start and current tape carrying them was changed as well, and the later comparison really sets the latch. All final joins match, including the guessed starts after consumption.

**Consume first in product time.** Here the write has not begun even at the end of consumption. Just before consumption change the list as above. Follow genuine product steps through its erasure. Restore the old list in the copies where it is still present. In particular the frozen start of the consuming segment is restored. Its **current** configuration has already set the latch and erased the region. The producer can now write the original list. It joins the original frozen tapes. The consumer joins the later starts with the latch set.

One permutation must work at both changes in the second case. At the first boundary consider the actual product tuple. At the second consider the tuple with post-mismatch latch and the old order in every copy where the list is still present. All data outside the exchange are independent of the choice of permutation, even on the second tuple. Record **both** automaton states at each candidate spatial boundary. Three equal pairs give the same interchange in both scans. Membership agrees in both directions, so the second use works from altered to original order. It is unnecessary to assume the second original-order tuple was reachable.

In either order the purported invariant contains the starting product. Ordinary steps preserve membership. The one or two changes preserve it by the automaton equalities. The resulting bad final state would have to be included. This is a contradiction. In particular a changed frozen start is **never** claimed to be an ordinary transition. The argument concerns a proposed set closed under genuine transitions.

### Actual truth on the two versions

On the reversed lists the main prediction is zero and every smaller prediction is one. The separate history claims are all true, so their smaller predictions are correct. The regular-proof branch fails on every guess. Thus with only the order options the main truth is zero too. With the sampler options included, the main truth is still zero since those smaller predictions are one. The circuit premise makes **every** sampler defect claim true by the extraction argument. Without it the remaining possible errors in this comparison are on these sampler questions. The old one-tape lookups are answered correctly in all cases at large sizes.

In contrast, on the ordinary serial two-copy program the four-segment proof gives a positive main truth against its zero prediction. On headers with the hardness premise, even the sampler defect questions for that same enlarged main program are all answered correctly. This is an example of avoiding reconstruction of hard records, without assuming any stronger ability to evaluate them.

## Scope and evidence

The limits above are for the displayed global forward segments, column order, fixed data, counts and tests. A different proof may use order information in other ways. In particular an [indexed proof with relations](when-a-shorter-question-finds-a-real-error-on-the-same-clock.md#local-proofs-on-the-actual-input) can compare the two copies of the generator directly for **each** zone on the [fixed-sweep implementation](what-one-indexed-proof-must-hide-at-the-frozen-clock.md#why-the-old-rule-can-beat-the-reversed-lists). They do not cover reverse-time proofs, other spatial encodings, repeated local summaries or nonuniformly chosen test inputs outside the stated comparison. Proving that some suitable comparison always finds a real discrepancy for an arbitrary ordinary program remains the missing step.

The proof of the regular test checks the actual ordinary transition. A call to the [recursive summary oracle](why-fixing-the-payload-growth-in-advance-can-fail.md#the-query-interface) can depend on an entire query word without a regular local transition. Treating both answers as allowed may lose an exclusion. Granting the correct bit for free would no longer check the stated system. Nothing here disproves the oracle control for a prescribed width.

**Checks.** The arithmetic of the asymptotic costs, grammar construction, automaton checks, actual machine constructions, change of the list at a product snapshot and circuit extraction are hand arguments. No independent priority claim is made.

* [Singleton offers](../lean/FrozenSamplerSingleton.lean) at `425e111f3` proves `goodAnchor`, `oneRow` and `legalSingletons`, using the previous independent-pair bounds. Build [the imported module](../lean/FrozenSamplerDominance.lean) first.
* [Interchange](../lean/FrozenReplayPermutation.lean) at `d7f5993d8` proves `threeBoundaries`, `interchange` for every transition payment, and `changed` for distinct initial block symbols. [Clock segments](../lean/FrozenProductCuts.lean) at `ccda92db9` proves `separated` given the cut charges and local order, and `twoChanges` given the two membership implications. Lean 4.19.0 at trust zero with mathlib `c44e0c8ee` reports only standard axioms. In particular `interchange` and `twoChanges` require only `propext` and `Quot.sound`, and `changed` only `propext`.
* [Rewind replay](../experiments/check_order_in_the_frozen_clock_rewinds.py) at `5b9e221af` uses headers of $1636$ bits and $128$ or $1024$ blocks. All $56$ tested observers, with $276$ total marked steps, permit the two false reports with identical counts. Genuine scans reject, and a changed write allows actual acceptance. This control reads its stream from the payload. It uses small deterministic inner programs giving both truth signs.
* [Product replay](../experiments/check_the_clock_product_against_reversed_live_lists.py) at `ab6a86d5c` uses a header of $`2{,}048{,}804`$ bits, $`24{,}390`$ transitions in the table, a raw length of $107$ and a padded length of $`17{,}181{,}861{,}798{,}319{,}201`$. There are $`12{,}180`$ steps after the long scan. The clock is $`(N+2)^2`$, including the stationary tail. Among $`13{,}204`$ tested partitions with up to three segments there were $`86{,}424`$ eligible earlier writes and $`102{,}390`$ eligible earlier consumptions. The replay checks $24$ splices in each order, including the two different uses of the same permutation, the literal transitions across the changed comparison, preservation of frozen starts between changes and **all** final joins. It uses distinct fixed blocks with an easy parity bit, unrolled generation and three-state monitors with arbitrary starts at the altered region. It does not claim circuit hardness for the small print.

```sh
python3 -B experiments/check_order_in_the_frozen_clock_rewinds.py
python3 -B experiments/check_the_clock_product_against_reversed_live_lists.py
lake env lean --trust=0 -DwarningAsError=true -o FrozenSamplerDominance.olean FrozenSamplerDominance.lean
lake env lean --trust=0 -DwarningAsError=true FrozenSamplerSingleton.lean
lake env lean --trust=0 -DwarningAsError=true FrozenReplayPermutation.lean
lake env lean --trust=0 -DwarningAsError=true FrozenProductCuts.lean
```

Use the repository root for Python. For Lean, use the `lean` directory with the built module and the pinned mathlib dependencies on `LEAN_PATH`.
