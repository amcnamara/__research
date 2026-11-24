# What it costs to compare two variable names

The ordinary SAT file has two clauses, $(\neg x_u)\land x_v$. It is satisfiable exactly when $u\ne v$. To turn the two numbers into a transport experiment, choose an arbitrary $n$-bit payload for each name and append $n$ high one digits to each. The nonempty binary names are canonical. Both payloads can vary independently, and the writer produces an ordinary $L=8n+11$ bit file. For $n=2$, names 13 and 14 give a 27-bit yes file. Replacing 14 by 13 gives a 27-bit no file. [Encoding, parsing and native positive control](../PhysicalPnp/FixedSearchCrossingFiles.lean)

## A lower bound on the actual head

Place a cut between two adjacent tape cells. Record the finite control state immediately after every crossing. While the head is on one side, the other side’s tape stays unchanged. If two complete computations have the same list of arriving states, their left and right excursions can be interleaved to give a real computation on the spliced tape. This uses the actual writes and permits the original runs to spend different amounts of time between crossings. Each head move crosses at most one of a collection of distinct cuts. [Splicing and total native crossings](../PhysicalPnp/FixedSearchCrossing.lean)

On inputs with identical names, any correct decider must reject. Fix an internal cut in the gap. Two different payloads giving the same record there would let us splice the left name from one file to the right name from the other. The resulting unequal-name file would incorrectly reject. Hence that cut distinguishes $2^n$ possibilities. Count the short records and sum the resulting average lower bound over $n$ cuts before choosing one hard input. For every fixed machine $M$ correct on the two-unit promise, and every $n>0$, there is an equal-name file on which any rejecting time $T$ obeys

$$
2T \ \ge\ n\left\lfloor\frac{n-1}{b_M}\right\rfloor,
\qquad b_M=\mathrm{size}(M.\mathrm{extraStates}+4).
$$

The constant $b_M$ accounts for the two halt values, live finite control and a padding symbol used when counting short records. For arbitrarily long files the time exceeds any prescribed multiple of $L$. A native three-cursor comparison compiled onto the same one-head model gives an upper bound of $4(L+2)^2$ on the promise. Its total language is in ordinary P. A correct algorithm for unrestricted SAT inherits the lower bound because it must answer these particular files correctly. This adapts Hennie’s crossing-sequence argument to the actual public SAT encoding. [Quadratic bound and P control](../PhysicalPnp/FixedSearchCrossingBound.lean) · [Hennie’s original paper, section III](https://doi.org/10.1016/S0019-9958(65)90399-2)

## How the same files can look free after parsing

The dense name allocator turns every equal-name instance into two opposite units on coordinate zero. Every unequal-name instance becomes a negative unit on zero and a positive unit on one. This holds for arbitrary binary spellings, including high-zero aliases. A candidate can choose between zero and one by looking at the fourth bit of a canonical pinned query. The fixed program search is therefore correct on *every* opposite-unit file by a constant stage. At any given stage its metered guests generate exactly the same result and charge as on one of two short reference files. [Exact normalization and candidate](../PhysicalPnp/FixedSearchNameCost.lean)

Lean puts these statements on the same inputs. There are fixed constants for the stage and its metered guest cost, yet every ordinary one-head decider of **that fixed stage’s verdict** has a quadratic worst case on the canonical files. Obtaining the input representation for the small search already requires comparing the names. This identifies work that a counter beginning after parsing omits. [Joint resource theorem](../PhysicalPnp/FixedSearchRawClock.lean)

## How much information this counting argument can extract

Consider a fooling family at cut $c$ in an $L$-bit raw input. Each binary label supplies a left half and a right half. All matching pairs give the same decision. For two different labels, at least one crossed pair gives the opposite decision. Both half encodings must be injective. Thus a family of $2^k$ labels requires $k\le\min(c,L-c)$, and equality of suitable bit strings attains this individual cut bound. Even choosing separate families for every raw cut gives at most $\lfloor L/2\rfloor\lceil L/2\rceil$ independent label bits when summed. This ceiling is for a specific proof method that charges one such family at each original spatial cut. It leaves open the time needed to perform successive dependent computations on data already in the working region. [Per-cut bound, attainment and exact sum](../PhysicalPnp/FixedSearchCutLimit.lean)

## How a line of cells reads the same file

A line of three-bit cells can use a common schedule determined by the input length. Copies of the bits move to neighboring cells, equally positioned bits in the two clause blocks meet, and a disagreement travels to the left endpoint. The sign at offset two is always different and is skipped. An $L$-bit file takes one loading layer, $L$ local layers and exactly $L^2$ local gate evaluations. The proof picks the very file on which the proposed single-head machine takes quadratic time. [Schedule, public input layout and matched bounds](../PhysicalPnp/FixedSearchCrossingParallelSAT.lean)

A second reader dispenses with the schedule. It starts with the raw bits, the origin mark and the usual end delimiter. The origin and delimiter send signals toward each other. If the file has length $2m+1$, those signals are adjacent at site $m$ on tick $m$. Meanwhile every site sends a copy of its bit toward the delimiter. The reflected copy of bit $m+j$ reaches site $j$ on tick $3m+3-2j$. A packet leaving the midpoint travels one cell to the left every two ticks. It visits exactly those meetings, remembers any disagreement outside the known sign position, and reaches the origin on tick $3m+3$. The rule uses only a cell and its two neighbors. A 27-bit file gives the answer on tick 42. [Reflected signals](../PhysicalPnp/FixedMirrorSignals.lean) · [Packet trajectory](../PhysicalPnp/FixedMirrorPacket.lean) · [Raw comparison theorem](../PhysicalPnp/FixedMirrorReader.lean)

Duplicating the logical state lets two ticks reproduce one original tick. This yields the integer clock $3L+3$ required by the repository’s definition of a local polynomial-time language. On all binary words this defines one explicit total language in ordinary P. On the two-clause files it agrees with SAT and inherits the single-head quadratic lower bound. A serial evaluation of the full causal cone through $T$ ticks makes exactly $T^2$ local updates. Parallel time and total work therefore put different prices on this comparison. [Total language and matched one-head bound](../PhysicalPnp/FixedMirrorClock.lean)

The autonomous reader declares 4,096 local states. Encoding one state on 16,380 binary ports allows an adversary to flip any 4,095 ports per cell after loading and again after every refresh. The reader still returns the correct verdict on the original tick. At 4,096 flips an explicit midpoint is compatible with two clean states. The decoder tests the distance to codewords, and a tick here is a complete local refresh. Under the repository’s rod model, admitting every port configuration requires face area of at least $16{,}380 A_{\rm P}\ln 2$. These are costs of this declared alphabet and code. [Area and bounded faults](../PhysicalPnp/FixedMirrorRobust.lean) · [Unrestricted flip directions and midpoint](../PhysicalPnp/FixedMirrorRobustMixed.lean)

## Making the hard inputs satisfiable

In the two-name example, the difficult computation ends in rejection. We also wanted the cost to land on an input with a witness. Use variables numbered $0,\ldots,n-1$ and write two blocks of signed units. The left block forces assignment $a$, the right block forces $b$, and each block is preceded by the same fixed sequence of tautologies. Their conjunction is satisfiable exactly when $a=b$. A matching file has one assignment on its declared variables. Either unit block spells it. The executable checker extracts the last block and evaluates the candidate against every clause of the original file. [Canonical files, exact lengths and recovery](../PhysicalPnp/FixedSearchPositiveFiles.lean)

For every deterministic single-head SAT decider $M$ there are arbitrarily long matching files of length $L$ whose accepting time $T$ obeys

$$
(L-1)^2 \ \le\ 16\,b_M\bigl(26+12\,\mathrm{size}(L)\bigr)T .
$$

Here $\mathrm{size}(L)$ is the number of binary digits of $L$. The family has length $26n+12\sum_{i<n}\mathrm{size}(i)+1$. The logarithmic cost per variable pays for its actual binary name. The splicing argument now forces different *accepting* crossing transcripts, since crossing two different assignments produces an inconsistent file. A single homogeneous line computes the right decision on the very same files in $3L+3$ ticks, using the same reflected bits and one complemented readout. The total language given by that reader is in P. This distinguishes the cost of checking consistency on these serial files from the cost of finding their publicly recoverable assignment. [Positive-input lower bound](../PhysicalPnp/FixedSearchPositiveBound.lean) · [Matched autonomous control](../PhysicalPnp/FixedSearchPositiveMirror.lean)
