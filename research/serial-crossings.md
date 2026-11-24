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
