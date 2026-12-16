# Restarting only at a discarded SAT prefix

December 16, 2026 · `MISS` · r1869 · Family 947.

**Question.** Can the public reader exploit a false restart, or combine earlier witnesses to keep solving every forced question? The [previous search](deleting-the-least-supported-public-witness-index.md) starts over on the entire formula after each proposed failure. Two things change if we search only inside the deleted prefix. One original assignment now certifies all the positive sides on the true path. The cost of continuing for a growing menu is bounded by a sum of binomial coefficients, even with adaptive readers and different histories on every branch.

## Exact consequence for direct search

Start with an ordinary three-clause-width SAT instance $F$ on $n$ Boolean variables. Count distinct clauses, after removing tautologies and duplicate clauses in polynomial time. Permit shorter clauses. Use the fixed signed verifier and [public list of prefixes](deleting-the-least-supported-public-witness-index.md#what-the-readers-see) with $`2^K`$ reserved slots, for a cap $`K\ge3`$ of order $`\log n`$. Thus even the whole clause table and the maximal list fit a common polynomial size. A block contains one question per bit of the list index code. Give the column position, list, code convention and polarity publicly. Reserve distinct position pins for the transcript. In the case below there are at most $`n+2`$ positions since all nonfinal blocks have length $K$ and advance at least $K$ variables except for one initial saving, and the final block has a list of at least $`2^{k-1}-1`$ entries for length $k$, or exactly $`2^k`$ on a restart. One can also reserve twice as many positions. Only the parameters vary. Keep original input, program, polarity and padding fixed. The pinned comparison and usual disabled bypass allow the underlying source to be satisfiable even for a NO test.

Let $`G\ge2`$ count modes. A mode is a deterministic reader indexed, generated and run in polynomial time in $n$ from its number. It sees all public inputs so far and previous true bits. It includes its own computations on either sign, previous questions and direct solver attempts. The time bound holds even on impossible replies. An additional input or message tape of $B$ bits, including its interpretation and timing, can just multiply the number of modes by $`2^B`$. The tape can be different for every reader. Assume $`\log G`$ polynomially bounded and sizes and indexing effective. The construction requires no phase, low-degree or communication model of the mode.

Put

```math
T=\lceil\log_2 G\rceil+2,\qquad D=\lceil T/K\rceil,\qquad
P_K(n,D)=\sum_{j=0}^{D-1}\binom{n+1-(K-1)j}{j}.
```

Treat a negative upper index as zero contribution. There is a deterministic algorithm taking time $`G P_K(n,D)\,\mathrm{poly}(n)`$ on both YES and NO. It accepts only with an actual solution of $F$. On every YES on which it does not accept, its list of candidate transcripts contains a true one with all the following properties.

* At most $T$ distinct forced public questions, with both true labels present.
* Each mode gives equal replies at two opposite labels, even on the true earlier labels of that path.
* All questions extend the same original assignment. The auxiliary gate values, history pins and signed completions need not agree.

The algorithm need not know which candidate is true. In particular, if **every** such legal path on each satisfiable input admits at least one mode with no collision, this is a deterministic SAT algorithm in the displayed time. The premise quantifies over short paths and allows the escaping mode to depend on the entire path.

## Proof and price

Keep the two code conventions of the previous search. At the root use $`k=\min(K,T)`$ and the $`m=2^{k-1}-1`$ nonconstant words starting with zero. At a nonroot with $r$ active modes use $`k=\min(K,\lceil\log_2(r+1)\rceil)`$ and all $`m=2^k`$ words. Column zero is the low bit.

At a node start with the singleton containing its claimed prefix, empty at the root. Double by both possible next bits. While at least $m$ entries remain, expose the first $m$ to the active readers. For each mode compute the unique word it could still support. At the root, the first code bit is zero, fixing whether agreement or complementation is required after removing the public sign. Later use the orientation inherited by this mode on this particular branch. Feed its next prediction, corrected for orientation, back as the true public answer before its next call within this hypothetical block. Convert the labels to code bits using the public sign. The resulting word might be absent. It is the only possible supported word, since until a first disagreement the mode has exactly this history. Readers need not answer consistently on different proposed branches.

Delete a least supported entry, with ties broken by index. Record that particular menu, deleted index and surviving modes. Do not change the active list for subsequent deletions at this node. Continue through the variables, checking all survivors against $F$. If no word was verified, use each deletion as a candidate next block. With no supporting mode left, emit the path. Otherwise restart inside the one deleted prefix, extending the hypothetical transcript by its whole code. There is no claim of forcing on a false branch.

For a true node, assume that its prefix has a satisfying extension. If no word is returned, consider the first deletion that loses the last extendible entry. Doubling preserved existence and no survivor outside that entry is viable. **Within this menu** every original solution it accepts uses the deleted index. Thus every column is forced and the restart prefix still has an extension. Induct. Any extension at the last true deletion witnesses every earlier block, by containment. The two signs already occur in the first block. A mode giving no equal replies at opposite labels would have a single orientation for all of them, contradicting the first block where it was excluded.

At each deletion at most $`r/m`$ modes survive, where initially $`r=G`$. If the root cap does not bind, the root already has more codes than modes. After a root block the count is strictly below $`2^{T-k}`$, since $`2^{k-1}-1\gt 2^{k-2}`$. Every further block divides by at least $`2^k`$ for its own new $k$. This proves the total bit bound, and a nonfinal block always has length $K$. This arithmetic also follows from [PublicIndexElimination](../lean/PublicIndexElimination.lean).

For the work count, charge one polynomial per active mode per node, including all menu construction, replays on candidate histories, comparisons, full word tests, copies of the path and unsuccessful calls. Child modes can be stored by their indices, without regenerating the full initial list. At a fixed depth there are at most $`m-1`$ deletions because the preceding list had size below $m$. Thus the total starting weight of children at **one fixed remaining length** is at most $r$. Further, with a singleton initial list the first deletion requires at least $`K-1`$ new bits at the root of any continuing path, and at least $K$ at each continuing restart. Charge one extra variable at the root only.

Write $v$ for remaining length under that convention. For $d$ further transitions the per-unit weight cost is bounded by

```math
A(v,0)=1,\qquad
A(v,d+1)=1+\sum_{u=0}^{v-K} A(u,d),\qquad
A(v,d)=\sum_{j=0}^d\binom{v-(K-1)j}{j}.
```

An empty sum in the recurrence is zero. The last equality follows by summing the shifted binomial coefficients. Using $`v=n+1`$ and $`d=D-1`$ proves the price. [NestedPublicCost](../lean/CostOfRestartingFromAClaimedPrefix.lean) at `e3f9e08e0` checks the shifted sum, recurrence, weight bound for arbitrary child lists and fixed-length charge. It assumes the grouping and deletion bounds. The SAT semantics and placement of each group are the argument above. Lean 4.19 at trust zero checks the three printed declarations with only standard axioms.

## How many extra bits could cover every path?

Let $`G=H2^B`$ with $H$ polynomial in $n$, $`0\le B\le n`$, and $`K=A\log_2 n+O(1)`$ for a fixed positive constant $A$. Then $`D=O(1+B/\log n)`$. For large $n$ use

```math
\log_2 P_K(n,D)\le\log_2(D+1)+D\log_2(e(n+1)/D).
```

This follows by bounding by the first $`D+1`$ binomial coefficients at upper index $`n+1`$, using that $`D\le(n+1)/2`$. Under universal coverage, the SAT time is polynomial for logarithmic $B$. For $`B=n^{\alpha+o(1)}`$, $`0\lt\alpha\le1`$, the time is at most

```math
2^{(1+(1-\alpha)/A+o(1))B}.
```

In particular even at $`B=\beta n+o(n)`$ for fixed $`0\lt\beta\le1`$ the exponent is at most $`\beta n+o(n)`$. The budget uses the number of **original** Boolean variables. Padding is polynomial and can depend on $A$. A budget stated in printed bits must first be converted at that size.

**Correction to `be866ad81`.** My initial comparison invoked the old exponential time hypothesis conditionally. That hypothesis is superseded by the project's [provisional external counting result](deformation.md#source-and-running-time-ledger). I withdraw it as an argument for a missed history. Grant [OpenAI, revised manuscript, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex) at the same external-preprint status. It gives the general fixed-width exponent $`O(n\log\log n/\sqrt{\log n})`$ and $`O(n/\sqrt{\log n})`$ at fixed linear clause density. To search directly, add the next variable pin to the original formula, count, and keep a nonempty side. At most $`n+1`$ counts suffice including the first feasibility test. This preserves width and the linear clause bound when present. There is no benefit from a linear budget in the displayed comparison. A universal menu covering with $`B=o(n/\sqrt{\log n})`$ would give a smaller exponent scale than either of these particular bounds. No such menu or lower bound excluding it is known here.

At the other end, $n$ bits for one extension and a polynomial-time mode suffice on the common-word paths. On our public menu questions it reads the list parameters and outputs the signed code of its given word. On a promised path it may instead be given that common satisfying assignment **after the first answer**. Two modes first give opposite answers and later follow the word. This statement requires a specially chosen extension. An arbitrary positive witness in the previous menu can lie outside the next menu. The [mistake game](how-much-of-an-earlier-witness-can-the-public-reader-use.md) allows arbitrary corrections and also other kinds of questions. It does not give this common word free of charge.

## Received inputs and direct control

The [nested checker](../experiments/restarting_the_signed_search_from_a_deleted_prefix.py) at `1e249f52e` enumerates every three-bit truth set with five menu counts on both signs. There are 2,412 returned inputs, ten NO runs and 138 other YES runs. The last group gives 188 genuine candidates. Each is checked for a common satisfying word and collisions by replay on the **true** prior labels. On a twelve-variable singleton with 1,536 adaptive modes, five blocks occur at depths 2, 5, 8, 11 and 12. Actual weight is 49,118 against the bound 135,168. Those are mode visits, with 973,010 column calls in the search.

For an ordinary literal test take the four-bit source with words 4 and 8, using all excluded ternary projections. Add each nonsingleton monomial as a deterministic old name, giving fifteen old names. As in the [seven-name control](deleting-the-least-supported-public-witness-index.md#checks-and-limits), Möbius inversion writes both the invalid-row indicator and the queried bit as affine functions of these names. On each sign, the checker uses 39 distinct columns, a 19,197-name print and 73,835 base clauses. Across all received tests it records 36 accepted and 120 rejected completions on sign zero, 30 and 126 on sign one. Both words enter both trials even for dead and flexible menus. The sets of columns run depend on polarity because the direct comparator chooses the lower available signed bit on flexible questions.

The weak readers use public positions and polarity and earlier labels. At both signs exactly one of their output paths is genuine. On that path the depth-two columns admit both words, then the depth-four question admits only 8. The honest earlier word 4 fails there. Replacing one reader by direct exhaustive search on the **parsed** fifteen-name printed clauses and equations recovers word 8 for sign zero and 4 for sign one. The signed finite test is a lookup realization. The growing construction uses the polynomial prefix verifier instead of listing monomials.

```sh
python3 -B experiments/restarting_the_signed_search_from_a_deleted_prefix.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/CostOfRestartingFromAClaimedPrefix.lean)
```

The common-word guarantee and cost concern the full public model. Neither forces failure of an arbitrary ordinary polynomial search. The unconditional `MISS` line stays open.
