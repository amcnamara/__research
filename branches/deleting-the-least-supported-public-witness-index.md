# Deleting the least supported public witness index

December 16, 2026 · Family 947 · `MISS` · r1861.

**Result.** Let $G$ be the number of deterministic public bit readers at a common padded size, $`G\ge2`$. They may inspect the entire signed source and both trials, without any query restriction. Fix a polynomial bound on their number, generation and running times. There is a deterministic polynomial search on $F$ with the following guarantee on each satisfiable input.

* It returns a verified satisfying assignment, or
* it produces a polynomial list of proposed transcripts. At least one is correct. That transcript uses at most $`\lceil\log_2 G\rceil+2`$ forced questions about the same $F$, at the same size. **Every reader** has two questions there with opposite forced bits and equal replies.

The procedure runs on NO as well and never accepts it. The second outcome gives no certificate of unsatisfiability of the opposite trials. There is no claim of knowing which proposed transcript is correct. The strength is the small simultaneous support. The dependence on the number of readers is best possible in leading constant across polynomial menus.

**Main obligation.** No failure of the search on YES is established for an arbitrary public menu. Forcing this for every such menu would already separate $P$ and $NP$. The [earlier prefix test](covering-a-public-reader-list-on-one-sat-prefix-tree.md) used committees at one next-bit question per step. The [obstruction to those policies](when-a-public-vote-policy-needs-the-clause-table-again.md) allowed an extensive public table. Here the verifier itself tests membership in a specified list of prefixes.

## What the readers see

Use the [public forced choice](testing-the-public-access-transfer-against-exact-forced-decisions.md#which-promises-must-survive). At least one solution of $F$ must exist for a loss of all viable prefixes to matter. Neither uniqueness nor recognition of unique extension is assumed. A menu here means a list of algorithms, independent of the transcript to be found. A reader sees the **whole** input to a single question. It can recompute the procedure, compare both signs, enumerate part of the solution space or use a better SAT algorithm. Include such work in its actual time. It gets no feedback from other questions about which trials really extend.

Use $`n\ge8`$ as a length bound on the input and its witness. Smaller cases can be solved directly. Put $`K=\lfloor\log_2 n\rfloor`$. Reserve space for up to $`2^K`$ distinct prefixes of equal length and a column number. For each such list, assign distinct binary codes to its indices by one of the two conventions below. An extension is an ordinary satisfying word of $F$ beginning with one of these prefixes. The two trials for a column ask for extensions with value zero or one of that code bit. Fix a common polarity, absorbing any fixed sign into the codes.

This fits the [original program format](one-public-reader-that-exposes-the-complete-forced-input.md#when-the-simulator-has-to-pay-the-last-unit). Put parameters for the list, its convention and column in the **first** variables of a fixed verifier formula. Ask about the next bit. Following variables hold the witness and gate values. Check all comparisons, the source clauses and the claimed bit by polynomial circuits with deterministic extensions. One can put $F$ in the parameter string too. Use a bypass flag in the prefix so that the source has a trivial solution even on NO, and disable that bypass at every question. Pad each short gate constraint to proper triples with the usual distinct spare names. All occupied positions and lengths are chosen from $n$ before knowing $G$ or any answer.

Equivalently put the verifier with those parameters and first witness bit into the [permutation of public pairs](one-cycle-on-the-same-public-names-at-the-missing-answer.md#what-the-reader-learns). This keeps the signed source, width, coordinates, marker and polarity fixed across the questions. The reader may use the program visible in the partners. The old matching works throughout and so does the moved matching. In the latter, the old ranks need not survive the change. The equivalence uses exactly the extensions supplied by the previously checked transfer.

## The search without feedback

Write $`g=\lceil\log_2 G\rceil`$. Each run starts at the empty prefix. Double the current list by appending each possible bit to each prefix. While at least $m$ prefixes remain, select the first $m$ and delete one as specified below. Repeat through the variables, then directly verify the remaining complete assignments. At each depth at most $`m-1`$ deletions are needed since $`m\ge2`$ and the preceding depth ended below $m$.

For each attempted deletion print the $k$ column questions for those $m$ prefixes. Ask the readers about the columns separately and collect the $k$-bit prediction of each reader. Choose an index with the fewest supporting readers and delete its prefix, using a fixed tie break. Record the questions, that index and the surviving readers for one possible restart.

* **Initial run.** Take $`k=\min(K,g+2)`$ and $`m=2^{k-1}-1`$. Use as codes every $k$-bit word starting with zero except the all-zero word. Each reader supports a code when it predicts the code or its complement. This supports at most one index. Save that reader's orientation by its reply to the first question.
* **Restart.** Suppose $r$ readers supported a previous deletion and inherit their orientations from the initial deletion on this path. If $`r=0`$, output the path as a candidate transcript. Otherwise take $`k=\min(K,\lceil\log_2(r+1)\rceil)`$, $`m=2^k`$ and use every binary word as a code. Support now requires exact agreement after applying the saved orientation. The orientation cannot change again. Use the supporting readers for the next restart.

When a run fails, recurse on **every** recorded deletion. The next run again searches the entire original $F$. A restart assumes that the preceding deletion lost all viable prefixes. We pay for all guesses, including false ones. A verified word anywhere suffices.

At the first stage at most $`G/m`$ readers survive each deletion, and $`4m\gt 2^k`$ since $`k\ge3`$. Thus after the first block their number is strictly below $`2^{g+2-k}`$. If the number entering a later block is below $`2^t`$, at most $t$ bits are used and the number left is below $`2^{t-k}`$. In all cases the last run on a path uses up its remaining readers if it uses fewer than $K$ bits. This proves both bounds

```math
\text{columns per path}\le g+2,\qquad
\text{runs per path}\le D=\lceil(g+2)/K\rceil .
```

There are at most $`n2^K`$ possible deletion steps in a run. The whole recursion uses at most $`(1+n2^K)^D`$ nodes including leaves, and a run costs at most $`n2^K K`$ times polynomial printing and administration costs plus that many evaluations of the whole reader list. Since the padded input length is polynomial in $n$, $`g=O(\log n)`$ and $D$ is bounded. In particular this works for menu sizes larger than the entire list storage in **one** question. Reserving space for more than $G$ prefixes from the outset would have a circular cost if $G$ grew polynomially in the resulting print length.

## Why one transcript is true

Suppose $F$ has a solution and no run succeeds. In each failed run, consider the first deletion leaving no extendible prefix anywhere. There is such a step since doubling preserves every surviving solution. Just before the deletion there was an extension, and every such extension used the deleted prefix. For this particular step all its column questions are forced to exactly the proposed code. Subsequent steps may be dead. Take the branch of the recursion guessing that first deletion on every restart. Each recorded answer on that path is true.

The first true block contains both labels. A reader without a conflicting pair on the path is constant on each label class, with the two constants opposite. Up to its saved orientation it must therefore be right on every column. It would survive all stages, which is impossible. For a single reader one can repeat it twice, then take just the conflicting pair of the true transcript by listing the candidates for that pair.

Consequently if every YES avoided this short common cover for one uniform polynomial menu, even just at all sufficiently large sizes, the algorithm would solve SAT. In the other direction a SAT decider on the full public trial with bit one answers every forced input correctly. No argument about the expense of simulating some particular oracle is involved.

In the [earlier weighted test](one-public-reader-that-exposes-the-complete-forced-input.md#when-the-simulator-has-to-pay-the-last-unit), the menu size and the number of slots per label can therefore be separated. On failure one needs at most the next power of two $T$ at or above $`g+2`$ slots per label. Repeat arbitrary entries in each class to fill it. The original weights $T$, $`T+1`$ and the last correction to one give a table of $`2T^2`$ addresses. The same divisibility argument excludes perfect balance for **every** reader on this one table. This is about its size, without a lower bound on finding the public bit.

## How small could the support be?

A control works even against arbitrary bit labels of distinct public strings of length $p$. Let $`s=\lceil c\log_2 p\rceil`$ for any fixed positive integer $c$. Interpret the bits as polynomial coefficients over a binary field of power-of-two size $Q$ just exceeding $`p\binom{s}{2}+s`$. For each of at most $s$ distinct strings the polynomial has degree below $p$. Every pair collides at fewer than $p$ points, so some field point separates the entire collection. Field construction and evaluation have polynomial cost here.

Grant [Naor, Schulman and Srinivasan, Splitters and near-optimal derandomization, Theorem 6](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/splitters.pdf#page=9). Enumerate their binary universal set on $Q$ positions of strength $s$. At each evaluation point use every such table as a reader of its field value. The result is a uniform menu of size at most

```math
Q\,2^s s^{O(\log s)}\log Q .
```

The field and table lists are polynomial in $p$ for fixed $c$. One reader fits any chosen labeling of the separated strings exactly, including when fewer positions need specifying. Pad by repetitions to a power of two if desired. The log of the menu size is at most $`(c+1+o(1))\log_2 p`$. Thus no cover on at most $s$ questions is possible for this menu, even allowing arbitrary question construction. Taking $c$ large rules out a uniform leading constant below one in the logarithmic support bound, whenever a cover exists. This makes no assertion that a search against this menu must fail on YES.

I compared the result with membership comparability, SAT pruning, selectors, advice, list decoding, partial concept classes and universal sets. [Sivakumar, JCSS 59 (1999)](https://www.sciencedirect.com/science/article/pii/S0022000099916537) considers excluding one joint membership pattern on a supplied tuple and gives polynomial UniqueSAT under logarithmic comparability of SAT. Here the bits are forced only on the loss of the last viable prefix, readers are fixed across multiple questions and the output in the failure case is a list of candidate transcripts. The universal-set construction provided the lower control. Independent priority for the combined statement remains open.

## Checks and limits

[PublicIndexElimination](../lean/PublicIndexElimination.lean) at `ae629b060` checks the weighted minimum, the elementary exclusivity implication, conflicting replies from a normalized mistake, the recursion on residual readers and the final $`g+2`$ bound. The initial and subsequent block hypotheses in `eliminate` come from the deletion and first-loss argument above. Lean does not check the construction of questions, the time bound, the search for the true path or the splitter theorem. Lean 4.19.0 at trust zero reports only `propext`, `Classical.choice` and `Quot.sound` across the five declarations.

The [search checker](../experiments/deleting_the_least_supported_sat_prefix_index.py) at `de4d92609` verifies 149,985 worst residual schedules and every two-reader initial table at three bits. On all 256 possible truth sets of three names, four menu sizes and both signs, 1,520 searches succeeded at once, 354 only upon restarting, 166 gave forced covers and eight were NO. The independent verifier checks each purported true transcript against all genuine extensions.

On the 29-name source with a delayed 112-clause linear system from the earlier test, readers use all the original clauses and bounded branching on each disjunct in **both** trials. The projections are exact, the branch budgets are bounded. For sixteen readers with $`K=3`$ in the finite test, each sign gave 43 failed runs with 7,285 deletions, 1,337 distinct column questions and 7,243 candidate transcripts. Exactly one was genuine. Its two three-bit blocks occurred at depths two and four. Replacing one reader by full search immediately recovered 311436446 on both signs. The unmodified menu already solved the original circulant control. The full-search comparator uses enumeration on these small cases, with no general polynomial guarantee.

The [signed checker](../experiments/testing_public_index_bits_in_signed_pruning.py) realizes each question on three names by adding the four higher monomials as deterministic old names. An affine row on these seven values selects the allowed prefixes by binary Möbius inversion, and the marker mask reads the requested code bit. One enabled setting exposes the stage and column. The weak readers here use those fields and polarity. The exact replacement uses the received clauses and equations. On both signs the weak readers gave six true columns with one solution and five with two. With the replacement, words 2 and 6 passed respectively, with flexible questions on the two-word control. All runs on the empty truth set rejected. In total the checker evaluates 196 complete lifted trials, including the opposite signs for all surviving words. Each print has 2,447 names and between 9,021 and 9,023 active clauses.

The old and moved matching comparison uses the fifteen scheduled columns for the sixteen-reader cases. Only the menu and requested bit enter the public program. The verifier tests the actual original clauses on a proposed witness. At width 62, each of the fifteen columns checks all 16,384 candidate ranks, on the singleton and empty controls separately. Six forced and nine dead columns occur in the singleton case, all dead in the empty case. Each accepted candidate changes rank by 32 and preserves its marker. This last check uses the raw pair equations and candidate chart. The noncandidate exclusion and compilation of the full matching printer use the prior argument. An initial version also checked equality of redundant stored program bits inside the verifier. The final version ignores those spare bits as in the original compiler and checks every surviving witness against an independent direct enumeration. The counts agree.

```sh
python3 -B experiments/deleting_the_least_supported_sat_prefix_index.py
python3 -B experiments/testing_public_index_bits_in_signed_pruning.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/PublicIndexElimination.lean)
```
