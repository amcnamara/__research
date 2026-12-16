# One more address bit in an adaptive public challenge

December 16, 2026 · Family 947 · `MISS` · `forcing-one-public-disagreement-against-direct-search`.

**Question.** In the [index deletion test](deleting-the-least-supported-public-witness-index.md), what if a public reader simply finds a witness? Can one keep changing the rows using each returned word until every reader has made a forced error? Require two opposite forced bits with the same reply for each reader. The conclusion sought in [the register](../OBLIGATIONS.md) allows a completely arbitrary input for each algorithm. Constructing a challenge within a prescribed clock is a stronger demand.

**Finding.** There is an obstruction to a relativizing argument with a fixed challenge budget. It persists when direct search returns entire words, the adversary has independent random bits and the deterministic and quantum classes agree. In the other direction there is an explicit simultaneous challenge in the *same* world, with an optimal worst-case number of questions for the specified menu sizes. Which side has the slightly longer oracle addresses matters. The oracle admits an equality gate for a hidden key. Printing that gate as ordinary clauses permits a direct attack on the example below. The unrestricted ordinary question is open.

## Two directions in one oracle

Fix any total computable nonnegative integer function $f$ with $`1+f(N)=N^{o(1)}`$. There is one recursive oracle $O$ such that

```math
\mathrm P^O=\mathrm{BQP}^O,\qquad
\mathrm{UP}^O\cap\mathrm{coUP}^O\not\subseteq \mathrm P^O/\mathrm{poly}.
```

The following statements hold together. Address lengths count the entire query including the type bits. Time includes writing the address. In the comparison below the party using longer addresses is allowed polynomial time in $s$. The two sides need not use the same number of steps.

**A fixed challenge budget.** Set

```math
s=2^t,\qquad b=b(t)=(t+3)^2+\max_{1\le j\le s} f(j)^2.
```

Use sufficiently large dyadic budgets. A challenge device of description length at most $b$, including all instance-specific auxiliary data, takes up to $s$ steps, has up to $s$ fresh random bits, sees the full public oracle interface through address length $s$, and makes up to $s$ requests to the reader. A request of length at most $`s/4`$ specifies a bounded deterministic verifier with witness length, time and oracle addresses at most $s$. Descriptions use a fixed machine convention. Include the instance in the request. A proper history has its two signed trials. Infeasible requests have a distinguished last reply. The canonical reply is the first feasible trial and first witness in a fixed order, or that last reply when none exists. The challenge can inspect all previous replies, even their full words, before making its next request.

One deterministic uniform reader given $s$ and the request returns the canonical replies throughout this interaction except on probability at most $`2^{-b}`$ over the challenge coins. It uses addresses through length $`s+1`$. It can independently verify a returned word and discard it on failure. A failure to find a word does not certify emptiness. For a deterministic device there is no exception. This holds simultaneously for every allowed device, including choices of short code made after the oracle is fixed.

For a prescribed polynomial challenge bound take $s$ to be a suitable power of two polynomial in the common printed size $N$, with enough slack for both trial verifiers and all requests. Include $N$ in the short description. Thus the reader is polynomial on the ordinary input clock with that budget convention. The same reader beats every inverse polynomial failure target eventually and even has error below $`2^{-f(N)}`$. There is no bound here for arbitrary externally supplied long hard instances, for arbitrarily large input-dependent advice, or for one fixed reader facing all possible polynomial exponents.

**A larger challenge budget.** At infinitely many row lengths $n$, use a fixed satisfiable verifier with one public oracle gate. It checks whether the proposed $`3n`$-bit key is valid for an $n$-bit address. There is exactly one such key. At each question only the right sides of $n$ unit rows change, fixing the address. The query reads the first key bit, with either fixed sign. Use the [original affine convention](testing-the-public-access-transfer-against-exact-forced-decisions.md#which-promises-must-survive) with unused rows zero, selectors $`(n,4)`$ and the old-coordinate mask. All positions and lengths are fixed. Gate or trial work can be generated deterministically from the key and address. The relativization uses an actual oracle gate in the source, so its string is outside ordinary proper three-clause syntax.

For every sufficiently large such $n$ and every dyadic $s$ at the still-changing scales specified below large enough for this display, fix an interpreter of at most $t$ bits and a budget $`0\le\ell\le s`$. Give it all binary mode strings of lengths zero through $`\ell`$, a menu of

```math
g=2^{\ell+1}-1,\qquad J=\ell+3.
```

A mode can itself be an algorithm description or advice. Allow $s$ steps per reply, addresses through length $s$, the positions of all $J$ questions, and **all earlier correct keys**. Include the side, position and dimensions. Fix timeout and malformed behavior. One deterministic polynomial-time generator given the budgets and interpreter, using oracle addresses through $`s+1`$, outputs $J$ legal questions on the same verifier, with the genuine keys. In this one block every mode gives equal replies on two oppositely forced questions. It does not need to be told which reader will be tried. It need not wait for a prediction to choose the next row.

The changing scales include every fixed polynomial enlargement of $n$ eventually, rounded up dyadically and above $n$. Hence taking a universal interpreter and $`\ell=s`$ includes direct polynomial-time algorithms with polynomial advice on a common size, by allowing enough time for interpretation. An algorithm deciding the first key bit on all rows would answer every question. This proves the asserted circuit lower bound, using the unique key as unambiguous certificate for either label.

The question count is sharp for menus of these sizes when position is supplied. With $`J-1=\ell+2`$ questions an interpreter can offer every nonconstant answer string up to complementation. Start with a zero, follow it by a nonzero string of length $`\ell+1`$, encoded by removing its leading zeros and first one. These are exactly the available modes. Some mode matches or complements every nonconstant label string. A constant label string has no required pair. Shorter strings can be extended. This lower example needs time to read its mode and position, which fits with slack for growing menus such as $`\ell=O(\log s)`$. The two directional theorems do not decide the race with equal horizons.

## What was granted

[Impagliazzo, Theorem 1 and Section 1.3](https://www.ias.edu/sites/default/files/math/csdm/10-11/rimpagliazzo_relativized_separation_of_worst_case_complexity.pdf#page=4) gives a relativized worst-case versus average-case separation and explains the importance of which polynomial clock is chosen first. [Hirahara and Nanashima, Theorem 3](https://ieee-focs.org/FOCS-2021-Papers/pdfs/FOCS2021-5stbVHiOp5jRHWlSl41FkR/205500a751/205500a751.pdf#page=2) even give efficient average performance for the polynomial hierarchy. Grant fixed inverse-polynomial tolerance under that hypothesis for a fixed uniform challenge. For example the ideal transcript bits on the random tape lie in the hierarchy by adaptive search with an NP oracle. Approximate a uniform bit position on uniform tapes to sufficiently small inverse-polynomial error and take the union bound to generate approximate requests. Apply the same assumption to the answer bits on this efficiently generated distribution and use another union bound. This comparison permits solver costs depending on the tolerance. A refuter starting with an assumed separation, as in [Chen, Jin, Santhanam and Williams, Section 5](https://arxiv.org/pdf/2203.14379#page=30), also has different quantifiers.

Grant the local [adaptive prediction tree and quantum dictionary](the-exact-clock-threshold-with-hidden-keys.md), the [space tag and delayed information](why-fixing-the-payload-growth-in-advance-can-fail.md) and the original history verifier. Here we need the *joint* price of predicting a block and hitting a key which the generator cannot inspect. We also need a stable answer to a randomized adaptive series of work-dependent requests. We make no priority claim beyond these comparisons.

## Two finite facts

### Replacing some rows

Fix public information and coins. Run a device on two coupled tables. In either world, each step answers by the least feasible object in an agreed order. Include an always feasible last sentinel. A direct query is allowed as a step with its unique answer. Suppose legality of the actual object is preserved whenever a recorded set of rows keeps its values. For a positive reply take the rows touched in verifying that object. For the sentinel no rows are needed.

If neither run touches a changed row on these supports then their transcripts agree. At the first difference each winning object would remain legal on the other table, contradicting the order. This argument uses both runs, since a formerly unavailable earlier witness may enter. If there are $a$ steps with at most $w$ recorded rows each and the chance any fixed row is refreshed conditional on **either entire marginal table** is at most $`\rho`$, the disagreement probability is at most $`2aw\rho`$. No independence between rows or between steps is needed. See [PublicRefresh.Reader.adaptive_disagreement](../lean/OneChangedPublicAnswer.lean).

The factor two is asymptotically necessary even with one step and width one. Take $m$ independent symbols uniform on an alphabet of size $d$. Return the first zero or the sentinel. Resample one uniform cell. The exact chance of a changed answer, summing over the first affected index, is

```math
\frac{2(1-1/d)}m\bigl(1-(1-1/d)^m\bigr).
```

Take $d$ growing and $`m/d`$ tending to infinity.

### Predicting while receiving the earlier keys

Take $j$ target cells and a disjoint hidden set $H$. Each cell holds a uniform key consisting of a label bit and one of $K$ tails, independently. Fix everything else. An adaptive program has up to $q$ events. It can probe equality of an entire key in either set. At a target cell it can announce the label and receive the whole key if correct. Count only successful trajectories, requiring the right labels on every target. A positive hidden probe means a hit in $H$. The two upper probabilities, respectively for success and for success **and** a hidden hit, are

```math
2^{-j}(1+1/K)^q,\qquad
2^{-j}(1+1/K)^q\frac{q}{2K}.
\qquad (1)
```

One can output all unannounced labels at the end. To see this, fix the keys on a set $D$ of cells. The terminal count is bounded by $`2^{|H\setminus D|}K^{|I\setminus D|}`$ with $I$ the whole index set. For an unknown probe, forget the restriction on the negative branch. The positive branch fixes a new cell, costing at most $`1/K`$ of the terminal factor, or $`1/(2K)`$ on a hidden cell. At an announcement, success permits only $K$ tails with the predicted label. Each costs $`1/K`$ of the factor so the sum costs one. A known cell routes deterministically. For the joint event, until a hidden hit use the second bound, then the first. At the first possible hit the extra factor available when increasing $q$ by one is at least $`1/(2K)`$. This gives (1) by induction. [PublicBlock.winning_hit](../lean/HiddenHitInAPredictedPublicBlock.lean) proves both estimates with all feedback, constraints and leaf counts. It extends [ClockPredictions.adaptive](../lean/AdaptiveClockedKeyPredictions.lean).

On a nonconstant block a mode avoids a collision only by predicting every sign correctly or reversing every sign. For a fixed orientation simulate the reader and use its prediction in that orientation to announce the key bit. Success releases exactly the feedback it should have received. This is why the word returned after a question is permitted in (1). Releasing it before the prediction invalidates the bound.

## Constructing the oracle

Use disjoint types for an equality table $G$, direct data $A$ and deterministic computation $Z$. Invalid queries give zero. At the tower

```math
n_0=2^{16},\qquad n_{i+1}=2^{n_i}
```

each $n$-bit address $x$ has its own uniform $`3n`$-bit key. Other lengths use the zero key. A $G$ query concatenates $x$ and the proposed key after its two-bit tag. For the first-key-bit language give the empty string label zero.

At one tower length draw the whole key table. Initially every row remains hidden. At each dyadic $`n\lt s\lt 2^n`$ let $D$ be the still hidden set just before this scale. If

```math
|D|\cdot2^{-8b(t)}\ge 2^{n/2},
```

choose a uniform subset $`H\subset D`$ of exactly the size on the left. Otherwise set $`H=\varnothing`$. Put $`R=D\setminus H`$. The data $`A[s]`$ at total address length $`s+1`$ give the membership of $H$ and the bits of a table containing the actual keys outside $H$ and freshly resampled independent keys on $H$. Then replace $D$ by $H$ and leave the old copy in place. The copy made at the last release and all later copies for this tower equal the true table. An earlier resampled copy can still disagree on its then-hidden rows. These slots just need a constant number of type bits, $n$ address bits, a bit index and padding. They fit since $`s\ge2n`$. Use defaults at other data lengths. The tower and bit layout are computable in time polynomial in $s$ without computing the potentially expensive function $f$.

A scale is changing when $`D\ne\varnothing`$ at its start. At every such scale,

```math
|D|\ge 2^{n/2},\qquad |R|\ge 2^{n/2-1},\qquad t\lt n/16.
\qquad (2)
```

Indeed after the first scale a previous surviving subset required $`8b(t-1)\le n/2`$. The first scale has $`t=1+\log_2 n`$. Thus the final release is much earlier than the next tower length. Conversely $`b(t)=2^{o(t)}`$. At any fixed polynomial enlargement of $n$ the cumulative log shrinkage through that scale is $`n^{o(1)}`$, so these scales still change eventually.

**Conditioning used below.** Fix all earlier towers, all data through length $s$, the sets already sampled and the keys outside $D$. Before choosing $H$, the actual keys on $D$ are still independent uniform. Their old copies were sampled independently whenever they were hidden. Even after fixing $H$ this remains true, until we expose the new copy. Use the random experiment before any conditioning on the success of one of the following tests. All exclusions will be added on this same experiment.

### Computing with one more address bit

At total length $L$ a $Z$ query specifies a deterministic binary machine and input, with space $`L^6`$ work bits, a separate query area of $L$ bits, time $`2^{L^4}`$, and access **only to** $A$ at total lengths at most $L$. Include self-delimiting data, a type and padding in $L$. Reject on overflow or timeout. The machine has a single binary work tape. This realizes polynomial space with access to $A$ using polynomial length queries.

For the more precise budget, inside $Z$ at $`L=s+1`$ one can simulate a $Z$ query of length at most $s$ on its own old terms. Keep its binary work tape verbatim in $`s^6`$ bits. Its tape heads, query, instruction and input handling and $`s^4+1`$ counter bits fit with room for $`O(s^2)`$ other bookkeeping bits in $`(s+1)^6-s^6`$. Reuse that tape area on each such call. The simulated computation has only direct data queries, so it needs no further stack of space computations. Polynomial simulation overhead and even $`2^{O(s^2)}`$ such computations cost at most $`2^{s^4+O(s^2)}\lt2^{(s+1)^4}`$ steps for large $s$. The old machine never receives access to a new slot. This is an address separation. Both outer algorithms pay for all their own queries and work.

To simulate the original oracle through length $s$ use the literal direct and computation tags. Off the tower use zero keys. At earlier towers use their last copies from the data tag. A current table which might be queried has a fresh copy accessible at length $`s+1`$. Use that copy for the small-challenge simulation. At $`s=n`$ the new table cannot be queried and all older tables have been released. A later tower cannot enter any of these simulations.

### Following a search-dependent device

Use the fixed verifier enumeration inside $Z$ at $`s+1`$ to compute each requested bit of the first feasible reply under the copied table. The entire request with a fixed simulation program and bit index fits. This costs polynomially many external queries for a complete word and one for a trial bit. Check emitted witnesses under the actual oracle before using them. On an invalid result use any fixed fallback.

Compare the ideal trajectory with the one using the copy everywhere, including direct device queries. Conditional on the prefix specified above, $H$ is independent of each of the two marginal tables separately. The two tables agree off $H$. Use the first finite fact with the refreshed set $H$, at most $`2s`$ direct or reader steps and support at most $s$ per step. Only key queries can differ. In particular the cost of the internal enumeration of *failed* witnesses is absent from the support. Every legal first reply has one verification path. A sentinel is always legal. The chance of different trajectories, for fixed device and coins, is at most

```math
4s^2\,2^{-8b}.
```

On equality of the ideal and copied trajectories the actual interaction also agrees step by step. Its own direct queries use the real table. On the common path the copied reply is the true one and therefore passes every required check. This argument needs no ability to resample the device after returning a word.

Average over coins, apply Markov at $`2^{-b}`$ and take a union over fewer than $`2^{b+1}`$ codes. The excluded fraction is at most $`8s^2 2^{-6b}\le s^{-3}`$. This argument makes no report about the correctness of arbitrary negative replies off the good trajectories.

### Generating one adverse block

Take any changing scale with the verifier display affordable. Fix $H$ and the old prefix. Partition the **first** $`BJ`$ rows of $R$ in lexical order into $B$ successive blocks of size $J$, where $`B=16t`$. They fit by (2). In reference simulations use actual keys on released rows from $`A[s]`$ and answer every equality test on $H$ negatively, even when the new copy on that row would hit. The $Z$ and earlier data queries of a simulated reader are unchanged. This is the computation used to *choose* a block. Give each simulated mode the real prior keys in its own block.

Inside $Z$ at $`s+1`$, find the first block with both labels and an opposite repeat for every mode in this reference. Enumerate the rows, the modes and all their steps, checking each pair of sign classes. Use new queries for successive bits of the selected rows and witnesses. The interpreter and parameters have $`O(t)`$ bits. The $J$ rows with their keys cost $`O(sn)`$ bits, one mode at a time suffices, and the output has polynomial length. Even scanning the full row space and trying all modes takes only $`2^{O(s)}`$ simulations, within the previous computation budget. The generator can issue all these questions without being told any true key from outside.

**Existence in the reference.** If all blocks failed, each block could be explained either by a constant label string or by a mode and one orientation succeeding throughout. This gives

```math
2g+2=2^{\ell+2}=2^{J-1}
```

choices per block. For a fixed sequence of choices, concatenate the predictors in the fixed order of blocks, announcing each sign as described after (1). A constant explanation just predicts a constant. Fix the keys outside these blocks. Probes in all other rows are fixed or answered negatively by the reference. There are at most $`q=BJ(s+1)`$ probe and release events across the blocks. Use (1) with $`j=BJ`$ and $`K=2^{3n-1}`$. Taking a union over the explanations, the chance of no suitable reference block is at most $`2^{-B}(1+1/K)^q`$.

**Transfer of the selected block.** A false pass would give a real mode and orientation predicting every label on that block, with at least one hit in $H$. Without a hit its reference execution with the same earlier words would coincide. For each fixed candidate block freeze all keys outside that block and $H$. Use (1) with $`j=J`$ and $`q_1=J(s+1)`$. Union over all blocks and modes **before** the selection. The charge is at most

```math
B (2g) 2^{-J}(1+1/K)^{q_1}\frac{q_1}{2K}.
```

A separate bound for hitting any hidden key would lose the factor $`2^{-J}`$ and would not support long mode strings. An argument that conditions on the chosen block being the first good one also needs justification. Here neither step is used.

For (2) we have $`BJ(s+1)\lt K/4`$, so both exponential corrections are less than two. Even summing the last two exclusions over $`s+1`$ values of $`\ell`$ and fewer than $`2s`$ interpreter descriptions costs at most $`s^{-3}`$. For instance $`J\le 2s`$, $`B\le s`$ and $`K\gt s^{47}`$. Signs may be an input to one interpreter, or count the two signs separately with the same slack.

### Keeping quantum simulation

At a changing scale condition on the prefix as before. In a quantum circuit of length and query budget at most $s$, everything except equality queries to $D$ is fixed. Include the input in a binary description of length at most $s$. Use the usual fixed exact gate set with Hadamard, reversible Boolean gates and phase gates, allowing standard purification. Grant the [reference dictionary proof](the-exact-clock-threshold-with-hidden-keys.md#one-dictionary-for-a-reference-computation) with $`\tau=s^{-6}`$.

For specificity, start with negative replies on $D$. Add heavy true addresses under the reference distribution averaged over query slots. Exclude a table if one can add $s$ such addresses, or after $`j\lt s`$ additions stop with no heavy true addresses left and total remaining true weight at least $`(s-j)\tau`$. The guessing argument records $s$ distinct true addresses with probability at least $`(\tau/2)^s`$ on an excluded table. Each guess is sampled from the current query weights with missing mass counted as failure. Independently decide whether to update the reference with each guess. Follow a heavy sequence, then hold the reference and remove previous guesses at cost at most $`\tau`$ each in the final light part. The tree of guesses is independent of the true keys on $D$. Any fixed leaf of distinct guesses is right with probability at most $`2^{-3ns}`$. The union over descriptions therefore costs at most

```math
2^{s+1}(2s^6\,2^{-3n})^s\le s^{-3}.
```

On a good table compute the reference amplitudes in polynomial space with $A$. Resolve older true rows using earlier copies. Membership in $D$ is available from the previous data, or all rows are initially hidden. Simulate each original $Z$ call with its own bounds, reusing space. Standard path summation over the fixed gate set gives exact comparisons of weights and prefix weights in polynomial space. Branch down the address tree only through prefixes of weight at least $`\tau`$. There are at most $`1/\tau`$ at each depth. Apply direct $G$ tests to the heavy addresses and update until none remain. Each reference task is implemented by polynomial length $Z$ calls, here with no one-bit limit on the simulator. The number of iterations is at most $s$. The hybrid bound on acceptance probability is at most $`4s\sqrt{s\tau}=4s^{-3/2}\lt1/6`$. At other scales the accessible tables have already been released. Choose a covering power of two polynomial in the uniform circuit size, including the input. This proves the quantum collapse.

### Choosing a recursive oracle

All three exclusions are probabilities in one finite experiment for the current tower length. They were bounded without supposing any of the other tests had succeeded. Summing $`3s^{-3}`$ over the changing dyadic scales costs less than one. Earlier data and earlier tower tables are already fixed. At this tower take the lexicographically first whole table, subset sequence and copies satisfying the tests. This choice can enumerate all device codes and coins, all modes and reference blocks and all finite quantum circuit tests with exact comparisons. It terminates, since $f$ is computable and the scales and table choices are finite. Later choices cannot enter any earlier test. The public slots never reveal which machines or terms passed the construction tests. Thus the oracle is recursive. Uniform algorithms using it need no time bound on the construction of $f$.

## Printed comparison and reproducibility

[The signed transcript check](../experiments/changing_a_witness_along_a_public_transcript.py) uses actual clause arrays. For each of 16 Boolean tables on four addresses it prints one proper triple excluding the wrong bit at each address and deterministic product names. It decodes both the source and the question again. There were 96 changed trajectories in 256 trials with first differences split 60, 28 and 8 across steps. Tracking either side alone missed 18. Verifying a copied positive word rejected 78 instances. In a separate one-flip control, using the changed index gave 128 differences in 128 tries against 128 in 512 over all indices.

[Full earlier words](../experiments/pricing_a_hidden_lookup_along_a_correct_public_prediction.py) checks (1) on 16 strategies and orientations with 4,096 tables each. Correct blocks numbered 360 or 600. Those with a hidden hit numbered 117 to 210. In 192 small disjoint-block selections there were **three actual false reference passes**, each with a successful hidden hit. This explains the exclusion in the existence proof. [Budget controls](../experiments/budgeting_an_adaptive_public_challenge.py) include a smaller menu test, scale arithmetic and a checksum warning. With four two-bit keys, seeing the other three and the checksum modulo four raises optimal missing-key probe success from a quarter to one.

For the literal control print the lookup itself. For two address bits and six key bits, each address and each key position require one proper clause forbidding the wrong key bit when the address matches. The reader parses the two true unit pins and the 24 source clauses from the public trials. The six signs at that address determine the key. On both of two neighboring tables, all addresses and both polarities, the 4,103-name, 15,359-base-clause body accepts all 16 constructed words. It rejects all 112 opposite or one-key-bit altered controls. For larger addresses the same reader works by scanning the printed implication table or its fixed gate layout. The table has $`3n\,2^n`$ entries, and this scan is polynomial in the supplied length. Even generating this print from the equality oracle is a new expense. A succinct ordinary verifier for the same hidden table has not been obtained.

Run each linked script with Python 3 and NumPy available. For Lean 4.19, in the matching Mathlib checkout with `PNP` the repository root, run

```sh
lake env lean --trust=0 -DwarningAsError=true "$PNP/lean/OneChangedPublicAnswer.lean"
lake env lean --trust=0 -DwarningAsError=true "$PNP/lean/HiddenHitInAPredictedPublicBlock.lean"
```

The two support declarations and the two prediction declarations report only `propext`, `Classical.choice` and `Quot.sound`. The oracle construction, interpreter costs and circuit consequences are handwritten. The tests do not instantiate a tower table.

**Remaining step.** A fixed-budget row generator with uniform nonnegligible success can fail even in a world with hard forced answers. One could instead let the challenger inspect and exceed the particular reader's resource bound, or exploit something specific to the ordinary printed formula. The reverse construction here spends an extra address bit to learn which fresh labels to test. It gives no corresponding operation on a succinct ordinary source. Nothing in the result rules out a single missed ordinary history elsewhere. Neither the unconditional objective nor its conditional version is established.
