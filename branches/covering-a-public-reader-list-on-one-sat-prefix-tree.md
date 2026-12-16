# Covering a public reader list on one SAT prefix tree

December 16, 2026 · Family 947 · `MISS` · r1861, first test.

**Finite result.** Take $`G=2^g`$ total public bit readers with $`g\ge1`$. On a SAT instance $F$ a uniform deterministic procedure makes fewer than $`2gG^4+1`$ complete prefix searches. Its overhead and number of calls to the readers are polynomial in $G$ and the input length. On any **satisfiable** $F$ at least one of the following holds.

* The procedure returns a verified satisfying assignment.
* There are fewer than $`8G/g`$ forced prefix questions on that very $F$ which, with two reference questions, suffice for **all** the readers. Each reader has two questions in this set where its answers are equal and the forced bits are opposite.

A single prefix question can serve many readers. The second assertion is existential. The procedure does not get an oracle telling it where a failed search first went wrong. Calling the searches on NO remains polynomial, and final verification rules out false positives.

The [earlier menu test](one-public-reader-that-exposes-the-complete-forced-input.md#when-the-simulator-has-to-pay-the-last-unit) took up to $G$ arbitrary pairs. Here it suffices to test a fixed collection of small majorities on one input to get the second assertion if all fail. The new concentration of the conflicting pairs is conditional on a failed search on YES. **The main lower bound remains open.** No argument yet forces this failure for an arbitrary uniform polynomial list at some size.

## Public inputs and orientation

Use the [forced choice convention](testing-the-public-access-transfer-against-exact-forced-decisions.md#which-promises-must-survive). Each question asks about one next witness bit with a specified prefix. Both possible continuations are actual signed trials. A correct bit is required only when exactly one trial has an extension. Denote the bit there by $b(q)$. Readers can inspect the entire input, run arbitrary polynomial preprocessing and use either or both trials. They receive no secret address and need never run a membership simulation. Every call is charged, including timeouts and work on empty trials.

* Directly on a proper signed formula, pin the prefix using the first binary affine rows. Probe the next old name using a unit tag mask. Undo the known marker sign when appending a bit to the prefix.
* Equivalently use the [single-cycle change of partners](one-cycle-on-the-same-public-names-at-the-missing-answer.md#what-the-reader-learns). The public program describes $F$, a prefix and an index. Reorder the witness coordinates to ask for the requested bit in the first position, as in the parent verifier. Pay its polynomial compilation and printing cost. Keep a single padded program length, source, matching width, marker, polarity and layout through the entire search. Only the public application of the program switches varies. Either matching alone suffices.

Include reference questions $`q_0,q_1`$ forcing zero and one respectively. Directly, a constant tag and its complement suffice, or use two forced old constants. In the fixed matching compiler two special programs require the first witness bit to equal the desired constant after undoing the fixed sign. There is no need to tell the readers to treat these as references. All the questions have the same public dimensions. Dummy directions can be ignored in the SAT check. Uniformly pad the reader list to a power of two by repetition.

For reader $i$ use the normalized reply

```math
c_i(q)=A_i(q)\oplus A_i(q_0).
```

If this disagrees with $b(q)$, there is a collision within $`\{q_0,q_1,q\}`$. Equal answers at the references already work. Otherwise the two bits are opposite there and $q$ matches the wrong reference. One can try both possible normalizations if the reference label is unknown. One known zero is enough for the searches, with the one reference needed only for this last inference.

## A fixed polynomial list of searches

Grant [Littlestone, Algorithm 1](https://ai.stanford.edu/~pabbeel/depth_qual/littlestone1988.pdf#page=6), which halves a class of consistent predictors after a revealed majority mistake. A failed prefix search here supplies no mistake index. Running the majority of the remaining readers after every possible first mistake would require a tree of up to $`n^{O(\log G)}`$ runs for $n$ bits. A single guessed bad position cannot simply be certified by failure of the completed word. The [sentinel example](omitting-one-suspect-on-a-failed-public-search.md#one-answer-at-each-occupied-branch) also warns about assuming a cheap rule for eliminating positions. Use the following fixed sublists instead.

For each $`j=0,\ldots,g-1`$ let $`s_j`$ be the largest power of two at most $`g/(j+1)`$. Split the ordered voters into consecutive blocks of size $`2^{j+1}s_j`$. These sizes divide $G$ since $`g/(j+1)\le g-j\le 2^{g-j-1}`$. Run a search for every $`s_j`$-element subset of each block. The current question goes to all members of this committee. Append the majority of the normalized bits with the sign undone, breaking ties consistently. Allow a second run with the opposite normalization. Test the completed assignment against $F$. For each block the number of committees satisfies

```math
\binom{2^{j+1}s_j}{s_j}
   \le (e2^{j+1})^{s_j}
   \le 2^{(1+\log_2 e)g}
   \le G^3 .
```

There are at most $G$ blocks at each level. Including construction, printing and per-reader time, the bound is $`O(gG^5 n)`$ times a polynomial bound on one public query and a reader call, plus polynomial input and verification work. In particular, the algorithm is uniform also on failed paths and needs no advice about which committee is relevant.

Assume $F$ is satisfiable and all these runs fail. In the correctly normalized run of each committee there is a first step from a live to a dead prefix. Its other child has an extension. This is a genuinely forced query with at least half the committee in error. Later replies are irrelevant. This uses neither a unique solution nor any rule on flexible branches.

## Concentrating the collisions

For the proof only, start with all readers in a residual set $R$ of size $r$. For $`r\ge2`$ choose $j$ so that

```math
G/2^{j+1}< r\le G/2^j .
```

Some block at level $j$ contains at least $`s_j`$ remaining readers by averaging. Take any tested committee within it. Remove the $d$ wrong members of this committee at its first forced error and retain that one row. At $`r=1`$ use the singleton at level $`g-1`$. In all cases

```math
4d(j+1)\ge2s_j(j+1)>g .
```

The potential $`W(r)=\sum_{k=1}^{g}\min(r,2^k)`$ falls by at least $`d(j+1)`$ because its last $`j+1`$ terms each fall by $d$. It starts below $`2G`$ and stays nonnegative. This proves the asserted strict bound, counting even a repeated row every time it is used. Every reader removed has a conflicting pair in the retained rows plus the references.

On YES this argument takes the *same* $F$ for the entire list, with a fixed public shape even across different paths and both orientations. If every satisfiable $F$ at every length avoided this short cover for some one uniform polynomial list, the displayed searches would give a deterministic polynomial SAT algorithm. Conversely, if a polynomial SAT algorithm exists, the exact signed-trial reader has no conflicting pair at any size. Neither the finite reduction nor the test below establishes which possibility holds.

## Testing the original trials

The [prefix checker](../experiments/covering_a_public_reader_list_on_one_sat_prefix_tree.py) uses old names in order, in both polarities. It creates $`16`$ public voters. Both signed trials reduce to the old clauses with the received unit pins for prefix and marker. A voter propagates units and explores both DPLL branches to depth $`1+(i\bmod3)`$ in a cyclic order starting at the zero-based voter index $i$. Witnessed beats unresolved, which beats refuted. On a tie the voter takes the corresponding bit of $`40503(i+1)`$ with the public sign applied. Sharing unit propagation across equal questions saves repeated work. These comparisons use all old clauses. The full signed evaluations use the registered gate lift as well.

* On the initial circulant systems on 15 and 29 names some committees succeeded. The 15-name signed runs return words 9368 and 9374, each verified at the original clauses. The initial 29-name test uses the projected clauses directly.
* The changed 29-name system has a full-rank ten-coordinate tail with offsets 0, 1, 3 modulo ten. Seventeen earlier coordinates are tied separately to pairs in that tail. The remaining two early coordinates have XOR equal to the first. All 112 proper clauses are visible. The first coordinate is forced zero. The second is flexible. The short DPLL orders branch on early names before reaching the last ten. This leaves the early tail equations with no unit propagation even when a wrong choice has been made. An input-dependent linear solver can use the tail immediately.
* Per sign all 212 committees in both orientations fail, and the checker visits 6,496 distinct prefixes. The checking harness independently enumerates both words, finds the first live-to-dead steps, then chooses committees in the residual sets. Eight removals for the positive orientation and seven for the negative leave **seven distinct questions per sign including the two references**. The references in this control use the first forced bit and an opposite forced bit of a true path. Both label classes at each voter have a common reply. The independent linear solver on the received signed rows finds a real word on every retained question. The original full verification checks both signed trials for each of those questions at 156,821 names and 620,471 active clauses. The gate body is stored once and reused across histories.

## A fixed source with public matching switches

The independent [physical switch control](../experiments/two_public_switches_on_one_moved_matching.py) at `a6628f9d7` uses the compact ordinary-label version of the parent move. Here the program edit rotates a triple, which saves names on this tiny control. The asymptotic transfer above uses the original doubled rows. The **additional move** in this check is always the same single transposition and one changed right side. Unlike the two different clause lists used for the earlier compact example, all four requests use one proper source.

The nine pairs match $D$ names 1 through 9 to $Z$ names 10 through 18. Divide them into three triples. The last two advance the partner cycle by the requested bits of $a$. The first triple is reserved for the extra move. On the candidate branch the stored program $u$ has marker $`w=u_0\oplus u_1`$. Each program triple has $`Z=(0,1,1-w)`$ and $D$ reads that vector advanced by its stored bit. The vector of pair differences for that triple is zero if the bits agree and $`(1,w,1-w)`$ otherwise. The first triple has old differences $`(i,iw,iw)`$ and $`Z=(0,0,w)`$ for an extra bit $i$. Old zero therefore selects $`u=a,i=0`$. Swapping just its last two partners and requiring right side one on its first pair selects $`u=a,i=1`$.

There is also a regular word per nonzero old label. In the program triples $Z$ is all zero. In the first triple the last $Z$ bit is one just when both last label bits are zero, so the moved test excludes every regular word. At nonzero old labels take the OR of the three middle coordinates as marker. This agrees with any candidate at that label. The regular word is independent of the requested program. The changed test accepts its one candidate because both last differences in the first triple are canceled by the swap when $`i=1`$.

There are 519 old words, so the active width is nine. The independent clause census checks all 511 regular labels and all eight candidates, one or two words per nonzero label and the two projected old labels 1 and 7. The public reader reconstructs both signed prints, obtains the source from old clause positions and solves the selected pairs with the clauses by exhaustive branching. It succeeds in all 16 cases over four programs, old and moved, and both signs. There are 31 old names, 104 proper clauses, 160,915 names after lifting and 632,511 active clauses. Both returns per case were checked at the actual verifier. The direct reader bypasses the intended difficulty of the move here. This is a layout control with no lower bound for a general SAT algorithm.

## Formal scope and replay

[PublicMajorityCollision](../lean/PublicMajorityCollision.lean) at `4a2139563` proves the potential bound, its decrease, the cover with its existential set of retained forced queries, and the two-reference inference. Take the query type to consist of forced rows, the predicate to be normalized disagreement and the supplied challenge to come from the block argument and failed runs. Block enumeration, polynomial costs, viability and physical lifts remain handwritten or finite. Lean 4.19.0 at trust zero reported only `propext`, `Classical.choice` and `Quot.sound`. Run the Python checks from the repository root with NumPy and NetworkX available.

```sh
python3 -B experiments/covering_a_public_reader_list_on_one_sat_prefix_tree.py
python3 -B experiments/two_public_switches_on_one_moved_matching.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/PublicMajorityCollision.lean)
```
