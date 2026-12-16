# Using the number of conditional extensions to choose a parity

December 16, 2026. Family 947, BIAS. The [previous obstruction](when-every-certified-affine-projection-keeps-both-words.md) survives changes of coordinates with bounded binary degree certificates. Here the promise of **exactly two satisfying words** lets the chooser remove every layer of that example. The same method finds a single separating parity on a family carrying a hidden choice among linearly many possible differences. An extra satisfied clause can interfere. We do not have an algorithm for arbitrary [two-word formulas](two-public-words-with-a-local-correction-to-the-cut.md).

## Conditional extensions

The input is the number $n$ of physical positions and the whole list of proper signed ternary clauses. Count every auxiliary name. Resolve two otherwise identical clauses with opposite remaining signs to their common binary and remove subsumed triples. This preserves all words. Call the resulting formula $F$. Let $G$ be a consistent partial assignment. A proposed overwrite $A$ on positions $S$ is checked by requiring every clause touching $S$ to contain a literal made true by $A$ or by $G$ **outside** $S$. It can change even values that were fixed in $G$. Thus any word satisfying $F$ and extending $G$ gives a word satisfying $F$ after overwrite. The new word need not extend $G$.

For the usual disjoint context and overwrite, grant the conditional autarky and clause redundancy results in [Bonacina, Bonet, Kolokolova and Lauria, SAT 2026, Definition 2.3, Lemma 2.5 and Proposition 2.7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol377-sat2026/html/LIPIcs.SAT.2026.8/LIPIcs.SAT.2026.8.html). Drop the overwritten portion of the context to apply the ordinary check. The point here is to use several images of the **same** input, count full extensions to the original clauses and recover the difference of the first possible pair. Compare the [earlier use of greatest subsets](sat-autarkies-from-locally-maximum-physical-service.md). No priority claim.

If there are three distinct checked assignments on the same $S$, the context is impossible. For a one-literal trigger $t$ we can conclude $`\neg t`$ for both words. A cheap way to test this is to start with a preferred value for each name outside $G$. Remove from the proposal all its positions in any touched clause lacking a true literal in the context and proposal. Every such deletion is necessary within the given preferences, so this yields the greatest allowed subset. A position in the remainder can be flipped alone if every clause protected by its assigned sign still has another true literal. Two such positions give three images without requiring both flips to be legal together.

This already solves the layer part of the obstruction. In each layer a marker implies its own guard. Each outgoing pair of markers protects an external literal by one clause with both markers negated. Incoming occurrences as an external name come in sign pairs. Therefore the majority literal for each marker sets it to zero, in the original orientation, even after a permutation and independent sign changes. This count uses the shortened formula. Each outgoing pair is used once, so the two signs of an external position occur on different pairs. The marker implications are recovered from their two paddings. No binary shortening removes the outgoing pairs.

Take one guard true as context. The setting of **all** markers to zero already protects every clause touching a marker. This setting survives deletion. In the active layer each marker can then be flipped alone. Even incoming occurrences are protected by other zero markers. Thus two of these markers suffice to refute that guard. The contradiction internal to its private clauses is never solved. Repeating at each guard and propagating the resulting negative pins removes every private variable, leaving the original formula. This accounts only for the surrounding layers. The original formula can be an arbitrary two-word problem.

## Two images can suffice

Fix any polynomial list of candidates $`(t,A,B)`$, with $t$ a signed literal, the images on the same domain and setting $t$ respectively true and false. Begin with established common facts, possibly none, and take unit closure. Keep working in the original $F$.

1. Choose an unset $t$ from the list. Take the unit closure after adding $t$. A conflict allows us to assume $`\neg t`$. Otherwise require both overwrites to pass in this closure. If they fail, skip this trial.
2. For a passed trial let $`d=A+B`$ in binary notation, with zeros outside the common domain. If it vanishes on all positions fixed **before** the trial, record $`(j,d)`$, where $j$ is the position of $t$. Otherwise skip recording. In either case provisionally set $`\neg t`$ and propagate.
3. Continue, retrying skipped candidates after new pins, until conflict or no move. Take a parity mask $a$ for what remains. In reverse order over the records, flip $`a_j`$ exactly if $`a\cdot d=0`$.

To see why this works, follow the two real words until the first provisional pin that would exclude either of them. All earlier pins and their propagated values hold on both. A real word satisfying the trigger supplies both images, so the images are precisely the true pair. This also means that a trial whose images disagree on a previously fixed position cannot be such a first exclusion. At the first exclusion the recorded vector is exactly the true difference. Later provisional steps may use false premises. Their only role now is algebraic.

Each recorded vector is one at its pivot and zero at all earlier pivots. Therefore the reverse operation sets every recorded inner product to one. If there has been no exclusion, both words are still present, so they agree on all pivots and the parity difference on them is unchanged. Conflict is possible only in the first case. The same algebra allows linear tests in place of coordinate pivots, if the diagonal values remain one and earlier tests vanish on later differences. [RestoringPossibleDifferences.triangular](../lean/RestoringPossibleDifferences.lean) proves both algebraic conclusions over the binary field. It does not verify the certificate generator.

For a **fixed list** even the existence of a first exclusion in an exhaustive run is independent of order. Suppose one run ended with both words still present. Every other run, up to its first exclusion, has its common pins contained in this final closure. Indeed unit propagation and each fixed overwrite check persist under consistent extension of the context, or the trial gives a conflict. If the trigger were already true in the final closure, applying the two images would give real words disagreeing on it, impossible. If unset there, the run was not exhaustive. Thus each accepted negative pin is already there. This rules out a first exclusion in the other run. The claim assumes the same initial facts, dictionary and closure convention. It does not identify the residual formulas under arbitrary changes of list.

## Safe use of a missed trial

A fair residual parity suffices for success at least half. If there are at most $`\lfloor\log_2 n\rfloor+1`$ unfixed positions, one can enumerate the residual words and choose a differing bit when two remain. Otherwise try the [unchecked full differences](finding-the-bit-that-exchanges-two-hidden-words.md) of the dictionary. A mask uniform subject to being odd on one such nonzero vector is fair on every different nonzero vector. For $m$ distinct proposals, sampling uniformly among them gives success $`1/2+1/(2m)`$ if one is right. Pad to the next power of two with ordinary fair draws for a bounded fair-bit clock. The reverse operation preserves the guarantee.

In fact the unpadded bound is sharp if a rule, given just the list, must never go below half on **any** pair of distinct cube points. Even allow arbitrary random Boolean functions. For a uniform base point $x$ let $`p_d`$ be the probability of separating $x$ and $`x+d`$. Write $s$ for the random sign function. Then
```math
\sum_{d\ne0}(2p_d-1)
=1-2^{-n}\mathbb E_s\left(\sum_x s(x)\right)^2\le 1.
```
All summands are nonnegative under the requirement. One of the proposed directions must have average success at most $`1/2+1/(2m)`$. This is a limitation for a list alone. A computation examining $F$ can use restrictions on both base points and differences.

All charges are polynomial in the input and dictionary. There are at most $n$ successful pinning steps, one pass over the list per step suffices with a restart after each change, and each pass uses only clause scans and unit propagation. The final map is an ordinary parity on physical positions, including when evaluated on nonsolutions. There is no oracle, acceptance filter or hidden witness in the construction.

## A hidden subtree

Take any uniquely satisfiable payload, and a rooted forest with one literal $`e_i`$ of the payload attached to each vertex $i$. Assume just one of the attached literals is true. Give vertex $i$ a tag $`t_i`$. Impose $`t_i\Rightarrow e_i`$ at roots. On each parent-child edge $`(j,i)`$ impose
```math
(t_j\Rightarrow t_i),\qquad \neg t_i\vee t_j\vee e_i.
```
Pad each binary with both signs of a fresh-to-that-row position already in the formula. The two words on all positions have all tags off or the subtree of the enabled vertex on. Any highest active tag must be enabled, and every descendant of an active tag must be active.

Include trials setting a whole subtree on and off with the root of that subtree as trigger. Test in parent-first order. When the parent is off, assuming the trial trigger forces its attached literal, so both overwrites pass. Earlier forced negative tags may be skipped. Before the first real exclusion the enabled vertex cannot have been set by propagation, since its tag differs. Hence some trial records the true difference, giving perfect separation. No path to the payload assignment is required.

One way to generate this list anonymously uses an arrow from signed literal $a$ to signed literal $b$ for the binary $`\neg a\vee b`$ accompanied by $`a\vee\neg b\vee c`$. Use both orientations, so also the contrapositive. Try the whole directed reach from each signed endpoint and its complement when consistent. For the forest with no isolated vertices, one distinct payload position per vertex, and no additional binaries or matching pairs in the shortened payload, these reaches include each required subtree. The assumptions eliminate spurious outgoing arrows. They are sufficient, not a recognition condition required for safety. Extra disjoint reaches may also be attached at a common value to both images, or a background of common values may be read from binaries linking endpoints to other names. Each proposal still has to pass the full check.

## Reproduction

Run the [chooser](../experiments/finding_two_conditional_extensions_before_setting_a_public_bit.py) and [hidden tests](../experiments/reading_a_triangular_list_of_public_two_word_differences.py) without arguments.

```sh
python3 -B experiments/finding_two_conditional_extensions_before_setting_a_public_bit.py
python3 -B experiments/reading_a_triangular_list_of_public_two_word_differences.py
```

* The two signed layouts with 2,302 positions each give 86,304 shortened rows. The blind pass finds exactly 19 guard exclusions. For each, 94 markers can flip singly out of 1,786 or 1,789 assigned positions. The 2,299 propagated constants leave six triples on three names. The returned parity has weight one and opposite scores in each layout. The script screens frequent literals for this trial. Trying every literal instead keeps the general polynomial bound.
* Three forests have 8, 16 or 32 tags, as many payload names, and 77, 157 or 317 proper clauses. The hidden difference has weight from one through fifteen, including even values. For all 56 choices of enabled vertex, under fresh signed permutations and both list orders, the recorded equations include the true difference. Truth is checked after construction.
* Add one clause with the first two root tags negated and either sign of payload position seven. Neither word changes. Single reaches miss 38 of 48 cases. On each miss two tapes differing only at a nonpivot position of the true difference pair the two outputs before any fallback. A second disjoint reach at a common value restores all 48 hits.
* Adding all three root pairs instead leaves no first move in 1,636 proposals on each of two 32-position instances. Using 32 proposals with common background gives all 16 equations.
* Finally add one clause per root requiring its tag or payload position five or six. The true payload already satisfies all three. In 16 signed cases all 1,668 trials fail to record an equation. The 32 distinct proposed directions still include the true one. The actual parity map has success $`33/64`$ in each case, checked by pairing tapes at each possible proposal. There is no guarantee that a missed instance has its true direction among the proposals.

An independent replay from the signed archive passed these tests. Lean 4.19 at trust level zero reports only `propext` and `Quot.sound` for the triangular identity.
