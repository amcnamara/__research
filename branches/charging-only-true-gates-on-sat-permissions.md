# Charging only true gates on SAT permissions

**SIZE stays open.** For one distribution against all small circuits, charging only active ANDs is equivalent, within a constant factor in the error and an additive linear cost in gates, to defeating small **one-sided tests**. These tests must reject every listed negative. The distribution may use arbitrary upward-closed families of traces. We can dispense with that freedom on SAT.

This explains two observations on the [affine control](a-literal-and-size-audit-of-the-affine-sat-decision-lower.md). Most ordinary losses in shared Gaussian elimination disappear under the active rule. But nine binary gates suffice to exhibit one active loss on every positive of the projected problem. For unrestricted SAT we obtain a quantitative necessary condition on the fraction of solutions surviving affine extraction.

## A fixed distribution

Use the [gate and witness conventions](how-many-distributions-are-needed-to-count-boolean-gates.md#the-counting-rule-and-the-gap-in-the-earlier-objection) on an $n$-bit decision problem. The positive set is $X$. Use any nonempty set $Y$ of true negatives, possibly a sample. A semi-filter $F$ is upward closed on subsets of $Y$, accepts $Y$ and excludes the empty set. For each literal true at $`x\in X`$ it accepts the trace on $Y$. Call it exact if it rejects each opposite literal too. A loss at $`g=a\land b`$ means acceptance of both incoming traces and rejection of the output trace. It is active if $`g(x)=1`$.

Allow both input literals, constants, binary AND and OR, arbitrary sharing and unbounded depth. For a law $`\alpha`$ on witnesses $`(x,F)`$, let $`D_s(\alpha)`$ be the greatest probability of an active loss at one designated AND in any such circuit of at most $s$ binary gates. The same law is used in every comparison. It may depend on $X$, $Y$ and $s$. If $`D_s(\alpha)<1/s`$, no circuit of that size separates $X$ and $Y$, by topological induction and the union bound.

For a positive law $`\mu`$ write
```math
B_s(\mu,Y)=\max\{\Pr_{x\sim\mu}[h(x)=1]:
            |h|\le s,\ h|_Y=0\}.
```
An OR of one-sided tests remains one-sided. A proposed SAT lower bound has to handle circuits for these tests that choose a satisfying assignment internally, even if they almost always fail to find one.

## Extracting one positive law from arbitrary witnesses

There is a constant $c$ with the following property. Put $`d=D_s(\alpha)`$. If $`cn\le s`$ and $`cnd\le1/1024`$, some event of probability at least $`1/2048`$ under $`\alpha`$ gives, upon conditioning and retaining just $x$, a law $`\mu`$ with
```math
B_{s-cn}(\mu,Y)\le 2048d .
```
This holds even without exactness. A different subset $`Y_F\subseteq Y`$ for each witness works too. Pull back acceptance by intersecting every trace with that subset.

Use the [linear-size pair of mask tests](how-many-distributions-are-needed-to-count-boolean-gates.md#a-compact-sampler-independent-of-the-function). Include both rails, computed together, but omit the final complementary ANDs. For all sufficiently large $n$, a uniform mask has probability at least $`1/512`$ for each witness of causing an active loss somewhere or making $F$ accept both signs of one of the two tests. To recall why, on a bad mask the narrow test is true at $x$ and its trace is inside the broad window. Unless a true gate loses acceptance, the narrow trace is accepted. Thus the broad trace is also accepted and badness forces acceptance of its complement. This implies acceptance of the narrow complement by upward closure.

By averaging over witnesses the first alternative costs at most $`cnd`$, since for each fixed mask there are at most $`cn`$ ANDs. Fix one mask and one centre for which the resulting signal $T$ has both signs accepted with probability at least $`1/2048`$. Use that event for conditioning, **once for all subsequent tests**. The signal and its complement cost at most $`cn-3`$ gates, enlarging $c$ initially if necessary.

For any eligible $h$ add just three gates
```math
(h\lor T)\land(h\lor\neg T).
```
Under the conditioning both children are accepted. The output equals $h$, so its trace is empty and it is true on exactly the hits of $h$. Its active loss probability before conditioning is at least the probability of the event times the conditional hit rate. This proves the inequality. Only the search for the common event costs a union bound over the small mask circuit. There is no such factor on the hit rate of $h$.

## Reconstruction by the greatest exact family

Assume that for each $x$ under consideration every restriction of $x$ to at most two coordinates has a match in $Y$. This condition is necessary for exactness. If there were no match at two positions, the first true literal would be contained on $Y$ in the opposite of the second, contradicting upward closure. For $`n\ge1`$ set
```math
F_x=\{A\subseteq Y:\ \forall i\ \exists y\in A,\ y_i=x_i\}.
```
This is exact by the two-position condition. Every accepted trace of any exact witness belongs to this family, since missing a match would place it inside an opposite literal. Although increasing acceptance can change which gate first loses it, for the law $`\widehat\mu`$ of $`(x,F_x)`$ we have
```math
D_s(\widehat\mu)\le B_{s+n}(\mu,Y).
```

Indeed fix a candidate AND with output $g$. Mark every literal $`[z_i=b]`$ that has no match on $Y$ among the rows with $`g=1`$. Conjoin $g$ with the disjunction of the marked literals. This selector is zero on all $Y$ and accepts every positive where the AND has an active loss. The marks are constants fixed after learning $g$ and $Y$. If both signs of a position are marked, use just $g$. Otherwise there are at most $n$ literals, for a total overhead of at most $n$ binary gates. An empty disjunction is false.

On the SAT permission array $`n=8\binom v3`$ for $`v\ge4`$, each word of weight at most two is negative. At least one triple still has all eight clauses compulsory. These words suffice for every two-position match, and they can be added to any sample. With them present, the previous inequality has a converse with no error loss
```math
B_{s-9}(\mu,Y)\le D_s(\widehat\mu).
```
Take $T$ to be the parity of the first two bits. In each of its two cells every column takes both values even on the rows of weight at most two. Therefore $`F_x`$ accepts both signs for every positive $x$. Charge three binary gates for each sign of the parity and three for the final construction. This argument also works for any fixed sample with the stated two cells.

[ActiveFusionProjection.lean](../lean/ActiveFusionProjection.lean) checks the exact-literal construction, greatest family, selector, exposure of an arbitrary one-sided test by one conflict and exposure by the two cells. It uses [CompactFusionMasks.lean](../lean/CompactFusionMasks.lean) for the gate definitions. The conditioning and gate counts are handwritten. Both files pass Lean 4.19.0 with `--trust=0 -DwarningAsError=true` and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Printed dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`.

## What a successful law must hide from elimination

In this section use all SAT negatives or any subset of them. A zero permission requires the corresponding clause. For every triple, group its eight forbidden assignment patterns by parity. If all four patterns of one parity are forbidden, insert the equation requiring the other parity. Insert both equations if both groups apply. On a positive $x$ the resulting affine space $`\mathcal A_x`$ is nonempty and contains all satisfying words. Put
```math
\lambda(x)=\frac{\#\{\text{satisfying words of }x\}}{|\mathcal A_x|}.
```
For each hardwired $v$-bit seed $r$, use shared conditional Gaussian elimination, setting every free variable to its seed bit. Reject inconsistent equations and check the resulting word on **every original clause**. Each such circuit $`H_r`$ is one-sided with size $`O(nv^2)`$. Row insertion can visit all $v$ pivot positions, at each visit conditionally updating $`O(v)`$ coordinates. Back substitution takes $`O(v^2)`$ gates. All uses of XOR, multiplexing and signs cost boundedly many binary gates per bit operation. A uniform seed samples the affine space uniformly since each free-coordinate setting has the same number of preimages, whatever the pivot positions.

Consequently for sufficiently large $`s\ge n^2`$ and any successful active law with $`D_s<1/s`$, the **same** positive distribution from conditioning obeys
```math
\mathbb E_\mu\lambda(x) < 2048/s .
```
This applies to any collection of polynomially many affine extraction procedures of sufficient size slack, with one inequality per procedure. If they share subcircuits their OR counts just once at its actual cost. In particular, a shared eliminated system and $b$ distinct trials cost $`O(nv^2+b(n+v^2))`$. Independent uniform seeds, allowing repetitions, give
```math
\mathbb E_\mu\big[1-(1-\lambda(x))^b\big]<2048/s
```
whenever this cost fits $`s-cn`$. The count includes $b$ separate full verifications.

On unions of complete packets the fraction equals one on every positive. The same holds on minimal SAT permission words. Each assignment needs one released clause per triple, so a minimal positive consists exactly of its required releases. Every triple then forces the assignment on that triple. To see the affine effect precisely, one complete forbidden parity per triple fixes all triple sums. For $`v\ge4`$ this determines the word, since the homogeneous equations imply by subtraction that all bits are equal and then all are zero. Neither support can sustain this active counting proof, even with arbitrary negative traces.

In fact replace the affine procedure by any verifiable randomized search with total circuit cost $`s-cn`$ after hardwiring its randomness. Its success probability averaged on $`\mu`$ is below $`2048/s`$. This holds simultaneously for all such search circuits. The minimum mass of the conditioning event is constant, so these inequalities cannot result solely from retaining a vanishing fraction of the original law.

## Two circuit checks

Run the two Python files with `python3 -B` and Z3 available. A truth vector packs many separate Boolean evaluations. It does not give the evaluated circuit a word operation.

**Shared cancellation.** [The first check](../experiments/sharing_boolean_elimination_under_the_affine_permission_guard.py) uses the [earlier literal projection](../experiments/check_binary_rank_selectors_on_both_affine_sat_restrictions.py). The full vectors have $211119840$ positions on $542$ names. Of these, $1496$ positions are retained as original inputs. The others are one on the control. Conjoining that promise to get a one-sided circuit on the full cube costs another $211118344$ ANDs. The recovered ten variables control the retained positions by repetitions and constants. For each column pair the $662$ projected negatives realize every assignment on distinct source coordinates. Pulling these rows back to the full array gives the exact family used here. Coincident or constant columns ask for nothing extra. The full vector check includes positions $57118752$, $57118755$, $57118757$ and $57118758$ released between masks $496$ and $504$.

* On the retained array, the zero-seed circuit has $99669$ live binary gates, including $48338$ ANDs, and uses $1496$ input negations. There are $44284$ shared binary gates with maximum use count $60$. Counting every use recursively in the unfolded formula yields a count with $354$ binary digits.
* Of $6207$ distinct recorded nontrivial XOR signals with a live sign, $312$ cancel two true inputs somewhere. Of those, $99$ are nonconstant on this projection, with $38$ seeing all four local patterns. At gate $28581$, inputs $28478$ and $28574$ cancel on mask zero and the output is one on mask one. Replacing every XOR by OR admits all $662$ negatives at the feasibility test. The ensuing clause check loses all $362$ positives.
* Actual elimination and verification give all $362$ positives. Of $203$ AND gates with an ordinary loss, just $12$ incur any active loss, at most $132$ positives per gate. Exhaustive unions of their hit sets first cover all $362$ at eight gates. The nine-gate construction using the parity of the first two source bits changes that minimum to one while preserving every output.
* For the $16$ possible subsets of the four permissions the literal SAT table from Z3 is `0xcccc`, bit $j$ for release mask $j$. Restoring the entire equation whenever any one clause remains gives `0x8000`. Using only complete packets gives `0xfffe` before verifying and `0xcccc` after verifying, for each of two seeds. Neither seed is a general algorithm for arbitrary broken packets.

**Sensitivity under a fixed answer.** [The second check](../experiments/a_mask_walk_inside_one_fixed_affine_sat_candidate.py) instantiates the [ordinary guard](how-many-distributions-are-needed-to-count-boolean-gates.md#keeping-the-affine-decision-and-distinguishing-the-tests-on-sat) on all $32$ permissions for four names. A Z3 counterexample query for each of seeds $37$ and $38$ excludes any difference from the same zero-seed $H$, acceptance of a negative, rejection of a positive complete packet instance, or rejection when the zero assignment works. There are $81$ positive complete choices among $256$. The two circuits charge $22877$ and $37851$ binary gates respectively, plus input signs.

Each uses eight visits and $16$ tagged tests. We used shortened lists of monomials of degree at most three on seven and ten bits as the two binary generators. A fixed list of $64$ scalar residues has numerically measured maximum nontrivial bias about $`0.3181`$. We deliberately chose a starting score to hit a wraparound, and synthesized only prefix entries actually used. These deterministic tests do not estimate the walk probability. Out of $6400$ checked scores per circuit, dropping the carry changes $1600$ and $2400$ high bytes respectively, including $4$ and $14$ wraps. Every window still obeys the required inclusions.

On the negative corpus both signs of each marked test project onto every value in every column. Thus each opposite-literal AND incurs an ordinary loss under the maximal family. All $16$ of these losses at any given positive are inactive. Flipping each of the $32$ addressed final comparisons individually on its designated input flips the output. The test signals themselves also pass the fault check, with complementary rails switched together.

As pointed out in the coordinator review, the identity for the guarded output holds with **any** smaller $H$ that accepts the designated positive cube and rejects the reserved negative cubes. Elsewhere, at the selected address the comparison is an equality by construction. Thus any further semantic promise admitting such an $H$ with enough room for the guard has the same ordinary counting obstruction. Applying this to a full SAT decider would require its existence with that slack. Joint simplification can still erase the guard.

## Consequence for SIZE

The fixed active rule has a different status from the [ordinary list obstruction](how-many-distributions-are-needed-to-count-boolean-gates.md). If one-sided hit rates below $`1/s`$ at budget $`s+n`$ exist for SAT at every polynomial $s$ on arbitrarily large lengths, use the maximal family on all negatives. This proves SIZE. Binary AND and OR with signs simulate unrestricted negations by the two rails and any fixed finite Boolean basis at constant overhead. A polynomial-time algorithm unrolls into polynomial circuits, so this implication would give $`P\ne NP`$ unconditionally.

Conversely suppose a law with that one-sided rate does not exist at a given length. For any positive distribution one test of size $`s+n`$ vanishing on all negatives has mass at least $`1/s`$. Repeatedly use the uniform law on still uncovered positives. After $`\lceil s(n+1)\rceil`$ tests, at most $`2^n\exp(-n-1)<1`$ are uncovered. Their OR computes SAT in $`O(ns(s+n))`$ gates. Thus SIZE also implies the existence of the required laws with the stated polynomial quantifiers. No positive law defeating all circuits has been supplied on the unrestricted array. The tests isolate the remaining burden, including the shared elimination bypass. They use no premise about quantum computation.
