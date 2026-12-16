# Choosing a safe prohibition when every site can change

December 16. FIND, family 947, r1862.

The [first positive matching](one-fixed-matching-of-positive-triples-for-all-the-live-calls.md) used many extra sites fixed by earlier prohibitions. A rule might depend on those sites to recognize a call, or on the existence of a region where the earlier witnesses have no local freedom. Both premises can be removed. The change requires putting the **between-path prohibitions first**, including transitive consequences. A direct reversal of these phases can lose a needed witness.

## Sufficient operation

Use a matching of positive triples on the consecutive $H$ target sites, with $`H=2(48s)^2`$. Only this body is compiled to the [base physical file](../lean/SafeFindUnmarked.lean). The ordered list $J$ gives the bans, as before, one setting per used pair. A word is relaxed if it respects $J$ and true if in addition it satisfies the matching. A full pair realizes all four settings in relaxed words. The bank size $`b\ge1`$ is polynomial in $H$ and the peeling degree $d$ is logarithmic or smaller, on fixed polynomial-time schedules.

Fix any integer $`r\ge1`$ and any constant $`0\lt\epsilon\lt1`$. It suffices to solve the following restricted live operation, uniformly within a polynomial clock.

* The input can be just $`(H,J)`$. Every history has fewer than $`H+H^\epsilon`$ bans. Each target occurs **negated once** in the binary clauses expressing $J$. Its total number of incidences in $J$ is at most $`H^\epsilon`$.
* At **every prefix**, including the final list, every site has at least $`H^{1-\epsilon}`$ full neighbours and the full graph survives peeling intact. Every setting on each full pair has at least $b$ distinct relaxed witnesses. Every ban was applied to a then full pair. At least one true word remains.
* For each site there are $r$ sites including that one, with $b$ distinct assignments on their common exterior. Holding **any one** of these exterior assignments fixed, all $`2^r`$ settings of the $r$ sites work in the relaxation. This too holds at every prefix. It guarantees availability, independently of how the ordinary caller orders each list.
* The answer may forbid **any** pattern at **any** full pair, provided some true word survives.

The implication is to deterministic polynomial SAT search on arbitrary inputs. The chronological list is prepared afresh at each public query. This is a different restriction from [following one actual suffix](keeping-one-matching-and-its-actual-replies-without-rebuilding.md), which kept all replies verbatim. Neither result requires the empty-history caller to reach the prepared lists. A rule needing the canonical banks, physical clauses and actual earlier assignments can receive them using the [existing construction](what-a-single-safe-pair-reply-suffices-to-compute.md). The extra cubes can also be supplied explicitly for fixed $r$.

## Branch only when a site lacks enough simultaneous choices

Maintain the original ternary formula $F$ on $n$ bits and a private binary system $A$, initially empty. Ordinary conversion to this arity is as in the [earlier construction](keeping-one-matching-and-its-actual-replies-without-rebuilding.md#a-switch-made-from-two-occurrences). At every node process tiny projections as in [`rounds`](../experiments/choosing_one_pair_on_a_fixed_matching_of_positive_triples.py). For every singleton and pair, including nonfull ones, list satisfying assignments of $A$ for each pattern up to $b$ by implication tests with pins. If a list is nonempty but short, test all its words against $F$. Return a verified hit, or add the unit or binary prohibition and restart. Exhaustion of $A$ kills that node. We use one $H$ and the same schedules throughout.

Suppress fixed variables and identify equal or complementary literals in the solutions of $A$, keeping the least original name for each remaining class. This is determined by unary and pair projections. A representative assignment reconstructs all $n$ bits. On these $q$ representatives every pair has three or four settings, and the missing list is exact since substitution in $A$ leaves only binary constraints. Use the full graph on the representatives.

### One common exterior

In this graph any clique $C$ can take **all** assignments with the same values outside $C$. The following proof also gives the construction.

For an outside name $j$, call a value required if setting some member of $C$ one way forces that value at $j$ in $A$. There cannot be two incompatible requirements. Different members have a full pair. Different settings of the same member forcing opposite values would make $j$ a copy or complement. Start from any solution. Assign all required values, leave the other exterior values alone and use arbitrary bits on $C$.

An incompatibility inside $C$ is impossible. An incompatibility of a member with an outside value would require the other outside value. If two exterior choices conflict, at least one was required. Its forcing setting would again require the opposite choice at the other site. This proves every resulting tuple obeys all binary constraints. The theorem `ChoosingAmongFullSites.box` in [Lean](../lean/ChoosingAmongFullSites.lean) checks this with explicit hypotheses of pairwise definability, nonidentification, an initial solution and pairwise freedom.

This is consistent with the classical median graph picture. [Gopalan, Kolaitis, Maneva and Papadimitriou](https://arxiv.org/pdf/cs/0609072) study the connectivity of bijunctive solution sets. [Xie, Feng and Xu, Theorem 1.1](https://arxiv.org/pdf/2303.14671#page=2) relate the cube polynomial of a median graph to the cliques of its crossing graph. We use the elementary forcing argument for the named coordinates and the change in the clique count below.

### The price of private splits

Choose a sufficiently large **constant** $t$ as specified below. If no $t$-clique remains, enumerate $A$ and check $F$. There are at most

```math
                    \sum_{j=0}^{t-1}\binom nj
```

words. Every shattered set of size at least two consists of flexible names in distinct classes and induces a clique. The bound follows by the usual projection induction. Removing one coordinate gives the union of its two sections, with extra count their intersection. A set shattered in the intersection can be enlarged by the removed coordinate, giving the binomial recurrence. With no shattered singleton there is at most one word.

Otherwise, if a representative $i$ belongs to no $t$-clique, branch on its two values, keeping $A$ and $F$ in original coordinates. A particular $`(t-1)`$-clique cannot survive in both children. Indeed each of its names would be flexible at **both** values of $i$, hence full with $i$ before splitting. This would give a $t$-clique containing $i$. See [`ChoosingAmongFullSites.disjoint`](../lean/ChoosingAmongFullSites.lean).

Representatives can only disappear, since constraints persist and merged classes can only merge further or become fixed. Likewise no missing edge reappears. At one depth the cliques of size $`t-1`$ in distinct splitting nodes are disjoint as **collections of sets**, by applying the preceding argument at their first divergence. Each splitting node contains such a clique. There are at most $`n\binom n{t-1}`$ splits in the entire tree since depth is at most $n$. In particular the cost is polynomial even if both assignments at every split still have exponentially many completions.

We now need public replies only when every remaining representative lies in a $t$-clique.

## A matching with no prescribed sites

Simplify $F$ under the same substitutions. Remove satisfied and tautologous clauses, stop this node on an empty clause and lengthen a short nonempty clause by repetitions. Write $m$ for an upper bound on the number of rows, e.g. the original count.

Take one signed path per representative. Untwisting the signs gives logical bits $`p_1,\ldots,p_L`$ along that path. A link forbids $`(1,0)`$ in this order. Its first three positions are positively oriented, its last three negatively oriented. Use two consecutive triples of the positive matching on those six sites, giving the clauses

```math
  (p_1\lor\neg p_{L-2}\lor\neg p_{L-1}),\qquad
  (p_2\lor p_3\lor\neg p_L).
```

The closure occupies the first six body positions for the first path, the next six for the second, and so on. Internally the first triple uses positions $`1,L-2,L-1`$, the second $`2,3,L`$. The second clause of a nonconstant monotone path forces $`p_3=1`$, contradicting the first. Both constants work, as checked by [`ends`](../lean/ChoosingAmongFullSites.lean). This gives the role of the last equality in [Tovey's occurrence cycle, Theorem 2.1](https://cedric.cnam.fr/~bentzc/INITREC/Files/CB11.pdf#page=2), which would fail the full-pair requirement if closed by an additional binary link.

After the closures use one matching triple for each simplified row. Each literal gets a distinct interior position on its own path, oriented by its sign. Extra triples for padding can take three positions on one path with signs $`+,+,-`$. They always hold on constant paths. No site has been reserved as a constant.

For each absent pattern on representatives $`i,j`$, append a prohibition on the corresponding **extremes**. Value zero uses the first logical position, one the last. Both events read as physical zero, so these initial binary clauses are all positive. Include every missing pattern, even if it would follow from other constraints on constant paths. Only after this entire list append the path links, once each. Every interior site of a path occurs on two links, once each way. The first and last sites occur negatively in the respective single links and positively in any additional between-path rows. Thus each site occurs negatively exactly once.

In the completed relaxation, for each path take the set of its occurring logical values. The product of these sets lies inside the representative relation. Indeed every seen value activates its extreme, so every independently chosen combination avoids the missing list. Conversely every representative assignment lifts by constant paths. Hence every full logical edge induces a complete bipartite graph of full site pairs. There are no other full pairs, since two sites of one path are comparable. The [earlier extreme argument](../lean/ClosingAPath.lean) proves this exact projection in untwisted coordinates. On true words the two closures force constant paths and the remaining triples implement $F$.

### Dimensions

Take $`b\le H^c`$ eventually, enlarge the fixed constant $t$ so $`t\ge r+2c+2`$, and choose a sufficiently large square width above with

```math
  n^2+2\le H^\epsilon,\qquad 3m+9n\le H/4,\qquad
  L_0=\left\lfloor H/(2n)\right\rfloor
  \ge \max(6,d+1,\sqrt H,H^{1-\epsilon},2+\lceil\log_2 b\rceil).
```

Here $`n\ge1`$ and the empty-variable case is immediate. One may first decrease $`\epsilon`$ to a smaller positive rational. These bounds are attained at polynomial $H$. Give each path length at least $`L_0`$ using whole triples and distribute surplus triples arbitrarily. The signed implementation also permits smaller lengths satisfying the actual finite tests. For the asymptotic claim, [`construct`](../experiments/choosing_a_pair_when_every_site_can_change.py) can take $`L_0`$ for its `size` parameter. In `search` with its default smaller minimum, choose $H$ still larger so the final round-robin padding itself gives that bound. Indeed the enforced minimum is at most $`\sqrt H+O(\log H)`$ under this choice of $t$, so the unused positions before that padding can be made at least $`3H/4`$.

There are at most $`H-q+\binom q2`$ bans, strictly below $`H+H^\epsilon`$. Incidence is at most $`\max(2,q)`$. Every site sees every site on the other paths of its clique by full edges. This proves the degree and peeling statements even for earlier prefixes, which can only have more edges.

### Cubes that pass through actual sites

Take a clique of size $t$ containing the chosen path and use its common exterior. Lift all other representatives by constants. On the $t$ paths **every independent monotone cut** is legal by the extreme argument. Choose one arbitrary site on each of $r$ of those paths, including the original site. The two adjacent cuts at that position agree everywhere else on the path. Vary them independently. Varying the cuts on the remaining $`t-r`$ paths supplies at least $`(L_0+1)^{t-r}\ge b`$ different exterior words. This proves the claimed local freedom even at the final list.

In particular every full physical pair has a common exterior supporting all four settings by the two-member clique argument. The many-exterior claim through each site has an existential choice of the other sites. It need not hold for every specified pair.

## Why every prefix is legal

Before links, a missing setting excludes only two active extremes on different paths. All unprescribed extremes may be kept inactive. Every new extreme pair is therefore full and the untouched interiors give at least $b$ extensions of **any** feasible two-site prescription.

During linking, take any prefix, even with the links interleaved. Different connected pieces of any path can take independent monotone cuts internally, subject to the extreme bans. A next link always connects distinct pieces. Keep all other paths constant at the common exterior of the one-member clique on this path. Its two extremes can now be active together. The two link positions can therefore take all four settings.

For the bank bound, consider any feasible prescription on two sites. Keep the settings on their paths from one relaxed extension, including the states of their extremes.

* If the two sites are on one path, keep that path and use the other $`t-1`$ paths of its clique for independent cuts. Even two active extremes on the prescribed path cause no difficulty, as both logical values are compatible with the entire cube. This gives at least $b$ extensions.
* On **different** paths there is just one pin on each. Keep its current setting by making each piece constant if necessary. In the piece of the pin use the pinned logical value. In any other piece containing the first or last site use respectively one or zero, deactivating that extreme. If both ends are in the pinned piece, it is the whole path. In all cases no new extreme becomes active, by monotonicity of the pinned piece. Each of these paths now has at most one active extreme.
* If two extremes remain active, their logical settings are compatible because **all** absent pairs were installed at the outset. A single active setting is feasible by flexibility. Choose any logical completion, then fix its two values on the prescribed representatives. This pair setting has at least $b$ completions by the private projection test. Keep the two paths as just arranged and lift all other paths by constants from these completions. They remain distinct, since the representatives on the prescribed paths were fixed. The extreme bans hold because any active extreme on the two retained paths agrees with its logical completion.

Any logical word satisfying $F$ lifts to a true word even at the final history, hence at every prefix. No prefix requires a promise about the order in which a fresh reader would itself choose exclusions.

### Why the order changed

Take two classes of three logical bits each. Forbid every cross-class pair of ones. Use $`b=2`$. Each class is a three-clique and all nonempty logical pair settings have at least two words. If all paths have already been linked, right before the **last** cross prohibition, prescribe ones at the **first** sites of its two paths. This forces the two paths to be entirely one. Every other path must be entirely zero by an already installed ban on its last site. The two first sites are a full pair, but this setting has just one relaxed word. The order used above avoids the short setting without storing any additional bits.

## Using the reply and charging the computation

Read the chosen sites on their two distinct paths and undo their signs. This is a setting of a full logical pair. Add its exclusion to $A$ in the two representative names, without disturbing the original formula. A true word preserved by the answer supplies the required logical extension. Rebuild and continue. Short eliminations preserve all true words unless they already return one. A split need only have one live branch. These facts prove completeness by induction assuming the operation only on live requests.

At any node, including a dead one, each valid short elimination or translated answer loses a present unary or binary setting permanently. There are at most $`2n+4\binom n2=2n^2`$ such losses before another split or termination. Check syntax and fullness and stop a branch on malformed output, refusal or timeout. Test every proposed final word on $F$. Together with the split bound, bounded list traversal and the [earlier compilation costs](what-a-single-safe-pair-reply-suffices-to-compute.md), this gives a fixed polynomial clock and unconditional verifiability. It gives a solution on every satisfiable input **if** there is a promised rule. It gives no rule for arbitrary live requests.

## Actual choices on the matching

The [partial reader](../experiments/reading_a_signed_matching_without_any_fixed_site.py) takes just $`(H,J)`$. The first nonzero forbidden setting is the first path link. If the preceding prefix has length $z$, the path count is $`H+z-|J|`$. Recover the path starts from the two-triple layout and follow the signed links. Verify the complete between-path list by testing transitive closure of its implications. No missing implication is needed to account for a one- or two-site inconsistency. In particular on flexible names, conflict from two assumptions gives a path from one assumption to the opposite of the other.

Replace each path by its signed representative. Remove tautologies. Take all binary-field affine equations supported by each clause scope and use elimination. A forced bit or a forced parity on a full pair gives a safe prohibition whenever a true word exists. If no such relation is used, the reader tries the particular affine solution with free coordinates zero, then the [covered equation procedure](how-many-signs-must-one-read-for-one-safe-prohibition.md#uniform-recovery-without-the-directory) for an appropriate layout without between-path bans. A full candidate is checked directly. Failure is inconclusive.

This suffices for the complete caller on a source written by four-clause XOR gates whose affine system has a unique word. Indeed the conditional parity after fixing and identifying names is still enforced by the simplified rows on its original scope. Shortening a row can separate it from that scope. For these gates without repeated input names, fixing literals leaves the usual complete lower-arity parity table. Identifying two inputs may give just a forced third bit written with a free repeated variable. The two complementary cases on the repeated variable still have the same two-name scope. If that variable is fixed too, a unit remains. Identifying all three leaves a unit. Thus the private substitutions preserve the parity consequences. Whenever the node is live, the affine constraints pin every remaining representative.

### The sign test survives removal of the fixed sites

Use the same gates and tests as [the exact probe construction](how-many-signs-must-one-read-for-one-safe-prohibition.md), with no between-path bans. Place the two closure triples per path first, primaries then test outputs in groups of eight then ordinary gates. After the closures put $`(-x,x,x)`$ per primary, all gate rows, and the test blocks. Each neighbouring filler of an output $z$ uses $`(x,-x,z)`$ with the first primary $x$. Give the remaining whole triples to the first primary in tautologous form. The signed history is now a path forest, of maximum degree two. There are no fixed sites and each occurs negatively once. All pairs on distinct paths are full. The other paths independently admit all cuts, so any fixed-dimensional collection on distinct paths has exponentially many common exterior choices, including throughout the prefixes.

The ordinary and changed linear parts are precisely as before. A test path has thirteen sites with the middle between its two positive neighbours at displacements three. It retains the same sign counts, binary pattern counts and address cancellation. In the canonical [frontier order](../lean/SafeFindFrontier.lean), primary closures offer independent choices before the first test path. Thus the cap has filled before any sign-dependent site. The same single-path dependence argument applies. In the earlier word used for the two-bit read, the unpinned test path has its first three logical values zero and last three one after its closing triples. Setting the earliest gate occurrence to physical zero is possible. It puts a logical one before the middle, giving the same useful XOR as before. Every matching triple touches at most one distinct marked path. Consequently the [two tape prices](how-many-signs-must-one-read-for-one-safe-prohibition.md#the-two-input-formats) still hold. This application uses the frontier order on the physical tape.

## Verification and scope

* [Prefix and split tests](../experiments/testing_every_prefix_without_any_fixed_site.py) checked all 2,153 exact binary tables on four flexible distinct representatives, 14,656 clique counts including empty cliques, and 25,408 tests of lost groups. For four compiled systems, 461 individual ban steps across eight orders had full eligible endpoints and the promised bank, with no site lost. At 18 positions an independent truth table checked every prefix. At 72 the changed-order control above gave capped counts $`(2,2,2,1)`$ on the threatened pair. Another 72-site run included a redundant implication. The final test also identified signed names and removed a constant before compilation.
* Thirty-two signed parity searches with 4, 5, 7 and 8 logical variables used 336 rule calls, 56 splits and 120 private short eliminations. In all of them the recovered answer matched exhaustive search. The inputs to the reader excluded the logical aliases and the original source. The main scripts are in `970d5dafe`.
* [Signed probe controls](../experiments/checking_all_the_signs_with_no_fixed_site.py) at `dd4cc2e1a` had 225,792 and 373,248 physical target sites with 217,185 and 355,215 bans respectively. The two cases have 23,362,067,442 and 68,973,960,540 full edges, counted by path sizes. The old guard parser declined all six sign tests. The new reader verified all six, including four by covering guards in the **logical test clauses**. No physical target site was fixed in the relaxation. The first comparison indexed the independent solution by path order twice. Correcting this test before publication restored the direct checks against the physical matching. The signed histories, Boolean words and all their clauses were explicit. The much larger compiled inventory is covered symbolically.
* A clean archive reproduced both script logs exactly and passed Ruff. [Lean checks](../lean/ChoosingAmongFullSites.lean) at `cb0c680fb` used Lean 4.19.0 with pinned Mathlib and `-t0 -DwarningAsError=true`. The three declarations report at most `propext`, `Classical.choice` and `Quot.sound`. The step counts, whole reduction, physical application and positive reader remain mathematical arguments with finite regression checks.

The comparison grants occurrence splitting, binary implication algorithms and the median graph facts. The contribution under test is the order and cost of preserving the queried projections with every site available. No independent priority determination. No unconditional class implication.
