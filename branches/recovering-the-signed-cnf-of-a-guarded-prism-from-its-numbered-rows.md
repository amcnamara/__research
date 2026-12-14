# Recovering the signed CNF of a guarded prism from its numbered rows

[Both constant words](the-guarded-prism-when-both-constant-words-satisfy.md) give the pair directly at error strictly below one sixth on every finite input passing that check. Even with both constants known, improving that guarantee by a fixed inverse polynomial on seven-regular mixed guards would place SAT in BQP.

[Balanced component branching](finding-balanced-branches-in-a-signed-prism-guard.md) applies this same inverse when a single q-Horn chart fails. It includes both polarities of the displaced marker rail and allows distinct charts on either side of every recovered splitter. The three-connected grids give an unbounded separation from every fixed logarithmic backdoor.

December 13 UTC. Family 947. [Receiver and decoder](../experiments/signed_gate_recovery_for_qhorn_prism_markers.py) · [Reproduction](../experiments/check_signed_gate_recovery_for_qhorn_prism_markers.py) · [Lean checks](../lean/GuardedHornProfiles.lean)

**What can be recovered.** Take an input of the ordinary [three-cycle SAT reduction](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md) with both splits, its prescribed frame, measured pairs and outcomes, and the two unmeasured output names. The clauses and measured pairs may be shuffled. The compiler uses its ordinary guard, including its simplifications, and may append copies of its constant equation. The algorithm receives neither the original formula nor any gate names, source maps, padding lengths, witness or count.

From those data one can recover, in polynomial time, a signed CNF whose assignments correspond **one for one** to marked selections of labelled edges, including the unused input choices. This works for arbitrary clause lengths. On every recovered q-Horn formula the requested two physical names admit an exact classical sampler of expected polynomial cost. A fixed polynomial time version achieves strict joint total variation below $1/4$. Even on connected, all-negative proper triples with distinct scopes, sampling the whole exterior at that error in BQP would put SAT in BQP. Neither the whole-word premise nor unrestricted pair generation is proved here.

## Find the gates without their names

Use [the unordered signed receiver](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) and [the inversion of the second split](reading-the-guarded-sat-marker-after-both-prism-splits.md#read-the-first-permutation-on-the-same-input). The service numbers come from the calibrated frame. The exported tag of each column recovers its successor, so the cycle of a first-stage slot is known. Each cycle is a Boolean name. We know the first-stage row numbers and the marked slot. Keep all occurrences. The following parse uses multisets within a row. It applies to the [actual gate sequence](../experiments/two_unmeasured_sat_names_in_a_parsimonious_prism.py), [positive conversion](../experiments/three_positive_uses_for_a_guarded_prism_marker.py) and [row permutation](../experiments/linear_positive_triples_on_a_programmable_prism.py).

Write $E$ for exact one, $M$ for the marker, and $`\bar x`$ for a separate name representing the opposite of $x$ when one was printed. Number the rows from zero.


**1. Locate the boundary.** In the signed equations before rail conversion, the only positive occurrence of the marker is in the final test $`E(M,d,\neg V)`$ with private slack $d$ and accumulated value $V$. Its first copy traded places with row zero. Row one is still $`E(z,z,\bar z)`$, fixing $z=0$. The next occurrence of this multiset is the displaced constant. The row after it is the second copy of the final test. All remaining rows are $`E(x,\bar x,z)`$ on disjoint pairs followed by any extra constant copies. Every linked rail has already occurred, for instance in a signed gate, a primary guard or a gate definition. Its link is single even when one sign is used only once before adding the link. These rows recover the mate relation, including the marker mate exactly when there is at least one primary bit. The pair $`z,\bar z`$ uses its own constant row.

**2. Separate the runs.** Between row one and the displaced constant, every nonsimplified conjunction $`o=a\land b`$ has pattern $A,A,B,B,C$ with fresh $p,q,r,o$ and
```math
 A=E(p,q,a),\qquad B=E(r,o,\neg a),\qquad C=E(q,o,\neg b).
```
The private names $p,r$ cause the duplications. The third equation is single. Both $q,o$ were just used, and its third rail is an input, a prior output or a rail with a mate link. The next row differs from $C$. The suffix consists of consecutive pairs of equal input guards $`E(x,d_x,\neg M)`$. Thus while at least five rows remain, compare the fifth and sixth rows, using the displaced constant if needed. Inequality identifies the next gate. At the first equality only guard pairs remain. Check the pattern, fresh names and the whole suffix.

**3. Orient the rails.** In each guard remove $`\neg M`$. The slack occurs twice. If the other name occurs more often it is the input $x$. Otherwise the two are private to this pair. Either can serve as the free primary, since they are opposite on $M=1$. Preserve one independent choice for *each* such guard. The code takes the earlier cycle. With the stable default sorting this also agrees with the compiler's original order when both are tied. Start a signed dictionary with these primary names and their mates.

**4. Read the Boolean gates.** In production order the unique intersections of $A,C$ and $B,C$ give $q$ and $o$. The only previously registered signal in $A$ is $a$. Check its opposite in $B$. Removing $q,o$ from $C$ gives $`\neg b`$. Equal or opposite inputs were simplified before gate creation. Register $o$ and its mate if present. After adding the two constant rails, row zero gives the sign of $V$ by its unique registered signal alongside $M,d$. Check that all names have been accounted for. The [gate identity](../lean/GuardedPrismReplacement.lean) fixes $p,q,r,o$ uniquely from $a,b$.

**5. Recover clauses.** A positive conjunction reached from $V$ splits into conjuncts. A negated conjunction reached there is one disjunction of negated leaves. A primary is a unit, true contributes nothing, and false contributes the empty clause. Indeed the compiler accumulates each failure by adjoining the opposite of a primary, then accumulates the formula by adjoining negated failures. Conjoining a constant, an identical signal or its opposite can prune the tree. It creates no other operation. Every live gate thus has one parent or is the root. Dead gates are still evaluated on completion. Deduplicate repeated literals and omit tautological rows.

On a primary word the gates are deterministic, the rail identities hold in both directions, and the marker-one guards have unique slacks. The final test is feasible exactly when $V=1$. Conversely the signed values in every marked solution satisfy this calculation. The recovered equations lift uniquely to the labelled edges by the three forced local tags in each first-stage row. Thus if the original formula is $F$ with $h$ free padding inputs, the marked count is $`W=2^h\#\mathrm{SAT}(F)`$. The unmarked orientation has its single checked default.

The parse recovers the needed function and its genuine free choices. For example, the empty formula on three inputs, the empty formula on one input with two padding bits, and the three-input clauses $`x\lor\neg x`$ and $`x\lor\neg x\lor y`$ give the same numbered successor data. All four yield three independent primary choices. The location of the padding boundary and the literal history of a simplified tautology cannot be inferred from this information.

## Price prefix extension on the recovered clauses

Grant [classical q-Horn recognition](https://www.sciencedirect.com/science/article/pii/0166218X94900337) and the [existing signed implication and forward-chaining code](../experiments/quadratic_horn_weights_on_signed_pivot_clauses.py). Earlier [private elimination](horn-private-agreement.md) and [weighted clause deletion](approximate-q-horn-deletion-on-the-recovered-raw-sat-input.md) supply useful comparisons. Here every clause of the recovered function must hold. One false row could change the marked count from zero to many.

Double the weights so that $`w(x)+w(\neg x)=2`$, $`w\in\{0,1,2\}`$, and each row sum is at most two. Supply singleton declarations and every pair from every recovered row to the existing pair solver. An inequality gives arcs $`x\to\neg y`$, $`y\to\neg x`$ for nondecreasing weights. Components containing both signs and every component between two such components must have weight one. Contracting this whole forced set leaves an acyclic order with sign-reversal symmetry. Peel a minimal nonfixed class and its opposite maximal class, assigning zero and two. Such a minimal class always exists while a nonfixed class remains. Otherwise the fixed vertex would be the unique minimum and by symmetry also the unique maximum. These choices satisfy all pair inequalities, and only forced halves remain. If a whole row now exceeds two, it contains at least three forced halves. Indeed a weight of two excludes every other positive weight. Therefore no other chart could have succeeded. This justifies using the pair solver at widths beyond three. Building all pairs costs at most quadratic size.

Each unit fixing a prefix bit respects the chart. Compute the least closed set of true weight-two literals using rows with such a head. Their other literals all have weight zero. In every extension these high literals are true. Taking all other high literals false only helps the rows without a head, which now leave at most two half literals apiece. Test the residual by binary implications and return a full extension, or certify infeasibility. This is the [earlier conditional solver](quadratic-horn-deletion-at-the-original-signed-sat-gap.md#what-a-conditioned-q-horn-solver-actually-returns). A depth-first prefix traversal skips infeasible children. It tests at most linearly many prefixes between consecutive outputs and before the first or after the last, including the empty case. A leaf gives a unique labelled completion for every orientation of the unused inputs. Storage and delay are polynomial in the received size.

**Probability and time.** Use [first replacement and the temperature correction](reading-the-guarded-sat-marker-after-both-prism-splits.md#draw-the-pair-before-knowing-the-count). The floor weights in XOR order are proportional to $(1,W)$. In order of discovery, accept mark $j$ with probability $1/(1+j)$ if still searching. Probability of reaching it is $1/j$. This gives the correct floor coin in at most $`1+\log_2(1+W)`$ expected arrivals and at most one extra exhaustion test. Write $D$ for the common logical multiplicity per selection, $N$ for the spin count, $T$ for the number of whole links, $q$ for suppression per unit excess energy and $`h_i`$ for the logical hot weight at XOR $i$ after factoring out the floor. The common exterior multiplicity cancels. Use arms $D$ and $`B=2^{N-T}q\lt D`$. The first returns the floor coin. The second requires a fresh zero of that coin, then a uniform compatible logical word at excess $`d>0`$, accepted with probability $`q^{d-1}`$. Otherwise restart. Accepted masses per attempt are
```math
  \frac{(D+h_0,\ DW+h_1)}{(D+B)(1+W)} .
```
The first bit is independent fair and the second has the accepted XOR with it. This uses fewer than two attempts in expectation and polynomial bit cost in expectation overall. The [fixed polynomial time coin](reading-the-guarded-sat-marker-after-both-prism-splits.md#draw-the-pair-before-knowing-the-count) tests only existence of a first leaf. With $r$ cycle names it uses zero on an empty list and $`3/4-2^{-r-1}`$ otherwise. The interval $`[1/2,1-2^{-r}]`$ in the nonempty case and the registered hot bound below $`2^{-r-2}`$ give the strict quarter claim.

## A connected separation from the pin budget

For $`n\ge4`$, take the cyclic rows
```math
  \neg x_i\lor\neg x_{i+1}\lor x_{i+2}
```
and add two inputs $a,b$ with
```math
 (a\lor b),\quad (a\lor\neg b),\quad(\neg a\lor b),\quad
 (\neg a\lor b),\quad(\neg x_1\lor a).
```
For the other instance negate $b$ in the fourth added row only. In the first, $a=b=1$ is required and suffices outside the cycle. Flip the two extra variables for a Horn orientation. Two adjacent ones force the entire cycle to one. All other solutions are precisely the independent sets of the cycle. Thus $`W=L_n+1`$ with $`L_0=2,L_1=1,L_{j+2}=L_{j+1}+L_j`$, by the two-state adjacent-bit recurrence for a closed walk. In the changed instance all four signed pairs are present, so $W=0$. Both instances are q-Horn by giving the cycle variables weight two and both signs of $a,b$ weight one.

With the mark fixed on, the previous [pin rule](reading-the-guarded-sat-marker-after-both-prism-splits.md) propagates outer conjunctions and sets failure outputs to zero. For each ternary, the first conjunction of its failure is $`x_i\land x_{i+1}`$. Its third exact-one equation retains $`q_i,o_i,\neg x_{i+1}`$. No unit is available from the final failure gate, which only disallows the simultaneous truth of $`o_i,\neg x_{i+2}`$ on its inputs. The binary rows likewise have no input unit, even when jointly inconsistent. Neither helper of that first live triple is private, and the negative rail of the middle input has its mate link. These $n$ rows are disjoint across the cycle. Every other ternary is pinned or has a private argument. Hence that rule spends exactly $n$ pins. Direct q-Horn testing on the remaining exact-one CNF also fails. The covering clause would require a sum at most two, and all three exclusions require each pair sum at least two.

At $n=31$, the two genuine programs have 681 first rows each, the same default, different successors and the same old budget of 13. The counts are 3,010,350 and zero. Adding two consecutive positive units to the plain cycle makes the old rule spend zero. The gain depends on the surviving equations.

## Why the full exterior is a stronger request

Here the SAT instances are connected, monotone after negating every variable, proper and have no repeated scope. The empty set is a known witness. The marker alone is very often one. A complete exterior sample carries additional information.

Start with a connected simple graph $G$ on $`n\ge2`$ vertices. Use $s=n+6$ independent clones of each vertex and every cross pair at each old edge. Let $`M_e=|E(G)|s^2`$ and $`t=6+\lceil\log_2 M_e\rceil`$. For each clone edge $uv$, make $t$ clauses
```math
       \neg u\lor\neg v\lor\neg z_{uv,j},\qquad 1\le j\le t,
```
each with a distinct private primary. Order the endpoints by old vertex, and use no padding. This is polynomial size, including the two splits, the physical clauses and the registered repetitions. The clone graph is connected and every private primary attaches to it. The earlier pin method still has a growing cost. Even one old edge gives $s$ disjoint live triples by taking one clone pair per distinct second clone. Also the first exact-one primal graph has a $`K_{s,s}`$ minor. Join each endpoint to its opposite rail and attach each first failure gate's $q$ to the first endpoint. Its third row touches the other endpoint's opposite rail. Contracting a matching of size $s-1$ gives a clique minor on $s+1$ vertices. Thus the [boundary-width comparison](reading-the-guarded-sat-marker-after-both-prism-splits.md) grows with $s$ even on this unate family.

On the marked floor all accepting primary words have equal weight by uniqueness of the lifts and the common logical and exterior factors. Let $S$ be the set of selected clones. Its weight before normalization is
```math
       2^{t(M_e-e(S))},
```
where $e(S)$ is the number of edges inside $S$. For a fixed $uv$, delete $u$ from each $S$ containing both. This is injective within the charged class, and each image has at least $2^t$ times the weight. Hence the probability of any violation is at most $`M_e 2^{-t}\le1/64`$.

Conditional on no violation, all private bits are free. The support $I$ of the nonempty clone groups is independent in $G$ with weight $`(2^s-1)^{|I|}`$. This is the ordinary [vertex cloning identity](https://arxiv.org/pdf/1007.1146#page=7), also used at a [different prism marker](testing-the-both-absent-marker-on-two-routed-prism-colors.md). A single maximum independent set suffices to bound the chance of smaller size by $`2^n/(2^s-1)<1/32`$. The private triples above make the edge constraints soft, which is why the preceding charge is needed.

**Decode a sample.** Undo the signed physical numbering as in the original receiver. In canonical coordinates check the measured pairs. Read each spin by the parity of its thirty free lanes and its gauge. Check floor energy and the calibrated shore. Each twelve-spin local filling gives its unique root tuple, so invert the recorded signs and equality groups to get the selected edge indices. Require the mark. At one occurrence of each recovered primary check whether its zeroth tag selected that occurrence. Recompute the complete lift and check equality with the selected set. The routine is `read_floor_primaries`. A malformed proposal or a wrong sector can be discarded. On this family every clone occurs in the clauses and is identified by its guard position. The graph reduction knows which positions it used for each vertex. No measurement or assistance from the hidden sample history is required.

Since $`W\ge2^{tM_e}`$, the default costs less than $1/64$ in probability. The hot probability is below $1/64$ by the original bound. Thus under a whole-exterior law within $1/4$ in total variation the probability of decoding a maximum independent set is at least
```math
        1-1/64-1/32-2/64-1/4=43/64>2/3 .
```
To decide 3-SAT use one vertex per literal occurrence, clique edges within clauses and conflicts between opposite literals. Meeting the number of clauses with an independent set is equivalent to satisfiability. An extra universal vertex ensures connectivity without changing the independence number of a nonempty graph. Check the output for size and independence, so an adversarial output cannot create a false YES. Trivial empty cases can be decided directly. This proves the BQP implication on the specified exterior task. It gives neither an unconditional lower bound nor a reduction from the full draw to this easier two-name output.

## Checks and scope

Run the [checker](../experiments/check_signed_gate_recovery_for_qhorn_prism_markers.py) from the repository root. The four flags can run separately. Only the verification routines use source truth or source name maps.

* `--logical` checks the mixed cycles of lengths 4, 14 and 31 and the forced-cycle controls. Across 242 formulas with zero to four input names, optional free bits and widths up to six, it checks 1,703 labelled marked lifts, 279 isolated choices and 4,959 prefix tests. Exhaustive charts agree on 239 acceptances and three declines. There are four indistinguishable presentations of three unused inputs.
* `--graphs` checks 560,439 occupancy vectors over all 43 connected labelled graphs on two through four vertices. It checks 1,048,596 individual edge charges. Two small split programs give 2,113 and 89 marked words. At full $`K_2`$ parameters, 16 endpoints and 768 private clauses give 15,408 first rows and 138,672 labels. Setting every endpoint to one forces every private bit to zero and selects 46,224 labels. The large generator evaluates the invariant first default once for all second rows, with equality to the original constructor checked on the small cases. A separate negative 31-cycle with private arguments spends 31 pins against 13.
* `--bundles` starts at predecoded physical bundles, with shuffled signed observations. Both $`\neg x\lor\neg y\lor z`$ and its opposite use 73,948 spins, 233,354 comparisons and tap $(120449,120450)$. The wholly negative triple uses 76,988 spins and 243,074 comparisons. Each yields seven marks and one default. Every selection lifts to an exterior checked against every observation. The reverse decoder recovers each marked word and rejects each default. These are predecoded controls.
* `--physical` uses the [full numbered files](../experiments/packed_numbered_prism_three_cycle_inputs.py) for the three one-input guards $`\neg x\lor\neg x\lor\neg x`$, $`x\land\neg x`$, and $`x\lor x\lor\neg x`$. For each layout the clauses, 1,942,560 frame pins and tap are common. Each observation list contains 68,114 pairs. The 63 final blocks give 21,584 logical spins. The program checks the labelled floor sets against the previous solver, the dyadic estimates with the thermal bound and three exact pair draws per case. These small instances also fit the previous reader. The growing separation above uses the service data of the original double split.

One seeded exterior per case and layout is completed on every pivot and helper. All frame pins, measured comparisons and tapped bits are checked directly. Compare the [separate deterministic repair](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md#packed-original-rows-and-verifier-control) of the same exterior. It preserves the two bits and observations. No repaired word is used to estimate a probability.

| Layout and one-layer signed rows | Marks | Original bill | Repaired bill |
| --- | ---: | ---: | ---: |
| Bare, 79,968,720 | 1 | 9,188,868,849 | 654,085,618 |
| Bare | 0 | 9,164,331,817 | 654,517,608 |
| Bare | 2 | 9,161,955,872 | 654,474,409 |
| Decorated, 105,222,000 | 1 | 9,184,116,821 | 671,537,876 |
| Decorated | 0 | 9,199,322,869 | 669,291,528 |
| Decorated | 2 | 9,192,151,835 | 670,414,702 |

At the original strict cutoff $146857050360/16$, two of six pass directly and six of six after repair. The receiver reads 21,584 spin bundles and the registered strength on either file. The linked [independent check](../experiments/check_both_physical_signs_of_the_guarded_prism_replacement.py) tests the parent temperature correction and repeated signed guards.

A separate finite comparison uses [the free-half receiver](../experiments/reaching_a_late_exhaustive_search_on_the_guarded_prism.py) at `ec7dc41c`. In `mixed` substitute `LatePair(r)` at lengths 14 and 31. Both signs at both lengths fail its certificate. Conversely, for both values of `possible` in its [instances(13, possible)](../experiments/check_a_late_exhaustive_branch_of_the_guarded_prism.py), prefix each row by positive input 14. After the ordinary double split, `QHornPair` declines both. The free-half method keeps all $`2^{13}`$ solutions with that bit set and prices the rest. These tests leave room for different simplifying choices in different components.

[Lean 4.19.0](../lean/GuardedHornProfiles.lean) with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` checks `three_halves` for an arbitrary finite row, `increase` and `charge` for the deletion argument, and `transfer` for the final rational bounds. Run `lake env lean --trust=0 /path/to/pnp/lean/GuardedHornProfiles.lean` in the pinned mathlib project. Each report lists only propositional extensionality, classical choice and quotient soundness. The gate parser, chart, probability reduction and asymptotic costs have mathematical proofs and executable controls.

For the conditional objective, ordinary q-Horn decision is already classical. Recovering these signed clauses identifies exactly where arbitrary SAT can remain in the genuine service image. A uniform procedure drawing the required pair on that unrestricted image would still suffice for SAT in BQP. The present signed solver does not provide it.
