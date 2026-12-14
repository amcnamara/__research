# Measuring a SAT path on one cycle of paired prism contacts

Family 947. December 13 UTC. [Construction](../experiments/one_cycle_of_paired_contacts_with_buffered_prism_flags.py) · [Transition bounds](../lean/PrismSegmentMass.lean) · [Conditional reader](../experiments/counting_prism_rotations_along_the_received_pair_cycle.py) · [Tests](../experiments/check_boundary_weights_in_one_cycle_of_paired_prism_contacts.py)

## Result

Use exactly **one cycle of paired contacts**, with all singleton destinations permuted. For any fixed positive total variation error strictly below half, a uniform polynomial-time quantum sampler for the two untouched names on this promise exists if and only if $`\mathrm{NP}\subseteq\mathrm{BQP}`$. The same holds for the XOR alone. Error half is achieved by independent fair bits. A polynomial-time quantum sampler below half remains missing. Under the external premise $`\mathrm P=\mathrm{BQP}`$ it would imply $`\mathrm P=\mathrm{NP}`$.

The [single cycle of moving triangle contacts](independent-sets-on-one-moving-cycle-of-prism-triangles.md) keeps disjoint triangles as the paired graph. Here the paired graph itself is one cycle. The permutation on the singleton destinations may have several cycles. All Latin colors move. The input is the [calibrated numbered file, frame pins, disjoint measured pairs and two other names](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md). Its generation is independent of whether a witness exists. A general upstream SAT translator is outside the promise.

## A short segment cannot freeze the ends

Grant the [pair-contact equations](reading-the-sat-marker-on-disjoint-triangles-of-paired-prism-contacts.md#exact-model-after-the-signed-read). Index the $d$ left cells cyclically by flags and the right cells by gaps. Write $j$ for the gap with flags $j-1,j$. A selected flag $i$ uses both tied contacts. The singleton target permutation is $`\sigma`$ with $`\sigma(i)\ne i,i+1`$ modulo $d$, ensuring three distinct neighbors. Set
```math
 y_j=x_{j-1}+x_j,\qquad y_j\le1,\qquad x_i\le y_{\sigma(i)}.
```
An inactive cell supplies its singleton exactly when its target is uncovered, and is silent otherwise. Thus each legal Boolean word $x$ determines one labelled selection of the same weight. The default is $x=0$. Marking the paired rotation at flag zero reads $`x_0`$. Negating the singleton rotation there reads $`y_{\sigma(0)}`$. These two signs can give different probabilities.

On $m$ consecutive flags assign the $m$ gaps from the left seam through the last internal gap to this segment. Take one outside source and one outside destination. Enumerate the two adjacent external flags, the source bit, the coverage at the external destination and both internal end flags. For $m=4,5$ the 20 and 115 admissible wirings have respectively 433 and 2629 nonzero entries, counting hidden end settings separately. Even with both adjacent flags zero, no such table forces both ends off for all incoming and outgoing conditions. More generally alternating flags with compatible outside neighbors cover **every** destination in the segment. For any length both phases survive if the external destination is covered. In particular every even ring has two nonempty alternating solutions for every legal permutation.

## A repeatable conditional weight

Instead let a block own all four of its requests. Denote the preceding bit by $l$ and the four successive flags by $a,b,c,d'$. Read toward the outside of an arm. The requests, in order, point to the gaps
```math
 (c,d'),\qquad(l,a),\qquad(a,b),\qquad(b,c).
```
For $l=0$ the words are $0000,1010$. For $l=1$ they are $0000,0100,0101$. The final bit is the input to the next block. The conflict with the first real flag beyond the arm will be checked separately. For $`k\ge1`$ blocks let $q=2^k$. The transition counts, with row $l$ and column terminal bit, are
```math
 T=\begin{pmatrix}2&0\\2&1\end{pmatrix},
 \qquad T^k=\begin{pmatrix}q&0\\2q-2&1\end{pmatrix}.
```
This follows by multiplication. A terminal one costs a full factor of at least $q$ compared with the smaller zero-terminal entry. The two nonzero counts in column zero must both be retained.

**Placement.** Grant the real first-true route in [the triangle construction](reading-the-sat-marker-on-disjoint-triangles-of-paired-prism-contacts.md#one-real-path-per-assignment), before adding its triangular dummy groups. This uses the variable and clause path idea of [Kováč, Theorem 1 and Figure 2](https://arxiv.org/pdf/1111.3996#page=4). The entrance and exit exclusions, first-true tests, inactive path argument and actual slot census are needed here. The [independent rotation check](the-same-prism-marker-with-different-activation-weights.md) confirms the specific earlier placement and shows why preserving the list of real choices alone is insufficient.

Put the $r$ real flags into $g$ groups consisting of singletons or disjoint forbidden pairs. Write each pair consecutively in the ring. Between each pair of successive groups insert a new central flag flanked by two arms of length $4k$, both directed **away** from the center. This adds $8k+1$ flags per group. Give each block the four local requests above, reflecting the order for a left-pointing arm. Their targets use both gaps immediately adjacent to the center and every internal arm gap. Both gaps at the real ends are free.

A real singleton has two available gap targets, one on each side. A forbidden pair has one joint gap and one unary gap on each side. Assign the real requests to those targets, using different targets for distinct predecessors. This fits because a real singleton receives at most two individual requests, and a pair receives at most one joint request and at most one individual request per member. Every real request in the compiler goes to a different group. The $r+g$ available gaps leave exactly $g$ gaps unassigned. Assign them in order to the $g$ central flags, one per center. No center requests its own incident gap. This specifies a legal permutation. Every left and right cell has degree three, and the paired cycle alone ensures connectivity.

## Exact mass and all remaining configurations

Call an extension **clean** when all $2g$ arm terminals are zero. A clean real assignment is legal precisely when it satisfies the original route. The unary targets at a real group see a zero next to the requested flag. A joint gap already has both real candidates. The center assigned to a remaining target is free exactly when that target is covered, otherwise forced zero. At a forced zero the arms contribute $q^2$. At a free center they contribute $q^2+(2q-2)^2$. After fixing these center bits and zero terminals, the internal arm choices are independent. Nothing about independence of unconditioned terminal events is used.

For a three-literal CNF on $`n\ge1`$ variables with $m$ clauses and $`p\ge1`$ padding flags, the earlier route has
```math
 r=p+5n+43m,\qquad g=p+3n+29m,\qquad P=p+2n+15m.
```
The only real choices are the empty choice and one complete path per satisfying assignment. A nonempty path has $s=p+3n+17m$ selected flags. These cover $2s$ gaps. Exactly $s+n+2m$ are assigned to real requests, counting both possible predecessors of every active merge. Each active fork contributes exactly one covered entrance target. Therefore $P=2s-(s+n+2m)$ centers are free, regardless of the number of true literals in any clause. The count uses *all* real requests, including requests from inactive flags.

Place the first padding flag at zero. On clean extensions the two signs agree, since both tests are off for the empty path and both are on for every nonempty path. Put
```math
 B_0=q^{2g},\qquad A=1+4(1-1/q)^2,\qquad S=\#\mathrm{SAT}(F).
```
In either sign the two clean masses, before the common physical multiplicity, are exactly
```math
 B_0,\qquad B_0 A^P S.
```
All factors are integers after multiplication by $`B_0`$, and $`2\le A<5`$. In particular every satisfying assignment has the same clean mass. By choosing a center bit with probabilities proportional to its two counts and then unranking each arm, these extensions can be sampled uniformly for a supplied real word.

**Total leakage.** Assign arbitrary bits to all real flags, centers and arm terminals. There are at most $`2^{r+3g}`$ settings. In any setting with a terminal one its arm contributes at most one internal word. Every other arm contributes at most $2q$. Even a setting with multiple terminal ones is charged once by this bound. Ignoring any inconsistent inter-arm conditions can only increase the sum. Thus all other labelled selections together have count $E$ bounded by
```math
 E\le 2^{r+3g}(2q)^{2g-1},\qquad E/B_0\le 2^{r+5g-k}.
```
Choose $k=r+5g+h$ with $`h\ge2`$. A single exact count for XOR one at the floor, divided by its physical multiplier and $`B_0 A^P`$, rounds to $S$. The possible additive excess in this quotient is at most $`2^{-h}/A^P`$. Leakage could invalidate a test for **zero** marked count on a negative formula. The normalization makes that test unnecessary.

## The physical promise and the fixed-error comparison

The marked row is placed first in its service class with its true default first, paired rotation second, silent rotation third. Keep numerical addresses in the other rows and put the default first throughout. Apply the [ordered three-class split](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md) and the frame in the [physical transfer](reading-the-sat-marker-on-disjoint-triangles-of-paired-prism-contacts.md#from-a-flag-to-the-two-physical-names). The sign choice uses the second label directly or complements the first. At fixed dimensions the frame, signed clauses and two queried names for a given sign can stay fixed across the singleton routings. Only the comparison data need encode that routing.

There are $d=r+(8k+1)g$ flags, $2d$ Latin cells, $18d$ labels, $V=162d$ split variables and $L=2+4V$ whole-bundle links. The paired cycle makes the simple bipartite cubic contact graph connected. With $U$ spare old edges and $N=38(3+3V+U)/3$ free bundles, each labelled solution has exactly
```math
 2^V 3^{U+3}\,2^{29(N-L)-14}
```
floor lifts in the measured physical exterior. The first factor counts logical completions. The second counts the named lanes. Both signs and all leakage configurations have this same factor. Complementation keeps both names individually fair even conditional on their XOR. The full original file has $N(3+7(2N+31)/2)$ pivots. For fixed precision $d=O((p+n+m)^2)$ and the emitted file is polynomial. Indexed arm choices, the displayed counts and the normalization have polynomial bit length.

Grant the original off-floor bound
```math
 \rho=2^N(524643/134217728)^{2N+31}.
```
The actual marker probability differs from $A^P S/(1+A^P S)$ by at most $`2^{-h}+\rho`$, by discarding two groups of nonnegative mass. For a claimed error $`1/2-\epsilon`$ choose positive integer padding and slack so that $`2^{-p}+2^{-h}+\rho<\epsilon/2`$. Satisfiable instances give an output above $`1/2+\epsilon/2`$ and unsatisfiable ones below $`1/2-\epsilon/2`$ after the claimed sampling error. Repetition decides 3-SAT. This reduction supplies the frame and checks and charges sampling conditioned on them. It assumes no free postselection. Conversely the [integer witness count](reading-the-sat-marker-on-disjoint-triangles-of-paired-prism-contacts.md#from-a-flag-to-the-two-physical-names) at the actual positive temperature and [randomized approximate counting](https://doi.org/10.1137/0214060) with amplified NP queries supply any fixed positive precision under $`\mathrm{NP}\subseteq\mathrm{BQP}`$. One fair bit besides the XOR restores the joint two-name law.

## Reading counts on arbitrary pointer placements

The [integer reader](../experiments/counting_prism_rotations_along_the_received_pair_cycle.py) takes the recovered labelled triples and one label index. Use the earlier [one-shore identification](fixed-pairs-on-one-shore-of-the-measured-prism.md) to translate the label on either shore to a condition on one left cell. That condition is one of pairing, singleton and silence. Recover the cycle from the two tied neighbors of each right cell. Start at the marked left cell and choose the smaller indexed neighbor first.

Visit the flags in this order. Each factor has the three arguments $`x_i,x_{\sigma(i)-1},x_{\sigma(i)}`$. At its last position test both inequalities. Read the distinguished factor into a marker bit. Forget flags after their last test. Keep one integer count for each assignment of the still required flags and the marker, summing over both choices of the next bit. At each cut this counts exactly the extensions of the processed prefix satisfying its finished factors. Retain the two kinds of predecessor, their sizes and new bits for unranking. At completion the two root masses are exact and the choice of a uniform rank in a nonempty sector gives a uniform labelled selection.

The largest number $w$ of flags kept after a cut gives at most $`2^{w+1}`$ rows. The marker is either unset throughout a layer or set throughout it. Counts have at most $d+1$ bits. The work, including backtrace, is $2^w$ times a polynomial in $d$, with no promise that $w$ stays small. The implementation also accepts a row cap and declines at its first overflow. The [older three-address join](joining-shared-color-parities-at-both-values-of-the-prism-marker.md) can also sum bounded separators. The specialization here reads its own order, tracks one Boolean value per live flag and never needs to recognize padding blocks or the original formula. Supply its counts and uniform selection to the [original receiver](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md). This preserves the true inversion, common completion factors and exact positive-temperature correction including restarts. The thermal routine uses random bits and has polynomial expected work when the table has polynomial size in this calibrated cold regime. A fixed time bound with arbitrarily small additional error follows by truncating the expected-time step.

### A single transposition at a common default

Take $d=2j+1$ for $`j\ge3`$ and $`\sigma(i)=i+2`$ cyclically. A selected $i$ forces $i+2$ by excluding its neighbor $i+1$. Hence only the empty choice survives. Transpose just the two images at $0,d-3$. Now choosing zero forces $d-2$. The ordinary odd chain from 1 reaches zero, so 1 is impossible. The last flag $d-1$ forces 1 and is impossible as well. Any selected even flag from 2 through $d-3$ forces $d-3$, which in turn must use 2. This gives all those even flags, excludes $d-2$ and hence excludes zero and every odd choice. In the remaining nonempty case $0$ and a nonempty suffix of the odd list from 3 through $d-2$ are selected. Each suffix works. There are $j-1$ of them. The mass in physical XOR order for either sign is exactly $`2:j-1`$ up to the common factor. The floor probability therefore approaches one after a single transposition, from zero before it. This example is computable directly. It demonstrates sensitivity to the permutation alone.

## Checks and controls

The [conditional census](../experiments/check_boundary_weights_in_one_cycle_of_paired_prism_contacts.py) runs on shuffled triples with all three alphabets renamed. No variable positions, arm lengths, start of the permutation, default or solver from the construction are supplied. The checks compare all ranks with an independent binary walk at 9 and 21 flags. The direct transposition at 513 flags gives $`2:255`$ in XOR order, width five and a peak of twelve rows.

**A nonzero leakage check.** Take a singleton $a$ which requires one of a forbidden pair $b,c$. Each of $b,c$ requires $a$. Use two groups, pairing the two spare targets with the centers in reverse numerical order. This is the program `toy`. The clean real choices are the empty set and $`\{a,b\},\{a,c\}`$. With $k=1$ there are 21 flags and their respective clean counts are $16,32,32$. Exactly 53 more configurations occur. This gives 133 distinct labelled choices in total. The two measured odds in XOR order are $`37:96`$ and $`25:108`$. The 12 silent cases on $a$ account for the difference. This would be missed by treating both marker placements as exact complements.

For a second program, make $b$ require $c$ and $c$ require $b$. This is impossible when either is active in the clean sector, since they conflict. Reassign the two spare targets to the centers. Only four singleton images change. The following are actual probabilities at the floor computed by summing all assignments to the terminals, with the requested measurement inversion included.

| Blocks per arm | First direct | First inverted | Second direct | Second inverted |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 0.721805 | 0.812030 | 0.344086 | 0.473118 |
| 8 | 0.909199 | 0.909210 | 0.070753 | 0.070781 |
| 18 | 0.909091 | 0.909091 | 0.00007629 | 0.00007629 |

At $k=64$ the exact count used 1029 flags and at most 38 rows for these orders. The previous [three-address join](../experiments/check_all_three_addresses_on_the_fixed_pair_prism_guard.py) also solves the first direct program, with 12 peak rows and 43881 intercell candidate pairs. At $k=8$ the earlier [implication search](../experiments/reading_triangle_choices_at_a_numbered_prism_marker.py) exceeded its 2000-branch limit. This example identifies a problem with explicit search. It does not give an obstruction to the general join.

**Formula size.** At one block per arm, clean-path tests of the unit repeated literal, its contradictory pair, a three-variable disjunction and two linked clauses have respectively 1, 0, 7 and 2 satisfying assignments. The endpoints of each such assignment's clean index range were checked. The direct cyclic reader on the one-clause example reached 10368 rows at cut index 44 with width 15, exceeding the test budget of 10000. This is a limit of that order and test. At $n=m=p=1$ with $h=5$, the actual scaled formula compiler used $k=219$ and $d=57898$ flags. The two extremal indices for the satisfying path both give valid marked selections. The analytic leakage price is at most $1/32$ relative to the clean unmarked count. This larger test uses labelled selections. Its full signed stream and all leakage configurations were not enumerated.

**Named and verifier controls.** In each test compare with the unchanged cyclic shift by two at identical size. At nine flags the change is the transposition, at 21 flags it is the first two-group program at $k=1$. The [decoded-frame run](../experiments/check_named_lifts_from_one_cycle_of_prism_pairs.py), `d2dba13c`, reads every shuffled measurement and uses the computed assignments in the actual signed receiver. Both queried sectors where present and the fresh thermal returns gave 20 full exterior words over the two comparisons and signs. Every measurement and returned XOR was checked at the actual names. Every realized word was at the floor. The analytic allowance above the floor was below $`2^{-2000}`$. The thermal check cross-multiplies integers to avoid reducing two unrelated large rational endpoints. The decoded bundle frame, including the numbering and all comparisons, is given at this stage.

Separately the [physical word check](../experiments/check_two_original_markers_on_one_paired_prism_cycle.py) supplies explicit selected labels and checks their named lifts. The number of changed disjoint pairs is 240 of 175034 and 1800 of 408314 respectively, leaving 4993200 or 11641680 pinned names fixed. The two formats use independent signed frames. Within one format and size the comparison has identical original clauses on each side, a common default for all four measurement lists, and the same tap before and after the edit for each sign. Each sign below includes a random and aligned lift of the first selected active route and a random lift of the second. This is a verifier comparison on specific supplied routes.

| Flags | Format | Clauses | Common default | Direct | Inverted |
| ---: | --- | ---: | ---: | --- | --- |
| 9 | Bare | 205553400 | 561139 | 1018282, 520967, 1017096 | 1018765, 520964, 1016900 |
| 9 | Decorated | 270465000 | 559121 | 1017220, 518921, 1016556 | 1016250, 518927, 1016140 |
| 21 | Bare | 479249160 | 1306476 | 2368757, 1211528, 2371510 | 2371538, 1211530, 2368886 |
| 21 | Decorated | 630591000 | 1304891 | 2369754, 1211136, 2367498 | 2368071, 1211142, 2369602 |

The one-repeat thresholds are $16227900/16$ and $37835460/16$. Across 11101009920 original clause evaluations the defaults and aligned examples pass, while each listed random lift fails. The registered scores use grouped copies and compare to $969857946900/16$ or $5271210093420/16$ with the same pass pattern. For example, at 21 flags the bare direct costs become $329771788457,30356143142,330484085912$. The aligned return changes the conditional distribution. Native passage and the measured sampling law are separate tests.

## Reproduction and proof status

[PrismSegmentMass](../lean/PrismSegmentMass.lean) builds on Lean 4.19.0 with `lean -t0 -DwarningAsError=true lean/PrismSegmentMass.lean`. The clean archive of `2804e968` includes `42219844`. The local table `transfer` needs no axioms. The exact chain powers `chains` and the exponent inequality `leak` use `propext` and `Quot.sound`. The two-arm bound `tipPrice` also uses `Classical.choice`. The interpretation of arm boundaries, global slot accounting, complexity transfer and graph arguments are outside Lean. The earlier statement about assignment counts is used at its original first-true placement only.

Run the tests with Python 3, NumPy and NetworkX. The physical checker requires arguments `9 0`, `9 1`, `21 0` and `21 1` in separate runs. Its one-repeat row hashes and whole-word hashes matched in the clean archive. The cycle reader and boundary checks are at `c18f16f8`.

The remaining distinction concerns the order of singleton destinations relative to a traversal of the paired cycle. No claim here gives a single cycle in both orders.
