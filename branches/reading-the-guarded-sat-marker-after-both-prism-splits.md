# Reading the guarded SAT marker after both prism splits

[Recovering the signed gate order](recovering-the-signed-cnf-of-a-guarded-prism-from-its-numbered-rows.md) supplies the missing projection on cyclic ternaries and arbitrary q-Horn guards. In particular one can preserve the free inputs and generate the pair by first replacement after the private-slack pin budget is exceeded.

December 13 UTC. Family 947. [Receiver](../experiments/reading_the_guarded_split_twice_at_the_numbered_prism_marker.py) · [Numbered and logical checks](../experiments/check_the_guarded_split_twice_at_the_numbered_prism_marker.py) · [Lean](../lean/GuardedPrismReplacement.lean)

**Result.** On the original [guarded three-cycle compiler](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md), the two previously published rotation tests both decline every genuine guard in every service-class order. Nevertheless the received clauses, frame, unordered measured pairs with outcomes and two output addresses suffice to draw the exact two-name law in classical expected polynomial time for every CNF of clause width at most two. The same holds with logarithmic *total* excess clause width over two. A fixed polynomial time option gives strict joint total variation error below $1/4$. There is no input describing the gate sequence, the CNF variables, the number of satisfying assignments or a witness. The algorithm works with the original two splits and the original higher-energy mass.

Once given the original binary clauses one could already use an implication graph. The missing operations here are acquiring usable equations, preserving the marked witness multiplicity and drawing the pair without counting it. Uniform sampling of the whole marked word and arbitrary CNF remain separate.

## Read the first permutation on the same input

Start with the [signed unordered receiver](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md). Use the recovered numbering of the three services $A,B,C$, their individual edge indices, the marked edge and its inversion bit $i$. We use the promised layout including the calibration and the physical frame. We require no ordering of either clauses or measurements. The receiver supplies the row numbers within a service by following the physical prism.

There are $k$ first-stage blocks and $m=9k$ final blocks. For $`0\le r\lt k`$, write $b=3r+j$, $`0\le j<3`$. Within a block write $`b+_3 t=3r+((j+t)\bmod3)`$. Let $p$ denote the first successor permutation on $3k$ slots. It has no within-block arrow and preserves the set of zeroth slots. The [actual two splits](../experiments/linear_positive_triples_on_a_programmable_prism.py) give the following labelled edge table.

| Tag | $A$ | $B$ | $C$ |
| --- | --- | --- | --- |
| $x$ | $3r$ | $b$ | $`p^{-1}(b)`$ |
| $u$ | $3r+1$ | $b$ | $`b+_3 1`$ |
| $v$ | $3r+2$ | $b$ | $`b+_3 2`$ |

Indeed the third service at slot $s$ contains the $x$ at $p(s)$, the $u$ one slot back and the $v$ one ahead. Sorting by the default within the second split leaves these three row labels unchanged. Every $A,B$ edge thus has a known tag. Read $p(C)=B$ at each $x$. Check every entry and the permutation conditions. Index the cycles by their least slots. Replace each first-stage slot by its cycle name, retaining repeated positions even within one row. This recovers exact-one equations $E$ among these names. The marker is the $x$ in slot $1-i$ of row zero, so the physical XOR is its membership plus $i$ modulo two.

In a full matching the three tags of a row occupy a permutation of columns. If $x$ chooses $j$, the unique way to avoid a double local color places $u,v$ at $j+1,j+2$ modulo three. The vacant local color is then $j$. It must receive the exported choice from $p(3r+j)$. Thus the choice propagates around its entire cycle. Conversely every solution of the recovered equations has exactly this labelled lift. Each local step is checked by $`\mathrm{GuardedPrism.tags}`$. Rows with identical equations still have their own labelled lifts, all forced. The inverse stores their slots even where solving the equations only needs one representative.

## All projections of this compiler

Grant the [reciprocal rotation test](rotation-covers-for-prism-matchings-with-reciprocal-color-exchanges.md) and the [one- or two-route test](joining-shared-color-parities-at-both-values-of-the-prism-marker.md#acquiring-the-equality-circuits-and-their-weights). Both need a union of complete three-by-three components on the designated endpoints. Reversing those endpoints preserves the following tests.

* On $AB$ each row is one such component. Each $C$ occurs twice locally and once outside. Its two local entries omit exactly the corner at tag $x$ and column $C$, in local coordinates. The exported entry is the corner in column $p(C)$. The exchange test therefore requires $p^2=1$. With reciprocity all three missing positions lie in the same tag row, one per rotation, so there are zero exceptional cells. The remaining check is bipartiteness of the graph of paired positions between cells. No color is private.
* On $AC$, tags $u,v$ connect all three local $`C`$'s. To complete a three-by-three component, the three missing neighbors there must be one $A$ vertex. This happens for all components exactly when $p$ takes each block of slots to a whole block. In that case each $B$ is twice local and once outside. Index each missing position by its local $C$ coordinate. The hole of color $B=b$ is at $C=b$, while its unique outside entry is at $`C=p^{-1}(b)`$. Reciprocity again requires $p^2=1$, again with three missing positions in one tag row. If reciprocal, the resulting graph just pairs whole blocks with three parallel edges. Here too no color is private.
* On $BC$ the local tags $u,v$ already form a six-cycle within each block. Each $x$ connects two different blocks. No component is a single three-by-three cell.

The [positive conversion](../experiments/three_positive_uses_for_a_guarded_prism_marker.py) always duplicates the constant equation $`E(z,z,\bar z)`$. A single cycle of $p$ therefore has at least four occurrences of $z$ on **every** genuine guard. Reciprocity fails before any exception budget is tested. The two-route test needs at least one private color per cell and also fails. The [separately folded controls](../experiments/check_three_positive_uses_at_two_unobserved_sat_names.py) show the distinction. Duplicating $E(a,x,s)$ gives three two-cycles and passes the reciprocal test in four orders. Duplicating $E(a,s,s)$ gives a two-cycle and a four-cycle and fails in all six. The actual marker in these controls has $i=1$.

### Rank and the profile tests

For each projection the degree-three bipartite graph decomposes into perfect matchings by repeated use of the degree condition in Hall's theorem. Thus all its edges survive the allowed-edge filter. The [color rank](independent-color-parities-in-a-received-three-shore-sat-matching.md) for a projection with $c$ connected components is
```math
 2k+c-d\ \ge\ k+1 .
```
Here $d$ is the number of classes of first blocks after identifying, for each block, all blocks that send a slot into it under $p$.

Indeed in a binary dependence of the three incidence matrices let $f$ be the coefficients on $C$. Subtracting the $u,v$ equations for each $B$ gives the same sum $`f_{b+_3 1}+f_{b+_3 2}`$ across a block. Its sum over that block is zero, so $f$ is constant on each block. The coefficients on $B$ must then be constant per block too. The $x$ equations require exactly the extra identifications defining $d$. Conversely choosing these $d$ bits and the $k$ free $B$ bits determines the $A$ coefficients uniquely. Thus full rank is $8k-d$ and pair rank is $6k-c$ by the component constants. The default guarantees consistency of the all-one right side.

In a single $AB$ component the three rotations give distinct third-shore parity supports of size three, each with its own exported color. The other three permutations repeat a local color twice, leaving just that exported singleton. The [full-weight filter](checking-signed-cofactors-and-missing-matching-profiles.md) keeps three points. Neither three nor six is the size of a binary affine space. This is a comparison for the displayed components. The argument does not preclude other simplifications of the chart.

## Recovering an enumeration with polynomial delay

Pin the output XOR. In the positive cycle equations propagate every forced value by the remaining sum. A repeated live name in one exact-one row is forced to zero. Collapse duplicate equations, retaining the same free-name set. The receiver checks that the zero branch propagates completely to the known default. On the one branch it accepts a contradiction as an empty list. Otherwise proceed as follows.

1. For each remaining ternary with a name used nowhere else in the remaining system, select one such name as private. Delete it and replace that row by a NAND of its other two entries. The private bit is uniquely one exactly when both are zero.
2. Greedily hit the other ternaries by names, choosing one meeting the most still unhit rows. Stop and decline beyond the pin budget. Branch over all values at those names. Apply their values to every remaining condition, including the NANDs. A binary exact-one gives both an ordinary positive pair and its negative pair. Units and contradictions are handled directly.
3. In each disjoint branch enumerate all models of the remaining binary CNF. Restore the pinned and private names. Lift the resulting solution to labelled edges.

For the last enumeration use [Aspvall, Plass and Tarjan's implication graph](https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math268_2007WS/2SAT.pdf#page=2). Test the component contradiction once per branch. Try both signs at each undecided name, closing the truth set under forward implication. Every consistent closed set extends. Indeed, among the unassigned components choose a sink, make it true and its opposite false, and continue. No edge points from an unassigned component to one already false, by the contrapositive edge and closure. A component and its opposite are distinct by the initial test. Include unconstrained names as free decisions. Thus every surviving child contains a solution and distinct leaves differ on a retained name. Binary depth-first search with this test has polynomial delay including first output and exhaustion. With a logarithmic budget there are only polynomially many starting branches, empty ones included. All arithmetic indices and one retained search path use polynomial space.

### What the guard guarantees

The following scope proof uses the [original signed gates](../experiments/two_unmeasured_sat_names_in_a_parsimonious_prism.py). They are unnecessary as input. After $z=0$, the complementary rail rows are binary and transfer every pin both ways. A nonsimplified conjunction with inputs $a,b$ creates new $p',q',r',o$ and
```math
 E(p',q',a),\qquad E(r',o,\neg a),\qquad E(q',o,\neg b).
```
Its unique values are $`(\neg a\land\neg b,\neg a\land b,a\land\neg b,a\land b)`$ in that order, by $`\mathrm{GuardedPrism.gate}`$. Both $p'$ and $r'$ occur privately after deduplication. With both inputs fixed, exact-one propagation alone fixes every output and helper. For instance $a=0$ kills $r',o$, and $a=1$ kills $p',q'$. Pinning $o=1$ forces both inputs true, with all helpers zero.

At marker zero the input and padding guards set their bits and slacks to zero. Forward propagation through every conjunction and the final row therefore fixes the whole word. At marker one the final row forces the accumulated value true. For an outer conjunction this forces its inputs true recursively, hence every clause failure false. Simplifying constants, identical inputs or opposites preserves that conclusion or gives an immediate contradiction. In particular a duplicated true requirement is still imposed once. With the initial true constant and no clauses the marked case is allowed.

In a failure conjunction of width $w$ at most $w-1$ gates are emitted when $`w\ge1`$. If $`w\ge2`$ and all $w-1$ are emitted, the last one's output is forced to zero. The third row of that gate is therefore at most binary. If fewer gates are emitted there are at most $w-2$ of them. All other gates in this failure chain contribute at most one unpinned nonprivate ternary each, since their first two rows use private helpers. The empty clause makes the marked branch impossible. Input, padding and final rows already have a marker pin. This proves the bound
```math
 \#\{\text{remaining nonprivate ternaries}\}\le
 \sum_{C}\max(0,|C|-2).
```
The greedy hitting cost is no larger. The default budget is the binary length of the received edge count. Increase it to any fixed multiple for the corresponding logarithmic promise. The operational test only needs the actual hitting cost. Padding by copies of the same constant row has no effect. All steps preserve each distinct solution exactly once, including distinct free padding bits.

## Draw the pair before knowing the count

Let $W$ count the marked solutions. It equals $`2^h\#\mathrm{SAT}(F)`$ for a genuine guard with $h$ free padding bits. The floor ratio in *physical XOR order* is $`1:W`$ after correcting the inversion bit. Write $n$ for the number of recovered cycle names, so $`1+W\le2^n`$.

**Stop at the first replacement.** Start a one-item reservoir with the default. On arrival $`j\ge1`$ from the marked enumeration, return one immediately with probability $1/(j+1)$. If the list is exhausted return zero. The per-arrival probability is [Waterman's Algorithm R in Vitter, section 2](https://www.cs.emory.edu/~cheung/Courses/584/Syllabus/papers/RandomSampling/1985-Vitter-Random-sampling-with-reservior.pdf#page=3). Here the first replacement decides the output because every subsequent arrival has that same mark. Survival through $j$ arrivals has probability $1/(j+1)$ by telescoping. Thus the floor coin has mean $W/(1+W)$ and the expected number of arrivals examined is
```math
 \sum_{j=1}^{W}\frac1j\ \le\ 1+n .
```
Group terms after the first in successive doubling blocks. There is at most one extra exhaustion test. Individual integer coins take expected polynomial bit cost by rejection from a power of two. Even the last index needs only $O(n)$ bits. The actual word at the first replacement would favor early arrivals. Only the output bit has the claimed law.

The earlier [rare enumeration of pinned sectors](conditioning-an-always-negative-sat-ring.md) also uses a reservoir. It completes the list on a rare draw and relies on a small active probability for exactness. Here the marked probability can approach one. The single opposing default and polynomial delay until the next distinct mark allow the early stop.

**Heat correction without a count.** Use the [received lift and its temperature bound](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md#original-mass-and-sampling). With $V=9m$ sources, $U$ spare edges, $N$ logical spins and $T=2+4V$ whole links, the logical floor multiplicity is $`D=2^V3^{U+3}`$ per solution. Every compatible logical atom has the same $`L=2^{29(N-T)-14}`$ named lifts. At $R=2N+31$ and $q=(524643/134217728)^R$, define
```math
 B=2^{N-T}q,\qquad
 h_b=\sum_{\substack{w\ \mathrm{compatible}\\ \mathrm{XOR}(w)=b,\ d(w)>0}} q^{d(w)} .
```
Here $d(w)$ is the integral logical energy above the floor. Factor out the floor weight and $L$. Then $`h_0+h_1\le B\lt D`$. Choose arms with weights $D,B$.

* On the first arm return the floor coin.
* On the second, require a fresh floor coin to be zero. Draw a uniformly random compatible logical word. Require $`d>0`$, then accept with probability $`q^{d-1}`$ and return its physical XOR using the measured offset.
* On any failed requirement restart independently. On success choose the first output bit fairly and return its partner at the accepted XOR.

The per-try mass for $b$ is
```math
 \frac{D z_b+h_b}{(D+B)(1+W)},\qquad (z_0,z_1)=(1,W).
```
The fresh zero supplies precisely the missing denominator. Normalization yields the original probability, and complementing both output bits is an involution preserving every weight and observation. Thus the pair is exact. Fewer than two tries suffice in expectation. Compatible uniform generation uses the disjoint links. The gap is at most linear in the number of bounded-size logical factors, so all powers here have polynomial bit length. This proves expected polynomial work, with no bound of that size on every random tape.

**Fixed polynomial time at quarter accuracy.** Test for a first marked solution. With none, use XOR zero. Otherwise draw one with dyadic probability $`3/4-2^{-n-1}`$, the midpoint of $`[1/2,1-2^{-n}]`$. Include an independent fair first bit as above. The floor error in the second case is at most $`1/4-2^{-n-1}`$. The total thermal change is at most $`2^Nq<2^{-n-2}`$ since $`n\le N`$ and $`q<2^{-7R}`$. Joint total variation is the absolute XOR error by the common fair orientation. This proves strict passage of the probability criterion, even at zero padding. The construction does not require producing an extension of the sampled pair.

## Growing and adverse controls

The [shared-color edge join](joining-shared-color-parities-at-both-values-of-the-prism-marker.md) also gives exact odds whenever its tables are affordable. Here is a width comparison on the actual guard before simplifying its gates. On $`s\ge4`$ inputs take all clauses $`x_a\lor x_b`$ for $`a\lt b`$. Repeat the first three for the first signing. For the second append the three all-negative pairs on the first three sites instead. Pad to common first-block size. In the first case at most one input may be false, giving $s+1$ marks without padding bits. In the second case the first three inputs must also have at most one true, giving zero. Both pass the enumeration test. The counts on this example also follow immediately from its clause pattern once given that pattern.

Every binary edge join with at most $b$ boundary labels per part satisfies $`s\le3\max(4,2b)`$ on these inputs. To see it, take the incidence graph of the received triples, with one vertex per labelled edge and one per service label. At each leaf put the triple and its three service vertices. At an internal join put the union of the two child boundaries. The bags containing any service label form its connecting subtree, and all incidence edges are covered. Assign the triple vertices to their $AB$ block and service vertices to their local block. Each block is connected by its $u,v$ entries and the local ends of $x$. An exported $x$ connects consecutive occurrences on a cycle of $p$. Replace every bag vertex by the three cycle names of its assigned block. Occurrences of each name now form a connected subtree since consecutive blocks touch and all vertices of each block have connected union of bags. These bags cover every pair of names in a recovered exact-one row.

The resulting primal graph contains a clique minor of order $s$. Join each input to its complement by its rail row. For each original positive pair the fresh $q'$ of its failure gate shares a row with the first input's negative rail and a row with the second input. Assign $q'$ to the first input branch. These disjoint connected branches touch pairwise. Their bag subtrees therefore have a common bag. For example root the tree and use the deepest of the nearest-to-root points of these subtrees. Every other subtree contains that point by intersection and connectivity. Each expanded bag has size at most $`3\max(4,2b)`$, as required. This comparison bounds boundary width, without assuming exponentially many nonzero states or excluding better algorithms on the reduced equations.

At $s=9$, both signs give 455 first blocks. The actual three color ranks are 1199, 910 and 745 against the receiver cap 22. All 455 displayed components have the six profiles just described. The new marked enumeration returns ten versus zero. For a sparse comparison take the directed cycle of implications on $s$ variables. Its only marked inputs are all zero and all one. Append $`x_1\lor x_2`$ and $`\neg x_1\lor\neg x_2`$ to eliminate both. At $s=31$ the two cases have 434 and 456 first rows and respectively 218 and 228 cycles of length above two. No branching pin is needed. On 30 inputs with no clauses the first eight marked words are distinct without completing the exponential list.

**Limit of this elimination order.** In the connected all-positive cyclic triples $`x_j\lor x_{j+1}\lor x_{j+2}`$, the first failure gate uses the two negative inputs. Its output remains free at this propagation stage. The row with $q'$, that output and the positive middle input still has three live names. The first two also occur in other gate rows and the third occurs outside. The last failure output is zero, which imposes a NAND with the third literal's failure bit but does not fix either operand. Thus the middle rows survive with disjoint supports across the cycle. They require $s$ pins by this rule, even though setting every input to one works. The checker at $s=31$ declines with budget 13. Finding a better projection through the gates is a separate test.

## Checks and reproduction

Call `GuardedPair(rec)` on the [numbered receiver](../experiments/receiving_colored_prism_joins_from_numbered_measurements.py). Use `.draw(rng)` for the exact pair, `.short_coin()` for the dyadic control and `.selected()` for a deterministic stream of marked selections. The default is available separately through the recovered cycle set. The [checker](../experiments/check_the_guarded_split_twice_at_the_numbered_prism_marker.py) runs all four groups with no arguments.

* `--edge-cases` checks nine guards without inputs and forces the thermal arm through acceptance on six compatible logical words using the predecoded 6,232- and 21,584-bundle controls. The tapped spin can flip even on an empty marked floor. The resulting gaps are one or three. Both XOR values agree with direct named lifts at both inversion signs. These tapes test individual paths of positive probability.
* `--fast` checks 1,600 general residual systems against 7,829 completions, both orientations in all 76 leaves of a four-atom thermal trial through acceptance or restart, 257 survival lengths, two folded controls and three genuine controls from predecoded bundles. The folded cases also agree with the actual shared-color table in membership order, $(2,1)$ and $(0,1)$. The signed binary row gives $(1,3)$ at 46,208 bundles. This group includes the growing comparisons above.
* `--guards` checks 926 ordered formulas with zero through two rows, each of width zero through two on two names with signs and repetitions, at zero and one padding bit counted together. Another 360 seeded formulas use up to five literals per row. Together these give 5,171 marked words with full forward and backward checks against the compiler. Three further block padding lengths retain the three assignments of a binary disjunction.
* `--physical` regenerates [scrambled numbered one-layer rows](../experiments/packed_numbered_prism_three_cycle_inputs.py) on each layout and applies the registered repetition count in the law and scoring. The same file and tap per layout serve $`\neg x`$, $`x\land\neg x`$, $`x\lor\neg x`$ with 63 final blocks. There are 21,584 bundles, 1,942,560 pins and 68,114 measured pairs in each case. The counts in actual XOR order are $(1,1),(1,0),(1,2)$. The short XOR coins have means $191/256,0,191/256$, within the certified bounds for the whole thermal interval of width below $`2^{-2000}`$. Four exact draws per program and layout exercise the full sampler. The separate four-atom trial forces rare thermal choices directly.

For each of the six floor selections per layout, lift a seeded named word and complete all pivots and helpers. Also apply the [deterministic passage repair](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md#packed-original-rows-and-verifier-control) before completion. Check all physical pins, measured comparisons and both tap bits, then price the complete words. The strict cutoff is $146857050360/16$.

| Layout | One-layer signed clauses | Unmodified bill range | Passes | Repaired bill range | Passes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Bare | 79,968,720 | 9,183,296,099 to 9,249,779,360 | 0 of 6 | 660,651,787 to 662,336,548 | 6 of 6 |
| Decorated | 105,222,000 | 9,160,659,678 to 9,223,989,412 | 2 of 6 | 669,464,238 to 672,747,362 | 6 of 6 |

The repair is a separate verifier control. All probability calculations use the original law.

For the conditional objective the covered inputs already admit polynomial SAT decision. The outstanding target is uniform pair generation on unrestricted guarded CNF. The unbounded ternary pin cost above reopens the search for a signed projection with cheaper prefix extension.

[Lean 4.19.0](../lean/GuardedPrismReplacement.lean), mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, checks the two finite gate and tag identities, the survival recurrence, the doubling-block visit bound and the accepted mass identity. In the pinned mathlib project run `lake env lean --trust=0 /path/to/pnp/lean/GuardedPrismReplacement.lean`. The gate identity uses no axioms and the tag identity uses propositional extensionality. The four rational calculations use only propositional extensionality, classical choice and quotient soundness. Recognition, propagation, search delay and the whole sampling reduction remain mathematical arguments with executable checks.
