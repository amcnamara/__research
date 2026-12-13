# Reading the colored join and its marker from unordered numbered measurements

The [inverse for the actual double split](reading-the-guarded-sat-marker-after-both-prism-splits.md) reads cycle names from these labelled triples and samples the two physical addresses exactly on guarded binary formulas. The marker odds use one default and a first replacement from a polynomial-delay stream.

On [cells with at most two routed colors](when-a-two-route-prism-marker-needs-no-completion-count.md) the recovered inversion bit and a local interval can already suffice for the two-name law. The argument uses the same lift and temperature bound.

December 13 UTC, family 947. [Reader](../experiments/receiving_colored_prism_joins_from_numbered_measurements.py) · [Packed signed input](../experiments/packed_numbered_prism_three_cycle_inputs.py) · [Lean checks](../lean/UnorderedPrismPairs.lean)

**Result.** For the [calibrated three-cycle compiler](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md), the signed numbered input, physical frame, unordered collection of measured pairs with outcomes and two untouched addresses determine an ordered list of distinguishable edges with both matching endpoints and every third-shore color. They also determine the index of the marked edge, whether to complement its bit and the common multiplicity of both sectors. The procedure takes polynomial time. It needs no source formula, orientation, row identifiers, program permutation, assignment or join decomposition. In particular it supplies the inputs to the [shared-color counter](../experiments/shared_color_completions_at_the_prism_marker.py) and [routed rotation reader](../experiments/rotations_of_two_routed_colors_at_ranked_prism_joins.py).

The promise includes the original placement on the circular ladder, the calibration contacts and the whole-bundle comparison pattern. Any permutation of the printed rows or measurement list is allowed. Use the physical naming convention of the reduction for selecting the pinned frame. The [earlier unordered quotient](../experiments/unordered_linear_prism_service_rows.py) keeps the equality classes but does not address the three row classes or track the output sign. The [ordered inverse](../experiments/reading_linear_prism_successors_from_ordered_comparisons.py) uses the position of a measurement in its list. Here the underlying graph gives the lost order. The general sampling difficulty remains in counting or sampling the joint choices after acquisition.

## Orientation from the two controls

Write \(m\) for the final number of blocks, \(V=9m\) for the number of sources, \(M=3+3V+U\) for the old edge count including \(U\) spares and \(N=38M/3\) for the free logical spins. Work in the existing receiver's spin frame. It recognizes the old graph and the twelve interior coordinates per edge up to relabeling and ornament symmetry. Group each measured pair by the bundles of its ends. Disjointness, thirty pairs per link and fourteen pairs within the single output bundle are checked. Every whole link gives an XOR on two logical spins by adding its thirty comparisons and the two recovered offsets. The fourteen internal comparisons leave the two tap names free, with physical XOR equal to the tapped spin plus a known offset. This is the [saturated-component test](../experiments/disjoint_name_pairs_at_the_original_planar_sat_floor.py) specialized to disjoint links.

Count **whole links** incident to each old edge, ignoring the internal pairs. In the [actual port layout](../experiments/disjoint_name_pairs_at_the_original_planar_sat_floor.py), edges 1 and 2 have degree one and edge 0 has degree two. Each source uses two edges joined by a link. The first has two service contacts and the other has one, giving degrees three and two. Every service has degree three. Spares have degree zero. Thus there are just two degree-one edges. Their common old endpoint is vertex 0. The remaining edge from there is directed from vertex 0 to vertex 1, by the original enumeration beginning \((0,1),(0,s),(0,s-1)\) at side \(s\). The [prism order routine](../experiments/disjoint_name_pairs_at_the_original_planar_sat_floor.py) already distinguishes the rungs by their two squares. At side at least six each rail edge has one square since the two rails are longer than a square. Starting with the directed rail, take the unique other one-square edge at each successive vertex. Its two-square neighbor identifies each corresponding vertex on the other rail. This identifies the entire enumeration. Verify the actual edge set against it. Starting a walk at an arbitrary least received name would lose this information.

On both old shores run the existing signed indicator elimination and [hexagon contraction](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md#acquisition-from-the-signed-comparison-list). The calibration rules out exactly one shore. In the recovered edge order, positions \(3+2j,4+2j\) have the same unary root for source \(j+1\). Check the roots cover exactly the service names. Positions \(3+2V\) through \(2+3V\) give the service triples. Within each triple one can ignore the order of its three entries. Each final mixed triple has a unique source whose **one-based** name equals 1 modulo 3. Name \(3i+1\) there gives successor slot \(i\). Regenerate every triple and compare it to the observed signed-positive table after the minority-phase correction. Check the three-cycle condition and equality with the independently contracted classes. At the physical tap, test all readings of its unary table, including all fillings of both keys. Each yields the same difference between its physical output XOR and the root's positive truth. This difference supplies the polarity, checked against the ordinary or complemented first-row placement.

For \(i=0,\ldots,m-1\), let \(y=p(i),z=p(y)\) under the recovered permutation. Return one edge labelled \(i\) with triple
\[
 \left(\lfloor i/3\rfloor,\ \lfloor(y-m)/3\rfloor,\ \lfloor(z-2m)/3\rfloor\right).
\]
Each of the three lists covers every row three times because the successor maps are bijections between consecutive classes of slots. Retain all labels even where endpoint pairs coincide. Each selected edge is the common choice of its three occurrences. The marked index identifies the tapped equality group. The unique local tag completion in the parent proves both directions of this correspondence. There is no sparsity, low rank or equality of conditional counts assumption in this step.

## Original mass and sampling

Let \(Z_0,Z_1\) be the unweighted counts in edge-membership order, then reverse them for an inverted tap to obtain \(z_0,z_1\). The common logical multiplicity is \(D=2^V3^{U+3}\). This includes the two source fillings at either truth and all 27 calibration fillings. We check it as the product of the recovered table multiplicities. There are \(T=2+4V\) whole links. At a fixed compatible spin word a separate bundle has 29 free bits. In a linked pair choose the first bundle in the order of the received pairs and force its partners. Exactly one total parity equation ensures that the partner has the desired parity. The tapped bundle has fourteen free initial bits and one free output bit. Its final output bit is forced. Hence
```math
 L=2^{29(N-T)-14},\qquad
 \#\{\text{named floor words at XOR }b\}=L D z_b .
```
These are measured exterior words. Optimizing a pivot or a private path is a separate verifier operation. Both physical orientations at each XOR have equal mass for every temperature, by complementing both tap bits.

At \(R=2N+31\), \(q=(524643/134217728)^R<2^{-7R}\). Write \(A_b=LDz_b,\ H=L2^{N-T}q\). After factoring out the floor energy, the total additional mass lies in \([0,H]\), since each of the \(T\) disjoint spin equations costs one dimension and a positive energy gap is at least one. Thus the true XOR-one probability belongs to
\[
 \left[\frac{A_1}{A_0+A_1+H},\frac{A_1+H}{A_0+A_1+H}\right].
\]
Its width is below \(2^{-13N-217}\) given a single floor witness. This applies even at \(z_1=0\). An additive approximation to the ground probability with error \(\eta\) adds at most \(\eta\) to this bound. Relative count errors at most \(\rho<1\) preserving zeros give error at most \(2\rho/(1-\rho)\) by bounding the normalized numerator and denominator separately. If using a randomized estimator, charge its failure probability too.

With exact counts and a uniform joint selection sampler the reader implements the [thermal race](sampling-weighted-perfect-matchings-in-the-measured-planar-sat-prism.md). The first proposal arm has weight \(D(Z_0+Z_1)\) and lifts a selected floor word uniformly. The second has weight \(2^{N-T}q\), draws a uniform compatible spin word and accepts only at positive gap \(d\), with probability \(q^{d-1}\). On acceptance use the same uniform named lift. Every restart repeats both arms. Each proposal therefore assigns the correct unnormalized weight to every accepted atom, and the mean number of attempts is less than two. Drawing a uniform first tap bit and the sampled XOR also suffices for the two-bit task alone.

## Cost and checks against existing solvers

Use `ReceivedJoin(reader, pins, observations, tap, weight=...)`. The ordinary `NumberedCyclicSAT` reader uses the repetition count in the received file. When a single layer represents many, supply the registered power explicitly. The packed reader below uses that power by default. Pass `.triples` and `.marker` to `SharedColorTable`. Its `.counts()` gives edge-membership order and `.draw` samples labelled selections. Use `.floor_counts(counts)` and `.interval(counts)` for named counts and a thermal enclosure, or `.draw(counts, table.draw, rng)` on the receiver for an exterior sample.

The signed parse, grouping equal incidences, recovering the prism and checking both shores take polynomial time in the received clauses. For example, after the existing signed parse the comparison list, site lists and three-state tables have \(O(N)\) entries. The explicit elimination and equality tests on \(O(N)\) indicators fit in \(O(N^3)\) bit operations apart from index management. The ladder walk uses bounded degree throughout. The sampler uses counts of \(O(N)\) bits and powers of \(q\) with \(O(N^2)\) bits. There is no table of size \(2^N\) at acquisition. For \(m\) edges in the recovered triple list and maximum number \(b\) of boundary rows in the supplied binary join, the [exact table](../experiments/shared_color_completions_at_the_prism_marker.py) uses at most \(2^{b+1}\) keys on a boundary and at most \(4^{b+1}\) pairs per merge. Charge the time for constructing that join too. The measured frame can be recovered on every input of the stated construction, even where this counting method takes exponential time.

At logarithmic [color rank](independent-color-parities-in-a-received-three-shore-sat-matching.md), the existing disjoint branching on at most \(3^r\) pins and positive minors already works at either marker value. The permanent approximation theorem of [Jerrum, Sinclair and Vigoda](https://people.eecs.berkeley.edu/~sinclair/perm2.pdf) concerns nonnegative matrices. An unfiltered permanent need not preserve the relative marker weights. The [local support calculation](lifting-affine-color-profiles-of-matching-components-to-a-named-sat-word.md) can also find witnesses without resolving their counts.

On the connected Latin ring the compiler puts all nine labels of a block consecutively in the first class. Ordering the acquired edge indices numerically therefore gives a constant-width join without a supplied decomposition. At a prefix within a block, its own nine row labels and at most the incoming, outgoing and first-to-last color contacts suffice. A private color forces one of the three rotations. The two ordinary rotations leave the routed singleton unused and the distinguished rotation uses it. Each shared constraint equates that use with the previous block's use. Hence the membership counts for the distinguished edge are \((2^k,1)\) for \(k\) blocks. This control has a direct one-bit solution and a small cut. The gain here is finding all labelled inputs to the counters after row-order erasure. In particular the same acquisition also transports the [two routed colors](../experiments/rotations_of_two_routed_colors_at_ranked_prism_joins.py) wherever that test succeeds. Neither the small-cut calculation nor the routed-color criterion covers arbitrary three-cycle programs.

## Packed original rows and verifier control

The finite checker emits the standard one-repeat clauses for the numbered prism with the registered temperature supplied separately. The first \(N\) names mark separate centers of the pinned triangles as in the original template. All other numbers, signs, clause positions and literal orders are scrambled. A dense signed 32-bit matrix is used only where the addresses fit. For larger instances use ordinary polynomial-length indices. From the received matrix the packed reader finds the degree-one helpers, degree-three right-hand copies and the common anchor. It traverses the signed length-three paths, then checks each received clause at a unique source path and signed template slot. All expected slots must occur and their total must match the file length. This is a direct indexed check, independent of the file digest. One helper switch is a valid change of gauge. Changing a lone anchor occurrence fails the template test. The next step groups exterior sites by identical incident stars, checks the first \(N\) chosen sites and the private triangles, transports the signed gauges, and uses the ordinary ornament inverse. The separate old parser comparison uses the same bytes, gauges, pins and exterior bits on a smaller input.

**Returning a verifier word.** The [general rank guarantee](rank-of-named-measurements-and-native-passage-on-the-planar-sat-source.md) already implies passage for these measurements. The packed repair avoids a general basis computation. In each untouched bundle and on one side of each whole link, align all pure names with their favorable literals. Reserve the single mixed name or any one name if none is mixed to maintain the original parity. Every incident star can now have at most one failed exterior pair, so choosing its pivot makes its cost zero. Complete the opposite sides by the observed pairs. They retain their parities. Leave all thirty lanes of the tapped bundle unchanged. This preserves both output bits individually, all measured comparisons, all pins and every spin.

At most \(T+1\) bundles lack the alignment. Each touches five stars counting repeated mixed contacts before applying \(R\). Every star costs at most 15 by optimizing the pivot. The three wholly pinned stars per free bundle cost at most \(45N\) in total. Consequently the complete cost \(C\), on either printer, satisfies
\[
 C\le45N+75(T+1)R<45P/16,\qquad 2P=(7R+6)N .
\]
Indeed \(19(T+1)\le2N\) by \(N\ge38(V+1)\), and \(R\ge19\) suffices. [Lean 4.19](../lean/UnorderedPrismPairs.lean) checks the unique partner at the required XOR, the tap relation, preservation of both parities and the strict arithmetic from the displayed size and cost hypotheses. The graph recognition, pricing premise and runtime analysis are separate. The repaired word is a deterministic control. Use the unmodified draw for the original law.

## Signed replay

[Acquisition tests](../experiments/check_receiving_colored_prism_joins_from_numbered_measurements.py) scramble all old vertices and ornaments, free physical names and signs, comparison order, pair directions and the order of the queried names. The twelve-block pair gives projected counts \((6,8)\) in both cases. Enforcing the third class gives \((1,2)\) and \((1,0)\). The inverted folded controls give edge counts \((2,1)\) and \((0,1)\), hence the same respective output counts. Latin rings of sizes 1, 2 and 4 give \((2,1),(4,1),(16,1)\) with peak boundary sizes 7, 8 and 9.

[Packed signed replay](../experiments/check_packed_numbered_prism_three_cycle_inputs.py) includes all spun names, all ordinary triples and **every clause of the one-repeat file**. Repetitions are priced algebraically by copying the actual optimized pivot and private bits, leaving wholly pinned terms at one. No expanded multi-billion-row scan was made. At twelve blocks the two programs for each layout have byte-identical printed input, pin frame and tap identities. Exactly 120 pair records change. The free dimension per compatible spin word is 108,620 and \(D=2^{108}3^6\). There are 376,200 pins and 13,034 measured pairs. At eighteen blocks (the two-block ring) these numbers are 161,864, \(2^{162}3^6\), 560,880 and 19,514. The packed files include exterior, pivot, anchor and private names.

| Blocks | Layout | Signed rows | SHA-256 prefix | Total names | Tap addresses |
|---|---|---:|---|---:|---|
| 12 | Bare | 15,486,900 | bbba8d91 | 8,679,771 | 8,510,068 and 8,632,525 |
| 12 | Decorated | 20,377,500 | 5b5dfca8 | 11,125,071 | 10,721,777 and 10,949,672 |
| 18 | Bare | 23,089,560 | c87d2cc8 | 12,940,749 | 11,682,684 and 12,848,337 |
| 18 | Decorated | 30,381,000 | 6860df05 | 16,586,469 | 15,663,718 and 16,296,332 |

For each nonempty sector draw one labelled floor selection, then a fresh thermal sample per input. In the order bare then decorated, here are the registered bills for the draws conditioned on XOR one.

| Blocks | Layout | Original | Repaired | Strict cutoff |
|---|---|---:|---:|---:|
| 12 | Bare | 345,962,709 | 25,023,741 | 345,298,696.875 |
| 12 | Decorated | 352,700,743 | 24,595,861 | 345,298,696.875 |
| 18 | Bare | 768,207,916 | 54,593,476 | 766,573,976.25 |
| 18 | Decorated | 770,981,379 | 57,991,689 | 766,573,976.25 |

One of the sixteen direct draws passed. All sixteen repairs passed. The prior general parser and the packed parser independently agree on every exterior name, decoded bundle gauge and optimal loss in the smaller one-repeat checks at 2,815,800 and 3,705,000 signed clauses. Their respective losses are 13,874 and 13,941. The negative sign control uses a single flipped occurrence at the anchor. A preliminary test at the first signed address of the decorated ring hit the degree-one helper 12,770,313 and correctly permitted a gauge change. Both gauge cases are now tested explicitly on the smaller files.

Use Python with NumPy and NetworkX from the repository root and the pinned Lean toolchain.

```sh
python3 -Bu experiments/check_receiving_colored_prism_joins_from_numbered_measurements.py
python3 -Bu experiments/check_packed_numbered_prism_three_cycle_inputs.py
python3 -Bu experiments/check_packed_numbered_prism_three_cycle_inputs.py legacy 0
python3 -Bu experiments/check_packed_numbered_prism_three_cycle_inputs.py legacy 1
lean --trust=0 lean/UnorderedPrismPairs.lean
```
