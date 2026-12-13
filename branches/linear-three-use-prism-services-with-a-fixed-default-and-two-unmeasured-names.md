# Linear three-use prism services with a fixed default and two unmeasured names

[Unordered labelled recovery](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) uses the two calibration contacts to locate the directed rail. It reconstructs both matching endpoints, the full color class, tapped label and sign from the numbered measurements and checks all ground and named factors on the twelve-block controls.

Family 947, December 13 UTC, working transfer. [Program](../experiments/linear_positive_triples_on_a_programmable_prism.py) · [Finite counts](../experiments/check_linear_positive_triples_on_a_programmable_prism.py) · [Lean](../lean/LinearPrismSuccessors.lean)

**Decision.** Keep the [two unobserved names](deciding-sat-from-two-unobserved-physical-names-of-a-planar-prism.md), the observed homogeneous frame, three positive exact-one service partitions and one explicit default ground word. Impose linearity too. Any two service triples may share at most one variable. At a fixed padded size the ordinary numbered clauses, frame, output addresses, default and measurement targets can be fixed. Only a permutation of some measured partners varies. Even restricting its cycles to length **three**, advancing through three prescribed classes, preserves the SAT sampling implication. When the cycles instead have length **two** and join two classes, the contracted problem has an unconditional classical approximation algorithm. Both statements concern this circuit syntax. There is no planarity requirement on the incidence graph of the service triples.

At fixed positive total variation error below \(1/2\), a uniform polynomial-time quantum sampler of the two output bits or of their XOR throughout the first family exists exactly if \(\mathrm{NP}\subseteq\mathrm{BQP}\). Under the external premise **P = BQP** this is equivalent to **P = NP**. The construction narrows the remaining sampling requirement. Existence of that sampler is open.

## Why change the old tags?

In the [previous three-use program](three-positive-service-occurrences-at-two-unmeasured-sat-prism-names.md) the two mixed triples at a position shared both tags. Each input row had two possible tag assignments. [Döcker, Dorn, Van Santvliet and Willger, §§3.2 and 5, especially Lemmas 5.1–5.3](https://arxiv.org/html/2611.31145v1#S5) already give parsimonious positive and linear reductions. The check of their linear equality construction uses three terminals and sixteen other variables. Its entire terminal count is one extension for each of \(000,111\) and zero otherwise. Thus equality introduces no sign bias. We want to retain the original physical interface as well. The following change uses the old nine names per intermediate row and removes the extra factor of two.

Let \(E\) denote exact-one. Grant [the guarded conversion](../experiments/two_unmeasured_sat_names_in_a_parsimonious_prism.py) with marker \(b\), \(h\) padding bits and input CNF \(F\). There is one assignment at \(b=0\) and there are $`2^h\#\mathrm{SAT}(F)`$ at \(b=1\). The first is explicit by setting the primary and padding bits to zero and propagating the gates. Use the [positive conversion](../experiments/three_positive_uses_for_a_guarded_prism_marker.py). The first row \(E(z,z,\bar z)\) forces the two distinct positive rails \(z,\bar z\) to \(0,1\). An extra row \(E(a,\bar a,z)\) defines each other needed opposite rail once. Duplicate rows meeting any once-used name and always duplicate the first row. Padding to a common row count only repeats the constant row. These operations preserve both counts.

Move a row containing the positive marker to the front. Within every row put the unique default one first. Put the marker in position 1 of the first row, with positions numbered \(0,1,2\). For the folded control only, the complemented marker occupies position 0. Call the resulting number of triples \(m\). Each slot \(s=3i+j\) receives its own three bits \(x_s,u_s,v_s\). Cycle the slots of each positive name, ordered by position \(j\) then by row \(i\), to make a permutation \(p\).

The permutation preserves the distinction between position 0 and positions 1,2. Also \(s,p(s)\) always lie in different rows. For a name occurring at most once per row this follows from duplication of single occurrences. In the gate construction every ordinary gate row uses fresh auxiliaries and distinct rails. The only repeated name within a row is in the doubled constant, or in the explicitly doubled folded \(E(a,s,s)\) test. Each repeated row has a second copy with those two occurrences in the same columns. A transition staying in that row would make it last in one column and first in the other, impossible in view of this second copy. These facts are checked at the program constructor.

## One extension per true triple

Within one block \(i\) suppress the row index and set \(y_j=x_{p(3i+j)}\). Indices on \(u,v\) are cyclic modulo three. Use the following three partitions.

1. Impose \(E\) on the three \(x\)'s, on the three \(u\)'s and on the three \(v\)'s separately.
2. Impose \(E(x_j,u_j,v_j)\) for all \(j\).
3. Impose \(E(y_j,v_{j+1},u_{j-1})\) for all \(j\).

Each partition covers the \(V=9m\) names once. A pure row intersects any mixed row in at most one name. A third-part row uses two different tag positions from its own block and an \(x\) from another block, so its three names lie in distinct second-part rows. This proves linearity on all rows, including those introduced to handle repeated positions.

The first two partitions require the true positions of \(x,u,v\) to be a permutation. If the position for \(x\) is \(k\), assigning \(v\) to \(k+1\) and \(u\) to \(k-1\) would put both tags into the same third-part row \(k\). The opposite assignment works. It forces \(y_k=1\) and the other two \(y\)'s to zero. Thus \(y=x\), with exactly one tag assignment. Conversely every such input and successor pair extends. Around the permutation, equality identifies exactly the occurrences of each old variable. Reading one copy of each recovers the old assignment. This proves the bijection, including both signs of the readout.

The default is \(x_0=u_1=v_2=1\), with other bits zero in every block. In the third part at the default, the three columns have exactly the same values as in the earlier unrotated order \(y_j,u_j,v_j\). The order of the first and second parts stays fixed. The marker has one-based source number 4, or 1 for the complemented control.

The independent local test kept three of \(2^{12}\) boundary assignments including all eight possible successor triples. Lean 4.19.0 checks the local relation and the simultaneous completion for any function returning the successor triples. Run `lean -t0 -DwarningAsError=true lean/LinearPrismSuccessors.lean`. Within `LinearPrismSuccessors`, `orient` and `canonical` have no axioms, `relation` uses `propext`, and `global_lift` uses `propext` and `Quot.sound`. The permutation construction, weights and physical identification use the arguments here.

## Fix the cycle length and price one change

Run the same construction a second time on the just-produced triples, now ordered by partition. Within each triple put the default one first and prioritize the marker among zeros as before. Use successor order by partition. Each first-stage bit has exactly three appearances, one per partition, hence a three-cycle across three equal consecutive row classes. Distinct cycles share at most one block by first-stage linearity. The first row still contains the readout. The second stage preserves the assignment count again, with \(9m\) blocks and \(81m\) new bits. This remains linear in the guard size.

Under this normalization each of the three class maps is a bijection and their cyclic composition is the identity. Changing just one of those maps is impossible. Each changed bijection moves at least two entries. Hence different programs need at least four changed successor values. The folded comparison after this second stage attains four. A separate twelve-block example also attains four. The lower bound concerns this fixed class order and labelled successor entries.

Without the three-cycle condition, the two-row test doubles \(E(a,x,s)\) or \(E(a,s,s)\) with marker \(1-a\). Both have just one unmarked solution. The first has two marked solutions and the second none. Their permutations are \((3,4,5,0,1,2)\) and \((3,4,5,0,2,1)\) in array notation. One exchange joins two two-cycles into a four-cycle. This is a sensitivity example. The general reduction can change many partners.

## Physical weights and the conditional consequence

Use \(m\) from here on for the final number of blocks. The [port assignment](../experiments/disjoint_name_pairs_at_the_original_planar_sat_floor.py) uses three edges to select an old shore of the homogeneous even prism. Two consecutive edges supply each source, one edge each service. With \(U\) spare edges, \(M=3+3V+U\) is the old edge count and \(N=38M/3\) is the number of free bundles. Each source's two edges have opposite phases. Their link leaves four ports, three for services and one available for the readout. The old [three-state table](../lean/MeasuredPlanarOrnamentCodes.lean) gives one and two fillings in opposite orders, with product two at either bit. Each true service triple fixes one filling. All 27 control fillings survive on the selected shore and none on the other. Spare edges give three choices each. The number of logical floor words per guarded assignment is exactly
\[
                     D=2^V3^{U+3}.
\]
This includes the 27 control choices even when the old shore itself is known.

There are \(t=2+4V\) links, each on a distinct pair of thirty-name bundles. Each link compares corresponding lanes at thirty disjoint observed pairs. The last fourteen measured pairs use the first 28 names within the marker's spare bundle. Their targets absorb the port sign and physical frame offsets. The two unobserved names have XOR \(b\) at the floor. Conditioning on all logical spins leaves 29 free lanes per bundle before the comparisons. The thirtieth link equality is then redundant or a contradiction. The internal fourteen are independent since two names remain. Hence every compatible logical assignment has \(2^{29N-r}\) lifts at \(r=29t+14\). Complementing all free names preserves every spin and observation. The two assignments at a fixed XOR have identical multiplicity, and either individual output is fair even at positive temperature.

The variable links have zero-based indices \(2+27m+3s\) for \(0\le s<3m\) in measurement-group order. They are the first positions in the third partition and choose the third service ports of the \(x\)'s. The other endpoints and all port phases are fixed. Choose physical gauges once with all spin offsets zero, negating every occurrence of the first physical name in each bundle that needs a gauge change. Then the first pair in each group carries the target and the rest have target zero. Changing \(p\) changes only the source partners. No observed pin changes. The default truths in service order are constant, so taking the same first filling at each edge fixes the spin word across the programs. Concentrate each free spin on its bundle's first name. This is a common physical exterior satisfying the observations. With the ordinary marker \(b=0\) the outputs agree. The complemented control uses the appropriate internal target and again the two outputs agree.

The unmarked and marked ground masses are respectively
```math
    D2^{29N-r},\qquad D2^{29N-r}\,2^h\#\mathrm{SAT}(F).
```
At the registered \(R=2N+31\), a gap of one costs a factor \(q=w^R\) for \(0<w<2^{-7}\). Logical gaps are integral and at least one ground word survives, so the thermal probability outside the floor is at most \(2^Nq\). For \(\delta=1/2-\epsilon\), choose \(2^{-h},2^Nq<\epsilon/4\), padding the prism if needed. Even after TV error \(\delta\) the probability of XOR one exceeds \(1/2+\epsilon/2\) on SAT and is below \(1/2-\epsilon/2\) on UNSAT. Repetition with independent coins gives the decision algorithm. At positive error the [integer-weighted prefix sampler using amplified NP queries](exact-cover-in-the-measured-ordinary-word-of-a-homogeneous-planar-sat-prism.md) gives the converse if \(\mathrm{NP}\subseteq\mathrm{BQP}\). At error \(1/2\) two independent fair bits suffice. Exact sampling has only the necessary implication here.

The printed host has \(P=N(7R/2+3)\) pivots and \(570P\) or \(750P\) clauses. Encoding, constructing the common default and length padding all take polynomial time at fixed \(\epsilon\). Since \(t\le(3M-5)/2\), the [earlier repair](rank-of-named-measurements-and-native-passage-on-the-planar-sat-source.md) at any compatible supplied floor word costs at most \(44N+R(7r+N)/4<45P/16\). It preserves the two-name XOR. Feasibility and native passage leave the thermal marginal to be sampled. All these laws are conditional on the given frame. Obtaining an unknown frame remains a separate task.

## Acquisition from the signed comparison list

The [ordered reader](../experiments/reading_linear_prism_successors_from_ordered_comparisons.py) gets signed clauses, pins, the ordered measurement groups and the two output names. It inverts the signed labels to recover spin offsets, allowing arbitrary order and orientation within each group of thirty. It finds the two source edges of each bit from the chain links, then reads the first contacts of the final partition to recover \(p\). The readout identifies the ordinary or complemented convention. On the old shores it checks the calibration, unique service fillings by their minority indicators, all four joint source fillings and the readout sign. These checks reject a changed target in the [signed regression](../experiments/check_recovered_successor_lengths_on_linear_prism_ports.py).

The equality classes themselves are recoverable after erasing **all** measurement order, without recovering a preferred order on the partition. Apply [signed indicator grouping](../experiments/signed_prism_ports_as_general_perfect_matchings.py) to the measured spins on each shore. The two control equations exclude the other shore. In the active system each chain link and its service incidences give one free indicator with offsets. Their equalities identify no indicators of different sources. The internal marker pairs impose no further spin condition. The three fillings of each service give three keys of multiplicity one, and each key has precisely one entry different from its column majority. These signs recover the positive convention at every incidence. The [unordered reader](../experiments/unordered_linear_prism_service_rows.py) tests these properties, checks equal unary products and includes the nullary filling counts. Here is how it recovers the remaining structure from the supports.

Call three rows a loose triangle if each pair intersects and the three intersections are distinct. Count such triangles through each row.

* Each pure \(x\) row has count zero. The two mixed rows at one of its entries use the local block and a different predecessor block. For two different entries, mixed rows in the same partition are disjoint. Mixed rows in opposite partitions could meet on a tag only if the predecessor were local.
* A pure \(u\) or \(v\) row has count three. For each second-part row there is exactly one third-part row meeting it at the opposite tag, using a different position in the pure row. Their \(x\) entries lie in different blocks.
* A mixed row has count two. No loose triangle can involve its \(x\) together with a tag, since its other incident mixed row at \(x\) belongs to a different block. At its two tags one can choose the pure row of the first and the other mixed row of the second, or vice versa. Each choice closes a triangle. Two pure rows or two other mixed rows would be disjoint.

Join the mixed rows by an edge for each shared tag. In each block this is the bipartite graph on the two triples of mixed rows, with precisely the diagonal omitted, hence a hexagon. The two pure tag rows alternate on its edges. One edge of each type must be selected. They cannot meet at a vertex by exact-one, so they are opposite. The two uncovered vertices are antipodal and carry true \(x\) entries, with the other four false. Conversely choosing one antipodal pair gives the unique required two edges. In the block these antipodes are exactly the positions \(x_s,x_{p(s)}\). Taking connected components of these equalities gives the cycles. Each pure \(x\) row becomes an exact-one condition on the three class labels, retaining duplicates. The reader checks that the multiset of local hexagon conditions agrees after contraction. These facts also certify back-substitution when tags and all labels are scrambled.

## Two-cycle comparison

If every class occurs twice in the quotient, build one edge per class between its two row positions. Require the resulting graph to be bipartite. The two prescribed classes of rows in the length-two case guarantee this. The selected labels form exactly a perfect matching, including distinguishable parallel edges. Pick its row partners with probabilities proportional to the edge multiplicity times the permanent of the remaining minor, and select a labelled parallel edge uniformly. Restore the unique tags, sample every compatible filling independently with its correct multiplicity, then lift uniformly through the actual affine observations. In particular the first compact positive input gives three labelled parallel edges. The negative one has a four-use class and fails this matching test.

For the full registered law, the [existing weighted matching sampler](sampling-weighted-perfect-matchings-in-the-measured-planar-sat-prism.md) takes ground mass \(D\operatorname{per}(A)\) and an arm of weight \(2^{N-t}q\) drawing a uniform compatible logical word. A uniform proposal at gap \(d>0\) survives with probability \(q^{d-1}\), while a floor proposal on this arm restarts. Every rejection restarts the entire race. Exact counts therefore give the exact law. At registered strength the expected number of proposals is at most \(1+2^Nq\). The same bound holds for a clipped positive integral-scale mass estimate of at least one. The old analysis prices the adaptive estimates and bit costs using [Jerrum, Sinclair and Vigoda, Theorem 1](https://people.eecs.berkeley.edu/~sinclair/perm2.pdf). At requested TV error \(\eta\), per-minor relative error \(\eta/[64(N+1)]\) and failure \(\eta/[64(N+1)^2]\) suffice with at most \(2(N+1)^2\) estimates. Support tests handle zero minors. Time is polynomial in the explicit input and \(1/\eta\) in expectation. Finite controls use the exact small-matrix branch. The three-cycle reduction does not provide a general matching algorithm for its quotient.

## Joint color parities at the marker

On the prescribed three-class quotient, make one labelled edge per variable between its first two row classes. Color it by its row in the third class. A perfect matching chooses exactly \(n\) edges for \(n\) colors. If every color occurs an odd number of times, each occurs at least once, so each occurs exactly once. Conversely every valid choice has all color parities odd. This preserves the marked variable and each distinct matching. The tag and named-lift factors above are common to both marker values. In the twelve-block comparison, enumerating the first two classes gives the same six unmarked and eight marked matchings for both programs. Filtering all color parities gives counts \((1,2)\) and \((1,0)\), respectively. The conditioned marker probabilities are \(2/3\) and zero at the floor. [Finite checks](../experiments/check_linear_positive_triples_on_a_programmable_prism.py)

**A limit of explicit lists of edge pins.** In a \(3\times3\) block color edge \((i,j)\) by \(i+j\bmod 3\), with indices starting at zero. Three of its six perfect matchings use all colors, namely \(j=i+b\bmod 3\) for \(b=0,1,2\). Each edge occurs in exactly one of the three. On \(m\) disjoint copies with separate colors there are \(T=3^m\) valid outputs among \(6^m\) matchings. Choosing one of the three rotations per copy samples the valid outputs uniformly.

Consider any explicit list of \(K\) groups defined solely by requiring or forbidding individual edges. Suppose the list covers every valid output, as required by the [rare-parity sampler's odd-cover rule](sampling-a-rare-parity-after-restoring-a-signed-sat-word.md#distribution-and-costs). Let \(W\) sum the group sizes with multiplicity. A group pinning edges in at least half the copies contains at most \(T(2/3)^{m/2}\) valid outputs, because each touched copy loses at least one rotation. In a group pinning fewer copies, the fraction valid is at most \(2^{-m/2}\) from the untouched copies alone. Summing gives

\[
1 \le K(2/3)^{m/2} + (W/T)2^{-m/2}.
\]

With polynomial list length, the mass-proportional thinning rule therefore takes exponentially many proposals in expectation on this family. The bound concerns flat lists of ordinary edge pins for the full conditioned matching. Sampling independent factors locally, grouping richer conditions, and estimating only the marker have different costs. The open test is to retain that economy when a distant, coupled color choice changes the marker odds.

## Reproduction and finite comparisons

The equality test and the rotated local relation are in `check_linear_positive_triples_on_a_programmable_prism.py`. With the program from `f598789f` the signed bundle checks give the following numbers. A change count refers to logical contacts, each supported by thirty physical pairs. The assignment counts are before multiplying by \(D\) and the common lane factor.

| Final blocks | Input comparison | Free names checked | Contacts changed | Unmarked and marked counts |
|---:|---|---:|---:|---|
| 2 | Doubled folded triples | 22,800 | 2 | (1,2) and (1,0) |
| 9 | Guarded \(x\lor\neg x\) and \(x\land\neg x\), one padding bit | 93,480 | 6 | (1,4) and (1,0) |
| 12 | Three ordered classes with one switched pair of slots | 125,400 | 4 | (1,2) and (1,0) |
| 18 | Folded comparison split again | 186,960 | 4 | (1,2) and (1,0) |

For two blocks the changed contact indices are 68 and 71, for eighteen they are 554, 563, 635 and 644. The twelve-block comparison uses a separate fixed list found by a seed-7 search. The first side-four candidate worked after 1,500 attempts at side three. This establishes attainment of the four-contact lower bound without a minimum-block claim. The small counts use the earlier width-based edge tables. For twelve and eighteen blocks the check uses the [independent split on the three local fillings](../experiments/check_numbered_transposition_of_two_three_use_prism_contacts.py) instead. For the 81-block guarded refinement only the cycle structure, default and decoding were checked. Fifty additional padded guards tested default recovery.

The [ordered check](../experiments/check_recovered_successor_lengths_on_linear_prism_ports.py) scrambles physical signs, lane order and pair orientations. The [unordered check](../experiments/check_unordered_linear_prism_service_rows.py) also shuffles the entire list of measurements. At two blocks both recover the matching factor three on the positive program. The negative program has quotient rows \(E(a,s,s)\) twice. In particular deduplicating the two \(s\) positions would change the answer. On cyclic matrices with two diagonal ports and one shifted port the two readers got 5, 17 and 65 matchings. On 512 additional shuffles of the service tables including random root labels, row order and within-row permutations, the unordered reader agreed with every original cycle as a set. This is a finite control on the recognition argument.

### Original numbered inputs

The [literal regression](../experiments/check_physical_linear_successors_on_prism_measurements.py) uses the [earlier signed exchange files](the-named-overlap-after-two-prism-service-contacts-change.md). The two folded programs now use the rotated last partition. Compared with that earlier implementation, the tag rotation replaces the first name at 360 observed pairs, retaining the second endpoints, targets, taps and default. Comparing the two **linear** programs instead moves exactly 60 pairs. A transposition of this kind is independent of the gauge changes used to create the common print.

| Layout | Explicit clauses | Signed digest prefix | Changed free signs in producing the print | Unmeasured names | Exchanged bundles |
|---|---:|---|---:|---|---|
| Bare | 2,815,800 | `6521d0f8` | 362 | 1,399,436 and 1,421,410 | 649 and 487 |
| Decorated | 3,705,000 | `068f73bf` | 380 | 1,861,788 and 1,961,922 | 649 and 421 |

Both have 68,400 pins, \(M=60\), \(N=760\), \(V=18\), \(U=3\), \(t=74\), 2,234 measured pairs, lane rank 2,160 and named dimension 19,880 at fixed spins. Direct elimination and the separate three-filling count recover the original floor \(-320\) and XOR counts \(191102976,382205952\) on the first and \(191102976,0\) on the second, each times \(2^{19880}\). The old repeated-tag example had four times the logical mass, consistent with removal of its two binary choices.

The one-repeat file supplies the signed rows. For sampling we used the registered \(q\) for \(R=1551\), explicitly supplied at these compressed inputs. The registered \(P=4127940\) gives strict cutoff \(11609831.25\). The ordered run of `ea791a67` uses the matching sampler on the positive case and the finite width sampler on the negative case. From seed 51081 it retained the first occurrence of each feasible XOR, at trials 1 and 5 on the positive case and 1 on the negative. The one-repeat columns are literal counts on the complete named outputs. Registered columns multiply actual losses by their repetition counts, leaving pinned-only terms at one copy. Each repair retained the pins, measured XORs and requested output XOR. The displayed successful or failed native words are controls on the same sampled spins. These selected words cannot estimate marginal probabilities.

| Print and case | XOR | One repeat | Repaired | Registered | Repaired at registered strength |
|---|---:|---:|---:|---:|---:|
| Bare positive | 1 | 14,129 | 6,990 | 11,809,629 | 737,040 |
| Bare positive | 0 | 13,999 | 6,984 | 11,607,999 | 727,734 |
| Bare negative | 0 | 13,957 | 6,997 | 11,542,857 | 747,897 |
| Decorated positive | 1 | 13,714 | 6,810 | 11,471,314 | 763,210 |
| Decorated positive | 0 | 13,565 | 6,818 | 11,240,215 | 775,618 |
| Decorated negative | 0 | 13,766 | 6,811 | 11,551,966 | 764,761 |

Across all six measured samples and their six repairs, the fixed loss recovered from the two columns as \((1551L_1-L_{1551})/1550\) is 6,519 bare or 6,322 decorated. Only the remaining loss repeats.

The literal `bare registered` option in the same signed archive evaluated every repeated clause in batches with a fresh pivot and private addresses on each added copy. It assigned 1,242,601,141 physical sites per word and evaluated all 2,352,925,800 clauses of the registered bare layout on both the fixed default and the first marked matching sample. Their actual losses were 11,733,630 and 11,809,629. Both exceed the cutoff. The marked sample matches the multiplication in the table exactly. An earlier comparison drawing instead from the finite width sampler on this positive input gave 13,975 on one copy and 11,570,775 on the same full registered scan. To reproduce that exploratory draw, replace `(model if no else acquired).draw(rng)` by `model.draw(rng)` at `ea791a67` on the bare registered run. Different legal ground words at the same XOR need not have the same native cost. No claim of a full registered scan on the decorated layout is used here.

In the separate order-erasure run at `371ec762` the acquisition saw just the ordinary reader, the pins, the shuffled pairs and the registered weight. The taps were used for checking. Each layout again gave two marked and one unmarked quotient solutions on the positive input and one unmarked on the negative. The full short-file literal checks on the extra unordered matching draws gave 14,191 bare and 13,944 decorated losses, both at XOR one.

From a fresh Git archive run with `OPENBLAS_NUM_THREADS=1`, Python 3, NetworkX and NumPy. The first three commands and the trust-zero Lean check passed together at `9ac72e30`. The last four commands passed on the indicated source archives.

```sh
python3 -Bu experiments/check_linear_positive_triples_on_a_programmable_prism.py
python3 -Bu experiments/check_recovered_successor_lengths_on_linear_prism_ports.py
python3 -Bu experiments/check_unordered_linear_prism_service_rows.py
# ea791a67
python3 -Bu experiments/check_physical_linear_successors_on_prism_measurements.py bare registered
python3 -Bu experiments/check_physical_linear_successors_on_prism_measurements.py decorated
# 371ec762
python3 -Bu experiments/check_unordered_linear_prism_service_rows.py bare
python3 -Bu experiments/check_unordered_linear_prism_service_rows.py decorated
```
