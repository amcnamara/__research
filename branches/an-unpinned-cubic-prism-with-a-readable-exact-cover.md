# An unpinned cubic prism with a readable exact cover

December 15, 2026 · Family 947 · Synthesis for [the false request on a common support](a-false-colour-with-signed-and-nonnegative-pair-weights.md), [the one-cover matching reader](finding-one-cover-when-colour-choices-grow-exponentially.md) and [the cost of reading an exact-one row](before-counting-a-signed-colour-once.md).

## Transfer

Let $m$ positive exact-one rows each contain three distinct Boolean names, with $`m\ge 1`$. Count only used names. Occurrences may be unbounded and the rows can be disconnected. There is an explicit linear-size transformation to **ordinary three-dimensional matching without any pins** with these properties.

* There are $`51m`$ triples, and $`17m`$ elements in each of three shores. Each element occurs three times and no two triples agree in two positions. In the cubic incidence graph every nonempty cut of size at most three isolates a single vertex.
* There is one extension per solution and a polynomial inverse. The underlying rows are recoverable up to names even given only the compact signed print, with its names, signs and row order scrambled. The count here concerns covers. Each cover still has the [independent majority-site lifts](which-prescribed-girth-covers-survive-in-the-signed-print.md) of the compact print.
* On the native exact-one equations, the reduction preserves refutation at every degree bound at least two over every field. It preserves existence of the coherent pair certificates defined below. One prescribed old bit can be made part of the equations at a further cost of three input rows.

Grant [Döcker and coauthors, Corollary 8.4](https://arxiv.org/pdf/2611.31145v1#page=33) on linear three-connected regular matching. Using its instances as positive scopes gives NP-completeness and counting completeness under the above cut restriction by a parsimonious further reduction. Grant also the [November 28 prescribed-girth argument, sections 1–4](https://github.com/kolinhuang0427/open-math-results/blob/4b2f97a9d9ae2fe971a91fdbc8f9bf414ed4acff/targets/docker-2611.31145-cubic-3con-3dm-girth/PROOF.md). Its visible attachments are enough for that classification. Our operation replaces the auxiliary zeros in [the pinned prism](capping-mixed-three-edge-cuts-by-pinned-triple-decisions.md) and preserves the absence of nontrivial three-edge cuts. No claim to priority or prescribed girth.

## Six auxiliary zeros at a time

Use the pinned prism as given, with $`9m`$ copies of old occurrences, $`6m`$ complementary names and $`6m`$ auxiliary zero names. Number the last two families $`Y_j,Z_j`$ starting at zero in their given cyclic orders. Write $`k=0,1,2`$ for the row colours. Each zero occurs once in each colour. Each incident row has exactly one auxiliary zero.

Take only the 30 planted rows in [the finite table indexed by eight](../experiments/testing_unique_matching_extensions_at_girth_eight_and_ten.py), without its Heawood graph. In the numbering of `planted_rows` there are ten names $D$ numbered zero through nine, followed by 26 names $C$. Every $D$ is one and every $C$ is zero, forced in degree two over every field by [the integral matrix test](when-two-moments-force-every-choice-in-a-girth-replacement.md#why-the-two-finite-extensions-are-rigid). That test uses only these internal rows for this conclusion. There are six special names missing each colour.

For every consecutive group of six zeros take a fresh table. Replace the old occurrence of the zero at offset $j$ in colour $k$ by the special name at position $`10+6k+j`$. All names now occur once per colour. The forced assignment and the old prism maps prove bijectivity. Internal rows are linear by inspection. No exterior row contains two table names. Two equal old pairs have not been introduced since the exterior uses each special only once. See [the transformation and cut checks](../experiments/freezing_six_prism_zeros_by_one_regular_socket_table.py).

The first two shores still have connected projection. The incidence subgraph of the internal rows in colours zero and one touches all 36 names and is connected, verified on 56 vertices. The two incidences of $`Y_j`$ in those colours see the groups of $`Z_j`$ and $`Z_{j+1}`$ respectively, so they link all tables in a circle. Every occurrence copy touches at least one such exterior row.

## Why no new three-edge cut appears

Inside one table omit the exterior edges and suppress each special name, now a degree-two vertex. This gives a simple cubic graph on 48 vertices with 72 edges. A direct fundamental cycle test finds 48 zero-sum triples of columns, all vertex stars, and no zero or repeated column. This is the same [cut test](capping-mixed-three-edge-cuts-by-pinned-triple-decisions.md#which-edge-values-cross-a-cut) as before. The 174-vertex control from the larger table passes as well. The smaller one suffices.

Consider a bipartition with at most three crossing edges in the expanded graph. Inside each suppressed table it can at most separate out one vertex, since every crossing path costs at least one edge. Round each entire table to the majority of its suppressed vertices, assigning that side to all six restored zeros. Define the following counts.

* $p$ counts minority vertices of suppressed tables. Each costs three disjoint crossings, and there can be at most one.
* $u$ counts special names on the minority side on paths incident to such a minority vertex. Let $v$ count the remaining special names that differ from their table majority. Each of these latter paths costs two crossings.
* $f$ counts crossings on the exterior edges at special names, $b$ all crossings away from all tables, and $R$ the cut size on the restored prism.

Then

```math
3p+2v+f+b\le3,\qquad u\le3p,\qquad R\le b+f+u+v .
```

In the old prism either $`R=0`$ or $`R\ge3`$. At zero, $`f=u+v`$ because the rest of the graph is monochromatic. At three, the singleton cannot be a grouped zero. No other vertex has all three incidences at zeros, so $`b\gt 0`$. Thus either the rounded graph is constant with at most one actual deviation, or the rounded graph has a singleton cut and there are no deviations. A rounded singleton expands to one vertex as it lies outside the groups. [AuxiliaryPrismCut.round](../lean/RoundingAnAuxiliaryPrismCut.lean) proves this last arithmetic implication from the stated inequalities and implications. It assumes the graph arguments. The clean check `cd lean && ~/.elan/bin/lean -t 0 RoundingAnAuxiliaryPrismCut.lean` on Lean 4.19.0 reports `propext`, `Classical.choice` and `Quot.sound`.

## Reading the old coordinates after mixing

Start with [the compact reader](../experiments/rainbow_matchings_in_the_compact_sat_source.py). On these prints it gives the three partitions up to relabelling, with the first two colours possibly exchanged. The saturation step used to pass from clauses to exact-one rows is charged separately [here](before-counting-a-signed-colour-once.md#two-inputs-to-the-proof-calculation).

[Enumerate a fixed table](../experiments/reading_the_frozen_tiles_without_the_original_triple_order.py) by the image of one of its names and a colour permutation. At each internal row touching an assigned name there is just one incident row of the required colour and at most two orders for its other names. Reject collisions and inconsistencies. The fixed connected pattern has 30 rows, so even the direct bound has only a constant factor per initial site. The proof of uniqueness uses a separate [exhaustive overlap check](../experiments/testing_local_overlaps_at_a_fixed_socket.py).

Suppose an embedding meets a true table. Anchor any one template name at an actual name of that table. Record a partial injection and names known to be outside. For a template row through a mapped name the corresponding colour either has a host row inside the table, or the image is exterior. Inside, both other names must map by one of the two bijections, consistently with already recorded facts. Outside, both must be exterior because an exterior row contains at most one table name. Continue on rows incident to each newly mapped name. Forget all restrictions between entirely exterior rows. These weakened tests cannot exclude a real overlap. For every one of the $`6\cdot36^2`$ initial choices, the finite recurrence either rejects or finishes with the entire identity map in the original colour order. This also rules out automorphisms of that coloured pattern. A candidate disjoint from all actual tables could use only pure copied old rows, which are disjoint and cannot support even the three incidences of a single $D$. Thus every table and its positions are identified on the promised input.

Remove them. The equations meeting a zero are now binary complement links between occurrence copies and $Y$ names. The untouched rows mark the occurrence side of each connected component. Each such component is exactly one old variable, by the identity and cyclic shift of the prism. Collapse it and divide the multiplicity of each untouched scope by three. This recovers the original system, including repetitions. Conversely the table assignments and the two sides of each component recover every new name. No assertion about recognizing arbitrary similar-looking data is required.

For a cubic source having distinct scopes, write its old scopes in three consecutive colour classes before compilation. We recover these classes too. The occurrences of each old name have offsets zero, one and two in order. A first-half $Y$ sees three copies whose untouched rows have the **same** collapsed scope. A second-half $Y$ sees two such copies and the cyclic predecessor, which comes from a different scope. This identifies the first half without its indices. Its colour-zero row uses the unshifted special position, so the recovered position within the group of six, reduced modulo three, gives the old colour. Check that the reconstructed three partitions reproduce exactly the recovered scopes. This is the information needed by the matching reader beyond an uncoloured exact cover.

## No external pins in the decision call

For each prescribed bit use private partners in the three rows

```math
(a,b,c),\qquad(a,b,d),\qquad(a,c,d).
```

Put the old bit at $a$ when requesting one and at $b$ when requesting zero. Row differences give $`b=c=d`$, then exclusion $`bc=0`$ and Boolean reduction force these names to zero and $a$ to one. These steps take degree two over any field. Every prescribed value has a unique extension. [Compiling after this step](../experiments/asking_an_unpinned_triple_decision_on_the_same_equations.py) on $s$ requests uses $`51(m+3s)`$ triples. Thus even the adaptive calls of the [nested reduction](capping-mixed-three-edge-cuts-by-pinned-triple-decisions.md) may ask only for unpinned decision, at a constant cost per added pin in each call. This does not provide the decision procedure.

When a single positive trial has already been imposed on a cubic source, append these three rows last. After collapsing, the requested name now has six occurrences, its three fresh partners have two each, and all others still have three. [Check the three rows directly](../experiments/reading_a_single_request_already_inside_the_unpinned_rows.py) and recover the requested name. In the first half of the prism the positions for later old names have moved by a multiple of three. The first three positions of the requested name still label its old colours. Its cyclic predecessor is different at every position, so the same first-half test and colour recovery apply after skipping the three extra scopes. The direct recognition assertion for an embedded trial uses this positive layout. Arbitrary signs of a requested value are allowed in the forward compilation.

## Native proofs, conditional tables and raw clauses

Given any old pin, evaluate each new name as an old literal or constant. In the three optional rows keep the old name as itself and fix its partners. Each pulled-back axiom follows through degree two from the old axioms including the pin. This includes row sums, pair exclusions and Boolean equations. A proof pulls back line by line, multiplying by an affine literal using linear combination and multiplication by a variable. In reverse, the degree-two table calculation forces the zeros. Linear links then equate the copies, the untouched rows give the old equations, and any imposed pin follows through degree two. For exclusions replace one representative at a time by a copy using multiples of the equalities. These two simulations prove the stated degree equivalence.

Use the coherent test of [the 39-element case](a-false-colour-with-signed-and-nonnegative-pair-weights.md#which-feasibility-tests-agree). Its nonnegative homogeneous pair matrix has unit mass after scaling, with row sums, exclusions, diagonal identities and pin. A supported signed integral matrix has mass one. For each positive choice there must also be a signed integer conditional vector satisfying all scopes on its actual positive support, agreeing on conditional zeros and ones. Existence passes both ways. Forward, substitute the literals and constants on both axes. A complement is the sum of the other two choices of an old row through the name. This gives the support implication for the integral mate and lets any positive constituent provide the conditional vector. For a constant one use any live choice of an old row, and for a constant zero there is no probe. In reverse the table's forced zeros hold on the diagonal by the pair calculation. Nonnegativity and row sums make each zero diagonal's whole row zero. Exclusions in the optional rows similarly give the pin. Thus the positive matrix enforces all equalities of copies against every column. The supported signed mate and the conditional vectors obey every forced zero and the same linear links, so restriction to representatives gives the old test. Existence alone is asserted for signed data.

## Decisive tests

[Joint signed replay](../experiments/solving_the_three_hidden_trials_on_the_unpinned_prism.py) at seeds 37 and 38. Each backend receives the publicly restored coordinates. Each returned signed word is checked on all clauses.

| Starting options | Printed clauses | Result on both signs |
| --- | ---: | --- |
| 117, external requests | 29,835 | Covers at choices zero and two, none at one |
| 117 plus an embedded trial | 30,600 | Six, zero and six covers respectively with no supplied request |
| 144, twin edge copies | 36,720 | The restored parity mates agree, a word for the alternative verifies |
| 324, two tori of width three | 82,620 | Covers at zero and one, none at two |

On the embedded false trial the 6,120 triples have no pin. The [integer replay](../experiments/carrying_the_coherent_false_pin_through_the_prism.py) checks all 111 old conditional vectors and the two matrices of masses 65,529 and one. On extension, 2,916 positions are positive. Over the binary field the native refutation degree is exactly three by the transfer. In the printed system every pure scope meets any third-shore group at most once by linearity. Thus the [exterior-clause isolation test](before-counting-a-signed-colour-once.md#what-cap-three-misses-on-the-existing-signs) rules out degree three there, even with the false trial already embedded. For each sign we checked 8,160 separating cubes locally. Outside the chosen group every local block uses the selected rare bit. Each pure row loses at most one incidence. Within the group, varying the three majority sites in each omitted clause gives the alternating sum of absolute value one only on that clause. The small case matches all 68 direct cube tests.

For the [twin graph](../experiments/twin_edge_copies_in_a_cubic_signed_colour_pin.py) we reconstruct compact rows from the restored source before applying its native parity test and cover recipe. For the two tori, the direct [two-parity reader](../experiments/choosing_one_signed_cover_by_two_matching_parities.py) declines the enlarged display at its identification test and succeeds after restoration. It needs no basis of all covers. Its terminal path assumptions remain in force. For both external three-request trials, forcing the selected request adds no loss and either alternative loses exactly one clause under that same word.

At `090b876b4` run the transformation, local overlap check and joint replay from `experiments` with Python 3.14 and the parent dependencies. The clean archive gave 1,755 pin patterns on the small inputs with 766 positives, including disconnected rows and repetitions. A name used twelve times was checked separately. There were 1,296 direct tests of the embedded pins. The nine-option Latin example took 11 unpinned decisions of sizes 459 through 1,836 across the open and contradictory trials. The two 29,835-clause signs passed the original probes. Both shortened 3,144,952 calls passed with 270,336 paired with 306,240 and 306,242. The heavy case declined. Odd parity, the 2,048-assignment control and both Markdown checks passed.

The visible three-edge cuts and explicit auxiliary pins are gone. The public finite table still reveals the original instance, so arbitrary source selection remains the unresolved step. This result neither derandomizes an unrestricted algorithm nor proves a class separation.
