# Signed two-use prism ports as general perfect matchings

[The serial merge](signed-exact-one-choices-at-a-merged-serial-prism-marker.md) reuses the signed path construction below at unit weights, after a different input projection. Exact matching feasibility supplies one group for the conditional sampler. This application needs no external approximate counting theorem.

**Claim (family 947).** Start with the homogeneous measured prism of [the two-name problem](deciding-sat-from-two-unobserved-physical-names-of-a-planar-prism.md), on the registered frame with some original ground state surviving. The inputs are the original numbered clauses, the named frame values and measured signs of disjoint pairs. The following polynomial test may certify either old shore empty. On each shore left, count occurrences of recovered bits in the nonunary local choice tables and the remaining parity equations. Require at most two per bit, counting even a one-term parity as a use. There is no restriction on signs, bipartiteness, genus or component width.

For accepted inputs, a polynomial construction reduces the two ground masses to counts of perfect matchings of ordinary unweighted simple graphs, with known integer factors. Conditional on the external counting theorem below, a classical sampler gives the whole ordinary named exterior within TV \(\epsilon\) in expected polynomial bit time in input length and \(1/\epsilon\). Its two-name marginal has the same bound. One can fill the private names and score either literal layout. A draw need not pass the native SAT cutoff.

This extends the [bipartite matching reader](sampling-weighted-perfect-matchings-in-the-measured-planar-sat-prism.md) at 5cc82782. It also works on explicitly supplied affine observations when the same recovery test succeeds. All the changes of sign below use disjoint physical pairs. Auxiliary one-bit pins in the exact marginal check are separate.

## Acquire the tables on each shore

Use the earlier inverse of the numbered clauses, frame and [affine fiber](disjoint-pairs-of-physical-names-at-the-original-planar-sat-ground-level.md). It gives a logical parity system of rank \(s\) on \(N\) sites and the same number of physical lifts for each compatible logical word. This step also gives the two alternating old assignments of the connected homogeneous prism. Do the following twice. A structural rejection on either shore rejects the test unless that shore was already proved empty.

For each old edge list its three literal 12-bit ground fillings at the fixed ends. Each interior coordinate is constant or equals a state indicator up to a flip, by taking its majority as offset. Substitute those expressions and the old bits into the affine equations. Cancel repeated terms over \(\mathbb F_2\), retain each used indicator once, and first solve the equations treating all indicators as independent. Inconsistency proves this shore empty. Otherwise write each indicator as
\[
 y_j=c_j\oplus \langle m_j,t\rangle .
\]
Here \(t\) consists of free indicator coordinates. Group equal nonzero \(m_j\) under one bit \(z_{m_j}\), keep all the offsets and substitute constants for zero masks. Each unit mask occurs. Impose one more row per mask of weight at least two,
\[
 z_m\ \oplus\ \bigoplus_{i\in m} z_{\{i\}}=0 .
\]
Thus the grouped values encode precisely the solutions to the indicator equations and each solution has one encoding. The chosen elimination order can affect recognition.

On each old edge key its three fillings by the incident grouped bits. Discard fillings that give a wrong constant or disagree on repeated occurrences. Keep the lists of fillings, including all their multiplicities. Propagate constant coordinates of these tables, substituting into all parity rows as well. Empty tables and wrong constant checks prove emptiness. Each remaining table with

* zero bits contributes the size of its list,
* one bit gives two positive integer factors, one for each value,
* two or three bits must pass the following explicit test.

Look for a binary center \(b\) such that the keys are the single flips of \(b\), optionally including \(b\) itself in arity two. This includes opposite corners alone in arity two. A surviving binary table has no constant column, so two keys are opposite and three keys omit a corner. In arity three the three varying bits refer to the three distinct indicators of the edge. Their keys are single flips of the offsets. The implementation checks the key set rather than relying on a promise about it.

At this stage each bit has at most two uses as specified in the claim. An isolated bit with accumulated unary weights \(U(0),U(1)\) gives a scalar \(U(0)+U(1)\) and an independent draw proportional to those weights. A nullary parity must have target zero. In particular this retains the old unary relays of unbounded multiplicity without charging them as further incidences.

## Build an unweighted simple graph

For a nonunary table put one vertex with incident occupancies \(z_i\oplus b_i\). It demands exactly one occupied incidence. If the table also allows its center, add a private free slot, occupied precisely at the center. Assign the list size for each key as an integer factor on the corresponding occupied slot. All these separate factors and the unary ones lie between one and three.

For a parity of arity \(k\), use \(k\) triangles. Each has one slot and two carry positions. A triangle can be matched internally with prescribed external usage exactly when an odd number of its three vertices are used externally, and the completion is unique. Join consecutive carries by one edge, start with carry zero, and require final carry \((k\bmod 2)\oplus t\) for desired XOR \(t\). A leaf enforces final one and absence enforces zero. This also forces a single bit correctly at \(k=1\). The empty construction works at arity zero just for target zero.

For each bit with two ends, add the XOR of its two offsets to the XOR of all required row parities, counting each table as odd. The result is precisely the required parity of the loose occupancies, since twice-used bits cancel. End the loose slots, including the private center choices, on a single parity row with that target, copying the occupancy at each loose end. It adds one extension, and works even when no loose slot remains.

A path between ends with offsets \(a,b\) has odd length if \(a=b\), even otherwise. Alternating edge use from first occupancy \(z\oplus a\) gives final occupancy \(z\oplus b\). On a link active exactly for a specified value of \(z\), realize a factor \(m\) by replacing the link with \(m\) internally disjoint three-edge paths. If unused, every middle edge is required. If active, precisely one path uses both endpoints. There is no way to consume just one endpoint. Use path length \(2f+3+(a\oplus b)\) for \(f\) factors. Number links from zero, leave the first for readout and realize factor \(j\) for value \(v\) at link \(2j+1+(v\oplus a)\), \(0\le j<f\). A plain single edge suffices for equal offsets without factors if no parallel edge results. The new vertices are private. This construction has size linear in the recovered incidences and local lists, even for exponentially large products of unary factors.

Consequently the exact ground mass on this shore is
```math
 C\,\#\mathrm{PM}(G),
```
where \(C\) is the product of nullary list sizes and the isolated-bit sums. Each projected choice has exactly its required multiplicity. Read each bit by its first edge and offset, draw isolated bits and then choose independent uniform fillings from the corresponding lists. Discarding any detour labels during this redraw preserves the uniform law on actual ground words. Blossom feasibility certifies zero counts, including after either endpoint of a proposed matching edge has been fixed together with its mate. The empty graph has count one.

The [Lean 4.19.0 check](../lean/PrismMatchingParity.lean) proves triangle_count, chain_count, pinned_chain and detour_count on the local counting recurrences. Running `lean --trust=0 -DwarningAsError=true lean/PrismMatchingParity.lean` gives no axioms for each. The reduction from clauses and the mixing theorem remain paper arguments.

## Cost of both shore weights and the positive-temperature draw

**LM-GPM, external preprint.** I use [Liu and Meng, Theorem 1.1, page 2, October 19 version](https://arxiv.org/pdf/2610.26803v1#page=2), which attributes the theorem to [OpenAI, September 23 manuscript](https://github.com/openai/math/tree/main/preprints/A-Fully-Polynomial-Randomized-Approximation-Scheme-for-Perfect-Matchings-in-General-Graphs-September-23-2026). For a finite simple graph and rational \(0<\eta,\delta<1\), it gives a nonnegative rational count estimate with multiplicative error \(1\pm\eta\) except with probability at most \(\delta\). Worst-case time and fair bits are polynomial in total input length, \(1/\eta\) and \(\log(1/\delta)\). The input to this external result here is unweighted. I checked the stated premises. This record does not independently verify its mixing proof.

Let \(S\) be the total graph order on surviving shores. Use
\[
 \eta=\epsilon/[64(S+1)],\qquad \delta=\epsilon/[64(S+1)^2] .
\]
Return zero exactly when infeasible, otherwise clip to the integer-count range \([1,(h-1)!!]\) at order \(h\). Compute one weight per shore including its scalar. To unrank a matching, choose a vertex and weight each possible mate by the count after deleting the pair. Select proportionally and continue. There are at most \(2+S^2/2\) distinct estimates along the run.

As in the bipartite construction, put \(q=w^{2N+31}\) and \(H=2^{N-s}q<1\) at the registered weight. Cache the shore weights. Race their sum clipped to \([1,2^{N-s}]\) against \(H\). In the ground arm, choose a shore proportionally and unrank. In the other arm, sample a uniform compatible logical word, reject gap zero and accept gap \(d>0\) with probability \(q^{d-1}\). Restart on rejection. The exact relative weights at acceptance are one on each ground word and \(q^d\) on each positive-gap word. The number of attempts has mean at most \(1+H\), even on bad estimates. In particular ground unranking is run only once. Apply the uniform affine lift afterwards.

For an adaptive error bound couple to a process replacing each failed estimate by the truth on its first use. The probability of any replacement is at most \(\epsilon/32\) by fresh conditional estimates at each new minor. Every normalization in the replaced process changes a likelihood ratio by at most \(\exp(4\eta)\) in either direction. The race counts once, since the accepted split compares the clipped ground estimate with the same true positive-gap partition mass in both processes. The shore choice counts once and at most \(S/2\) matching steps remain. The ratio bound holds for every history, hence also for mixtures. The final TV error is at most \(\exp(\epsilon/8)-1+\epsilon/32<\epsilon\). Arithmetic uses polynomial-length counts, powers and products. Uniform choices below a given integer cost an expected polynomial number of fair bits.

The [unweighted implementation](../experiments/general_graph_perfect_matching_counts_for_prism_ports.py) at 860ec28b follows Sections 3–5 and Appendix A.1 of LM-GPM. It uses exact rational decisions at expected bit cost in place of truncated simulation. It computes the max-min completion (4.1), runs the replicated chain with refreshes, swaps and symmetric two-edge switches, marks virtual edges and estimates the annealing ratio and the one-hole observables from the same batch. The grid update (5.6) bounds the next scale even on bad estimates. The mixing budget is enormous. The [finite update checks](../experiments/check_general_matching_marked_updates.py) covered 225 pair states, 1,785 proposal supports, 618 marked updates and the exact complete-graph shortcut at 36 vertices. They did not run the asymptotic schedule.

## Literal discriminator

The [signed reader](../experiments/signed_prism_ports_as_general_perfect_matchings.py) and [independent three-fill census](../experiments/check_signed_two_use_matchings_on_both_prism_shores.py) at 5447bbec use the graph order threshold 48 for an exact recursive counter. The finite named mass comparisons all use exact counts. Local tests compare all projected multiplicities in 79 cases, including empty and unary checks. The old five-by-five relay gives 66, two reversed incidences on that graph give 81 and a single reversal empties both shores. The Petersen case gives 54. The bipartite reader declines the two reversals and Petersen, although the earlier bounded-width comparison still solves these finite cases.

On an even four-prism with twelve old edges use ten as service rows. Place the Petersen graph on one old shore and the pentagonal prism on the other. For each row use its designated opposite partner (index shifted by five) as the first choice and the two other neighbors as the other choices. The corresponding three positions on an inactive shore are constant \(1,0,0\). Thus both sets of comparisons can be imposed on distinct named bundles. For the first two tests omit the Petersen comparison \(2,3\), which follows on the original signing by even total parity. Flipping \(6,9\) forces the omitted comparison to disagree on the active shore and excludes the other shore. A duplicate of the first choice at vertex zero has fourteen internal physical pairs with signs absorbing its offset. Read the remaining two names. There are \(29\cdot30+14=884\) measured pairs. The two layouts give physical addresses \((288550,295613)\) and \((360663,381024)\). Within each layout the two measurements keep every pair and change just one target.

The third test restores the omitted comparison and joins the first five Petersen comparisons into one ten-bundle XOR. Link consecutive bundles cyclically with two distinct names per bundle, using the other 28 names as fourteen internal pairs. The sign sum absorbs the offsets. This case fails the earlier pairwise indicator recognizer, and the receiver finds a genuine ten-term row.

| Observations | Petersen mass | Other mass | Joint cells \(00,01,10,11\), common scale | Ground XOR probability |
| --- | ---: | ---: | --- | ---: |
| Omit one | 54 | 99 | 36,117,117,36 | \(13/17\) |
| Flip one | 72 | 0 | 72,0,0,72 | \(0\) |
| Join five | 891 | 99 | 594,396,396,594 | \(2/5\) |

The checker enumerated \(3^{12}\) choices on each shore, then imposed the two readout pins for each of the four outcomes. Each nonempty lifted cell has half the previous affine multiplicity per logical word. Positive-gap probability is below \(2^{-1000}\) in each instance.

Both signed unit-repeat files (563,160 and 741,000 clauses) were decoded and scored. Registered scoring retains shared sites and assigns fresh pivot and private names at each of 335 copies. The following full literal losses come from 178,676 pivots, with cutoff \(502526.25\) in each layout. The first pair of losses forces the ground arm and the indicated shore on the unflipped observation. The last pair uses ordinary sampler draws before and after flipping a target.

| Layout | Named sites | Clauses | Two conditional losses | Two ordinary losses |
| --- | ---: | ---: | --- | --- |
| Bare | 53,799,717 | 101,845,320 | 483285,507070 | 495010,510085 |
| Decorated | 69,880,557 | 134,007,000 | 487087,479717 | 495797,493452 |

The second bare word in each pair fails that cutoff. The probability comparison concerns the measured exterior law.

## Growing comparison and remaining bridge

Replace spoke \(4,9\) in both service graphs by a common relay. Choose a connected cubic graph on \(r\) vertices with \(m\) edges, cut one nonbridge, turn each vertex into a triangle and attach the cut ends in place of the spoke. Odd external degree is necessary and sufficient at each triangle. Since \(r\) is even, summing requires equal boundary bits. Conversely, connectedness gives incidence rank \(r-1\) over the binary field, so either common bit has \(2^{m-r}\) extensions. All external links together supply the designated first choices. The two masses and all joint cells scale alike, also allowing a common power of three from spare old edges.

Take the cubic expansion of an even toroidal grid from the bipartite predecessor. Contracting the triangles and the original expansion squares recovers a toroidal grid minor, using the path in the original core between the attachment points to replace the cut link. The new service graph has odd cycles and unbounded treewidth. The checker verifies the exact factor four on a tetrahedral relay, and recovers connected nonbipartite graphs with 202, 442 and 778 service rows, on logical observations. The full numbered controls above are separate finite tests.

For the original two-name investigation, fanout after grouping is the remaining issue. A bit already in two services cannot also supply an arbitrary parity check here. General measured instances can reuse many such bits. An efficient quantum sampler for the unrestricted original two-name promise at fixed TV error strictly below \(1/2\) would give \(\mathrm{NP}\subseteq\mathrm{BQP}\) by the earlier transfer and hence \(\mathrm P=\mathrm{NP}\) under the external premise \(\mathrm P=\mathrm{BQP}\). This restricted classical construction leaves that implication open.
