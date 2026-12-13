# Disjoint pairs of physical names at the original planar SAT ground level

**Theorem.** Give the sampler an ordinary numbered SAT prism, its observed frame and an additional list of signed XORs of two free Boolean names. Every name occurs at most once in the entire list. At the registered positive temperature, uniform polynomial-time quantum sampling to total variation \(1/4\) on this family is equivalent to \(\mathrm{NP}\subseteq\mathrm{BQP}\). The lower direction already holds when the evidence preserves the unmeasured minimum, a compatible original ground can be constructed, and a passing native word can be constructed in polynomial time. With the external premise \(\mathrm P=\mathrm{BQP}\), existence of this sampler is equivalent to \(\mathrm P=\mathrm{NP}\). Existence remains open. With arbitrary individual-name pins on the same homogeneous prism, an exact classical sampler takes expected polynomial time, including when the pins raise the minimum. [Prior 60-name measurements](independent-set-sampling-at-the-unmeasured-planar-sat-ground-level.md) · [Numbered construction and unary sampler](../experiments/disjoint_name_pairs_at_the_original_planar_sat_floor.py)

## What a matching measures

The receiver acquires the thirty free names of every logical spin, its parity offset, the pinned frame and the underlying ornamented prism from the signed native rows. Form a multigraph on the \(N\) free bundles. An observed physical pair is an edge, including a loop for a pair inside one bundle. A component is saturated if every physical name in it belongs to an observed pair.

An XOR of observed equations descends to the spins exactly when its support is a union of whole bundles. Since the observed pairs are disjoint, choosing one name forces its mate. Choosing its bundle forces all thirty names. Thus the only such supports are unions of saturated components. Conversely, summing every equation of a saturated component gives its logical spin XOR with the known naming offsets. These component checks have disjoint supports. With \(E\) observed pairs and \(s\) saturated components the residual spin rank is \(s\), the rank on the naming choices at fixed spins is \(E-s\), and every compatible spin word has exactly
\[
2^{29N-E+s}
\]
named lifts. This counts every observed pair, including loops and parallel edges. If every component has an uncovered name, one original spin draw followed by the uniform affine lift samples the entire conditional law exactly. A parity of two physical names can have a different effect when all thirty lanes in a component are observed. [Signed normalization and affine lifts](../experiments/named_parities_on_observed_planar_sat_fibers.py)

## Realizing a graph using each port once

Let \(G\) have \(n\) vertices, \(m\) edges and degrees \(d_v\). Use an even circular ladder with \(M\) old edges and \(h=2M/3\) old vertices. At its two original minimum shores each edge has exactly three twelve-bit fillings. At old endpoints \(01\) the actual words are \(793,1177,2201\). At \(10\) they are \(794,806,838\). In order they have the following digits.

| Physical spin coordinates | Values on the three fillings |
| --- | --- |
| Two leaves on the active ornament | \(00,10,01\) |
| Its two twins and root | \(110,001,001\) |
| The two leaves on the inactive ornament | \(00,00,00\) |
| Each middle site | Its opposite old endpoint on all three |

The active leaf positions are \(10,11\) for \(01\) and \(5,6\) for \(10\), with zero-based indexing. The respective twin, twin, root triples are \(8,9,7\) and \(3,4,2\). The earlier energy calculation enumerates all 4,096 local assignments. Lean checks these port values directly against the proven lists of minimizers. [Original local energies and port declaration](../lean/MeasuredPlanarOrnamentCodes.lean)

Choose one old shore in the reduction. Reserve three edges. On the first reserve edge, take both inactive leaves. Set them equal, by separate equations, to a middle site on each of the next two edges whose value on the chosen shore is zero. All \(3^3\) fillings survive there. On the other shore those middle sites are one and the same leaf pair has become active, where \(11\) is absent. This selects the shore with two disjoint comparisons.

For each vertex use an even chain of \(c_v=2\max(1,\lceil(d_v-2)/2\rceil)\) source edges. On a source write the triple as \((A,A,1-A)\). Its multiplicities at \(A=0,1\) are \(2,1\). Use one distinct port from each end of a chain link, with the signed equation enforcing alternate values \(A=x_v,1-x_v,x_v,\ldots\). Whatever \(x_v\), the chain then has \(2^{c_v/2}\) fillings and \(3c_v-2(c_v-1)=c_v+2\) unused ports. This covers \(d_v\), including at an isolated vertex. For each edge \(uv\) of \(G\), allocate one service edge and identify its two active leaves with \(x_u,x_v\) at unused source ports. The signed identifications take account of the root complement and the alternating orientation. Exactly one service filling accepts each allowed pair \(00,10,01\). All source, guard and service comparisons have distinct logical endpoints. A decoder can also read a used port. Reading an output imposes no further equation.

Put \(c=\sum_v c_v\), \(U=M-3-c-m\ge0\). The number of logical comparisons is \(t=2+c-n+2m\). Replace **each** by thirty disjoint two-name equations between the sorted names of its two bundles. Give the first pair the target corrected by the two naming offsets, and give the remaining pairs target zero. Their XOR recovers precisely the requested spin comparison. At fixed compatible spins the thirty pairs have \(2^{29}\) assignments in place of \(2^{58}\). There are \(s=t\) saturated components and \(E=30t\). The exact conditional logical ground count and each logical ground's physical multiplicity are
```math
g=3^{U+3}2^{c/2}\#\mathrm{IS}(G),\qquad 2^{29(N-t)},\qquad N=h+12M.
```
Every independent set has identical projected weight. The empty set supplies an explicit original ground, and the unconstrained ground count is \(g_0=2\cdot3^M\). The probability of the physical evidence in the original uniform ground law is \(2^{-29t}g/g_0\).

## Positive temperature, verification and the unary boundary

At \(R=2N+31\), the registered energy parameter is \(q=w^R\) with the original rational \(w<2^{-7}\). Above the common integer floor the total relative logical mass is at most \(2^Nq\) in either ensemble. The positive-temperature evidence is consequently the ground evidence times \((1+\tau/g)/(1+\tau_0/g_0)\), with both \(\tau,\tau_0\in[0,2^Nq]\). The registered physical representation has polynomial length. It may be expanded, or its exact repeated native clauses may be generated address by address. Preparation of an independently supplied hot program has its own input cost.

Replace each original graph vertex by \(n+6\) nonadjacent copies, with all cross edges for each original adjacency. Occupied groups in the uniform independent set have activity \(2^{n+6}-1\). The probability of a smaller-than-maximum occupied set is at most \(2^n/(2^{n+6}-1)<1/32\). After the thermal error and a \(1/4\) sampling error, the decoded maximum has probability greater than \(2/3\). Check its size and independence on the input graph. The reverse implication follows from approximate NP-oracle counting of integer-weighted named prefix extensions, with enough accuracy per conditional bit and amplified NP calls. It applies to every feasible instance, regardless of the availability of a minimum. [Named-prefix upper bound](exact-cover-in-the-measured-ordinary-word-of-a-homogeneous-planar-sat-prism.md) · [Stockmeyer's approximate counting](https://doi.org/10.1137/0214060)

The native constructor has lane rank \(r=29t\). Since \(c_v+2\ge d_v\), \(3t\le4M\), so \(r/N\le58/19\). Its guaranteed loss is at most \(44N+R(7r+N)/4<45P/16\), with \(P=(7R/2+3)N\) at registered \(R\). A compatible spin vector follows by binary elimination. A supplied sampled vector can also be held fixed during the repair, preserving the decoded independent set. The repaired naming distribution need not have the conditional Boltzmann weights. [Native repair with full physical verification](rank-of-named-measurements-and-native-passage-on-the-planar-sat-source.md)

For unary observations, \(k<30\) pinned names in a free bundle leave \(2^{29-k}\) fillings at either spin. All thirty pins fix its spin. Inconsistent repetitions or frame values are detected by the affine reader. Sum the permissible unmeasured ground multiplicities on each old shore, multiplying the surviving local filling counts, and sample a shore with those integer weights. This first test applies to any homogeneous connected bipartite cubic old host covered by the two-shore theorem. On an even prism it also has a polynomial fallback when both shores are excluded. Sum each edge's 4,096 local assignments subject to its individual spin pins at each endpoint pair, keeping its minimum, count and minimizing words. Add the old unary costs and eliminate successive rung pairs. On prisms longer than four, the rungs are exactly the edges on two squares. The two resulting rails give a cyclic column order, with the initial or closing column and a current pair forming the width-four boundary. The cube has eight old sites. The implementation verifies its actual width and uses conditional recounts to sample an old word and its compatible minimizing local fillings. The ground count has \(O(N)\) bits and each recount uses polynomial work. In either case use the existing exact ground/uniform-tail race and the uniform affine lift. The expected proposal count is at most \(1+2^Nq\), and all energy-test integers have polynomial bit length. [Two-arm draw and counting routines](../experiments/conditioned_cyclic_planar_sat_spin_words.py)

## Same numbered instances

On the registered six-sided prism both layouts had \(P=389{,}310\), cutoff \(1{,}094{,}934.375\), and original logical floor \(-96\). A four-vertex star and path used 360 measured pairs on 720 distinct original names. Both had \(t=12\), lane rank 348, and \(2^{6264}\) named lifts per compatible spin vector. Their counts were \(314{,}928\) and \(279{,}936\) against \(774{,}840{,}978\) before observation. Mapping the output taps through the received signs and summing every minimizing phase gives exactly 34,992 logical witnesses for each of the nine star sets and for each of the eight path sets. The ground evidence probabilities were \(2^{-348}(8/19683)\) and \(2^{-348}(64/177147)\). The verifier used the largest decoded set in 32 independently generated registered words per sample case, and then used the incumbent parity-preserving repair on that same vector.

| Layout | Input | Maximum set returned | Sample loss | Repaired loss |
| --- | --- | --- | ---: | ---: |
| Ordinary | Star | \(1,2,3\) | 1,144,966 | 35,093 |
| Ordinary | Path | \(0,3\) | 1,100,162 | 38,015 |
| Decorated | Star | \(1,2,3\) | 1,162,951 | 45,286 |
| Decorated | Path | \(0,2\) | 1,138,114 | 41,877 |

Each return was checked against its pins, measurements and 221,906,700 ordinary or 291,982,500 decorated literal clauses at their physical multiplicities. Removing one pair per saturated component restored rank zero on both layouts. Sixty individual named pins fixing adjacent old endpoints to zero removed both old shores. The width-four fallback sampled the new floor \(-95\) with 6,198,727,824 minimizing logical words, independently confirmed by the marked energy histogram. The tests also compare 45 signed matchings and their single-pair deletions per layout with binary elimination, including loops, and compile all 1,024 simple five-vertex inputs. Family 947. [Full replay](../experiments/check_disjoint_name_measurements_on_the_original_sat_prism.py)
