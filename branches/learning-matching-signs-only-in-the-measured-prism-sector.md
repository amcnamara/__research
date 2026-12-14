# Learning matching signs only in the measured prism sector

[Six conflicting signs on a serial image](a-reused-parity-on-the-merged-serial-prism-guard.md#a-noncut-bit-invisible-to-the-degree-equations) defeat this sign fit even though one extra parity is decidable by deterministic matching. The latter test supplies a witness for the serial sampler.

**Result for family 947.** The two unobserved names [come with the signed clauses, frame pins and actual disjoint measured pairs](deciding-sat-from-two-unobserved-physical-names-of-a-planar-prism.md). Use the [two-use matching reduction](signed-two-use-prism-ports-as-general-perfect-matchings.md) with the [additional measured parity rows](planar-matchings-with-parities-on-reused-prism-ports.md). Keep the homogeneous old prism, survival of at least one original minimum and the registered temperature. This test drops planarity. On each recovered shore with a perfect matching before the extra equations, assume the following condition.

Order the vertices. For a perfect matching $M$, let $Q(M)$ be the parity of pairs of edges with interleaving endpoints. After grouping equal or opposite indicators and eliminating degree equations, let $`L(M)=\bigoplus_{e\in M}\ell_e`$ have $k$ coordinates, with measured target $b$. There must exist binary $`c,a_e`$ such that

```math
                  Q(M)=c+\sum_{e\in M}a_e
                  \quad\text{whenever } L(M)=b. \qquad (1)
```

A shore ruled out by an inconsistent linear row is discarded. A sector without matchings satisfies (1) vacuously. Both the graph and the labels come from the input. No orientation, embedding, cut structure or sign coefficients are supplied.

There is a randomized sampler of the complete thermal exterior, hence also the two specified names, within total variation $`\epsilon`$ in expected $`2^{O(k)}\mathop{\mathrm{poly}}\nolimits(|I|,\log(1/\epsilon))`$ bit time, taking the maximum $k$ of the shores. The receiver checks a public rank limit, logarithmic by default. One high probability event gives **exact integer** masses, every adaptive prefix mass and the exact law of the subsequent draws. The earlier [actual-matching sign lemma at 043cbf79](learning-pfaffian-signs-on-actual-matchings.md) learns one expression $`a_0(M)+\sum_i L_i(M)a_i(M)`$ with affine coefficients on all matchings. That identity implies (1) by substitution. A ten-vertex input below separates the two tests even after pruning every edge that never occurs in a matching of the requested sector.

## Learning a sign from a prescribed syndrome

Use the earlier characteristic-two monomial test, with the extra step of extracting one syndrome **before** fitting. The recovered graph is simple, including the paths used for signed copies and multiplicities. Test unrestricted matching existence first by ordinary maximum matching. For $n$ vertices, $m$ edges take a binary extension field $K$ of the smallest power-of-two size $`q_0\ge16\max(1,n)`$. Exhaustive irreducible-polynomial search and a generator table are polynomial at this size. Work over the commutative group algebra
```math
       R=K[\mathbb F_2^k],\qquad E_u E_v=E_{u+v}.
```
For $`x=\sum x_u E_u`$, write $`\pi(x)=\sum x_u`$. Since $`x^2=\pi(x)^2 E_0`$, an element is a unit exactly for nonzero augmentation and its inverse is $`x/\pi(x)^2`$. Each ring operation costs $`2^{O(k)}\mathop{\mathrm{poly}}\nolimits(\log n)`$ after setup.

Give edge $e$ entry $`X_e=t_e E_{\ell_e}`$ in an alternating matrix $B$. The $`t_e`$ are independent uniform field elements. As a formal polynomial the Pfaffian in characteristic two is $`\sum_M t^M E_{L(M)}`$. For each binary polynomial $f$ among $`1,x_e,Q`$, obtain the field value
```math
                      T_f=\sum_{M:L(M)=b} f(M)t^M.
```
Indeed a disjoint edge monomial asks for the product of its entries times the Pfaffian of the remaining principal minor, followed by coefficient extraction at $`E_b`$. Expand $Q$ into crossing pairs. Distinct matchings have distinct monomials, even if every evaluated weight happens to coincide.

The [program](../experiments/learning_nonplanar_pfaffian_signs_only_on_the_measured_prism_sector.py) skips a draw if $`\pi(\mathop{\mathrm{Pf}}\nolimits B)=0`$. Otherwise one Pfaffian and inverse suffice. A nonsingular augmented matrix always has a unit pivot in its first row. Simultaneous row and column swaps, pair elimination and the alternating Schur complement compute the Pfaffian. Ordinary unit-pivot row elimination gives the inverse. For endpoint set $U$ of size two or four the complementary minor is
```math
            \mathop{\mathrm{Pf}}\nolimits B_{\bar U}
              =\mathop{\mathrm{Pf}}\nolimits B\ \mathop{\mathrm{Pf}}\nolimits(B^{-1})_U .
```
Here all signs disappear. To see the identity, start with generic skew entries over the rationals and move $U$ last. Congruence by a unit triangular matrix eliminates the off-diagonal block, leaving $`B_{\bar U}`$ and its Schur complement $S$. The inverse block is $`S^{-1}`$, whose Pfaffian is $`\pm1/\mathop{\mathrm{Pf}}\nolimits S`$ by squaring and taking determinants. Clear denominators using the full determinant, obtaining an integer polynomial identity up to sign. Reduction modulo two and substitution at an invertible $B$ give the displayed equality, even when $`B_{\bar U}`$ is singular. Thus the calculation uses $O(n^3+m^2)$ ring operations per draw.

Set $`T_Q=cT_1+\sum a_eT_{x_e}`$ by equating binary coefficients, and solve the joint binary linear system. An honest solution is never lost. Each false coefficient vector has a nonzero discrepancy polynomial of degree at most $n/2$. The full augmented Pfaffian is another nonzero polynomial of degree at most $n/2$. The union of an erasure and accidental equality has probability at most $`n/q_0\le1/16`$ by the polynomial root bound. For per-shore failure allowance $`\delta`$, use
```math
      R_0=\left\lceil (m+1+\lceil\log_2(1/\delta)\rceil)/4 \right\rceil
```
independent trials including erasures. The probability that **any** false vector survives is at most $`2^{m+1}16^{-R_0}\le\delta`$. Inconsistency certifies failure of (1). A returned fit has the stated probabilistic guarantee. The empty graph uses the empty Pfaffian $1$.

## Using the fit after arbitrary forced choices

Let $F$ be a sequence of disjoint forced pairs, smaller endpoint first. Leave the remaining vertices $U$ in sorted order. Let $`\tau(F)`$ be the inversion parity of the order listing the forced pairs first and then $U$. For any completion $`M=F\cup D`$, the full interleaving exponent is $`\tau(F)+Q(D)`$. In fact the inversions of a forced pair against the two endpoints of a subsequent pair have odd parity exactly for interleaving. Rearranging the later endpoints has no effect on their total contribution against the forced pair. [Lean minor_sign](../lean/PrismSectorPrefixSign.lean) proves this factorization of the signed exponent for an arbitrary remaining pairing and permutation of the remaining endpoints, assuming the fit on the completed matching. It was checked by Lean 4.19 with trust zero and only propositional extensionality.

For nonnegative binary integer edge weights $`w_e`$, form the skew matrix $`K_z`$ with increasing-endpoint entry $`(-1)^{a_e+z\cdot\ell_e}w_e`$. The weight of completions is
```math
 \frac{(-1)^{c+\tau(F)+\sum_{e\in F}a_e}\prod_{e\in F}w_e}{2^k}
 \sum_z (-1)^{z\cdot(b+L(F))}\mathop{\mathrm{Pf}}\nolimits K_z[U]. \qquad (2)
```
Summing the characters cancels every unrequested matching, whatever its sign. For each survivor (1) and the prefix factor make the remaining sign positive. This proves (2) with zero weights, dead branches and the empty minor. Use signed integer fraction-free elimination with simultaneous pivots before exact division by $2^k$. The number of pairings bounds minor bit length by $`O(n(\log(n+1)+\max_e\log(2+w_e)))`$, with at most $k$ extra bits for the sum. A uniform index into the total mass chooses the next mate by consecutive intervals of these counts. Recurse with the same fit and reduced index. This uses polynomially many evaluations of (2) regardless of sector rarity.

Use unit weights on the actual graph with its detours and multiply by the recovered per-shore constant. Read the selected taps and restore each local filling uniformly. The [previous two-arm calculation](planar-matchings-with-parities-on-reused-prism-ports.md#acquisition-twists-and-conditioning) uses the sum $g$ of these two ground weights against $Aq$ for $A$ affine logical words and the registered per-gap factor $q$. On the second arm a uniform compatible word with gap $`d>0`$ is accepted with probability $`q^{d-1}`$. Use the common uniform named lift and check the disjoint query. With correct signs this gives the exact thermal law. With $`\delta=\epsilon/2`$ on each shore, the probability of any learning error is at most $`\epsilon`$, with no charge per prefix or trial. The implementation caps the proposed first mass between $1$ and $A$ and falls back to a compatible uniform proposal on detected bad counts or total extinction. These changes can matter on promised inputs only on that error event. Since $`Aq<1`$, even corrupted nonnegative counts leave expected race length below two. The claim concerns a fresh learning run followed by the sample. An unverified fixed fit carries no unconditional guarantee.

## A strict test and its numbered images

Use edge masks in lexicographic order from bit zero. On $`K_{3,3}`$ the six matchings sum to zero modulo two while the six exponents sum to one. The parity of the three diagonal choices (mask 273) separates them into two and four matchings, each affinely signable. A wrong nonconstant form is the XOR of the two diagonal checks on two disjoint copies. If a fixed target admitted a fit, fix a representative matching of the second copy for each of its two possible parities. The first copy would have one linear part for both parities with two possibly different constants. Those constants are themselves an affine function of the first copy's parity, a contradiction. Two separate checks work on all four sectors.

A single cubic three-edge-connected graph gives the strict comparison to (1) of the earlier sign lemma. In order its edges are
```math
 (01,02,06,15,17,24,28,34,35,38,46,59,67,79,89).
```
Mark $01,24,35$, mask 289. The odd matchings are $20769,6337,17682,8748,2612$. Their union covers every edge and $`1+x_{02}+x_{15}`$ is their crossing sign exponent. Of the other eight matchings, $6689,9537,20618,9738,16692,2260$ sum to zero modulo two and have odd total crossing exponent. Their even cardinality also cancels a constant. Thus there is no fit on the opposite sector. Any earlier all-sector identity would restrict to an affine fit there. Vertex relabeling preserves these conclusions since reordering vertices changes the sign by the permutation parity plus one unary term per reversed selected edge.

[Direct enumeration](../experiments/check_learned_matching_signs_on_measured_prefixes.py) compares the learner to the full binary equation systems on 15 sectors including a planar control, an empty graph and an empty label class. Five cases fail to admit a correction. It directly checks 1,983 field moments, 15,171 unweighted or weighted prefix prices (11,420 zero), and 1,475 unranked indices with multiplicity. Of the positive prices 1,883 have odd prefix permutation, so omitting that sign can give a negative count.

[Numbered test](../experiments/check_nonplanar_matching_signs_at_measured_prism_names.py) uses six or ten old edges as service rows on each shore of the eight-vertex prism. Nominate the diagonal or the matching 20769 as A. Opposite services use the triangular or pentagonal prism with A on the rungs. The active service compares equal edge positions. A spare row relays the first marked choice, giving multiplicities two when absent and one when present. Use the three spare A duplicates in one parity component. Inactive A indicators equal one. The two unobserved names complete a separate component at the opposite end of the first mark. Only one measured sign changes per pair of tests. The solver sees the clauses, pins and named pairs. A separate trellis computes the ground XOR probability from the extra pair equation.

| Active service | Sign | Disjoint observations | Ground masses including the other shore | Ground XOR probability | Learned sign |
|---|---:|---:|---|---:|---|
| $`K_{3,3}`$ | 1 | 629 | 1458, 2916 | $7/9$ | yes |
| $`K_{3,3}`$ | 0 | 629 | 972, 0 | 0 | yes |
| ten vertices | 1 | 989 | 24, 99 | $35/41$ | yes |
| ten vertices | 0 | 989 | 42, 0 | $1/7$ | impossible |

For example the odd ten-vertex side gets two single and three double weights times three spare fillings, while its opposite gets eleven matchings times nine. The first mark occurs in the two singles. In all cases $`Aq<2^{-1000}`$ bounds the possible additive thermal correction to a ground probability. The two-use and planar readers both decline the received service. The nonplanar reader draws pairs and verifies a complete named word for each admitted case on 563,160 bare and 741,000 decorated original clauses. For sign one on the two graphs, the 335-repeat reconstruction with fresh pivots and private names gave

| Layout | Raw clauses | $`K_{3,3}`$ loss | Ten-vertex loss |
|---|---:|---:|---:|
| Bare | 101,845,320 | 525,830 | 500,370 |
| Decorated | 134,007,000 | 488,427 | 475,027 |

At $`178676\cdot45/16=502526.25`$ the first bare draw fails. All three other draws pass. The guarantee is about the sample law, with a separate literal check for passing words.

## Unbounded nonplanarity and large original tables

[Growing construction](../experiments/check_sign_learning_on_nonplanar_prism_grids.py). Use the previous [truncated square grid](planar-matchings-with-parities-on-reused-prism-ports.md#one-long-equation-on-a-growing-connected-graph) of even side $t$, with $v=4t^2$ vertices and $m=6t^2$ edges. Replace each vertex by a triangle and each old edge by an external link between the appropriate ports. At one link of each top square, remove the link and one edge of a new graph, connecting the two pairs of ends instead. On the first square insert the ten-vertex graph at edge $67$. On the other $t-1$ squares insert the Heawood graph at edge $01$, in the 14-cycle order with extra chords $`i,i+5\bmod14`$ for even $i$. Each insertion is at a distinct square. Choose all external links before splicing, use 20769 in the first insertion and $`01,23,\ldots`$ in each Heawood graph, replacing each pair of cut edges by both connectors. This gives the designated perfect matching A. Only the three original marked edges are measured together. Do the same on the second shore with a pentagonal prism cut at its first rung in place of the ten-vertex graph. There is no relay. Each service uses one old prism edge, rounding up to the next admissible even prism. Thus all signs and readings have the same disjoint-pair implementation as above.

Each insertion has even order so its two connectors agree on every matching. Restoring the old edges gives matchings of the original pieces with matching splice bits. For a splice between consecutive ordered blocks, every edge in the first block interleaves the new connectors modulo two exactly as with its old cut edge when the bit is one. Indeed the number of its ends straddling a cut endpoint counts whether that endpoint lies inside the edge. The same holds in the second block. Interleaving between connectors adds a constant times their occupancy. At bit zero there is no change. Hence the combined exponent is the sum of the old exponents plus a linear correction for the bit. Iteration and relabeling preserve affine signability on the requested sector.

The triangle grid is planar and has a Pfaffian signing. All 24 Heawood matchings have even exponent in the stated order, each edge used eight times, by exhaustive enumeration. Thus the odd ten-vertex fit and the planar second base suffice. The even sector on the first base stays impossible. For each value of its splice bit select a fixed extension into all other pieces. Every outside coordinate then depends affinely on that single bit, so a global fit would restrict to a local one.

To verify existence and multiplicity of extensions, external links at a triangle have odd degree, with a unique filling in each case. Removing the $t$ top links leaves a connected skeleton. Prescribing their bits arbitrarily leaves $`2^{m-t-v+1}`$ solutions of the odd-degree equations by the spanning tree rank, since the sum of the right sides is even. Thus the two masses before unused old edges are
```math
                 (5,\ 11)\,24^{t-1}\,2^{2t^2-t+1}.
```
The splice occupancy reaches both values at every insertion. All edges occur in the accepted sector. For a grid link start with all external links. For a desired triangle edge toggle a skeleton cycle through the corresponding two incident links, which exists since the cubic skeleton is bridgeless and hence has no cut vertex. Each inserted piece can accommodate either choice. For an inserted edge start with a local matching using it and extend. The measurements survive all these choices.

The $t-1$ vertex-disjoint Heawood graphs with one edge removed are nonplanar. Each is bridgeless of girth six with 20 edges on 14 vertices, exceeding the planar bound 18 by Euler's formula. Consequently planarization needs at least $t-1$ vertex deletions. Any orientable embedding has genus at least $t-1$ as well. Disjoint regular neighborhoods of these subgraphs each have positive genus after capping their boundaries, and gluing the complementary surfaces along circles cannot reduce the sum of genera. This rules out a fixed apex or bounded genus description of the recovered graph. The input itself has the prescribed planar old prism.

For the earlier table comparison use the lower $t-1$ rows of square and octagonal cycles from the same grid, restricted to the intact interior. The same binary-tree balanced cut of the square markers separates $`\Omega(t)`$ adjacencies. Each witnesses a mixed square or octagon by overlap, leaving $`\Omega(t)`$ vertex-disjoint mixed alternating cycles by bounded conflict degree. The all-links matching, including the designated matching 20769, has the requested odd bit. Every subset of toggles keeps that bit and changes a distinct comparison crossing the cut for each cycle. This gives $`2^{\Omega(t)}`$ completable partial syndromes on every join tree of the original individual service alphabets. It leaves open other decompositions, including methods tailored to the inserted graphs.

The growing replay constructs the logical equations at $t=2,4,8$ and runs the learner at $t=2$, obtaining 15,360 and 33,792 on 72 vertices and refusing the opposite target on the first shore. The raw named test above is separate. The experiment supplies no algorithm for arbitrary unobserved signs, unbounded additional rank or uncontrolled reuse of a port. Reaching the conditional goal via the original two-name reduction still requires a polynomial quantum procedure on the unrestricted hard inputs.
