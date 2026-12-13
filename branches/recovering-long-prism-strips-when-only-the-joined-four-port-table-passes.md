# Recovering long prism strips when only the joined four-port table passes

**Family 947.** Changing one sign on the [original two-name input](deciding-sat-from-two-unobserved-physical-names-of-a-planar-prism.md) changes the limiting probability that the two names disagree from zero to one. Each old shore gives a connected plane cubic matching graph. A single component of edges on squares carries \(2m+1\) independent parity coordinates, even with all its links to the surrounding grid fixed. Each of its \(2m\) elementary four-terminal tables fails the planar identity at both characters. Taking the halves in consecutive pairs repairs all the identities. The [new reader at ecdb0657](../experiments/recovering_measured_strips_of_joined_four_terminal_prism_matchings.py) recovers this calculation at a cost of **three parity bits** at a time, including the shared bit.

This uses the [four-terminal algorithm before internal pins](four-edge-matching-signatures-before-internal-pins-on-numbered-prism-grids.md) and grants ordinary transfer matrices on a supplied strip. The distinct input operation is to **find the strip, section boundaries, equations and signs** while paying for neither all its equations simultaneously nor a correction for every failed half. The observations couple marks from different sections. The algorithm recovers a distribution from numbered clauses and measurements. It has no input telling it which phase ought to win.

## Receiver and scope

Use the same homogeneous registered prism, frame pins, disjoint observed pairs, two free named bits, and at least one surviving original minimum. The earlier extraction supplies the simple graph \(G\), common filling multiplicity per matching, and independent measured equations modulo degree rows on each unexcluded shore. Require the connected cubic and small-cut tests of the four-edge reader. In particular no nontrivial three-edge split is allowed. Use that reader's marked edges on four-cycles, and group their components by common even order with four contacts and an apex planarity check.

For each group of order \(2k\) try to read a two-rail ladder with \(k\ge3\) columns. Its degree-two vertices in the induced graph must be the contacts. Start at the least contact and its unique contact neighbor. From each rung take the two unique forward neighbors among unseen vertices. Check that they are distinct and adjacent. Require exhaustion, correct final contacts and exactly \(3k-2\) internal edges. These give the rails and rungs with no extra edges. The choices on a genuine ladder differ at most by exchanging rails and reversing columns.

For every proper divisor \(b\ge3\) of \(k\) divide all recognized ladders of that order into consecutive sections of \(b\) columns. The sections are independent of both symmetries. Use the cyclic contact order top left, top right, bottom right, bottom left. As before, on each section find all combinations of observations supported there modulo binary degree equations, allowing incident links. Carry the affine right sides. Keep a globally independent basis of such private constraints and complete by original rows for the shared space. Drop unmarked sections from the replacement list. No partition or change of basis is supplied. The number of trials is polynomial.

At price \(h+\max p_i\le B\), with \(h\) shared and \(p_i\) assigned private rows, compute the signed tables for all characters and check every identity. Require the substituted networks to be planar. Try increasing price and then decreasing number of participating sections. If no sectioning succeeds within budget, decline this input unless that shore has independently been excluded. A passing computation with zero count excludes the shore. Charge both shores. With the default logarithmic limit this is an expected polynomial-time test and exact sampler on the accepted class. More generally the bit cost is \(2^B\operatorname{poly}(|I|)\).

For clarity, an edge internal to a section participates only in that section's signed sum. An edge between sections affects both selected masks and each applicable private right side, but the external network pays its shared sign only once. The signed integer replacement and Walsh averaging give exact counts with any specified subset of **exterior** edges required or forbidden. Draw those edges by interval sizes. Once their choices fix all terminal masks, invert each signed table entry and the products for suffixes to count internal labels. If the remaining shared syndrome is \(d\), the interval for current label \(l\) has length equal to its local count times the suffix count at \(d\oplus l\). Skip zero intervals. Divide the index by the nonzero suffix count to unrank the actual section with both its private target and \(l\) imposed. This needs no passing property after pinning internal edges. The inherited two-shore choice uses actual multiplicities. The uniform affine lift and the positive-gap arm at registered weight restore the complete exterior and the pair. The code refuses an input violating the two-trial bound.

## From the opening control to genuine three-edge marks

For a ladder with \(k\) columns, number the rails \(0,\ldots,k-1\) and \(k,\ldots,2k-1\). A state \(s\) occupies the indicated subset of the four contacts, beginning with the top left in the least significant bit. For an even table \(W\), group the possible left and right two-bit states in orders \(0,3\) and \(1,2\) according to parity. The blocks are
\[
 E=\begin{pmatrix}W_0&W_6\\W_9&W_{15}\end{pmatrix},
 \qquad
 O=\begin{pmatrix}W_3&W_5\\W_{10}&W_{12}\end{pmatrix}.
\]
The planar identity is \(\det E=\det O\). Joining two ladders across their two horizontal links with no label on those links multiplies the respective blocks, since both selected bits must agree. Thus two different violations can compensate.

The [supervisor's four-column screen](../FRONTIER.md#december-13-0145-utc-reserve--tests-for-the-next-handbacks) fixes odd parity on \(04,15,26\) at the left and \(04,12,23\) at the right. The shared tags are \(37,15\), respectively. Direct enumeration gives defects \(-3,-1\) at both characters. The joined table has zero odd block and even block
\[
 \begin{pmatrix}12&6\\2&1\end{pmatrix}
 \quad\text{or}\quad
 \begin{pmatrix}0&6\\0&-1\end{pmatrix}.
\]
All 22 edges occur in the joined support over boundary states. The right measurement has a shortcut. At vertex 2 the degree equation says \(x_{12}\oplus x_{23}=1\oplus x_{26}\). Thus odd parity on the right simply asks for \(x_{04}=x_{26}\). This motivates the stronger test.

Use **five** columns per half and put one shared mark on rung \(05\) in every half. Take three kinds of private marks and use \(x_{ab}\) for the bit on edge \(ab\).

| Kind | Three edges whose bits are added modulo two | Required value |
| --- | --- | --- |
| \(B\) | 01, 49, 67 | 1 |
| \(L\) | 01, 49, 27 | \(y\) |
| \(R\) | 01, 49, 78 | 1 |

Take \(m\ge2\) pairs, \(BR\) followed by \(m-1\) copies of \(LR\). The shared sum is even. There are 23 possible local fillings counting the contact configurations. The [finite enumeration](../experiments/check_pairing_two_failed_measurement_tables_in_a_single_strip.py) removes occupied contacts and enumerates all perfect matchings on the remaining vertices. It also compares the joined tables with all pairs of fillings that agree at their joint. The individual defects \(\det E-\det O\) are \(-5,2,-2,1\) on \(B,L_0,L_1,R\), respectively, for **each** of the two shared characters.

Here are the products. Every even block is \(u(2,1)\) with the displayed two-entry column \(u\). The odd block is the same under both characters.

| Section | Ordinary \(u\) | Signed \(u\) | Odd block |
| --- | --- | --- | --- |
| \(BR\) | \((11,7)\) | \((1,1)\) | zero |
| \(L_0R\) | \((11,6)\) | \((-1,2)\) | \(\operatorname{diag}(1,0)\) |
| \(L_1R\) | \((10,7)\) | \((0,1)\) | \(\operatorname{diag}(0,1)\) |

Both determinants now vanish. Applying a [two-term correction](planar-source-gluing.md#testing-finite-temperature-pieces) separately to every failed half would start with \(2m\) exceptions, beyond a logarithmic exception allowance. That comparison charges the expansion as stated. A supplied pairing of halves lets the same transfer calculation collapse it immediately.

The four-column shortcut has also disappeared. For each mark, compare it on the 23 local fillings to the parity of any selection of at most two of the 13 internal and four contact bits, up to complement. None agrees. On the eight fillings at empty boundary, each mark together with the shared contribution takes all four values, and no single edge reads the private bit up to complement. The census is a finite check on the entire domain of one fixed gadget. The extension to growing graphs is given below.

## A coupled chain of disjoint observations

Use a square grid as in [the earlier four-edge construction](four-edge-matching-signatures-before-internal-pins-on-numbered-prism-grids.md#many-simultaneous-failures-at-fixed-cost) of even side \(t\ge6\). Put the \(10m\)-column strip at site \((2,2)\) in zero-based coordinates in place of one square, using compass order N,E,S,W for its four contacts. All other sites are squares. Pair consecutive outward ports separately on each side. The total service count is \(4(t^2-1)+20m\). Take \(t=m\) on the growing even subsequence.

As in the earlier printer use one old edge per service, rounding the prism edge count up to the next multiple of six. Each unused edge contributes three true fillings. For a half attach the A indicator to edge \(01\) at vertex 1 and to \(49\) at 4. Attach the third private mark at 6, 2 or 8 for \(B,L,R\), respectively. Use 0 for \(05\). Give every other vertex an arbitrary incident A. Use the two other ports for the remaining incident edges. Enforce equality at the two ends of each edge in each old orientation using the earlier offset convention. A dormant A is one while the other dormant ports are zero. A mixed-type comparison gets a fresh old-end offset, zero on activation and one when dormant.

Write \(a_i\) for the XOR of the six A duplicates at offset 4 in the two halves of the old mixed interiors for the three private marks in service half \(i\). On either old orientation this is the desired three-edge parity XOR one. Its six corresponding duplicates at offset 2 give the **same** XOR, since each such entry is complemented in every old minimum. This is checked on all six actual old words. Traverse the constant-target halves first, starting with \(B\), then all the \(L\)'s. Print a check setting the first \(a_i=0\). Every subsequent check compares its own offset-4 XOR with the preceding offset-2 XOR. Require equality except upon entering the first \(L\), where we add an old phase \(x\) and set the right side to \(1\oplus d\). Hence all \(L\)'s have the same private target \(y=x\oplus d\). The shared check uses the separate duplicates on \(05\), with even dormant count. Every comparison and parity consumes distinct logical sites.

Realize a multi-site check by fourteen internal pairs on each thirty-name bundle and a cycle through the two spare names at each bundle, with sign offsets absorbed in the targets. Changing \(d\) changes one observed physical pair only. Reserve the two spare names of another old site of the same color to read \(x\), leaving them unmeasured. This realizes the sign switch with no replicated observation or supplied private basis. Its interpretation as equal marks holds at the old minimum. The original affine constraints govern the entire positive-gap arm as usual.

## Why the measured graph forces the comparison

Every link at the strip goes to a different grid neighbor. Internal squares share edges along both rails. A four-cycle meeting multiple sites must traverse two parallel grid links since the links between sites are a matching. None of those cycles meets the strip. Hence it is recovered as **one** marked component. The [small-cut argument](four-edge-matching-signatures-before-internal-pins-on-numbered-prism-grids.md#many-simultaneous-failures-at-fixed-cost) applies unchanged for this length. In particular a set of \(a\ge2\) vertices within any one site spans at most \((3a-4)/2\) edges by counting horizontals on each occupied rail and at most \(a/2\) rungs. Splitting two sites costs four links internally. A single split site with both sides represented elsewhere also costs four since deleting that site leaves the contracted grid bridgeless. The two-edge and three-edge recognition rules have no proper cut.

Fix all links between sites and between halves absent. Each half has all four combinations of its private bit and its shared contribution available independently in the unconditioned matching graph. Fill the untouched squares by opposite sides. Therefore the attained label set contains the entire \((2m+1)\)-dimensional cube, even after these link choices. This prices both the global [degree rank](planar-matchings-with-parities-on-reused-prism-ports.md) and the [attained rank](attained-parity-rank-on-numbered-planar-prism-matchings.md) before imposing the target. Unmarked groups cannot carry a combination involving those labels. The prior whole-component test places all \(2m+1\) inside the strip and pays full rank.

**Every local profile has a genuine extension.** For a selected pair of both rail edges at an interface and no edges at the other interfaces, fill either adjacent half with that column removed. This extends the local states \(0,6,9,15\) by choosing each double link or its absence. At the outer ends use a square face in the contracted grid turning at N and W or at E and S. Its other three squares each see two adjacent occupied contacts and have a unique remaining pair. Both faces can be used together. If the local interface has one occupied edge on either side, the top and bottom choices interchange through each five-column half. The total of \(2m\) interchanges makes both ends top or both bottom. Use the face turning at N and E or at S and W. These are all achievable local states, so every local filling in the census extends to an unconditioned matching.

It follows that **no nontrivial linear combination of measured labels** on that matching graph can be represented by the parity of at most two edges plus a constant. With all links absent, any combination involving the shared label depends on each half separately. One involving two or more private bits needs at least two internal edges per affected half since no single bit suffices there. For a single private bit, the same argument requires both edges inside its half. All 23 profiles extend, contradicting the local census. Thus even arbitrary linear rewrites using all true matchings do not give binary identifications of these extra rows. The three-port comparison already uses each ordinary edge at both ends. The one-indicator [signed cut test](signed-cubic-cuts-in-the-two-unobserved-names-of-a-sat-prism.md) also has a different hypothesis, as each service here exposes all three choices.

**Eligibility after the measurements.** In each section at empty external boundary the desired private targets already permit every one of its 28 internal edges somewhere, including the two joining the halves. For each of masks \(0,6,9,15\) both shared labels occur, by strict inequality of absolute signed and ordinary weights. Hence any such internal occurrence at empty boundary can be retained while adjusting the global sign at another section. For a connector between sections use both rails there and neither at the other interfaces. At a link to the surrounding squares take the N,W or E,S face as above. For an ordinary grid adjacency away from the strip at least one incident face avoids the strip, since it is two sites from the perimeter. Use that face. Each doubled boundary edge also has its two-link cycle. The internal square edges all occur with no links. This constructs actual target-compatible perfect matchings covering **every** edge at either sign. Each edge can also be omitted since its endpoint has another available edge.

**Recovering the private rows.** A section of ten columns can carry precisely its two private coordinates. With links absent the other halves vary independently, so any further direction would depend on choices outside. Thus \(p_i=2\) and \(h=1\). The receiver may have scrambled the rows, added degree equations and changed the shared representative. These do not affect the tests. To see this, first change basis in the private rows and their targets together. For a supported row the difference in degree potentials is constant outside the section, whose complement is connected through the rest of the grid. Its external contribution is fixed by the even exterior order and the even crossing parity. The internal degree correction is already included in the target. Adding private rows or degrees to the shared coordinate multiplies the signed table by a constant sign and separate signs on the selected links. This multiplies every complementary product by the same sign. Reversing the strip or exchanging rails preserves the identity. Conversely the half defects stay nonzero under these changes.

**Three is sharp for the receiver's equal sections.** A proper section of length at most \(5m\) misses an entire half, so its supported directions cannot include the shared coordinate. If the total price were two, there could be at most one private dimension per section and at least \(2m\) sections would be needed. Thus their width is at most five. At five each can take only its own private mark, and the defects above rule them out. At three or four, consider the initial \(B\) half. The first section here means the one at that end, independently of which end the reader starts from. A row supported there cannot involve a different half, by the empty-link choices. It cannot read \(B\) either. Replace the final rung of \(B\) and first rung of \(R\) by the two rail edges between those columns, starting from all rungs. No edge incident to this first section changes, but the mark on \(49\) does. Every later section misses the first two columns of \(B\). Replacing their rungs by horizontals flips \(01\), changing \(B\) alone among private labels. Hence the shared coordinate and \(B\) must both remain unassigned in the span of private directions, and any nonempty private layer would cost at least three. This lower bound concerns this section rule alone.

The grid below row two also retains the [balanced-marker obstruction](four-edge-matching-signatures-before-internal-pins-on-numbered-prism-grids.md#many-simultaneous-failures-at-fixed-cost) on the original three-choice services. Start with links absent and the strip already filled at target. Any binary tree of service groups has a cut balancing the markers of a \((t-3)\times(t-3)\) square subgrid. At least \(\Omega(t)\) neighboring pairs differ across it by counting mixed rows or mixed columns. At each differing pair use a mixed square or a mixed octagon around a grid face. Bounded overlap permits \(\Omega(t)\) cycles on disjoint squares. Choose each affected square's opposite filling so its cycle alternates. Toggling arbitrary subsets preserves the measured signs and changes an independent crossing comparison per cycle in the partial syndrome. This forces exponentially many completable keys on that cut for the indicated table method. Neither this nor the rank comparison is a general circuit lower bound.

## A uniform observable gap

Write \(k=m-1\), \(v=(2,1)\). The first section kills the odd block. In the even block the leftmost column remains that of \(BR\) and each subsequent multiplication pays \(v u\). This is 28 or 27 for the ordinary \(L_0R,L_1R\) and 0 or 1 for the corresponding signed products. Let \(A,D\) denote the contractions of the outside graph with the **first** even table alone, ordinary or signed respectively, setting the odd block to zero. Every outside contribution is nonnegative, the empty boundary is feasible and \(A\ge7D>0\) entry by entry. Neither value depends on \(y\). Including the common spare factor \(C\), the two logical floor masses are
\[
       M_0=C\,28^k A/2,\qquad M_1=C(27^k A+D)/2 .
\]
The zero factor cancels the second character exactly on the first shore. All residual labels still have to be drawn subject to their joint parity.

Consequently
\[
 \frac{M_1}{M_0}\le (27/28)^k+\frac{1}{7\cdot28^k}\le \frac{95}{98}.
\]
[Lean 4.19 with trust zero](../lean/PrismJoinedStrips.lean) proves the four row multipliers, the uniform integer comparison for positive \(k\), and the resulting probability inequality. The matching tables and their acquisition are verified separately. At \(d=0\) the probability that the two unobserved names differ is at most \(95/193\) at the floor and tends to zero. At \(d=1\) the floor probability is its complement. The change in either law on including higher energies is bounded by \(2^N q/g\), with \(N\) the number of logical spins, \(g=M_0+M_1\), and \(q=(524643/134217728)^{2N+31}\). This tends to zero as well. In particular the single sign influences two unmeasured names even though every underlying matching edge remains eligible. Either name separately is fair.

## Independent counts and complete outputs

The [growing test at 75e9ea5e](../experiments/check_connected_prism_strips_with_large_attained_rank.py) sweeps the square grid independently for \(A,D\), ignoring the receiver's sectioning. It also permutes the graph identifiers, mixes the measurement coordinates by reversible row additions and adds random vertex potentials with their target shifts. The recovered counts coincide with the unmodified logical-row reader. The table excludes the common factor from unused old interiors.

| Grid and pairs | Services | Covered edges per sign | Local profiles extended | Whole rank | Joined price | Count at \(y=0\) | Count at \(y=1\) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 260 | 390 | 276 | 13 | 3 | 489317442854212517888 | 407961673302431243518 |
| 8 | 412 | 618 | 368 | 17 | 3 | 1136323969116482309930769024139264 | 880931819918107737398518932402974 |

These cases check the old receiver's actual logarithmic limit. It declines both. At each size the five-column split has price two and fails the signed test. No cheaper candidate in the recovered list succeeds.

For the [numbered tests at 5016e4cb](../experiments/check_two_prism_taps_on_paired_strip_signatures.py), close a strip of two sections against a three-column ladder, linking corner \(i\) to corner \(i+1\) modulo four in the specified cyclic order. The rotated contacts prevent crossing four-cycles. On the first strip's surviving even states, the three-column completion has weights three and one at 0 and 15, zero at 6 and 9. Thus \(A=73,D=7\). The counts are 1,022 and 989. The census unranked all 2,011 indices in scrambled coordinates, caching repeated exterior queries and local calls. All outputs were distinct within each sign and met their actual targets. The weight without splitting uses rank five, so its full count is affordable on this example. At limit three the whole-strip and unsplit readers both decline.

One readout uses the old phase. Another uses a spare A duplicate of the first rung \(05\) at the other endpoint on the first phase. It is one on the dormant phase. Among active-phase matchings 588 of 1,022 and 564 of 989 contain that rung. Two spare interiors contribute nine per matching, giving the same two totals 9,198 and 8,901. For each tap separately use 5,759 disjoint measured pairs, checking directly that only one observed sign changes. The unsplit signed counter also prices the readout by adding the actual measured pair at one and accounting for its new affine lift count. The two probabilities at the floor are \(989/2011,1022/2011\) for the phase, and \(1577/2011,1586/2011\) for the rung. The positive-gap correction is less than \(2^{-1000}\).

The original files were recovered separately at unit repetition with the registered factor raised to 1,247. Each unranking used received measurements, frame values and clauses. In every case we drew the two specified names directly and completed a separate full unit-repeat assignment, checked every pin and observation, and rescored the clauses. The better of the two ordinary syndrome orders gave width 19 on both shores. After a width-18 trial declined on the initial uncoupled control, the readout check used the full rank-five calculation and its extra event.

| Layout | Probe | Named addresses | Unit clauses | Loss at \(d=0\) | Loss at \(d=1\) |
| --- | --- | --- | ---: | ---: | ---: |
| Bare | Phase | 1218135, 1239886 | 2,252,640 | 11,060 | 11,218 |
| Bare | Rung | 1156735, 1254469 | 2,252,640 | 11,210 | 11,113 |
| Decorated | Phase | 1510799, 1553684 | 2,964,000 | 11,075 | 11,051 |
| Decorated | Rung | 1503973, 1550628 | 2,964,000 | 11,033 | 10,955 |

For the phase probe, restore all registered pivots and their private names, assigning fresh indices to the additional copies and retaining the common exterior. Both signed archives 5016e4cb and 75e9ea5e passed. Lean used the standard axioms of propositional extensionality, classical choice and quotient soundness for the row and sign comparisons. The last probability comparison uses only the first and third.

| Layout | Full names | Full clauses | Loss at \(d=0\) | Loss at \(d=1\) |
| --- | ---: | ---: | ---: | ---: |
| Bare | 799,360,401 | 1,513,600,800 | 7,362,460 | 7,559,486 |
| Decorated | 1,038,350,001 | 1,991,580,000 | 7,460,909 | 7,430,981 |

The cutoff on both is \(2{,}655{,}440\cdot45/16=7{,}468{,}425\). Three of these four individual draws pass. The theorem is about sampling the specified law. The separate rung draws were checked at unit repetition only. The larger grids use the actual logical incidence and observation rows and separate scrambled graph checks. The complete original clause replays use the compact case.

## What remains

The one-sign reversal here uses a triangular chain of checks. On the demonstrated family the enormous ratio can be read by first recovering the paired transfer, while the elementary pieces taken separately violate the identity. Neither a large gap nor a failure at each small piece forces the general two-name computation to be difficult. For the [unrestricted problem](deciding-sat-from-two-unobserved-physical-names-of-a-planar-prism.md) arbitrary repeated uses still have to be acquired and handled, including constraints coupling many different regions after elimination. A uniform polynomial quantum sampler at fixed total variation below one half there would imply \(\mathrm{NP}\subseteq\mathrm{BQP}\), and hence \(\mathrm P=\mathrm{NP}\) under the external premise \(\mathrm P=\mathrm{BQP}\). This restricted exact classical sampler does not establish that implication.
