# Testing the distance of a fixed candidate to all physical Hall words

There is a uniform reduction from closed quantified Boolean formulas to succinct, always-satisfiable HALF-CLIQUE instances with a single public candidate. At a given quantifier depth the candidate is identical for every matrix and quantifier prefix. One can read any of its original SAT variables in polynomial time in the source length. The distance is measured over **every** original SAT variable.

* If the quantified formula is false, the candidate differs from **every** satisfying word on fewer than \(1/25000\) of the variables.
* If the quantified formula is true, it differs from **every** satisfying word on more than \(1/12\) of the variables.

The candidate violates exactly two original clauses in both cases. Their numbers and signed literal triples agree at every common size. Thus counting its failed clauses, or listing them exactly, gives the same result on both signs. Deciding the distance gap is PSPACE-complete on this clock syntax. A source-polynomial BQP test for this gap, together with the external premise \(P=BQP\), would imply \(P=PSPACE\) and hence \(P=NP\). Construction of such a test is open. In the earlier decoding problem the reader received an approximate satisfying word as additional input. The candidate used here is already known to the reader. [Clean clock reduction](one-fixed-matching-proof-on-succinct-reversible-orbits.md) · [Prior decoder with supplied word](decoding-quantified-truth-from-a-hamming-close-original-hall-word.md)

## Board and complete set of alternatives

Use the reversible clean computation that XORs quantified truth into a work bit, starting with clean scratch. At depth \(d\), its \(2^{2d+1}-1\) gates have polynomial-time indexed access. Insert an identity as the first tick. Run this sequence and then its inverses in reverse order. The old board has \(n_0=2^{4d+3}\) states, optionally enlarged by a disjoint two-cycle. Conjugate its vertex names by the midpoint clock mask, as in the forced-bit construction. The two clean starting states have public names \(s,t=s+1\) and belong to different cycles. The midpoint zero-work name is now zero. Its cycle contains \(t\) on true and \(s\) on false. The extra first identity makes \(f(t)\) a fixed public name at each size.

Replace the edge out of zero by a directed path through \(M=32768 n_0\) fresh names in numerical order, and let \(n=n_0+M\). The two missing columns of row \(i\) are \(i,f(i)\), except that row \(s\) duplicates row \(t\). Both the named board rows and their two missing columns remain accessible in source-polynomial time. Use the original printer on \(V=2n+2\) vertices, in the order left shore, right shore, two isolates. The selected cliques all have size exactly \(n+1\). Writing \(U\) for a union of permutation cycles that contains the cycle of \(t\) and omits the cycle of \(s\), they are precisely
\[
                L=\{s\}\cup U,\qquad R=[n]\setminus U.
\]
The original lift is parsimonious even on the private pads, so this accounts for every satisfying physical word. The reduction and all results allow every neutral-cycle choice. [Hall characterization and full-word bijection](a-forced-physical-hall-bit-on-guaranteed-satisfiable-succinct-orbits.md) · [Board and distance implementation](../experiments/fixed_candidate_distances_on_succinct_hall_boards.py)

For the candidate choose \(U_*=\{t\}\) in the displayed vertex rule, then evaluate the complete printer. This is a selection of cardinality \(n+1\). All ordinary network, panel, equality, guard and sorter clauses are satisfied. The only absent edges between its selected vertices are the edges from \(s,t\) to right \(f(t)\). In each corresponding permission packet the three pad bits are zero and exactly the final switch clause fails. The edge rank and spelling depend only on \(s,t,f(t)\) and the side. These are exactly the two signed clauses asserted above. [Original compiler](clique-permissions-on-a-fixed-three-occurrence-exact-cover-print.md)

## Physical distance of two lifted selections

Put \(B=\binom V2\). The complete word has \(W=10083B+1440\) sites. For two target-cardinality selections let \(D\) count disagreement across the three literal slots of every logical network row, including repeated literal positions. Every gate assignment and the final cardinality row satisfy the logical exact-one conditions. The Hamming distance of their two complete lifts is exactly \(180D\).

Indeed there are six different primary copies of each old occurrence, with \(6D\) differing copy sites. Each copy participates once in the copied logical row and twice in its outer equality cycle. The \(18D\) resulting different port occurrences each have an opposite, uniquely determined private site in their panel. Each differing port or private occurrence contributes three distinct window fields, giving \(108D\) physical differences. The subsequent equality triplets give another \(3(6D+18D)=72D\) fields, since the \(6D\) primary names may recur and each of the \(18D\) private names is distinct. The outer shared slacks, zero guards and switch pads agree. This counts all numbered fields. [Panel and equality printer](../experiments/signed_exact_cover_component_prints.py) · [Logical gates and outer cycles](../experiments/clique_permissions_on_a_three_occurrence_cover.py)

Suppose the selections swap \(k\) vertices in each direction and put \(h=2k\). The edge-product rows alone give
\[
                        D_{\rm edge}=k(10V-10k-4).
\]
The unchanged zeros and unchanged ones each number \(V/2-k\). Pairing a changed endpoint with an unchanged zero costs four occurrences and pairing it with an unchanged one costs six. Among two changed endpoints, equal change directions cost four and opposite directions cost six. Counting unordered pairs gives the formula. It follows that \(D\ge (5V-4)k\).

For the upper bound, at most \(h(V-1)\) edge gates are touched, each with nine slots. The insertion-sort comparator in sweep \(i\) on adjacent positions \(j-1,j\), with \(1\le j\le i\), may be scheduled in layer \(2i-j\). The layers \(1,\ldots,2V-3\) preserve the order of every pair of comparators sharing a wire. Sorting a bit pair is nonexpanding in Hamming distance, so there are at most \(h\) touched comparators per layer. Each has twelve logical slots. The final cardinality row agrees on both selections. Consequently
\[
                          D\le (33V-45)h .
\]

On false every allowed \(U\) omits the full fresh path. Therefore \(h\le2n_0\). Since \(W>10083V(V-1)/2\), the physical distance fraction is less than
\[
               \frac{11880}{10083}\frac{h}{V-1}
                  <\frac{1.179}{32769}<\frac1{25000}.
\]
On true every allowed \(U\) includes the full fresh path. Then \(k\ge M\) and the distance is at least \(180M(10n+6)\). Here \(n\ge262152\), \(M>0.999n\), and \(W<20200n^2\). These inequalities imply \(12\cdot180M(10n+6)>W\). On this reduction the source truth decides which of the two exhaustive cases holds, giving the stated polynomial-space upper bound in the succinct description length. Physical expansion alone requires \(\Theta(n^2)\) output names.

## Looking up any candidate variable

A selection of half the vertices can be supplied by its prefix-count function \(c(i)\) on the first \(i\) vertices. The candidate prefix count uses only three comparisons for its distinguished \(s,t\) membership and arithmetic for an interval on the right shore. Its cost is polynomial in \(\log n\).

The logical network has \(S=7B+1\) rows and the outer cubic system has \(m=24S\) rows. An edge-input rank is inverted by binary search on \(a(2V-a-1)/2\). A comparator rank is inverted by an integer square root of its triangular offset. At comparator \(j\) of sweep \(i\) the inputs are \([j\le c(i)]\) and the OR of vertex \(i\)'s bit with \([j<c(i)]\). This directly computes any copied logical source row, including the threshold row. It also yields an exact linear-in-\(V\) distance computation for two explicit selections. Their two prefix counts split each sweep into at most five intervals of constant comparator price.

The following index counts include the wires first created inside the sort. In first-appearance order each original vertex wire has \(V\) uses. The total weight first introduced through the first \(e>0\) edge gates is \(7e+V\min(V,e+1)\). Each interior comparator creates wires of weights \(4,2,2,2,2\) in order. In the last sweep its low output has weight \(3+[j=V/2-1]+2[j=V/2]\) and its high output has weight \(2-[j=1]\). The other three weights are two. Binary search in these cumulative counts finds the value, first rank and occurrence count of the requested wire.

The first \(18m\) physical names give six three-slot windows of each outer panel. The next \(12m\) give the three representatives of each distinct panel name. In the copied-row region each panel introduces six fresh names. In a wire group of \(r\) logical occurrences its \(6r\) outer equality rows introduce four names apiece for the first \(2r\) rows, then three each for the remaining \(4r\). The total \(20r\) permits another weighted first-appearance lookup. All later physical field values are zero. These formulas provide bounded polynomial-time access with \(O(\log V)\) prefix comparisons on \(O(\log V)\)-bit integers. They cover the full numbered candidate even when constructing the explicit network would require exponential time. [Complete random-access implementation](../experiments/addressing_every_field_of_a_public_hall_candidate.py)

## Exact controls

The candidate reader agreed at every one of 891,624 sites of three independent lifts. Another 24 complete Hamming comparisons and 512 direct logical gate comparisons checked the multiplicity identity, edge formula and layered sorter estimate. A depth-96 instance used 819-bit site numbers for 10,006 random and boundary probes. At the stated padding factor, the source with an extra neutral pair has side 327,690 and \(2,165,449,836,498,933\) original sites. The two legal distances on false are \(6,134,341,680\) and \(9,909,307,440\). On true they are \(386,570,649,770,640\) and \(386,570,649,862,800\). The large computation sums original gate-occurrence multiplicities and uses the exact factor 180. [Direct and full-scale tests](../experiments/check_all_named_hall_candidate_fields_and_large_distances.py)

A smaller print uses two fresh names and one neutral pair so that the binary files can be read in full. Small padding gives a finite distance comparison. The constant-gap theorem above uses the stated larger padding. Both side-12 files have 3,278,415 variables and 8,414,696 proper signed clauses. A separate read of each permission suffix and exhaustion of every left subset produced exactly two satisfying assignments per input. Their literal Hamming distances from the identical candidate were 209,520 and 324,720 on false, and 329,040 and 421,200 on true. All four words passed every original clause. In both files the same candidate failed exactly row 8,412,968 with literals \((-34998,3277765,3277766)\) and row 8,413,128 with literals \((-41478,3277825,3277826)\). [Original file checks, word digest and complete row replay](../experiments/check_fixed_candidate_distances_on_complete_numbered_words.py)
