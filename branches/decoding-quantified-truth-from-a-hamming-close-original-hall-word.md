# Decoding quantified truth from a Hamming-close original Hall word

For every closed quantified Boolean formula \(Q\) there is a succinct, satisfiable HALF-CLIQUE input with five equal-length clock lanes. Suppose a fixed word differs from **some** satisfying original word on at most \(1/12800\) of its numbered SAT variables. A bounded-time randomized reader given \(Q\) and bit access to that word recovers the truth of \(Q\) with probability greater than \(2/3\). Its address is computable in time polynomial in \(|Q|\). The bound covers every neutral-cycle choice and adversarial placement of every allowed error. The reader needs one word-bit query.

The board is a homogeneous permutation clock. At each tick the same permutation of five labels operates on the whole lane set. Grant Barrington’s width-five formula simulation and the balanced-leaf characterization of PSPACE by an \(A_5\) word problem of Hertrampf, Lautemann, Schwentick, Vollmer and Wagner. The result here concerns uniform sampling and error tolerance in the complete original SAT-word coordinates. [Barrington, Theorem 1 and Lemmas 1–3](https://people.cs.umass.edu/~barring/publications/bwbp.pdf) · [Hertrampf et al., §3](https://doi.org/10.1109/SCT.1993.336526) · [Earlier single forced field](a-forced-physical-hall-bit-on-guaranteed-satisfiable-succinct-orbits.md)

## Addressing the quantified program

Expand the \(d\) quantifiers into a binary AND/OR tree and let each leaf evaluate the quantifier-free matrix under the assignment on its path. The root program evaluates to identity on false and to a prescribed five-cycle \(\gamma\) on true. Choose \(\gamma(1)=0\). We use \(L_0=1,\ L_h=4L_{h-1}+1\), giving \(L=(4^{d+1}-1)/3\). The extra slot at each internal node keeps complements and clock indexing simple.

For any requested five-cycle, a constant table supplies two five-cycles whose commutator is the request. Use left-to-right gate application consistently. For AND, the two children compute their positive predicates. For OR, compute the two negated predicates, then complement their AND. A further output-negation request toggles that last complement. The four equal segments apply the two child programs followed by their individual inverses in the same child order. Their product is identity unless both child predicates hold. For a noncomplemented result choose their commutator as \(\gamma\) and append identity. For a complemented result choose \(\gamma^{-1}\) and append \(\gamma\). A leaf’s tick evaluates one assignment and outputs identity or its requested cycle.

To read an instruction, compute segment and remainder, reflect the child index in an inverse segment and toggle its elementary inversion flag. Keep one assignment bit per descent, the requested child cycle, and its requested leaf polarity. At most \(d\) descents and one literal matrix evaluation suffice. All named integers have \(O(d)\) bits. The table of witnesses is constant and covers all 24 five-cycles. This makes the gate descriptions uniform without expanding the tree. [Gate lookup and commutator table](../experiments/random_access_five_lane_hall_words.py)

## A fixed fraction of the complete physical word

Use a period \(J=4L-2\). Run the \(L\) forward gates, then \(2L-2\) identities, then the reverse sequence of inverse gates. A board name is \(5j+i\) for clock \(j\) and lane \(i\). There are \(n=5J\) names. The whole lap is identity, so the board permutation has five cycles. Set \(s=(0,0)\) and \(t=(0,1)\), and replace row \(s\) by row \(t\) as in the single-field result. Each complete word is indexed by the arbitrary subset it takes of the other three cycles. There are eight satisfying original words.

At each of the \(2L-1\) clock states \(L\le j\le J-L\), the forward product has acted and no inverse gate has yet acted. In a true input \((j,0)\) belongs to the \(t\)-cycle. In a false input it belongs to the \(s\)-cycle. The Hall choice in **all** words includes the former and excludes the latter. These \(n/10\) marked rows avoid \(s,t\), and their names are known before any gate queries. [All Hall choices](a-forced-physical-hall-bit-on-guaranteed-satisfiable-succinct-orbits.md)

Write \(V=2n+2\) and \(B=\binom V2\). There are \(W=10083B+1440\) original variable names, including guards and private switch bits. Indeed the old host has \(m=24(7B+1)\), with \(60m\) old physical variables and \(3B\) switch variables. For a marked vertex let its partner range over the other \(V-1\) vertices, including the isolates. The public edge network contains the marked vertex in its corresponding left or right product row. Across six copies and six cyclic windows, its direct field in ring position 1 occurs three times per copy and the opposite field in ring position 4 occurs three times per copy. The latter reads the complement. This gives 36 distinct signed coordinates per incidence. Two marked endpoints of one edge use distinct product rows. Distinct windows, copies and the three positions in each window are different numbered sites. [Original edge panels](../experiments/disjoint_switches_for_almost_regular_half_clique.py) · [Complete word size and parsimonious lift](clique-permissions-on-a-fixed-three-occurrence-exact-cover-print.md)

The total number of available signed addresses is
\[
    K=36(n/10)(2n+1),\qquad
    \frac K W=\frac{(36/10)n(2n+1)}
       {10083(n+1)(2n+1)+1440}>\frac1{3200}.
\]
Indeed \(3200K-W=(1437n-10083)(2n+1)-1440>0\) for \(n\ge10\). This charges the entire numbered word. For comparison, in the unrestricted permutation model one can subdivide the previous known midpoint edge by the old side’s number of fresh vertices. They inherit its forced orbit and comprise half the new rows. The homogeneous construction has no distinguished subdivided edge.

## Sampling and adversarial edits

Draw a uniform integer in \([0,K)\). Division by \(36(V-1)\) gives the marked clock, and the next digit gives the partner by skipping the marked vertex. For the ordered pair \(a<b\), numbered from zero, the edge index is \(e=a(2V-a-1)/2+b-a-1\). The local digit gives a copy \(c\), position \(r\in\{1,4\}\), and displacement \(h\in\{0,1,2\}\). With window \(w=(r-h)\bmod6\) and \(g=0\) or 1 according to whether the marked vertex is the first or second endpoint, the physical site is
\[
                    324e+108g+18c+3w+1+h.
\]
XOR its value with \([r=4]\). For an unedited satisfying word this returns \([Q]\) at every sampled address. Rejection from the next power of two is exactly uniform on success and uses fewer than two trials in expectation. Capping at eight trials leaves failure probability at most \(2^{-8}\), independent of all word bits. Binary arithmetic and the unbiased coin budget are polynomial in \(|Q|\). [Ranked physical sampler](../experiments/random_access_five_lane_hall_words.py)

For a fixed approximate word, at most \(W/12800<K/4\) of the marked answers can be wrong. Even if sampling failure returns an arbitrary bit, the success probability exceeds \((1-2^{-8})3/4\). A bounded-error bit evaluator for the same underlying word may first be amplified to error \(1/32\), leaving success greater than \(2/3\). A distribution of near words fixed before drawing the coordinate works by conditioning. If the candidate can depend on the chosen address, flipping just that address of an exact word can spoil every answer. At exactly \(K/2\) aligned edits the signed-marker votes can tie. The optimal radius for other algorithms remains open.

A source-polynomial BQP construction of the stated bit access on every input would put PSPACE in BQP. Under the external premise \(P=BQP\) it would imply \(P=NP\). Obtaining the close candidate remains open. Full word emission separately costs at least \(W\) output bits. [Ordinary source and expanded verification](one-fixed-matching-proof-on-succinct-reversible-orbits.md)

The independent gate-list recursion checked 242 quantified inputs, 150,834 gate indices and 301,426 clock-slice observations with all five lanes. At depth 96, 4,096 forward/reverse checks and 8,192 original literal-field valuations used direct addresses on a side with 197 bits. At the smallest homogeneous side the exact marked fraction is \(28/86319\), with 756 accepted ranks among the 1,024 possible coin strings in one trial. [Address, finite-gate and uniformity tests](../experiments/check_addressed_five_cycle_programs_and_physical_hamming_radii.py)

## Original Hamming and clause scores

The native replay recovered the missing cells from the received signed permission packets, enumerated every feasible Hall set and rescored each distinct lifted assignment against every original clause. In each case it placed the entire allowed Hamming budget on distinct marked coordinates of the physical word. The vote stayed correct for each assignment. Editing exactly half the marked fields gave a tie in both orientations.

| Layout and source signs | Full sites | Full clauses | Complete satisfying words per sign | Marked fields | Allowed physical edits |
| --- | ---: | ---: | ---: | ---: | ---: |
| Subdivision, false and true | 1,544,139 | 3,963,336 | 1 | 2,448 | 120 |
| Five-lane clock, false and true | 2,330,613 | 5,981,976 | 8 | 756 | 182 |

The comparator chose no original vertices, evaluated all edge/control gates and used the existing nearest panel lift at the failed sorter row. This candidate missed exactly twelve original clauses on **each** of the four received files. On both true inputs all its signed-marker answers were false. Its Hamming distance to any satisfying word is therefore at least the full number of marked fields. On false inputs its marker votes all read correctly, although the twelve clause failures remain. Across the four files the checker scored 103,638,288 clause/valid-word pairs. [All alternatives, actual corruptions and direct low-loss control](../experiments/check_original_hamming_votes_and_low_loss_on_five_lane_hall_inputs.py)
