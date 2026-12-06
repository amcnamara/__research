# The first comparable pair of dense signed SAT lists

A proper ternary clause has three distinct nonzero binary addresses from \(1,\ldots,n\). Each literal has a separate negative-sign bit. The input is a fixed array of \(m=7\binom n3-r\) clauses, distinct up to literal order. A circuit returns the positive truth values of one full satisfying word. All AND and OR gates and constants are free of inversion charges. Each shared NOT gate costs one.

Put \(B=\binom{n-1}{2}\). Below \(r=B\) each satisfiable array has a unique word \(x\). The saturated catalogue for \(x\) contains \((4-x_i)B\) negative occurrences at every site \(i\). Deleting fewer than \(B\) clauses keeps the two possible occurrence intervals disjoint. Write \(l,u\) for the number of strict subsets and supersets of the binary name \(i\) among the actual addresses, and put \(t=\min(l,u)\), \(s=\max(l,u)\). Define

\[
 K_i=\binom{n-1-t}{2},\qquad
 D_i=K_i+\max\left(0,lu-\binom{s}{2}\right).
\]

**Theorem.** For \(0\le r<B\), a positive function of the received bits gives \(1-x_i\) on every satisfiable array exactly when \(r<D_i\), allowing arbitrary order of the literal slots. The upper uses a polynomial-size circuit. For \(r<\min_iD_i\) the exact deterministic inversion cost of the full word is \(\lceil\log_2(n+1)\rceil\). For \(\min_iD_i\le r<B\) it is at least \(\lceil\log_2(n+2)\rceil\), at any gate count. At seven variables the cost is exactly three for \(r=0,\ldots,10\) and exactly four for \(r=11,\ldots,14\). These seven-variable prices also hold with the three literals internally sorted by address. The row positions remain freely indexed. [Parent saturation and puncture result](the-witness-inversion-budget-on-dense-distinct-sat-lists.md)

## Two positive bits per literal

For address \(a\), let \(I\) mean that every one-position of \(i\) is present in \(a\), and \(O\) that some one-position of \(a\) lies outside \(i\). If \(b\) is the received negative-sign bit, form
\[
 P=O\lor(I\land b),\qquad Q=I\land(O\lor b).
\]
The integer \(P+Q-1\) is \(-1\) on strict subsets, \(1\) on strict supersets, zero on incomparable addresses, and \(2b-1\) at \(i\). All sign dependence is confined to the named site.

On scopes containing \(i\), a monotone sign-dependent row flag has either constant value or the value \(b_i\). Let \(h\) count the sensitive scopes and \(A\) the always-flagged scopes, including any without \(i\). The saturated number of flags is \(7A+(4-x_i)h\). Count the flags on the actual received rows and use threshold \(7A+3h+1\). This gives \(1-x_i\) whenever \(r<h\). The constant \(A\) is computed on the all-positive literal choice at each scope.

If \(l\le u\), taking all three \(P\)'s gives \(h=K_i\). Requiring at least four of the six \(P,Q\) bits makes the two other signed-independent contributions sum to zero or one at sensitivity. If \(O'\) denotes the incomparable names, the sensitive pairs consist of two \(O'\)'s, one \(O'\) and one upper, or one lower and one upper. This exchanges the two-upper pairs in the former test for the \(lu\) mixed pairs. If \(u<l\), taking any of the three \(Q\)'s gives \(K_i\), and threshold three among all six exchanges the two-lower pairs for the \(lu\) mixed pairs. Choosing the larger count gives exactly \(D_i\). Positive sorting networks evaluate the thresholds. The inherited shared inverter then complements the \(n\) outputs with \(\lceil\log_2(n+1)\rceil\) NOTs. The earlier all-ones to all-zeros sign chain gives the matching lower.

## A sharp comparison between words differing in one bit

Take \(x\) to be one on the strict upper names and zero elsewhere, and \(y=x\cup\{i\}\). Their complete catalogues share \(7\binom n3-B\) clauses. Match those identically. The remaining lower-array candidates are the forbidden signs of \(y\) on incident scopes. The upper-array candidates are the forbidden signs of \(x\). For any lower name \(a\), upper name \(b\) and third name \(k\) outside \(\{a,b,i\}\), match the ordered lower scope \((a,i,k)\) to \((i,b,k)\). Both changing addresses increase bitwise. The first literal stays positive and the second stays negative. The third literal is identical. It suffices to avoid repetitions of \(\{a,k\}\) on the left and of \(\{b,k\}\) on the right.

Suppose first \(l\le u\), and list the lower names \(a_1,\ldots,a_l\) and upper names \(b_1,\ldots,b_u\). Write \(o=n-1-l-u\).

- For each incomparable \(k\), match \(\{a_j,k\}\) to \(\{b_j,k\}\).
- For \(j<h\le l\), match \(\{a_j,a_h\}\) to \(\{b_j,a_h\}\).
- Orient the complete graph on the \(u\) upper names with outdegrees differing by at most one. Cyclic forward edges and one orientation for antipodal pairs give such an orientation. At each \(b_h\), match distinct \(\{a_j,b_h\}\) to distinct \(\{b_k,b_h\}\) along its outgoing edges, until the lower names or the edges run out.

The third group has size \(\min(lu,\binom u2)\) since every outdegree is a floor or ceiling of the same mean. Distinct types of source and target pairs separate the three groups. If \(l>u\), carry this construction out with the roles interchanged, then reverse every matching of pairs. The resulting literal comparison still sends a lower name to \(i\) and \(i\) to an upper name. Thus the number of additional matches is
\[
 to+\binom t2+\min\left(lu,\binom s2\right)=B-D_i.
\]
The combined arrays have the required length at \(r=D_i\). Deleting the same positions extends the comparison to every \(D_i\le r<B\). The unique complemented bit decreases from one to zero on a positive raw comparison. This excludes every positive readout there, independently of size or the choice of row statistic.

## A lower bound on the full output circuit

Keep the two arrays with their actual matched row positions. Prepend sign moves that turn the all-ones word into \(x\). To construct the prefix from its prescribed *end*, undo a one-to-zero witness flip by negating the flipped literal in each currently present row that would otherwise fail at the previous word. On each affected scope this is the inverse of the bijection that moves the occupied corner into the old forbidden corner. All addresses and positions are fixed. In chronological order the changed sign is always zero to one. Starting at the prescribed upper array, append the forward sign moves from \(y\) to the all-zeros word.

The resulting increasing sequence of satisfiable arrays forces \(n-|x|\) one-bit decreases in the prefix and \(|x|+1\) in the suffix, hence \(n+1\) decreasing edges. Each NOT can split each interval with monotone earlier wires at most once. With \(q\) NOTs at most \(2^q-1\) edges can decrease an output. This proves the lower bound for exact search, even on this explicitly solvable family. In particular for every \(n=2^p-1,\ p\ge3\), site 3 has a strict lower and a strict upper, and the construction yields \(D_3<B\). Some unique lists require at least \(p+1\) inversions. The argument uses the decrease bound for Boolean function systems. [A. A. Markov, 1957](https://www.mathnet.ru/eng/dan22436)

## All fourteen unique punctures at seven variables

At \(n=7\), the only sites with \(D_i<B=15\) are 3, 5 and 6, each with \(D_i=11\) and sole strict upper address 7. The four remaining bits retain their positive readouts throughout the unique range. Define \(e=7B-\#\{\text{received clauses containing 7}\}\). It counts omitted clauses containing 7. Its test \(e<5\) is positive since address 7 is maximal. A single NOT gives the other phase.

For each vulnerable \(i\) there are five scopes containing \(i\) and 7 and ten containing \(i\) without 7.

- If \(e\ge5\), count every clause containing 7 or having a negative literal at an address covering \(i\). The saturated count is \(7B+(4-x_i)10\). When \(x_i=1\), the omissions remove at least five counted clauses. When \(x_i=0\), they remove at most fourteen. The positive threshold \(7B+26\) returns \(1-x_i\).
- If \(e<5\), count clauses containing 7 and, in a **different** literal slot, a negative address covering \(i\). The other address must be \(i\) by properness and its sole-upper property. The saturation counts are 20 and 15. At most four such clauses disappear. Positive threshold 16 returns \(1-x_i\).

Multiplex the two tests by the shared phase and its complement. The three-NOT final inverter gives actual positive witnesses at a total cost of four. More generally, if every site that fails its simple radius has a sole strict upper, use one phase per distinct such upper. Replace five by \(n-2\), ten by \(B-(n-2)\), and use the early threshold \(7B+3[B-(n-2)]-(n-2)+1\). The sum of the two numbers of incident scopes is \(B>r\), giving the same strict gaps. All circuits use polynomially many AND and OR gates.

A four-match boundary array even keeps every row internally sorted. Take \(i=5,\ x=\{7\}, y=\{5,7\}\). Add the following four pairs to the 230 common clauses.

| Lower clause | Upper clause |
|---|---|
| \((1,2,-5)\) | \((5,6,-7)\) |
| \((1,4,-5)\) | \((1,5,-7)\) |
| \((2,4,-5)\) | \((2,5,-7)\) |
| \((3,4,-5)\) | \((3,5,-7)\) |

These arrays have 234 clauses. The stitched sign moves preserve internal address order. Requiring a global lexicographic ordering of the indexed clauses is a separate promise.

## Checks and remaining bounds

Seventy-five independent bipartite matchings on opposite extreme-word clause catalogues reproduce every radius through \(n=12\), including 22 improvements over the earlier flag. The independent Hall calculation finds the largest matching and its complementary alternating-set cut. Tests enumerate 68,029 unsigned scopes, run the compiled three-NOT circuit on 384 adversarially punctured arrays over all 128 words, and run the four-NOT circuits on 2,048 additional arrays at \(r=11,12,13,14\). Complete one-bit comparisons verify 48,636 pairs of clauses through \(n=31\). Exhaustive word searches check 120 raw chain checkpoints and 40 internally sorted checkpoints. The ordinary SAT witness is polynomial-time computable on the entire unique range. General exact inversion prices above the first comparable pair and randomized prices with failure probability remain open here. [Circuit and comparison construction](../experiments/optimal_positive_address_cuts_on_dense_sat_lists.py) · [Independent checks](../experiments/check_sharp_positive_cuts_on_punctured_sat.py)

## Handoff for larger upper sets

A pending circuit test groups the incident scopes at \(i\) by the number \(q=0,1,2\) of other addresses strictly above \(i\). Let \(B_q\) count those incident scopes and let \(e_{\ge q}\) count all punctures on scopes having at least \(q\) such upper names. The observed positive count of scopes in the tail gives the threshold \(I_q=[e_{\ge q}<\sum_{h\ge q}B_h]\). The endpoints have \(I_0=1,I_3=0\). At a transition \(I_q=1,I_{q+1}=0\), try the positive row flag that accepts at least \(q+1\) upper names or \(q\) upper names and a distinct negative name covering \(i\). The excess between the two saturated scores is \(B_q\), while the flag losses lie between the two puncture tails. This suggests three local witness statistics and two tail statistics. The proposed shared inversion compares \(I_1+I_2+(1-x_i)\) with \(I_1+I_2\), using up to three unary wires per site. A follow-up would need a compiled circuit on the received bits, a proof covering coincident or empty strata, and a growing comparison where the rail count gives a new exact price. The tested implementation above covers sole upper addresses.

The three-stratum test has now been proved and implemented. The first valid transition gives a simpler unary construction, all 91 fifteen-name radii have exact prices, and a growing interval forces the next inversion. [Complete circuit, proof and raw tests](three-positive-strata-for-the-last-unique-indexed-sat-witness.md)
