# Two compulsory reports on a pair of Hall blocks

On two unrestricted ordered four-by-four Hall blocks, suppose a selector uses at most 17 positive runs. Extract a block and a local five-set from every report. Name the top block A and let its top word require the rectangle \(W\). **Deleting any one edge of \(W\) forces the same word in B.** Write \(V\) for that second word's rectangle. The 17-run question is equivalent to a 15-run question on one of just three products where both \(W\) and \(V\) have already lost an edge. These are equivalences of selector existence, allowing returns to earlier blocks. The circuit answer remains five shared NOTs for the full host at either 17 or 18.

A related improvement holds at any fixed tuple of companion blocks. At least **eleven** of the sixteen single punctures have the extra static cost there. The earlier [transversal theorem](expensive-single-permission-deletions-in-the-ordered-hall-clique-relation.md) finds four disjoint expensive positions. The eleven need only be distinct.

## Setup and inherited bounds

Both shores have size eight. Lower-left cross permissions are present and upper-right ones absent. Each output on a positive input is a clique of size nine, with arbitrary behavior allowed elsewhere. The first row block used coincides with the last column block used. Otherwise the nine vertices either use an absent upper-right permission or number at most eight. In that block at least five vertices are used. Keep the first five in a public order, retaining the block tag. Every such local report extends by the four external vertices of the compatible shore. Extraction cannot increase runs, and canonical lifting preserves them. A lower bound on this reduced report therefore covers raw outputs with six, seven or eight local names. All constraints below apply to extracted words.

Let \(F\) denote the full sixteen-bit block and \(P_e=F-e\). Two edges are aligned if they share an endpoint. Write \(D_{ef}=F-e-f\) for an aligned double. Let \(v(x)\) be the game price on a single block. It is zero on negative masks and otherwise the minimum over legal five-sets of one plus the largest price after deleting an edge required by the five-set. For the actual selector let \(L(x,y)\) be the maximum number of runs on a descending positive chain starting at \((x,y)\). A restriction never increases \(L\), and a change of extracted report costs at least one. The [ordered-block bound](hall-witness-switches-on-ordered-triangular-block-hosts.md) and [companion check](expensive-single-permission-deletions-in-the-ordered-hall-clique-relation.md) give the following facts.

* \(v(F)=8,\ v(P_e)=7,\ v(D_{ef})=6\). Three holes in one row or column also have price six.
* \(L(x,y)\ge v(x)+v(y)\). The right side increases by one if either input is \(F\), an aligned double or a block missing three collinear edges. We use one extra unit even when both qualify. For the three collinear holes use the pendant certificate at mask f777 and its transports.
* The same bounds hold with arbitrary additional companion price added. Given a reported companion word one can invalidate it by a single deletion dropping that price by at most one. Deleting the final permission needed by the last feasible companion is allowed when a distinguished block remains positive.

The [finite check](../experiments/check_the_two_first_hall_reports_on_ordered_blocks.py) recomputes the game by all 56 local words. In that check, *linked* doubles \(D,D'\) are distinct and have \(v(D\cap D')=6\). They are *strongly linked* if their three holes together are collinear. There are 312 linked pairs, including 96 strong ones. Each of the 48 doubles has twelve submasks of price six including itself. Their legal menus have a unique common word \(u_D\). The 48 words \(u_D\) are distinct.

## Three connected cheap punctures cannot coexist

Fix all the other blocks, of total game price \(K\). Call a puncture cheap if its level is at most \(7+K\), necessarily equality. At every aligned double below it equality persists by the extra unit for that double. Hence connected cheap edges have one report, using adjacency by a common endpoint. If it is local, the word at each \(P_e\) survives deletion of any edge aligned with \(e\). It must avoid both endpoints of \(e\), since every local word uses both shores. Three distinct connected edges use at least four vertices. That leaves at most four vertices available for the five-set.

The common word must therefore be a companion word. Invalidate it at every puncture by the same companion deletion. The new price must be exactly \(K-1\) by the game floor, and the same punctures are still cheap. Iteration through zero is impossible. Consequently each nontrivial component of cheap edges has one or two edges. On eight vertices there can be at most five cheap edges, since every such component uses at least three vertices per two edges. The check enumerates 176 connected triples and 144 five-edge sets avoiding them. It does not assert that every such set can occur.

## When both blocks have holes

From here on there are exactly two blocks. Three observations give the propagation.

**Double against double.** If \(L(D,E)\le13\) at two aligned doubles, then on every price-six submask of \(D\) with \(E\) fixed the level is exactly 13. The analogous statement holds with \(D\) fixed. Thus the report at the pair is either \((A,u_D)\) or \((B,u_E)\). If two such capped pairs \((D,E),(D',E')\) have a price-six intersection on each side and one intersection still qualifies for the extra unit, the reports agree. Their common restriction has level at least 13. In particular this is impossible if both coordinates differ. If just one differs, the tag must come from the unchanged side.

**A triple and a local word.** Let \(T\) consist of three collinear edges. If one local word is legal at all \(P_e\) for \(e\in T\), there are two strongly linked doubles or three pairwise linked doubles obtained by deleting a required edge aligned with one of those \(e\) from \(P_e\). Indeed take the line to be a row. A word using that row can use only the fourth column, giving three doubles on the line. Otherwise some selected column meets the triple. If at least two rows are selected this gives two doubles in that column, with three collinear holes in their intersection. If just one row is selected all four columns are used. This gives three parallel doubles. Any two leave the complement of a two-by-two square of holes, of price six by the finite game. The check covers 704 legal choices across all triples.

**Double against a triple.** Fix a set of doubles \(D_i\) on A, either two strongly linked or three pairwise linked. For a collinear triple \(T\) on B it is impossible to have
\[
             L(D_i,P_e)\le14 \qquad(i\text{ arbitrary},\ e\in T).
\]
Assume the cap, so all levels equal 14. Consider the row of three reports indexed by \(e\) for one \(i\).

1. A varying row has at least two pairs of unequal entries. For each such pair \(e,f\), \(L(D_i,D_{ef})\le13\) by comparison with both entries. Two varying rows would give *different* such pairs in the two rows. Their B doubles are strongly linked and their A doubles linked. The double-against-double observation forbids this.
2. With three rows we now have two constant rows. With two strongly linked rows, their intersection on A still gets the extra unit. The rows then agree entry by entry at 14, so both must be constant as well.
3. The constants agree. Otherwise at the common price-six A intersection all three B punctures have level at most 13 and are cheap, an impossibility. If the constant were an A word, it would have to be legal at every price-six submask of each of the two A doubles. A submask losing that word would again make the three B punctures cheap. This contradicts distinctness of \(u_{D_i}\).
4. A constant B word gives at least two linked B doubles by the triple observation. Both A rows have level at most 13 against each of these doubles. This yields four capped corners. Even three suffice for a contradiction. Two in one row force the A word at their common corner, while two in one column force the B word there.

All comparisons use the same selector. No alignment between the companion-dependent expensive matchings has been assumed.

## Propagation at the top

Suppose \(L(F,F)\le17\). There cannot be two strongly linked or three pairwise linked A doubles \(D_i\) with \(L(D_i,F)\le15\) throughout. Indeed, against \(F\) every price-six submask of every such double has level exactly 15. Their linked intersections give a common report. It must be a B word since the A words \(u_{D_i}\) differ. Its rectangle contains a collinear triple, each edge of which would lower all these levels to at most 14. This contradicts double against a triple.

Let the top word be in A. At every \((P_e,F)\) for \(e\) in its rectangle \(W\) the level is 16. In a collinear triple of \(W\), different replies would give two distinct aligned pairs with unequal replies. Their doubles would be strongly linked and both at level at most 15 against \(F\), impossible. The constant reply on the triple must be in B. A local constant would give two strongly linked or three pairwise linked doubles at level at most 15 by the triple observation. A four-cell rectangle is covered by overlapping triples. A six-cell rectangle consists of two parallel triples. If these had different replies the three perpendicular doubles joining corresponding entries would be pairwise linked, again at level at most 15 against \(F\). This proves the common B reply on all of \(W\).

## Exact reduction and its limit

Put \(I_W=\{x:W\nsubseteq x\}\) and similarly define \(I_V\) for the required cells of that B reply. Every positive point of \(I_W\times I_V\) lies below a first puncture \((P_e,F)\) where this B reply was made and now fails. Thus its level is at most 15. In reverse, given such a selector on the product, first report A when \(W\) is present, else B when \(V\) is present, else use the residual selector. Along a descending chain the first two choices each add at most one run. No treatment of infeasible outputs is needed.

Row and column permutations, local transposition, and exchange of the two extracted blocks leave three products to check. Their rectangle sizes are \(4,4\), \(4,6\) and \(6,6\). The single-coordinate ideals have 61,440 and 64,512 masks, respectively, of which 23,617 and 26,689 are locally positive. Even the locally negative masks must be retained while the other block is positive. The finite check also extracts and canonically restores all 440 eligible nine-name sets, including 328 with overfull local parts.

This proves a necessary first switch and an equivalent residual problem. A choice on just the top grid of punctures need not extend to its lower masks. The exact 17-versus-18 answer and any transfer to unrestricted computation remain open.

## Checked propagation

[TwoPunctureTagGrid.lean](../lean/TwoPunctureTagGrid.lean) checks the implication from these local report conditions to the contradiction on two or three rows. In `capped_rows_impossible`, the inputs are a triple with a third element available for every pair, distinct A favorites, agreement somewhere for each two rows, the separation of unequal pairs, a legal constant A rule, and the three forced corners for a repeated constant B. The preceding geometry and level argument supply these hypotheses. `prepend` checks the strict level step when adding the two priority tests. The graph geometry and the construction of the level function remain mathematical arguments with the finite check above.

Lean 4.19.0 with `lean --trust=0 -DwarningAsError=true lean/TwoPunctureTagGrid.lean` reports only propext for `incompatible`, propext and Quot.sound for `prepend`, and those two plus Classical.choice for `two_rows` and `capped_rows_impossible`.

## An assignment on the collinear masks fails at a single additional mask

Use the first column in each block for \(W,V\). Retain precisely the residual masks of price at least six with collinear missing cells. The [compressed table and checker](../experiments/check_partial_levels_on_the_two_punctured_hall_faces.py) give a legal partial assignment at level at most 15 on all \(38^2\) pairs. There are 300 entries at 13, 716 at 14 and 428 at 15. These numbers are labels satisfying the necessary inequalities. They need not be minimal levels in a larger selector. The check includes all 13,440 strict comparisons, the forced common-word tests across price-six submasks including 531 pairwise meets, and the exclusion for doubles against collinear triples on both sides. A finite CNF search supplied the table. Verification only uses the Python standard library and the parent checkers.

Three entries suffice to rule out an extension with these same levels and words. The following masks are hexadecimal and the five-set labels are decimal.

| A mask | B mask | Level | Tag | Local five-set |
| --- | --- | ---: | --- | ---: |
| effe | fffe | 14 | A | 236 |
| fff6 | ffee | 13 | A | 110 |
| effe | fff8 | 13 | B | 206 |

At \((\mathtt{6ff6},\mathtt{fffe})\) the first report is illegal, so the level must fall to 13 by the floor \(6+7\). Intersecting with the second and third inputs gives \((\mathtt{6ff6},\mathtt{ffee})\) and \((\mathtt{6ff6},\mathtt{fff8})\). Each retains the extra unit on B, hence each must be at level 13. Comparisons would force both A110 and B206 at the omitted input. This incompatibility uses one doubly punctured square in A and no continuation to a negative pair.

A next restriction retains all masks with price at least six, giving 164 or 239 choices per axis. This includes the noncollinear intersection above. Exclusion there for each of the three products would prove 18. Feasibility there would require a further extension to lower prices. A bounded 80-second CaDiCaL 2.1.2 attempt on the first shape with at least one collinear axis per pair returned unknown. The partial assignment only excludes that particular continuation.
