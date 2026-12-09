# Naming a Hall word on the full two-deficit permission face

Install \(n-2\) disjoint missing edges across two public \(n\)-cliques. Each of the remaining \(n^2-n+2\) cross permissions varies independently. The missing graph \(X=1-Y\) can have any of ranks \(n,n-1,n-2\). The output names an actual \((n+1)\)-clique at either deficient rank. A uniform polynomial-size circuit returns zero at full rank.

Let \(q(n)\) count the minimum shared NOTs. Even allowing arbitrary size and arbitrary outputs at full rank for the lower bound, for \(n\ge3\) we obtain
\[
 \left\lceil\log_2\left(\left\lceil3n/2\right\rceil-1\right)\right\rceil
 \ \le q(n)\le\left\lceil\log_2(2n-1)\right\rceil.
\]
In particular \(q(n)=1+\log_2 n\) at every dyadic \(n\ge4\), one more inversion than on the full one-deficit face. The bounds also settle, for example, \(q(7)=4,\ q(12)=5,\ q(23)=6\). The same counts cover an exact complete original SAT word on positive inputs. [One-deficit cut and physical completion](naming-a-hall-cut-with-one-public-unmatched-pair.md) · [Original SAT correspondence](clique-permissions-on-a-fixed-three-occurrence-exact-cover-print.md)

## The named upper across both ranks

Retain the positive raw input \(Y\). A required subroutine tests whether the maximum size of a matching in \(X\) is below a target \(r\), optionally after removing one specified left row. Delete that row and its installed edge when applicable. If \(b\) installed edges survive, any further increase by \(h=r-b>0\) is equivalent to \(h\) vertex-disjoint directed augmenting paths between the unpaired row and column sets. There are at most two further edges to acquire at the targets below. The symmetric difference of two matchings gives disjoint augmenting paths, and flipping disjoint paths attains the increase.

Contract each surviving installed pair into one node. Any augmenting path that uses either endpoint of that pair internally traverses the pair, so contracting it preserves vertex-disjointness. By vertex Menger, failure to have \(h\) disjoint paths is equivalent to the existence of a deletion set of \(h-1\) directed nodes after which no source reaches any sink. Endpoints are eligible for deletion. If \(h\le0\) the tested failure predicate is zero. If \(h\) exceeds the number of available sources or sinks it is one. For \(h=1,2\), test the empty deletion or each single node. Each nonreachability test starts all surviving sources as reached and propagates the positive unreachability marks by AND of the inputs \(Y_{ij}\) OR the previous row-node mark. After \(b\) rounds through the installed pairs, test all remaining arcs into sinks. OR these nonreachability tests. The result is an AND/OR circuit using the received signs. This is the installed-matching decision argument with the row puncture and target specified. [Prior Menger construction](balanced-clique-hazards-and-circuits-with-located-permissions.md)

Let \(D_1=[\nu(X)<n]\) and \(D_2=[\nu(X)<n-1]\). For \(d=1,2\), compute \(u_i^d=[\nu(X-i)<n-d]\) for every row. On its own rank stratum \(\nu=n-d\), \(A_d=\{i:u_i^d=0\}\) consists of rows exposable in a maximum matching. From any maximum, these are the rows reachable by alternating paths from its \(d\) exposed rows. A path exchange and the symmetric difference give both inclusions. Every reached column is matched, and its mate gives a distinct reached row other than the \(d\) starting ones. Thus \(B_d=N_X(A_d)\) has \(|A_d|-d\) columns. All of \(A_d\) together with the columns outside \(B_d\) form a clique of size \(n+d\). Omit the first \(d-1\) exposed rows to return exactly \(n+1\) names. There are always at least \(d\) such rows.

Write \(a_d=\sum_i u_i^d\). The rank-one-deficit interval has indices \(0,\ldots,n-1\), and the two-deficit interval has indices \(n,\ldots,2n-2\). Use index \(a_1\) in the first and \(n+a_2\) in the second. A full-rank input has \(a_1=0\). The unary thresholds at \(1\le j<n\) are \(D_2\lor[a_1\ge j]\), the threshold at \(n\) is \(D_2\), and the remaining ones are \(D_2\land[a_2\ge j]\) at positions \(n+j\). Hence every threshold is computed positively.

One shared decoder pays \(\lceil\log_2(2n-1)\rceil\) NOTs for all level flags. On each active stratum, reverse the sort of its \(u_i^d\) using their exact sum to obtain the other signs. Column \(j\) is eligible when \(\bigwedge_i(u_i^d\lor Y_{ij})\). At deficit two, a selected row is returned precisely when an earlier exposed row exists. Gate the two stratum outputs by their flags and by \(D_1\). A vertex's opposite rail on positives tests for \(n+1\) selected vertices among the other names. The original permission completion and its all-zero sentinel then require only positive gates. There are \(O(n)\) rank tests, \(O(n)\) possible single-node deletions per test, and \(O(n^3)\) binary gates per propagation, giving \(O(n^5)\) size before physical restoration. [Emitted gates](../experiments/hall_words_with_two_public_unmatched_pairs.py)

## A four-by-four core and the cost of omitting a padding pair

Start from the side-four Hall deletion game with two **disjoint** missing cells. Each of the 72 choices of the installed two-pair matching has price six. For \(n=4+k\), append \(k\) more installed pairs. Start every optional entry at one. A named \((n+1)\)-word uses at least five old vertices and at most six, since both old missing pairs are disjoint. At most one padding pair can be omitted.

For \(k-1\) steps there is always a fresh padding pair used by the current report. Remove the selected endpoint's permissions to all four old vertices on the opposite shore. This kills the current word, which uses both old shores. Taking the opposite padding endpoint preserves any old five-clique, simultaneously on all charged pairs. Every intermediate graph is positive. Now hold these padding permissions fixed. Every legal global word still projects to an old five-word by taking its first five old vertices. Every legal old five-word extends. The six-run lower on the entire old face therefore applies on this fixed slice, including to a circuit that chooses the padding state from the old input. This gives \(k-1+6=n+1\) runs when \(k\ge1\). At \(k=0\) the old bound gives six. This already crosses the dyadic threshold. [Original deletion game](naming-a-hall-clique-on-positive-cross-permissions.md) · [Aligned and disjoint puncture controls](four-inversions-to-name-a-side-four-hall-clique.md)

## Two viable old omissions on the same descending chain

Here every charged change deletes a single raw permission. Take \(p=n-2\ge1\) installed pairs and an old two-by-two core of four unmatched terminals. Initially all optional bits are one. Every \((n+1)\)-clique uses at least three old vertices. In the first \(p-1\) steps take any fresh pair used by the report, choose any selected old vertex on the opposite shore, and delete their shared edge. This kills the word. Keeping the other endpoint of that pair admits an extension with any three old vertices. Each cell is used once.

Record, for each of the four old vertices \(v\), its number \(a_v\) of first-phase charges. Their sum is \(p-1\). There is one still-untouched pair. Let \(W\) be the word actually reported at this point. Choose one old row \(r\) and one old column \(c\) maximizing
\[
 a_r+a_c+{\bf1}[r,c\in W].
\]
Each charge occurs in two of the four candidate sums. Since \(W\) contains at least three old vertices, at least two choices have indicator one. Their average is at least \(p/2\), so the chosen score is at least \(\lceil p/2\rceil\).

Delete the old permission \(rc\). Every new legal word contains exactly three old vertices and one endpoint per pair. It omits either \(r\) or \(c\). Both omissions are possible as long as each individual pair has an allowed endpoint under each choice. This is initially true since each pair has at most one charge and retains an unconditionally legal opposite endpoint. A pair charged at \(r\) can now be assigned either way whenever \(r\) is omitted. There is a symmetric statement for charges at \(c\).

While the reported omission has an untouched-by-this-phase pair in its group, spend that pair. In the following table \(r',c'\) are the other old row and column. Each deletion invalidates the current word. It also leaves at least one endpoint available for each old omission.

| Original charge | Current old omission | Selected pair endpoint | Delete its edge to |
| --- | --- | --- | --- |
| From \(r\) to the pair column | \(r\) | pair row | \(c\) |
| From \(r\) to the pair column | \(r\) | pair column | \(r'\) |
| From the pair row to \(c\) | \(c\) | pair row | \(c'\) |
| From the pair row to \(c\) | \(c\) | pair column | \(r\) |

For instance, when \(r\) is omitted and the pair row is selected, the new deletion to \(c\) allows the pair column under this omission, and disappears when \(c\) is omitted. When the pair column is selected, the deletion from \(r'\) still allows the pair row under both omissions. The two remaining cases exchange shores. Distinct pairs have no intervening constraints.

When the reported group first has no unspent pair, force the *opposite* omission by deleting the other old edge at the vertex to be omitted. This costs one further word change, even if both groups are exhausted. Viability of the opposite omission has been preserved explicitly. Spend every remaining pair in that group. Finally spend the one initially untouched pair at any selected opposite old vertex. The old three-word is now fixed, and that pair can still be assigned either way before this last deletion.

The number of positive constant-word runs is at least
\[
 1+(p-1)+{\bf1}[r,c\in W]+a_r+a_c+1+1
 \ \ge\ n+\lceil p/2\rceil=\lceil 3n/2\rceil-1 .
\]
The leading one counts the initial run. The last two ones are the forced switch of old omission and the final pair. Since every joint word has fixed weight, every change loses a bit in ascending order, which prices \(2^q\) as before. The proof makes no assumption about whether the selector had previously chosen a different old triple, or which of several returning orientations it uses. Lean 4.19 checks all four repairs leave both alternatives viable and checks the averaging step. The repair has no axioms, and the arithmetic lemma reports propext and Quot.sound. [Formal two-omission step](../lean/TwoOmissionsAtAPublicMatchingCut.lean) · [System inversion theorem](https://doi.org/10.1145/320941.320945)

## Comparison to installing just one more pair

There are four ways to extend the supplied matching by a free-row/free-column pair without changing its old pairs. Grant the previous one-deficit reader every such guess. Testing a guess amounts to setting that guessed cross permission to zero, so every clique it reports is sound on the original input. All four can fail on a genuine positive graph. Install a bottleneck at one existing pair: both unmatched rows have missing edges into its column and its row has missing edges to both unmatched columns. Take all other optional missing edges absent. One augmentation is possible. Any two must share the bottleneck, so the true rank is \(n-1\). Adding any direct missing edge between the two free shores supplies a second disjoint augmentation and erases the Hall word. An ordinary recomputed near-perfect matching would have to change the old matching. Finding it and routing its selected pairs is a separate circuit cost.

At side four with fixed missing cells \((0,0),(1,1)\), a single guessed pair misses 1,820 positives, and even all four jointly miss 92. The two-deficit circuit succeeds on all 12,164 full-rank, 4,060 rank-three and 160 rank-two test inputs under the specified output conventions. The hidden-location adjacent-rank program from the prior ticket agrees at ranks four and three and gives invalid words at rank two. The generic all-host Hall circuit works throughout at four NOTs.

| Side | Independent permissions | Actual named-circuit entries | Shared NOTs | Verified inputs |
| ---: | ---: | ---: | ---: | --- |
| 3 | 8 | 275 | 3 | all 256 |
| 4 | 14 | 742 | 3 | all 16,384 |
| 8 | 58 | 18,588 | 4 | 36 masks over all three ranks |
| 16 | 242 | 1,022,276 | 5 | 36 masks over all three ranks |

At side three the generic 275-entry array can be improved to exactly two shared NOTs, still with the zero sentinel. With the one installed pair at cell zero, choose the first legal named word in the order \(54,60,39,23,53,46,58,30,51\). The maximum positive run count is exactly four across the 256 masks, and the deletion game at raw top 510 gives the matching lower. Merging the zero-rank negatives with the first run level is sound because all negative output bits are zero. The existing positive-rank compiler emits 302 entries and two NOTs. Every original named bit was checked, including the 1,024 cover comparisons in the eight-dimensional input cube. Other installed pair positions follow by public relabelling.

The two-omission adversary gave 10 runs on seven-by-seven and 18 on twelve-by-twelve with the exact emitted arrays. At side 23, direct rescoring of the canonical graph selector gave 34. The padding check enumerated 12,800 admissible next moves at \(k=4\), including the case where the old word is overfull. On the 9- and 10-vertex original SAT prints, the same three NOTs returned the exact complete words for graph masks 65502, 32734 and 61138, at deficits two, one and one. Each word passed respectively 935,376 or 1,168,296 clauses, including the bottleneck missed by all four guesses. Full-rank controls returned all zeros. The independent signed check of the earlier triangular family subsequently tested a different 20-by-20 host and 22,286,376 clauses per word. The conditional P versus NP objective remains open. [Current raw checker](../experiments/check_hall_words_with_two_public_unmatched_pairs.py) · [Earlier triangular family](hall-witness-switches-on-ordered-triangular-block-hosts.md)
