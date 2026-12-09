# Selecting one matching proof from original permission entries

A deterministic reader sees the original numbered two-shore input. One read reveals whether a specified cross cell is missing. The reader returns **one** mask. Its frozen forward proof accepts exactly when the missing cells retained by that mask form a perfect matching. Every missing graph containing a perfect matching must be accepted. On every other graph any returned mask is sound. The checker subsequently reads the original file. Its runtime and input accesses are separate from those of the selector. We grant the published mask construction, its exact recognition property, the fixed-menu price of \(n!\), and the hidden-permutation extraction lower bound of \(n(n-1)/2\). [Frozen mask file and preceding query result](fixed-permission-masks-for-alternate-pivot-files-on-matching-supergraphs.md)

## All compatible graphs at a leaf

Let \(L\) be the cells already read as missing and \(U\) all cells except those read as present. Write \(\mathcal P(U)\) for the perfect matchings in \(U\). When this set is empty the selector can stop. Otherwise put
\[
E(U)=\bigcap_{Q\in\mathcal P(U)}Q.
\]
A successful output exists at this transcript exactly when \(L\cup E(U)\) contains a perfect matching. Moreover, any successful mask \(M\) identifies one such matching **without further input queries**, namely \(M\cap U\).

Indeed \(U\) is a legal matchable completion, so \(P=M\cap U\) is a perfect matching. For every matchable \(Z\) between \(L\) and \(U\), the set \(M\cap Z\subseteq P\) has size \(n\), hence equals \(P\). In particular take \(Z=L\cup Q\) for every \(Q\in\mathcal P(U)\). Their intersection is \(L\cup E(U)\). Conversely any perfect matching in this intersection is contained in every matchable completion, since each such completion contains \(L\) and some \(Q\). Returning that matching as the mask works. This uses the entire interval of compatible matchable graphs. A sparse promise can exclude \(U\).

Consequently the optimum worst-case deterministic entry depths for a mask and for a named perfect matching are equal on the promise of **arbitrary** matchable missing graphs. One direction outputs the named matching as the mask. In the other direction run the mask tree and return \(M\cap U\). A tree measured only on matchable inputs can be truncated at its promised depth on all inputs. On a transcript where the output fails to name a permutation the decision procedure rejects. Otherwise it verifies the as-yet-unread cells of the named permutation using at most \(n\) additional queries. A deficient graph cannot pass this verification.

Beniamini and Nisan proved that the real multilinear polynomial of bipartite perfect matching has full degree \(n^2\). A binary decision tree of depth \(t\) has degree at most \(t\), by summing the products of branch literals on accepting paths. Applying this to the extended tree gives
\[
                         n^2-n\ \le D_{\rm select}(n)\ \le n^2-1 .
\]
For the upper bound inspect up to \(n^2-1\) cells. With one unknown cell, either \(L\) is matchable, \(U\) is deficient, or that cell lies in every perfect matching of \(U\). The leaf criterion then holds. In particular the leading constant is one. This bound counts deterministic individual original entry reads. A polynomial-time full-board matcher and proof methods with other intermediate clauses remain available. [Beniamini–Nisan, *Bipartite Perfect Matching as a Real Polynomial*](https://arxiv.org/abs/2001.07642)

A uniform polynomial-time selector can stop earlier. Find one matching \(Q\) in \(U\). Test its unknown edges individually for essentiality by removing each from \(U\) and checking for a perfect matching. An essential edge belongs to \(Q\), so together with \(L\) these tests suffice to check the criterion. If the criterion fails, query one unknown, nonessential edge of \(Q\). Every iteration queries a fresh named cell. With ordinary augmenting-path matching this costs \(O(n^6)\) word operations using an explicit matrix, allowing \(O(n^2)\) iterations and \(O(n)\) calls per iteration at \(O(n^3)\) each, and \(O(n^2)\) words of working storage. A mask with \(n\) selected cells can be listed in \(O(n\log n)\) bits. A dense mask uses \(n^2\) bits. The proof prologue has \(2(n^2-n)\) deletion lines for this mask, followed by the original frozen file. [Adaptive reader and original numbered switch addresses](../experiments/selecting_one_permission_mask_from_original_matching_entries.py)

## Different promises at the same interface

On pure permutations the all-cell mask needs zero reads. Naming that permutation costs exactly \(\binom n2\) queries. The earlier extraction argument requires success also on each one-extra-edge graph. For the ordered Ferrers family \(Z_\pi=\{(i,\pi(j)):i\le j\}\), a mask can succeed on at most one of the \(n!\) column orders. Learning the hidden order by original membership queries is a known half-graph problem. Each column is an initial segment of known rows. Process columns in fixed order, binary-search the last occupied row among the unused endpoint ranks, then remove that rank. This gives between \(\lceil\log_2(n!)\rceil\) and \(\sum_{s=1}^n\lceil\log_2 s\rceil\) reads for one mask. These values differ by less than \(n\). The fixed shore-degree proof already accepts this family without a selector. [Mande, Sanyal and Zamaraev, *Complexity of learning matchings and half graphs via edge queries*](https://arxiv.org/abs/2507.03151) · [Shore-degree proof](one-protected-stock-file-from-both-shore-degree-thresholds.md)

The exact small deterministic depths are as follows.

| Side | All matchable graphs, mask or named | At most one extra, mask | At most one extra, named | Pure permutation, mask / named |
|---|---:|---:|---:|---:|
| 2 | 2 | 2 | 2 | 0 / 1 |
| 3 | 6 | 4 | 5 | 0 / 3 |
| 4 | 12 | 7 | 9 | 0 / 6 |

For the one-extra promise, each input has a unique matching. Two distinct perfect matchings have union of size at least \(n+2\). At a partial transcript a permutation \(P\subseteq U\) is feasible precisely when \(|L\setminus P|\le1\). If there is one observed extra cell, that cell must be excluded by the mask. If there is none, any one cell in \(U\setminus P\) can occur alone as its extra and must be excluded. Take the union of the required matching cells over feasible \(P\), and the union of their required exclusions. Disjointness of these unions is necessary and sufficient for a mask. An explicit named answer requires all feasible \(P\) to agree. The table exhibits a smaller worst-case cost for raw mask selection under this restricted promise.

The minimax recurrence stops at a valid leaf and otherwise minimizes one plus the larger depth of the two answers over all unread cells. The Python checker intersects the literal acceptance sets of **every possible mask** through all 81 and 19,683 partial transcripts at sides two and three. At side four the compiled recurrence uses upper-mask matchability and essential edges, or the explicit one-extra test. It evaluated respectively 13,361,636, 3,505,216 and 3,860,265 distinct states for the all-graph, one-extra mask and one-extra named roots. The finite equalities leave the additive term in unrestricted growing depth open. [Independent small-mask test](../experiments/check_minimax_depth_for_one_original_matching_mask.py) · [Exact side-four minimax](../experiments/check_side_four_depth_for_one_matching_mask.cpp)

## Sparse supergraphs

The same uniform reader can exploit a sparse input without knowing its edge count. On a matchable board with \(n+k\) missing cells, put \(s=\min(k,n-1)\). One online selector valid on **all** inputs uses at most
\[
     \binom{n+1}{2}-1+\frac{s(2n-s-1)}2
\]
named reads on this board. For every growing allowance \(1\le k=o(n)\), the optimum deterministic mask depth on boards with a perfect matching and at most \(n+k\) missing cells is therefore \((1/2+o(1))n^2\). With all matchable graphs allowed the leading constant is one. The lower at sparse allowances is the published extraction bound on the pure and one-extra inputs. The pure-only zero-read entry in the table assumes a different promise.

Process the rows in order. For each row inspect its still available columns. A singleton is forced in the remaining graph and consumes its column. Park a row with multiple choices, retaining its complete neighbor list on the available columns. When all but the last available cell of a row have read zero it is safe to infer the last under the matchability promise. At the final row leave one cell unread. First try the recorded graph with this cell absent; if it is deficient try with it present. The retained lists and singleton assignments preserve existence and recover an actual perfect matching whenever the input has one. If the solution uses the last cell only in the second case, every matchable completion of that transcript contains the cell.

Before processing row \(j\), with rows numbered starting at one, there are \(n-j+1\) available columns plus the number of earlier parked rows. Each parked row contains at least two actual missing cells, and every row of a matchable input contains at least one. There can be at most \(k\) such rows. Charging an extra query in every later row for the earliest \(s\) parks maximizes the sum; the last row saves at least one query. This proves the displayed bound, including \(n^2-1\) when \(s=n-1\). It also applies with \(s\) equal to the number of initially nonsingleton rows, capped at \(n-1\).

With **at most one extra** there is a sharper named-matching upper bound of \(\binom n2+n-1\), attained as an optimum at the three tested sides. On a residual side \(t\ge3\) inspect at most \(t\) entries of one row. If only one cell is available, commit it and recurse. If two are available in columns \(a,b\), that row accounts for the sole extra; every other remaining row has exactly one missing cell. Merge \(a,b\) into one category. The other \(t-1\) rows permute the resulting \(t-1\) categories: one occupies one of \(a,b\), and every other column occurs exactly once. Search the singleton categories first so a merged-category answer is always implicit. The category permutation costs at most \(\binom{t-1}{2}\) entries. One further query in the merged category chooses which column is occupied there, giving the other to the parked row. This branch costs at most \(t+\binom{t-1}{2}+1=\binom t2+2\). At side two test both cells of one diagonal, taking the opposite diagonal if either is absent. Induction gives the claimed bound. The category merger uses the one-extra promise; the preceding parking reader needs none.

The direct checker tried all 65,536 side-four boards, including all 24 pure and 288 one-extra boards. The one-extra reader used at most nine queries there. On the growing finite controls it used at most 35 at side eight and 189 at side nineteen. [Sparse selector tests](../experiments/check_sparse_missing_boards_for_one_adaptive_mask.py)

## Received original switch lines and one forward proof

At side four the numbered original has 455,175 variable names, 1,168,296 proper clauses and 315 private pad clauses. For row \(i\), column \(j\) and \(v=2n+2\), the zero-based unordered-pair offset is
\[
             a=i(2v-i-1)/2+n+j-i-1 .
\]
The reader requests clause \(|F_{\rm body}|+8a+7\) and checks its three names against the public template. The middle literal's sign supplies one missing bit. This uses a constant number of arithmetic operations on \(O(\log |F|)\)-bit addresses per query. On a raw byte stream the cost of indexing is additional. The checker seeks past the fixed public header and body and scans the 360 variable-length tail lines to create a private offset index; only the requested record is exposed to the policy. On a strictly sequential source the initial pass also consumes the ordinary body. No encoded source edge list is supplied to the policy.

Each returned permutation mask prepends 24 deletion records to the **same 222,926-operation file**. On every excluded cell the prologue requests deletion of each possible spelling of its switch. The inherited suffix has its own public clause and enabled-switch deletions. All original pad clauses survive. Each run used stock forward checking on the original binary-identical DIMACS file, with exactly one selected file and no retries. Other checks in the table are independently run comparisons.

| Missing board (row-major integer) | Named reads | Selected mask | Selected stock | Unmasked permutation | Shore degrees | Hidden \(h=2\) histogram |
|---|---:|---:|---|---|---|---|
| 33831, diagonal and two extra cells in one row | 9 | 33825 | accepts | rejects | rejects | rejects |
| 10943, ordered Ferrers | 10 | 10260 | accepts | rejects | accepts | rejects |
| 37516, two doubled rows | 6 | 4740 | accepts | rejects | rejects | accepts |
| 33799, board 33831 with cell 5 restored | 8 | 33810 | rejects | rejects | rejects | rejects |

On the first input the actual queried cell indices were \(3,2,7,5,11,8,0,6,4\). The ordered Ferrers reader independently named the same matching in five reads. Written-first-pivot-only replay rejected each selected file. The SAT repair makes the second missing-graph row empty. A separate public Hall circuit read its input permissions, returned original vertices \(2,5,6,7,8\), and the lifted word satisfied all 1,168,296 input clauses. Its 455,175 named bits have SHA-256 ee0b3397a0ad3395b603da4b226a5e8fc32ac2dcd3c36b3655f513551f5e760d. The returned mask on this repair illustrates why an accepted stock proof or actual matching-bit verification is needed for a decision. [Original byte-level replay](../experiments/check_one_adaptively_selected_mask_on_original_matching_clauses.py)
