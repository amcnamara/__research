# Six shared NOTs are necessary for a named maximum matching at side six

Every circuit that outputs a maximum matching on every ordinary \(6\times6\) bipartite adjacency matrix needs at least six shared NOT gates, even with unrestricted positive circuit size. The existing polynomial-size circuit uses exactly six. Its 36 named incidence bits describe one maximum on each graph, including deficient graphs. The lower bound grants every possible choice among tied maxima. [Uniform upper and inversion model](the-inversion-price-of-a-maximum-cardinality-bipartite-matching.md) · [Complete-column composition](cross-edge-deletions-between-two-maximum-matching-obstructions.md)

Write \(D(n,m)\) for the least possible worst-chain number of output decreases among all deterministic maximum-matching selectors on \(n\) rows and \(m\) columns. A decrease means that some previously reported edge disappears on an increasing input step. Equivalently, on a deletion from \(G\) to \(H\), charge one when \(W(H)\setminus W(G)\) is nonempty. We prove
\[
 D(n,3)\ge 3n-2 \quad(n\ge3),\qquad
 D(n,n)\ge n(n-1)+\lfloor n/3\rfloor .
\]
At \(n=6\), the second inequality gives 32 decreases against every selector. Along a chain, fixing the earlier NOT gates makes the next gate's positive input monotone on each remaining interval. Its output splits each interval into at most two intervals. After \(q\) NOTs the output is monotone on each of at most \(2^q\) intervals. Five gates therefore permit at most 31 decreases. The all-input maximum-matching upper uses \(\lceil\log_2(n^2)\rceil\) shared NOTs for \(n\ge2\). The general lower also settles sides 23 and 91, requiring ten and fourteen gates respectively. The side-six lower leaves the exact value of \(D(6,3)\) between 16 and 17.

## A seven-edge graph with exactly five decreases

Use three columns and three rows. The first row has just edge \(a\) in column zero. The other two rows are complete, with edges \(b,c,d\) and \(e,f,g\) in column order. For a fixed selector let \(L(A)\) be its longest chain cost up to subgraph \(A\). Repeatedly deleting a reported edge gives \(L(A)\ge |A|-\nu(A)\). Each step preserving cardinality forces a replacement, and there are exactly \(\nu(A)\) cardinality drops before the graph is empty. If \(A\subset B\), then \(L(A)+{\bf1}[W(A)\nsubseteq W(B)]\le L(B)\).

Suppose the full graph has level at most four. Its two perfect matchings are \(acg\) and \(adf\). Exchange the two complete rows once to make the reported word \(acg\). Relabel the inputs and the complete selector together. The following eight subgraphs, together with the full graph, suffice.

| Subgraph | Possible maximum words | Consequence |
| --- | --- | --- |
| \(abcdef\), \(abdefg\) | \(adf\) on each | Both levels are exactly three, since the full graph drops a reported edge from each of them. |
| \(abce\), \(abeg\) | \(ac\) or \(ce\), and \(ag\) or \(bg\) respectively | Each has level two. The first sits below \(abcdef\), whose word omits \(c\). The second sits below \(abdefg\), whose word omits \(g\). |
| \(abe\) | \(a,b,e\) individually | Its level is at least two, so its singleton must belong to both preceding words. Their only possible common edge is \(a\), forcing \(ac\) and \(ag\). |
| \(bce\), \(beg\) | \(ce\), \(bg\) respectively | Both levels are one, since their respective four-edge parents return \(ac\) and \(ag\). |
| \(be\) | \(b\) or \(e\) | Its level is at least one. Its singleton would have to lie in both \(ce\) and \(bg\), which are disjoint. |

This contradiction proves the lower bound of five. The executable also supplies one selector on all 128 labelled subgraphs. Each digit indexes the increasing list of legal maximum masks at that graph. The full longest-chain recurrence attains five. The independent finite check of the lower bound starts with 22 possible word/level labels on the nine masks and propagates the constraints from all 25 strict inclusions. [Seed, complete selector and checker](../experiments/check_three_column_decreases_of_named_maximum_matchings.py)

The supervisor supplied a second check that keeps both possible top matchings. The union of the nine masks and their images under the exchange has fifteen masks and 192 possible simultaneous reports. Initializing each mask at its proved edge-count-minus-matching-size lower bound, the comparable-pair recurrence forces five for all 96 reports at each top choice. Initializing the same fifteen masks at zero gives four for 160 reports and three for 32. The deletion chain below the starting mask supplies the difference. Lean 4.19 separately verifies the nine-mask implication from the displayed menu and level hypotheses with trust level zero. [Lean declaration](../lean/NineMasksForMaximumMatching.lean)

## Keep two complete rows

On the full \(n\times3\) graph, protect any two rows. As long as an exterior edge survives, that edge and the two protected rows support a three-edge matching. Every possible maximum must use an exterior edge. While at least two exterior edges remain, delete any reported exterior edge. The child still has rank three, so a new edge appears in its named maximum. All \(3(n-2)-1\) such deletions charge. The remaining graph is the seven-edge graph above, with isolated rows, in a definite row and column permutation. The actual selector restricted to that subcube is a valid selector there. Append its chain of at least five decreases. This gives \(3n-2\) without any consistency assumption between selectors on different copies of the seed.

Partition \(n\) columns into triples and at most two leftover columns. Grow the groups successively, keeping previous groups complete and later groups empty. When there are \(a\) complete and \(b\) current columns with \(a+b\le n\), any maximum on the current group extends by matching the complete columns to unused rows. Every global maximum therefore projects to a maximum on the current group. Choose a worst chain for that projected selector on each face and concatenate at the shared endpoints. Each leftover group contributes at least \(nb-b\) by reported-edge deletion. The triples supply one further decrease per group. This uses the full-column composition from the earlier two-square test. [Column-face proof and two-column control](cross-edge-deletions-between-two-maximum-matching-obstructions.md)

## Checks and limits

The checker replays the earlier \(6\times2\) selector at ten decreases on all 4,096 masks. It examines all fifteen protected row pairs at side six, checking 2,027,160 possible maximum reports on 61,245 labelled parent placements and 3,501,720 permitted charged deletions. It verifies a row/column identification for each of the 180 terminal placements. The representative chosen for the pendant puts its row first and its column first.

On the already published six-NOT netlist, the two complete-column faces give projected chain costs 17 and 17. Direct comparison of its 36 output wires gives 35 decreases on the concatenated 36-edge deletion sequence. All 277 distinct queried matrices were checked against an independent maximum-cardinality computation. The emitted array has 30,201 entries. These last chain costs concern this particular circuit. The unconditional lower of 32 applies to every maximum selector. The construction concerns a polynomial-time search problem and supplies no implication from \(P=BQP\) about \(P\) versus \(NP\). [Executable circuit replay](../experiments/check_three_column_decreases_of_named_maximum_matchings.py)
