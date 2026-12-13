# Four-valent hubs in signed prism cut laws

**Working result, December 13 UTC.** [The receiver](../experiments/four_valent_hubs_in_signed_prism_cut_laws.py) gives an exact expected-polynomial draw of the two requested physical bits on a further class of [numbered measured prism inputs](deciding-sat-from-two-unobserved-physical-names-of-a-planar-prism.md). The signed indicator graphs can have a positive density of four-valent vertices and linearly many unsatisfied preferences on both old shores. The [cubic procedure](signed-cubic-cuts-in-the-two-unobserved-names-of-a-sat-prism.md) declines these growing instances. The general sampling question and its implication under \(\mathrm P=\mathrm{BQP}\) remain open.

Grant ordinary graphic recognition, the cubic parent's exact prefix and region comparisons, and high-temperature sampling for a supplied graph under the relevant hypotheses. On a supplied \((3,4)\)-biregular graph even the usual self-avoiding-tree calculation has at most \(3\cdot2\) two-step descendants per nonroot edge and log-odds influence at most \(1/3\) per edge. The two-step multiplier is at most \(2/3\). [Earlier high-temperature comparison](signed-cubic-cuts-in-the-two-unobserved-names-of-a-sat-prism.md) · [Self-avoiding-tree method](https://arxiv.org/pdf/0812.0754). Here the input supplies the signed clauses, frame pins, XORs on disjoint pairs of names and two other names. The operations tested are recovery of both graphs and normalization on those actual carriers.

## Identification and fixed eliminations

Use the [same verified affine reduction](packed-information-sets-on-surviving-sat-prism-shores.md) on each original orientation. As in the cubic parent require a surviving orientation, at most one active state indicator per old edge on each survivor, and spanning distinct nonzero masks of net weight one after cancellation. Keep every offset and omitted letter in the constant \(C_i\). The weights on free bits \(u\) are \(C_i 2^{-\sum_e\mathbf1[m_e u\ne b_e]}\).

For the binary generator with columns \(m_e\), compute a dependency basis as a check matrix. Enumerate all weight-three and weight-four supports by matching a pair sum of check columns to a single column or another pair sum. Keep only supports for which deleting the indicated labels in the **graphic** representation leaves a connected matroid. This is the nonseparating cocircuit test from [the earlier recognition argument](aligning-unmarked-edge-planes-on-planar-sat-flow-sources.md), with the minor taken on the graph side. Implement it by joining basis members in fundamental circuits with their respective nonbasis labels.

In any simple three-vertex-connected graph with degrees three and four these supports are exactly the vertex stars. Indeed, each support is a cut. A side without internal edges contains only one vertex, since otherwise the cut has size at least six. If both sides have edges the remaining matroid splits. Removing a vertex star leaves the edge matroid of a two-vertex-connected graph, hence connected. Recover a vertex per retained support, require two incidences on every label, and reject parallel recovered edges. Verify the full labelled incidence representation, including the rank and every dependency. The acquisition takes polynomial work, for instance by enumerating up to four labels and applying ordinary elimination. A sound accepted presentation suffices even without uniqueness.

Require that the union of open neighborhoods of the four-valent vertices consists of independent degree-three sites. Extend these sites greedily to a maximal independent set of low sites \(I\). This includes the entire low side of a \((3,4)\)-biregular graph. The graph \(K_5\) yields five correctly recovered stars and fails the independence check. A decline does not answer the sampling question.

**All edge subsets.** Keep this same \(I\) and every original vertex when passing to any subset of preferences. In particular an isolated retained hub still gets a uniform bit. Sum the spins of \(I\) exactly in the product of signed factors 2 for a realized preference and 1 otherwise. A removed vertex of residual degree zero or one gives a constant. At degree two its adjusted neighbors get weight 5 for agreement and 4 for disagreement. At degree three the adjusted triple gets weight 9 for unanimity and 6 otherwise, proportional to three pair factors of ratio \(\sqrt{3/2}\). All signs simply relabel the two values within each use.

The conditional influence from one direct retained edge is at most \(1/3\). Per removed neighbor the total is at most \(2/9\), by the single-edge bound of the cubic parent. A retained low site originally lost at least one neighbor to \(I\), so even after deletions it has at most \(2/3+2/9=8/9\) total influence. A hub loses **all four** of its original neighbors to \(I\), giving at most \(4\cdot2/9=8/9\). No orientation or edge order enters this inequality.

The [integer updates](../experiments/signed_cubic_cuts_of_the_measured_sat_prism.py) evaluate conditional probabilities without irrational arithmetic. The same unknown-bit bounding chain and coupling from the past as in the cubic parent therefore need \(O(n\log(n+1))\) expected updates on \(n\) retained vertices. Fill removed spins independently from their exact conditional laws. Every cut has the same coloring multiplicity. This gives exact samples both for the full signed products and for all insertion prefixes.

For a hub alone the uniform influence estimate sharpens to \(4/5\). With \(a\) incident removed sites of residual degree two and \(b\) of degree three, initially treat every other neighbor use separately. With \(i\) ones among the \(a\) adjusted single uses and \(j\) among the \(2b\) adjusted double uses, the odds for a one at the hub are
\[
 t_{ij}=(5/4)^{2i-a}(3/2)^{j-b},\qquad p_{ij}=t_{ij}/(1+t_{ij}).
\]
Signs may be absorbed independently before identifying repeated uses. Take \(a\) times the maximum adjacent \(i\)-difference of \(p\), plus \(2b\) times its maximum adjacent \(j\)-difference. Empty directions cost zero. The finite rational table, with entries in increasing \(a\) for each \(a+b\), is
\[
\begin{array}{c|ccccc}
0&0\\
1&1/5&1/9\\
2&2/5&31/99&9/41\\
3&3/5&17/33&103/245&1/3\\
4&4/5&71/99&9294/14945&53/99&18/41.
\end{array}
\]
A real site flip toggles all its uses. Telescoping over them bounds its influence by their individual bounds. Four independent triple neighbors with eight distinct other uses attain \(4/5\) locally. This is a row bound and requires no claim that every regular instance attains it.

For selection of the old orientation, restore the complete masses
\[
 g_i=C_i2^{h_i}\prod_j(1-d_{ij}/2)
\]
where \(d_{ij}\) is the probability of missing the next signed preference in the preceding prefix. Reuse the [signed insertion or boundary comparison](signed-cubic-cuts-in-the-two-unobserved-names-of-a-sat-prism.md#keeping-both-normalizers). The former needs a quadratic expected number of exact graph samples in the maximum mask count. The latter needs at most four expected proposals and five expected graph samples when its hypotheses pass. Reinsert eligible letter fillings uniformly. Restore the positive-energy ticket by the same independent ground collision, then sample the affine physical lift. Thus neither a supplied shore count nor a ground-only approximation is needed. A fixed positive TV tolerance allows a polynomial time cutoff by the expected bound.

The [degree-five boundary check](permutation-sweeps-at-unit-prism-influence.md) uses independent uniform update permutations, with a common event for the full partial-assignment chain even when every row sums to one. It treats signed \((3,5)\)-biregular graphs separately.

## Nonplanar connected family

Use a torus of \(s\)-by-\(s\) cells, \(s\ge3\). In each cell start with \(K_{3,4}\) on hubs \(0,1,2\) and low sites \(3,4,5,6\), and remove \(03,14\). Replace them by \(0\) to \(3\) in the next cell horizontally and \(1\) to \(4\) in the next cell vertically. This is a simple \((3,4)\)-biregular graph on \(7s^2\) vertices with \(M=12s^2\) edges and rank \(h=7s^2-1\). Each cell has a genuine four-edge cut that the receiver must exclude.

The graph is three-vertex-connected. Its internal cell remains connected after any one vertex deletion. For example 5 and 6 each see every hub, and 3 and 4 each see two. Deletions in distinct cells can destroy at most two external links, leaving the torus of cells connected. With two deletions in one cell the other cells form a connected exterior. Every surviving component inside meets one of the four ports \(0,1,3,4\). Indeed each nonempty subset of \(\{2,5,6\}\) has at least three neighbors outside itself in the cell. Thus every such component attaches to the exterior. The nonseparating test above applies.

Each disjoint rectangle of three columns and two rows gives a \(K_{3,3}\) minor. Take the middle cell of the first row. Use its hubs and \(3,5,6\). The only missing edge \(03\) is restored by going out to the right, up to the second row, left twice, down and right into the starting cell. The other cells on this detour are distinct and internally connected. Contract the detour to a single edge. This proves nonplanarity and gives \(\Omega(s^2)\) disjoint witnesses.

**What the input prints.** Use the [signed old-slot compiler](../experiments/check_frustrated_degree_four_prism_hubs.py). In the ten-edge tile use the order
\[
 04,05,06,13,15,16,23,24,25,26 .
\]
The four local cycle supports \(0178,0279,1245,3569\), indexing from zero, are independent and contain \(25\) just once in total. Add all but one torus face and both windings using internal paths avoiding \(25\). Those paths exist because deleting \(25\) retains connectivity. Projection onto the external links proves independence just as in the cubic parent. This gives \(5s^2+1=M-h\) independent checks with a bounded number of occurrences per edge.

Give each cell a negative \(25\) and put positive signs everywhere else. In the second list turn \(25\) positive on the cells with both coordinates even and below \(s-1\), counting from zero. These \(k=\lfloor s/2\rfloor^2\) cells are pairwise nonadjacent. Swap the lists for the opposing input. The two minimum sign discrepancies are \(s^2\) and \(s^2-k\), by one frustrated internal square in each negative cell and the attaining constant coloring. Both are linear.

Turn these cycle equations into [the original physical measurements](signed-cubic-cuts-in-the-two-unobserved-names-of-a-sat-prism.md#a-family-with-linear-frustration-and-a-reversible-measured-sign). An odd chain carries alternating indicators so the net bias is one. Its complementary pairs contribute an extracted factor two each. Fix one otherwise spare letter to indicator one on shore zero only. The opposite free letter has three options, giving \(C_0/C_1=1/3\). For every switch merge the two active equations containing its \(25\), adding the middle reading to equalize their targets when necessary. Exchanging the two targets flips exactly one RHS. Disjoint spin checks become a matching of physical names. Hold every name fixed including the two unobserved names reading old vertex zero. No larger physical parity is supplied.

**Recovered comparison.** Short cycles crossing cells use at least three external links and at least three internal edges because the external endpoints are distinct in each cell. Among cycles of lengths four and five the only odd differences are therefore the four local rectangles through \(25\) in each switched cell. Indeed the opposite hub and opposite low can be \(0,4\), \(0,6\), \(1,3\) or \(1,6\). Their only common edge is \(25\), and they touch all seven cell vertices. The short-cycle proposal finds exactly the required cells. The complete dependency test still runs before using them.

Condition on the four external neighbor colors. For each boundary sum the \(2^7\) interior weights, including the four touching external factors once each. In the stated order the possible ratios of negative to positive \(25\) sums and their multiplicities among the sixteen boundary assignments are
\[
 (13/15,2),\ (226/249,4),\ (86/93,2),\ (46/51,4),\ (52/57,2),\ (58/63,2).
\]
Equivalently weight \(x\) by two to the power of the number of agreeing edges in the all-positive local list and multiply its contribution by \(1/2\) on equality at \(25\), by 2 otherwise. The receiver evaluates these sums in its own signed coordinates. A vertex shift permutes the boundary assignments. Consequently the global ratio \(R\) before constants, averaged as one product under the actual less frustrated exterior, satisfies
\[
 (13/15)^k\le R\le(86/93)^k .
\]
The old XOR probabilities are \(R/(3+R)\) and \(1/(1+3R)\). They tend to zero and one. The named laws differ from those ground probabilities by at most \(2^N q\), with \(q=w^{2N+31}\), \(w<2^{-7}\). This threshold comparison concerns a reader that ignores the changing signs. A reader that determines the direction of the switch can already predict a coarse answer for large \(s\).

## Incumbents and finite checks

The [cubic reader](signed-cubic-cuts-in-the-two-unobserved-names-of-a-sat-prism.md) finds one low star per edge instead of both endpoints. There are no nonstar three-cuts. To see this, the minimum internal cut separating a tile is two, so a global three-cut can split at most one tile. If none split, torus edge connectivity four precludes the cut. If one splits, all other cells are constant and share a color, since the torus minus a cell has no bridge (each remaining edge is on a surviving square) and at most one remaining external edge could cross. For the split cell count internal crossings plus ports opposite to that color. A single vertex opposite to the exterior costs its full degree. For two or more such vertices, the cut cost is at least four. Indeed a set of \(i\) hubs and \(j\) low vertices costs \(4i+3j-2ij\) plus two per missing internal edge with both endpoints inside. For \(i=0,1,2\) the bound follows directly. For \(i=3\) the only cases below four before correction are \(j=3,4\), which include at least one and two missing edges respectively. This also excludes an alternative cubic presentation. The [compatible-sign reader](ferromagnetic-cut-laws-on-received-prism-indicators.md) fails independently of graph recognition.

The earlier packed method has one basis since \(h\le M<2h\). Complete one path per frustrated rectangle, omitting \(25\), to a positive spanning tree. The inherited bound on actual proposal acceptance is at most \((3/4)^{s^2-k}\) at the ground level. Every syndrome tree has width \(\Omega(s)\) via the grid minor and disjoint mixed squares of the cubic parent. Likewise the disjoint \(K_{3,3}\) minors above force \(\Omega(s^2)\) extra independent equations beyond any linear two-use base with hidden wires. Fixing a cut coordinate to contract an edge and projecting out a deleted edge preserve the two-use property and cannot raise the extra rank. On each nine-edge minor independent check restrictions of weight at least four can have rank at most three, whereas the cycle space has dimension four. This comparison concerns linear representations.

[Signed logical tests 60d2680e](../experiments/check_frustrated_degree_four_prism_hubs.py) covered all \(3^{12}=531441\) signed edge subsets of the compact \(K_{3,4}\) by fixing the signs on a spanning forest, leaving 10,576 orbits. Flipping a vertex only relabels colors, hence preserves the conditional comparison. All 126,912 retained-site entries agreed with brute force on seven spins. Maximum influence was \(65/97\). There were 480 shuffled binary-coordinate checks. The same code rejected \(K_5\) after correctly recovering its five stars.

At growing sides 3 through 6, the reader found \(4s^2\) low stars, \(3s^2\) hubs and \(s^2\) discarded four-cuts on both orientations. At side three the actual unary attained parity rank was 46 at budget 11. At side six there were 474 old edges, nine switch cells and branch width 22 against budget 13. The packed bound exceeded \(3.18\cdot10^{67}\). The two twelve-draw tests at this size consumed 13 and 25 proposals respectively, all logical equations checked. Larger cases used original logical slots and did not expand the signed microscopic words.

## Numbered inputs

The [original-clause checker 6bb42211](../experiments/check_numbered_marginals_at_four_valent_prism_hubs.py) used a compact \(K_{3,4}\) in row-major order. Its six four-cycles on labels \(0,\ldots,11\) have supports
\[
 (0,1,4,5),\ (0,1,8,9),\ (0,2,4,6),\ (1,2,9,10),\ (2,3,6,7),\ (4,7,8,11).
\]
Each mask occurs at most three times and label 10 occurs once. Flip its one coupled RHS in the first two tests. The third test needs the general signed prefix selector. The previous cubic and unfrustrated entries decline all three, while both the branch counts and information bases cover these small examples. Enumerating vertex colors with one fixed bit and restoring the spare letters gives the following counts, also checked by the independent branch program.

| Negative labels on the two sides | Pairs | First mass | Second mass | Ground XOR |
|---|---:|---:|---:|---:|
| \(\{10\},\varnothing\) | 914 | 2,165,130 | 7,617,321 | \(110/497\) |
| \(\varnothing,\{10\}\) | 914 | 2,539,107 | 6,495,390 | \(43/153\) |
| \(\{1,10\},\{0\}\) | 974 | 1,968,300 | 6,495,390 | \(10/43\) |

The first two use identical addresses. The queried names were 400406 and 438223 on the bare layout and 593771 and 596692 on the decorated layout. An independent syndrome path recounted all four named outcomes in every case. Each XOR splits equally within its two possible pairs, and the ground XOR lies within \(2^{-2000}\) of the genuine normalized probability. The sampler includes the thermal correction.

| Test | Bare sample and repair | Decorated sample and repair |
|---|---:|---:|
| First | 1,091,822 and 70,583 | 1,090,836 and 89,564 |
| Second | 1,064,550 and 73,505 | 1,122,491 and 90,051 |
| Third | 1,072,342 and 78,862 | 1,108,368 and 92,973 |

Read 844,740 and 1,111,500 signed clauses respectively in the complete one-layer files. At \(R=487\) the repeated scorer visited 221,906,700 and 291,982,500 clauses per word by batches of original addresses. There were 389,310 pivots and the strict cutoff was \(1094934.375\). Every sample and repair met the pins and observations. Four initial samples and all six repairs passed the cutoff. Repair is a separate operation that can change the queried pair.
