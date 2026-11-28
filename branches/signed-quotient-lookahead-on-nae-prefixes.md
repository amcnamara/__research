# Lookahead after contracting every selected NAE pair

Contracting the prefix changes the two-rail example's exact witness threshold from a linear incidence radius to **two**. On a growing subfamily of the bounded-component expander examples, the required order is **logarithmic**. Up to \(c\log n\) quotient incidence edges, any completion preserving the selected prefix has exponentially small passing probability, even after a small linear number of erasures. From \(C\log n\) onwards every reachable history extends to a perfect word. Here \(n\) is the number of expander ports and \(c,C>0\) are absolute constants for the construction. All loss counts are evaluated on the original printed rows. [Original sources and ordinary passing threshold](a-gap-robust-incidence-lookahead-obstruction.md)

## The residual rule

Use the given printed order. An opposed pair of literals \(x_u\oplus s_u,x_v\oplus s_v\) commits \(x_u\oplus x_v=1\oplus s_u\oplus s_v\). Before the next decision, write each site as its parity-component root plus its known offset modulo two. Compose each literal sign with this offset. Drop satisfied rows containing both signs of a root and collapse repeated identical literals. A two-literal NAE row requires the two evaluated literals to differ. A one-literal row is impossible. Every assignment to the remaining roots lifts to a unique assignment on each represented component once its root bit is chosen. Components absent from the residual can be oriented freely.

Measure distance in the incidence graph of the remaining rows and roots. Choose uniformly among pairs in the current row that can be opposed by **one common assignment** satisfying all unprocessed rows at incidence distance at most \(r\). The candidate itself is imposed on that assignment. Skip tautologies. Global recognition of relations implied by several unprocessed ternaries would use more information than this rule. All claims allow independently switching the Boolean conventions at any of the original sites. Computing representatives with their parity offsets transports both witnesses and losses under those switches.

## Radius two suffices on the two rails

Use the two rails of \(3L\) columns. First process their consecutive equality links, then the \(L\) decision rows \(\operatorname{NAE}(\neg a_i,b_i,c_i)\), then the four equality links per final column. An equality link uses the two rows \(\operatorname{NAE}(u,\neg v,h)\), \(\operatorname{NAE}(u,\neg v,\neg h)\) with a private helper. After any feasible processing of both rows their selected equations force \(u=v\). If the first choice opposes \(u,\neg v\), the second row becomes tautological. Either of the other first choices identifies the helper with a signed endpoint. The second row then forces the endpoint equality as a binary relation. Every first choice extends to either common endpoint value by choosing the helper. These observations also handle a link whose endpoints are already known equal.

At the start of the decision stage there are just two rail roots \(b,c\). From a decision row every remaining rung row sharing a rail root is at incidence distance two. When \(r\ge2\), seeing the two rows of even one rung forces \(b=c\) in the witness for eligibility. Either anchor-port opposition extends to an actual witness with both rails equal. The third choice \(b\ne c\) is impossible. This holds successively for all fresh anchors, and the remaining links complete as above. Every output word satisfies the original formula.

For \(r=0,1\), while the two rail roots are still unrelated all three choices are available and one forces \(b\ne c\). Once that happens the four rungs per final column give \(4L\) ordinary failures on every completion respecting the prefix. This exceeds the largest passing threshold \((21L-4)/8\). On the other histories the rungs complete to a perfect word. Thus the exact witness-completion probability is \((2/3)^L\) at these two radii. An independent fair fallback can additionally pass with probability at most \(e^{-L/48}\) for \(L\ge4\). All candidate and completion tests on these rails can be executed by parity propagation and the two rail bits. [Original word counts and fair fallback](a-gap-robust-incidence-lookahead-obstruction.md#physical-cost-and-two-ways-to-repair-the-paths)

## What a contracted incidence ball sees

Take \(q\) groups with two ports \(b_i,c_i\) and three private decision anchors. Print the \(3q\) rows \(\operatorname{NAE}(\neg a_{ij},b_i,c_i)\) first. Then print two-row equality links between ports in different groups. The *port graph* has the \(n=2q\) individual ports as vertices. Its *coarse graph* identifies the two ports of each group for measuring distances and cycles only. Let the latter have girth \(g\), treating a loop and a parallel pair as cycles of lengths one and two.

During the decision prefix every signed component lies in a single group. If an earlier choice opposed its two ports, its remaining decision rows are tautologies. Otherwise the still-live current row has a fresh anchor and two distinct port roots. No unprocessed equality link has lost either endpoint or its fresh helper. It remains a pair of proper ternaries between two groups. Thus automatic processing of binary residual rows cannot reveal any additional relation during this prefix.

Write \(k=\lfloor r/2\rfloor\). A path from a decision row to a link row of incidence distance \(2j\) traverses at most \(j\) different links before or at its last row. Successive row nodes share a root. Such a root stays in one group unless it is a private link helper, in which case its two incident rows belong to the *same* link. In particular every touched coarse edge has an endpoint within coarse distance \(k-1\) of the current group. For \(k=0\) no link is touched. For \(2k<g\), the set of all these edges is a forest. Indeed a non-tree edge in a breadth-first tree of this neighborhood, incident to a vertex of depth at most \(k-1\), would close a cycle of length at most \((k-1)+k+1=2k\). Edges with both endpoints at depth \(k\) need not be tested.

In the current group any one of the three candidates is consistent with the earlier internal equations. In every other group choose compatible port values and their simultaneous complements as two orientations. Every unprocessed decision row can set its own anchor, and past anchor equations are internal to their group. On the touched coarse forest orient groups recursively to make the two actual port values agree on each touched link in normalized coordinates. Both rows of every such link then hold at either helper value. Orient the other groups freely. This produces the required **single** lifted word for each candidate, after every reachable prefix. Looking ahead before contraction of the tentative candidate, as specified by the rule, is enough for this argument. Even if one recomputes the ball after identifying its two literals, the candidate still contracts only within its own group, so the same forest gives a witness for every touched row.

Consequently the number of groups in which at least one port-port opposition is chosen has law
\[
                        H\ \sim\ {\rm Bin}(q,19/27),\qquad 2\lfloor r/2\rfloor<g .
\]
The first such choice deletes subsequent tautological decisions in its group. Conditional on any previous groups, avoiding this choice requires three consecutive anchor choices with probability \((2/3)^3\). Skipping tautologies preserves this calculation.

There is also an exact finite-radius formula on **any connected port graph** with this row order. At each decision, delete the earlier decision rows and compute the residual incidence ball with all port sites distinct. Include a port edge when both its equality rows are in the ball. Let \(M(r)\) count the decisions whose two ports lie in different components of this visible port graph. Then the probability of reaching a perfect completion through the chosen pairs is exactly
\[
                              (2/3)^{M(r)} .
\]
On a history that can still satisfy all rows, there has been no port-port opposition, since the full port graph is connected. The earlier anchor choices have only retired private variables, so the current residual ball equals the one used to compute \(M(r)\). The two rows of a link have identical incidence distances from a decision. Even a single visible row of a link could always be satisfied by its fresh helper. Visible decision rows can set their fresh anchors. Therefore the test against the third choice is exactly connectivity by the visible equalities. On a disconnected pair it succeeds locally and loses the global witness with probability \(1/3\). On a connected pair it is ineligible. Both anchor choices extend globally. The link stage always completes from a surviving history by the local equality argument. Multiplication proves the formula, and repeated breadth-first searches compute it in polynomial time without summing decision histories.

## Port expansion and coarse girth on the same fixture

The original matching construction supplies large balanced cuts and coarse girth. One can select its matchings so that the **pruned port graph itself** also has logarithmic diameter. Here are the additional estimates, including the effect of pruning.

Draw \(d=648\) independent uniform perfect matchings on the \(n=2q\) labeled ports. The original balanced-cut calculation gives at least \(dn/6\) crossing edges on every cut with sides between \(n/3\) and \(2n/3\), with probability tending to one. Exposing permutations for all matchings gives conditional difference ranges at most two, since transposing two entries changes at most two crossings. [Balanced-cut and cycle counts](a-gap-robust-incidence-lookahead-obstruction.md#bounded-prefix-components-with-a-linear-erasure-allowance)

In addition, with probability tending to one, **every** set of \(u\le n/2\) ports has more than \(2u\) crossing edges. For \(n/8\le u\le n/2\) the expected cut is at least \(du/2\). The same permutation bound gives failure probability at most
\[
               \exp\!\left[-\frac{(d/2-2)^2u^2}{2dn}\right]\le e^{-n}
\]
for a fixed set. Sum over at most \(2^n\) sets. For \(1\le u\le n/8\), failure requires at least \(M=(d-2)u/2=323u\) internal matched pairs across the colors. There are at most \((du^2/2)^M/M!\) unordered descriptions of \(M\) distinct colored pairs. In each compatible description there are at most \(u/2\) pairs of any one color, giving probability at most \((n-u)^{-M}\). Therefore the probability that any \(u\)-set fails is at most
\[
       (en/u)^u \left(\frac{e d u}{(d-2)(n-u)}\right)^{323u}
       \le [4e(4u/n)^{322}]^u .
\]
The sum tends to zero by splitting it at \(\sqrt n\). These two estimates prove the additional expansion.

Put \(g_0=\lfloor\log n/(4\log(4d))\rfloor\). With probability tending to one the coarse graph has at most \(\sqrt n\) cycles of length at most \(g_0\), by the original first-moment count. Moreover these short cycles have disjoint **group vertices**. If two different short cycles meet, their union contains a connected subgraph with cycle rank two, minimum degree two and at most \(2g_0\) edges. To extract it take a spanning tree and two additional edges and prune leaves. Such a multigraph is a subdivision of a theta graph, two cycles meeting at one vertex, or two cycles joined by a path. With \(j\) edges it has \(j-1\) vertices and at most a constant times \((j+1)^3\) shape descriptions by path lengths. This includes loops and parallel edges. Assign the vertices to groups and each edge to two port ends and a matching color. Prescribing \(j\) distinct edge occurrences has probability at most \((n-2j)^{-j}\) for a compatible choice. The expected number of these subgraphs is at most
\[
       \sum_{j\le2g_0} O((j+1)^3)q^{j-1}(4d)^j(n-2j)^{-j}
          =O\!\left((\log n)^4(4d)^{2g_0}/q\right)=o(1).
\]
For large \(n\), \(q\le n-2j\) throughout this sum. Thus there is a common realization with all the asserted properties.

Delete one edge from every short coarse cycle. At most \(\sqrt n\) edges are deleted in total and each port loses at most one incident edge. The surviving coarse girth exceeds \(g_0\), every balanced port cut still has at least \(dn/6-\sqrt n\) edges, and every port set of size at most \(n/2\) has at least its size in outgoing edges. The pruned port graph is connected. With maximum degree \(d\), a vertex ball of size at most \(n/2\) grows by a factor at least \(1+1/d\) at its next radius. Thus its diameter \(D\) is at most \(2\lceil\log_{1+1/d}n\rceil\). This realization needs no reconnection bridges. Random matchings followed by deletion of short cycles realize the stated properties with probability tending to one.

## Passing probability on the original words

For \(2\lfloor r/2\rfloor\le g_0\), the binomial law gives \(H\ge37q/54\) with probability at least \(1-e^{-q/1458}\). Even erasing \(\lfloor q/54\rfloor\) arbitrary prefix choices leaves \(2q/3\) or more groups with opposite ports. Every word keeping the other choices is balanced on the normalized ports. Each crossed equality link costs one ordinary OR clause at either helper value. Its loss satisfies
\[
                f\ge dn/6-\sqrt n > (d+3/2)n/8\ge \gamma m_0
\]
for large \(n\), where \(m_0\le (d+3/2)n\) is the number of native NAE rows and \(\gamma\le1/8\) is the ordinary gap. The original physical passing event is \(f<\gamma m_0\), since each row prints two ordinary OR clauses. An independent fair fallback has a balanced port word except with probability at most \(2e^{-n/18}\). On these satisfiable inputs the true physical passing probability is at least \(1-0.55^N\), where \(N\) is the compiler selector count. For \(T\) trials, including arbitrary scoring of attempted completions and the allowed erasures, projection onto passing gives
\[
       C_{\rm full}\ \ge\
       \frac{(1-0.55^N)^2}{T(e^{-q/1458}+2e^{-n/18})}.
\]
Here the proposal must output one of the prefix-preserving attempts or its independent fair fallback. [Physical passing event](completing-raw-words-on-the-full-spin-reduction.md#a-low-loss-word-from-a-sampler-on-the-complete-image)

In the same realization, \(r\ge 2\lceil D/2\rceil\) suffices for **certain** witness completion. At a decision row take a port path of length \(l\le D\) between its two ports. Starting from either of the two ports in that row, both rows of each path link are visible within \(2\lceil l/2\rceil\) incidence edges. Before the first port-port opposition every earlier anchor choice only attached a private anchor. The seen links therefore force the two ports equal, forbidding that first opposition. Either anchor-port choice extends to a global all-equal port witness. During the link stage, every first-row choice extends to both common endpoint values using the fresh helper. A feasible second choice enforces the endpoint equality and still extends to the same common port word. Tautological rows are already satisfied. Induction gives zero native loss for every completion of the final equations.

For the upper regime the choices and a witness are executable in polynomial time. Traverse the visible signed paired rows to recover the normalized port orientations. In the decision stage exactly the two anchor choices are available. At each link, test the at most three local pairs by its private helper and the two common endpoint orientations, keeping the prefix parities. These local tests characterize eligibility in this regime by the preceding extension argument. Lift the roots and check the original clauses. The witness probability and the lower bound on a physical sampling moment are separate statements. An exact source witness alone gives no upper bound on that moment.

The finite checker follows every reachable signed quotient, combining histories only when their parities on all remaining variables coincide. It evaluated 10,184 candidate tests, skipped 2,438 tautologies and verified 1,006 candidate decisions independently against full-word truth tables. Thirty rail cases and 36 connected port cases include independent literal switches. Splitting the two visits to each vertex of an Euler tour of \(K_5\) gives a ten-port cycle. Its \(M(r)\) is 15 for radii zero through three, three at radii four and five, and zero from radius six. The observed perfect-completion probabilities agree exactly with the formula at all nine tested radii. [Reproducer](../experiments/signed_quotient_nae_lookahead.py)
