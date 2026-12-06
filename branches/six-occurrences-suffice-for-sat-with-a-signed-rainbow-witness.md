# Six occurrences suffice for SAT with a signed rainbow witness

Distinguishing proper ternary formulas admitting a signed rainbow witness from ordinary Boolean UNSAT is NP-hard with **at most six occurrences per variable**. The reduction uses 210 clauses and 108 private variables per old exact-one clause, plus five shared Boolean variables per old variable. It decodes any satisfying weak word. A source word with at least \(h\) failed clauses under every assignment gives at least \(h\) failed printed clauses under every assignment. The source hardness is qualitative. [Cubic source theorem](https://arxiv.org/pdf/math/0003039) · [Two signed templates and five-port lower bound](the-occurrence-cost-of-the-signed-rainbow-promise-for-sat.md)

## A triangle factor and an implication chain

Use the 108 edges of \(K_3^{\times3}\) as private comparison sites in each block, writing \(u>v\) for a comparison and \(v>u\) for its complementary literal. The 27 vertices are strings in \(\mathbb F_3^3\). The four directions, in order, are
\[
               (1,1,2),\ (1,2,1),\ (1,2,2),\ (1,1,1).
\]
Each direction partitions the vertices into nine triangles. Every vertex has the eight neighbors obtained by adding or subtracting a direction.

On each triangle of the **first** factor forbid the two cyclic orientations by two proper OR clauses. There is consequently a winner beating the other two vertices on this triangle. For each vertex \(u\) and each consecutive pair of directions \(p,q\) add the two clauses
\[
        (u+p>u)\ \lor\ (u-p>u)\ \lor\ (u>u\mathbin\pm q).
\]
Every such clause has three different comparison sites. Winning both comparisons in one direction implies winning both in the next direction. Thus the nine first-factor winners beat every neighbor. They are independent, one per triangle, and the maximum independent-set theorem from the preceding note makes them one of the nine coordinate slices \(u_k=c\). This uses only 18 triangle and 162 implication clauses.

For fixed \(k\), coloring every signed comparison by the \(k\)-th coordinate of its tail is strong. The three tails in an implication clause are \(u+p,u-p,u\), a graph triangle. Both opposite signs at any comparison site have different colors. Conversely any orientation with all edges out of a coordinate slice pointing out satisfies the two types of clauses. Every triangle of tails contains a slice vertex, which supplies a true comparison.

## Readout at the sixth use

In the length-two comparison graph choose the five directed edges
\[
              (00,12),\ (01,20),\ (02,10),\ (02,21),\ (10,21).
\]
Their nine cross-role color pairs are covered as in the five-port proof. At old position \(j\) embed a two-string \(a\) as the three-string with entries \(a_{\mathbf1[k=j]}\). Give the five resulting comparisons **separate output sites** shared with the other clauses at that old variable. To force output \(u>v\) when \(u\) belongs to the winner slice, add one clause with the two guards \(u+p>u,u-p>u\) in the last direction \(p\) and the output comparison \(u>v\). Do the same at \(v\) with the complementary output. There are thirty such rows per block. Their genuine colorings agree on both signs of each shared site under the honest exact-one choice. A satisfying Boolean word forces the appropriate port literals for whichever color of the winner slice is selected. The two disjoint unions of five-bit cubes therefore decode a single bit per old variable and exact-one in every satisfied block. The proof also gives the absolute error bound by charging bad source clauses to their corresponding blocks.

For an edge in direction one, each of its ends uses it twice as a guard and it appears twice in the cycle tests. For an edge in direction two or three, each end uses it once as a consequent and twice as a guard. All these edges have degree six. In the last direction each end uses the edge once as a consequent. If \(m(u)\) counts output comparison endpoints at \(u\), a last-direction edge \(uv\) has degree \(2+m(u)+m(v)\). For the displayed five edges \(m(u)+m(v)\le4\) on every last-direction edge. This last bound involves only 27 local names and follows directly by enumerating the fifteen embedded outputs. Among the 108 private sites, 7 have degree two, 9 degree four, 2 degree five and 90 degree six. Each of the 15 local output sites has two uses, hence six globally on a cubic input. For a source with \(m\) clauses and \(m\) variables the output has \(113m\) sites and \(210m\) clauses. Its degree sum is \(630m\). [Literal construction](../experiments/six_occurrences_for_the_signed_rainbow_sat_promise.py)

## Independent controls

All \(3^9=19{,}683\) first-factor selections were tested against the literal core adjacency. Exactly nine are independent, and all nine sets are actual coordinate slices. Every one of the 210 clauses contains a forced winning literal in each appropriate cube. The four-clause cubic negative gives 840 proper signed rows and 452 sites. Exact elimination of the private coordinates leaves zero compatible choices of the honest slices. The six-clause positive gives 1,260 rows on 678 sites, with nine compatible choices. The six color orders all return a perfect word on the actual clauses and decode the chosen original solution. Complete bare and decorated words have respective losses zero on 23,940 and 31,500 clauses. [Finite factor, exact degrees and native replays](../experiments/check_six_occurrences_for_the_signed_rainbow_sat_promise.py)

The subsequent paired-auxiliary construction reaches exactly five occurrences for the weak-witness problem. [Exact-five theorem](exactly-five-occurrences-for-sat-with-a-signed-rainbow-witness.md) Strong-witness recognition at degree five and the obstructions to affine copying and to private-free exact-one clauses have separate proofs. The six-use negative concerns perfect Boolean satisfaction. A single false printed row does not meet the separate original verifier's extensive NO threshold.
