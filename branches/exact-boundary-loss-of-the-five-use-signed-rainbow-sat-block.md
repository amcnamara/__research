# Exact boundary loss of the five-use signed rainbow SAT block

Fix the 30 exposed Boolean comparisons of a 564-clause block of the signed rainbow reduction. An eligible vertex of the comparison graph is one at which every incident exposed comparison points out. If \(E\) is the eligible set, the exact minimum over all remaining Boolean sites is
\[
                         9-\alpha(G[E]),\qquad G=K_3^{\times3}.
\]
This gives both an optimizer and an independent converse that permits arbitrary private bits. The reduction and its pairwise bank decoder are due to the [five-use construction](exactly-five-occurrences-for-sat-with-a-signed-rainbow-witness.md).

## Eliminating every private bit

The first factor splits the 27 vertices into nine triangles. Assign each triangle its two cycle clauses and the implication clauses issued by its three vertices. This partitions the printed clause occurrences, including the two separate implications that can mention the same comparison from its two ends. In any zero-loss part, the triangle is transitive. Its unique winner forces both initial private bits, then every descendant pair, then all outgoing comparisons. Two such winners cannot be adjacent, since they would disagree on their shared comparison. They are eligible, so at most \(\alpha(G[E])\) parts can each have zero loss.

Conversely take any maximum eligible independent set. It selects at most one vertex per triangle. Orient all core comparisons incident with it outward. In every triangle it misses orient its three edges cyclically. Other choices of core orientations are free. Set all twelve private bits at a selected vertex to one, and every other private bit to zero. Every selected winner can issue all its outputs. Every other vertex has at most one winning root comparison, hence its first two implication clauses hold and its descendants impose no requirements. Each cyclic triangle loses one clause. All named port values have been preserved. Since names shared between original blocks are precisely their pairwise banks, minimizing the sum of these local prices over shared port values gives the exact optimum before regularization.

The checker intersects three lists of 36 eligible masks with the multiplicities of their 1,024 local inputs. It computes each independence number by deletion/contraction and independently by intersection with all 90 maximal independent sets. It builds a complete 462-bit word for a representative of every one of the 15,552 resulting masks and scores all 564 clauses. The counts below are numbers of distinct 30-bit boundaries. [All-boundary checker](../experiments/check_all_boundary_loss_values_of_a_five_use_rainbow_block.py)

| Minimum failed clauses | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Port assignments | 24,768 | 1,346,624 | 28,978,176 | 239,918,080 | 503,395,072 | 269,707,776 | 30,371,328 |

## The zero set and the count on a whole source

The nine-element independent sets of \(G\) are the nine coordinate slices \(u_k=c\). One can check this directly by trying one vertex per triangle, or use the comparison-graph proof in the parent. A slice with true position \(k\) requires each five-bit bank at position \(j\) to belong to the face \(B_{[k=j],c}\) consisting of all comparisons pointing out of color \(c\) in the specified role. Conversely every choice in those six bank faces admits the optimizer above. Reading the five comparison endpoints gives six **pairwise disjoint** faces, of respective sizes 2, 4 and 4 in color order for each role. Twelve of the 32 five-bit words belong to none. Consequently the products for distinct slices are disjoint. Their total size is \(3(2^6+2\cdot4^6)=24,768\).

In the entire compact formula, each original variable has one bank for each pair of its three occurrences. On a perfect boundary each shared bank forces the same role and the same color at its two blocks. The roles produce one exact-one source solution. The color is common throughout each connected component of the source incidence graph. Conversely any such solution and one color per component permit all bank choices on the indicated faces independently. Distinct solutions or component colors give disjoint port assignments. Writing \(Z\) for the number of exact-one assignments and \(m_C\) for the number of clauses of a component, the number of distinct shared port assignments extendible to a perfect compact word is
\[
                     Z\prod_C(2^{3m_C}+2\,4^{3m_C}).
\]
There are \(3m_C\) banks because the source is cubic. Private completions can have their own multiplicities. On the explicit positive control, flipping private bit 247 at a nonwinning vertex leaves a complete satisfying assignment. The literal checker exhausts all \(27\cdot4\cdot2^{12}=442,368\) local private and root states, gives one full word for each admissible boundary, and joins the actual shared names. The connected six-clause positive has three old solutions and 412,317,646,848 distinct port assignments. Its negative counterpart has zero. [Projection and shared-bank checker](../experiments/check_exact_port_projections_of_five_use_rainbow_blocks.py)
