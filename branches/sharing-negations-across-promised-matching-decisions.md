# Sharing negations across promised matching decisions

**Theorem 1 (version 1, December 6, 2026).** Consider \(t\) independent \(n\)-by-\(n\) Boolean adjacency matrices, for even \(n\ge8\). Each matrix has one of four edge counts
\[
                  0,\qquad a=n,\qquad b=n+3n^2/4,\qquad n^2 .
\]
Gates have fan-in at most two, with unrestricted fanout. Write \(S_n\) for the least size of an AND/OR circuit that decides bipartite perfect matching on those layers. Constants and wires may be substituted freely. Then \(S_n=\exp(\Omega(\sqrt n))\) as a lower bound. Three requests about the same matrices have the following costs.

| Requested output | NOT gates sufficient at polynomial size | Lower bound using fewer NOTs |
| --- | ---: | ---: |
| The answer at a supplied one-hot index | 1 | Size at least \(S_n\) |
| All \(t\) matching answers | \(\lceil\log_2(t+1)\rceil\) | Size at least \(S_n\) |
| The recursive majority below, with \(t=2^{j+1}-1\) | \(j+1\) | Size at least \(S_n\) |

The polynomial in the upper bounds is uniform in \(n,t\). The budgets are therefore exact for polynomial-size families whenever \(\log(t n^2)=o(\sqrt n)\), including polynomially many matrices. Every requested answer admits a monotone extension on the matrix inputs, for example by applying the same outer operation to ordinary perfect matching. The lower bounds concern the **size** of the circuit. An unbounded-size monotone circuit can compute each answer.

The two interior layers already force ordinary matching on a square submatrix of side \(\lfloor n/8\rfloor\) with an identity padding block. Indeed, \((n-\lfloor n/8\rfloor)(n-1)\ge3n^2/4-1\), and the only weights congruent to \(n\) modulo \(3n^2/4\) are \(a,b\). The earlier Hall-rectangle argument and Rao's Corollary 2 give the claimed lower bound. The published STOC lower bound suffices with the exponent \(n^{1/3-o(1)}\). The empty and complete layers supply legal endpoints for the restrictions below. [Two-layer theorem](monotone-matching-between-two-edge-count-layers.md) · [Rao, ECCC TR26-129 revision 5, external preprint](https://eccc.weizmann.ac.il/report/2026/129/revision/5/download/) · [Cavalar et al., STOC 2026](https://doi.org/10.1145/3798129.3800824)

## One shared circuit for all the answers

For each block compute the monotone threshold \(g_i=[|X_i|\ge b]\). Obtain all \(t\) complements \(\overline{g_i}\) using a polynomial-size shared inverter with \(\lceil\log_2(t+1)\rceil\) NOT gates. One implementation selects the total number of high flags by binary search on its \(t+1\) possible values. At a given depth OR together the upper-half tests gated by their mutually exclusive active intervals. The lower-half test uses a single shared NOT. On the selected count \(s\), testing whether at least \(s\) of the remaining flags are set gives \(\overline{g_i}\). All rank tests use AND/OR gates. [Fischer, *The Complexity of Negation-Limited Networks*](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TM-065.pdf) · [Implemented layer inverter](../experiments/check_residue_and_shared_inverters_on_clique_permissions.py)

For an edge \(e\) of block \(i\), give the ordinary matching circuit its positive input \(x_e\) and the second wire
\[
   (\overline{g_i}\wedge[|X_i\setminus e|\ge a])
          \ \vee\ [|X_i\setminus e|\ge b].
\]
On either interior layer this second wire equals \(1-x_e\). Copy each gate together with its complement, using De Morgan's laws to compute both with positive gates. If the copied answer is \(v_i\), output \([|X_i|=n^2]\vee([|X_i|\ge a]\wedge v_i)\). The two outer layers now have their correct values independently of the second wires there. The ordinary matching circuit is a polynomial unrolling of augmenting paths. Collecting its \(t\) answers or applying any polynomial-size monotone outer circuit requires no further negation. [Augmenting-path circuit](../experiments/kleene_matching_on_partial_permissions.py)

For a supplied one-hot address, first select each entry of the requested matrix by an OR of selector-gated entries. The selected matrix still has one of the same four weights. Its circuit only inverts one high flag. Fixing the address to one position and the other matrices to empty gives the lower bound \(S_n\) at zero NOT gates.

## Simultaneous decisions force a stable block

Topologically order the \(q\) NOT gates. Their output tuple is lexicographically nonincreasing when the raw input increases coordinatewise. At the first differing gate the outputs of all earlier NOT gates are identical at both endpoints. Freeze those earlier outputs. The input of the first differing gate is now monotone and can change only from zero to one. Its negated output changes from one to zero. Identical tuples at two comparable inputs consequently force that same tuple everywhere between them. This argument applies to circuit wires on the full cube, including outside the promise.

Form a chain of \(t+1\) legal inputs by changing one consecutive block at a time from empty to complete. At most \(2^q-1\) intervals change the tuple. If \(2^q\le t\), take a stable interval. Keep the other blocks at their endpoints and vary its one matrix freely. Replace each NOT by the corresponding constant. On every legal value of the free block, its designated output remains the true matching answer. This gives a monotone circuit of the original size or smaller and proves the vector bound. Jukna established earlier multivariate-output lower bounds for monotone functions. Here the two middle matching layers, the two legal endpoints and the shared threshold-flag upper bound give an exact budget for these matrix decisions. [Jukna, *Information Processing Letters* 89 (2004)](https://doi.org/10.1016/j.ipl.2003.10.003)

## A single bit with the same budget

Let \(h\) denote the promised matching decision. Set \(T_0=h\), and form \(T_{j+1}=\operatorname{Maj}_3(T_j(X),T_j(Y),h(Z))\) on disjoint blocks. Thus \(T_j\) uses \(2^{j+1}-1\) matrices. We apply the first-NOT argument of Kardeş, Lemma 2.1, on the product of legal layers. The dependence on which blocks may be fixed matters for this promise. [Kardeş, *Nearly Optimal Negation Bounds for Monotone Boolean Functions*, arXiv v1, external preprint](https://arxiv.org/html/2612.00464v1#S2)

Inductively every circuit for \(T_j\) with at most \(j\) NOT gates has size at least \(S_n\). The base is the definition of \(S_n\). In a putative smaller circuit for \(T_{j+1}\) with zero inversions, fix all \(X\) matrices complete and all \(Y\) matrices empty. This computes \(h(Z)\) monotonically. Otherwise let \(g\) enter the first NOT. It is a monotone circuit. At those same settings, some **legal** \(z\) satisfies \(g(\mathbf1,\mathbf0,z)\ne h(z)\), by the definition of \(S_n\) on the four layers.

- When \(g=1\) and \(h(z)=0\), fix \(X=\mathbf1,Z=z\). Increasing \(Y\) keeps \(g=1\), and the output target is \(T_j(Y)\).
- When \(g=0\) and \(h(z)=1\), fix \(Y=\mathbf0,Z=z\). Decreasing \(X\) keeps \(g=0\), and the output target is \(T_j(X)\).

Both restrictions remove a NOT and preserve the whole product promise for the surviving subtree. The induction hypothesis rules out both cases. The shared inverter upper on all leaf flags uses precisely \(j+1\) NOT gates. Kardeş's total-function lower bound and construction of the recursion are external. The matching upper at the next gate and the comparison with one addressed answer here use the four-layer promise.

## Finite checks and transfer obligation

The checker built the shared circuit out of actual two-input gates, evaluated its wires and compared each answer with direct enumeration of perfect matchings. It checked 117,228 answer bits on 66,120 matrix inputs. At seven side-three matrices the circuit returning all answers and their recursive majority used three NOT gates among 11,065 gates. The one-hot reader used one among 1,661. At eight matrices the all-answer circuit used four. At the theorem’s eight-by-eight side, all 216 triples of six positive and negative graphs on the actual four layers returned the correct four-bit word in a 784,291-gate circuit with two NOTs. A permutation oracle checked the six graph labels against all 40,320 possible witnesses. The checker also examined 3,768 corner profiles, 22,512 interior profiles on stable blocks and 37 sharp examples of the change count. Both directions of first-gate disagreement occurred at three and seven matrices, with 1,364 resulting scalar restrictions. These finite counts test the constructions. The asymptotic necessity uses the monotone lower bound. [Reproducer](../experiments/check_shared_negations_on_matching_products.py)

All these matching tasks have unrestricted uniform polynomial-time algorithms. A transfer to an unrestricted lower bound would need to force a low negation budget on a decider for an NP language while preserving the input promise and output request. Replacing a simultaneous request by a single addressed bit can lower that budget from logarithmic to one on exactly this family. Catalogue family 040.
