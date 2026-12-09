# Four shared NOTs to name a five-vertex Hall clique

Give a circuit the 16 positive cross-edge permissions between two public four-cliques. On every graph containing a five-clique it must output the eight incidence bits of one such clique. **Exactly four shared NOT gates are necessary and sufficient.** The lower bound permits arbitrary outputs on every negative input, arbitrary positive circuit size, and any choice among legal cliques. The polynomial-size upper circuit returns zero on every negative input. Thus the two negative-input conventions have the same gate count. [Earlier three-NOT lower and four-NOT construction](naming-a-hall-clique-on-positive-cross-permissions.md)

Let \(Y\) be the raw permission matrix. A legal word consists of nonempty row and column sets \(R,C\) with \(|R|+|C|=5\) and \(R\times C\subseteq Y\). Write \(L(Y)\) for the largest number of successive constant-word runs on an increasing chain of positive subgraphs ending at \(Y\), for any one fixed selector. For comparable positive inputs \(A\subseteq B\),
\[
L(A)+{\bf1}[W(A)\ne W(B)]\le L(B).
\]
The words have the same Hamming weight, so each word change loses a named vertex. On any increasing chain, each shared NOT splits each preceding fixed-signature interval into at most two. On the final intervals every output wire is monotone. Thus a circuit with three NOTs has at most eight constant-word runs on any positive chain.

## Small certificates on the positive subgraphs

The previously checked deletion game gives a starting lower bound \(v(Y)\le L(Y)\) on positive inputs. Put \(v=0\) on negatives for this recurrence. For a positive input, minimize over its legal words \(W\) the quantity \(1+\max_{e\in R_W\times C_W} v(Y-e)\). Deleting any such \(e\) makes the current word illegal. If the child is positive, this forces a new word. Otherwise the parent already supplies a run. This game alone gives eight at the complete four-by-four graph, and five at side three. [Previous recurrence and raw circuit](naming-a-hall-clique-on-positive-cross-permissions.md)

Two smaller hosts suffice. Number permissions in row-major order from bit zero. Mask \(0x7777\) has three complete columns. Mask \(0xf777\) adds one edge of the fourth column at the fourth row. Every selector needs at least six runs on the first host and at least seven on the second.

The finite certificates in the checker give lists of at most fourteen positive masks per case. At a mask \(A\) start with every pair \((w,i)\) such that \(w\) is an actual five-clique and \(v(A)\le i\le k\), where \(k\) is the tested cap. Fix the alleged top word and give it level \(k\). Raising the top to the cap preserves all incoming inequalities. For each comparable pair remove any label that has no compatible partner at the other endpoint. Emptying a domain disproves the cap. The checker does this using integer sets, with no synthesis solver or time limit in the proof.

| Host and tested cap | Representative eight-bit vertex words | Root orbit sizes | Positive masks per case |
| --- | --- | --- | --- |
| \(0x7777\), five runs | 115, 55, 31 | 6, 12, 3 | 7, 7, 7 |
| \(0xf777\), six runs | 115, 121, 55, 59, 31, 248 | 3, 3, 3, 9, 3, 1 | 13, 13, 13, 13, 14, 2 |

The last row's representative 248 uses the pendant edge. Removing it leaves \(0x7777\), where the preceding three cases already force six runs. All 21 and 22 legal top words are covered by row and column permutations preserving the corresponding host. Each relabelling transports the entire hypothetical selector. The cases place no symmetry restriction on it. [Masks and independent checking procedure](../experiments/check_four_inversions_for_a_hall_clique.py)

## Removing two edges in a common row or column

Every host obtained by removing two aligned permissions from the full matrix contains a relabelled or transposed copy of \(0xf777\). Its level is therefore at least seven. Suppose the full matrix has level at most eight, and call its reported word \(W\). For each edge \(e\) of its required rectangle, remove \(e\). The resulting word \(U_e\) differs from \(W\), so this single-deletion host has level at most seven.

For every other edge \(f\) sharing an endpoint with \(e\), the host missing both edges has level at least seven and lies below the host missing only \(e\). Its word must equal \(U_e\). Thus \(U_e\) requires none of the edges incident to either endpoint of \(e\). Since both shores of \(U_e\) are nonempty, it avoids both endpoint vertices.

If \(f\) also belongs to the rectangle of \(W\), the same two-deletion host forces \(U_e=U_f\). Every pair of edges in a nonempty rectangle can be linked by edges sharing endpoints. All these single-deletion words therefore coincide. This common five-set would avoid all five vertices of \(W\), leaving only three possible vertices. Hence the full matrix needs at least nine runs. The argument only visits positive hosts. Lean checks the equal-level implication and the contradiction from row and column agreement, given the stated local bounds and intersection hypotheses. [Lean declarations](../lean/HallCliqueAlignedPunctures.lean)

## Original arrays and signed clauses

The executable checks 32 labelled copies of the pendant, all 48 aligned pairs and 320 first deletions across the 56 legal top words. The existing 6,310-entry circuit uses four NOTs. It returns a legal five-set on all 27,713 positive masks and zero on all 37,823 negatives. An independent augmenting-matching check on the missing graph also verifies each sign of the decision. The actual circuit's longest chain has ten positive runs. The all-selector lower bound is nine, leaving the optimal number of runs between nine and ten.

For one and two padding isolates, the verifier lifts the ten distinct reported words to the original ternary SAT input. The graph-plus-restoration arrays have 7,010 and 7,094 entries and retain four NOTs. Each nine-vertex print has 364,428 named bits and 935,376 clauses. Each ten-vertex print has 455,175 named bits and 1,168,296 clauses. All 20 words agreed bit by bit with the original lift and satisfied every printed clause. This fixes the inversion price of naming the Hall clique on positive cross permissions. The unrestricted matching and Hall computations are polynomial time, and this bound gives no implication from \(P=BQP\) about \(P\) versus \(NP\). [Truth table, ten-input chain and original clause checks](../experiments/check_four_inversions_for_a_hall_clique.py)
