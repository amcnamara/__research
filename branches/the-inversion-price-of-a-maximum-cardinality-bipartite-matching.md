# The inversion price of a maximum-cardinality bipartite matching

Let \(G\) be an ordinary \(n\)-by-\(n\) Boolean adjacency matrix, \(n\ge1\), and write \(\nu(G)\) for its matching number. The circuit must output \(n^2\) named incidence bits for a matching in \(G\) of size \(\nu(G)\), including on every deficient graph. Constants and shared binary AND and OR gates are available. Every unary NOT counts, including any inversion at an output. With \(N=n^2\), every circuit needs at least

\[
\left\lceil\log_2(N-n+1)\right\rceil
\]

NOTs. A uniform circuit of size \(O(n^4)\) uses \(\lceil\log_2 N\rceil\). The two integers agree at side 12, giving **eight**. They also agree on an infinite sequence where the optimal perfect-matching-or-zero circuit uses one fewer inversion. At side three the two general bounds are three and four. A 2,540-gate circuit attains three. Its maximum of seven decreasing steps along an increasing input chain is optimal among all selectors. [Circuit and finite selection table](../experiments/shared_inversions_for_maximum_cardinality_matching.py) · [Perfect matching or zero](total-named-matching-search-by-positive-row-coverage.md)

## Deleting reported edges

Start from any nonempty graph and remove one edge in its current output. Each such deletion lowers the matching number by zero or one, since the other edges of the old word still form a matching. If the two cardinalities agree, the new word must include an edge absent from the old word. In the reversed increasing chain one named output bit therefore goes from one to zero. Continue until the graph is empty. Starting from \(G\), there were exactly \(|E(G)|\) steps and exactly \(\nu(G)\) unit drops in cardinality. This forces at least \(|E(G)|-\nu(G)\) decreasing steps. On the complete graph the lower bound is \(N-n\).

For \(q\) shared NOTs, the binary signature of their outputs in topological order is nonincreasing on an increasing chain and strictly decreases at every output decrease. Indeed, the first NOT whose value changes sees a positive computation with all earlier NOT outputs fixed. Its change is necessarily from one to zero. While the whole signature is fixed the outputs are monotone. There are at most \(2^q\) signatures. This proves the lower bound for arbitrary circuit size and arbitrary deterministic choices between tied optima. [Markov's inversion theorem for systems](https://www.mathnet.ru/eng/dan22436) · [Formal signature lemma](../lean/MatchingWitnessInversions.lean)

## A polynomial circuit on all graphs

Sort the \(N\) input bits by positive AND/OR comparators, saving the comparator inputs. On nonempty graphs the possible weights are \(1,\ldots,N\). Bisect the ordered levels in parallel, using one shared NOT at each depth to complement the comparison in the current interval. The resulting exact-weight flags give the complement of every sorted bit. Reverse each comparator using the recorded positive inputs and the two known output complements. For inputs \(a,b\), the complement of \(a\) equals \(\neg(a\lor b)\lor(b\land\neg(a\land b))\), and the other complement follows by symmetry. After this reversal every raw edge has both rails. [Shared level decoder](../experiments/check_residue_and_shared_inverters_on_clique_permissions.py) · [Reverse sorting circuit](../experiments/graphic_nullity_gates_for_bipartite_matching_witnesses.py)

Run the deterministic alternating-path matcher using both rails and ordinary positive gates. After processing each new left vertex the current matching is maximum on the processed rows. If the optimum increases, the symmetric difference with a larger matching contains an augmenting path. Such a path must start at the new row, since a path starting at a previously exposed row and using the new unmatched row internally is impossible. The circuit searches from that new row and augments if a free column is reached. An AND with the positive nonempty flag on every output gives exactly the empty matching on the input omitted by the weight decoder. Insertion sorting and its reversal cost \(O(N^2)\) binary gates. The \(n\) augmentations each take \(O(n)\) breadth-first and recovery rounds on \(O(n^2)\) arcs. All gates, including the \(\lceil\log_2 N\rceil\) actual NOTs, can be generated in polynomial time. [Named alternating-path implementation](../experiments/kleene_matching_on_partial_permissions.py)

For the infinite separation let \(p=\lfloor 2^j\sqrt2\rfloor,\ n=p+1,\ K=2^{2j+1}\), with \(j\ge1\). Then \(p^2<K<(p+1)^2<2K\) and \(p^2+1>K/2\). Thus perfect matching or zero takes \(2j+1\) inversions. If \(\{2^j\sqrt2\}<1/2\), the integer inequality \(4K<(2p+1)^2\) gives \(K\le p(p+1)=N-n\). The forced-change bound and weight circuit then both give \(2j+2\) for maximum-cardinality output. Infinitely many \(j\) satisfy the fractional-part condition, since the irrational binary expansion of \(\sqrt2\) has infinitely many zero digits. The other digit occurs infinitely often too. At those sides the two general bounds leave one inversion unresolved, with the side-three finite result below.

## Exact side-three selector

For a fixed legal choice \(w(g)\) on every nine-bit mask, put \(d(0)=0\) and compute

\[
d(g)=\max_{e\in g}\left(d(g-e)+{\bf1}\{w(g-e)\setminus w(g)\ne\varnothing\}\right).
\]

This gives the largest possible number of decreasing steps on any increasing chain ending at \(g\). Refining a strict inclusion with a decrease retains at least one decrease. The supplied 512-digit table specifies the index of a maximum word in numerical order for each input. It gives \(d(511)=7\). Taking the least maximum mask at every input gives eight instead.

The threshold \(d(g)\ge t\) is monotone and has a positive DNF on its inclusion-minimal masks. Decode the eight exact levels with three shared NOTs. For each output edge take the OR over all table entries \(h\) containing it in \(w(h)\), requiring both \(h\subseteq g\) and the level flag \(d(g)=d(h)\). Equal levels force \(w(h)\subseteq w(g)\) for comparable inputs, and taking \(h=g\) supplies every desired edge. This yields 2,540 gate entries including two constants. The input masks \(0,128,384,448,464,472,504,508,510,511\) realize seven drops across their nine steps.

To rule out six decreasing steps, restrict a hypothetical selector to the 20 masks in the checker. Relabel columns once so that its complete-graph word is the diagonal, mask 273. On each listed \(g\) enumerate its legal maximum words \(a\) and every rank \(|E(g)|-\nu(g)\le r\le6\). A comparable pair \(g\subset h\) with labels \((a,r),(b,s)\) requires \(r<s\) or \(r=s\) and \(a\subseteq b\). The checker enumerates all assignments subject to these necessary conditions. It drops a label only when a comparable neighbor has no compatible label, then branches exhaustively on the smallest undecided domain. All branches fail. There are 156 initial labels, 116 comparable pairs and 405 search nodes. This certificate and the circuit replay use integer arithmetic and do not require the synthesis solver. The seven-change price applies to the best selection of maximum words; the three-NOT price already follows from the six-change lower bound and the emitted circuit. [Twenty-mask obstruction and exhaustive output checks](../experiments/check_shared_inversions_for_maximum_cardinality_matching.py)

## Replays on deficient inputs

Across all 512 side-three masks the previous partial output already had maximum size on 247 perfect graphs, nine deficient graphs of matching number two, and the empty graph. It was short on the other 255 inputs. The subsequent row-cover gate returned zero on all 264 nonempty deficient inputs. The present side-three circuit returns a maximum on every mask. Its cardinality is checked by an independent optimization over available columns, and every returned edge and endpoint is checked directly.

The uniform weight circuit also passed every graph through side four. At side 12 its 560,451 entries include eight NOTs. It returned the optimum on 32 test inputs and produced 132 actual reversed-chain decreases across the 144 selected-edge deletions, with 12 cardinality drops. Exact integer arithmetic confirmed the side sequence for the first 512 indices \(j\). These are results on ordinary adjacency and named search. General circuit size for matching remains polynomial, and the inversion bound for deciding perfectness from a single output is a separate question.
