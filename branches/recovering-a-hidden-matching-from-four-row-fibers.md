# Recovering a hidden matching from the received four-row fibers

The explicit satisfiable source on which all six whole-shore vote pins fail has a deterministic polynomial-time decoder from the signed clauses alone. It recovers **the entire hidden matching** and returns a perfect raw word under arbitrary site renaming, row and literal order, site switching, and any allowed choice of literal corners. At \(q=577\), after scrambling all 1,329,408 rows, the decoder located all 1,154 marked rows and produced a zero-loss word. Its two complete native witness extensions have zero loss over 58,493,952 printed clauses combined. The six pinned optima on this very source are all above the 124,632 passing cutoff. [Vote-pin exclusion and explicit source](pinning-one-vote-color-on-switched-matching-sources.md)

The decoder works more generally for a binary four-row lift of a simple base hypergraph under a connectivity test on the received equations. A matching can be unidentifiable when this test fails. One connected degree-six family has \(4^k\) different matching explanations, all compatible with perfect words on the same signed input. Its passing search is executable by elementary local choices.

## Recognizing the four rows and correcting their signs

Replace each base site \(i\) by two sites \(i^0,i^1\). Each base triple \(e=(i,j,k)\) has four ternary clauses, one for each local label vector \(t=(t_i,t_j,t_k)\) of a specified parity. The parity of allowed \(t\) may vary by triple. Signs and the order of the clauses are arbitrary. The ordinary source row supplies
```math
 b_r=1\oplus(\#\text{ negative literals in }r\bmod2).
```
Writing \(A\) for the binary incidence matrix, the input has a hidden word \(x\) with \(Ax=b\oplus\mathbf1_E\). A matching \(E\) consists of pairwise site-disjoint rows. Every two distinct rows over one base edge share one site, so at most one is in \(E\). In fact the correction below needs only this last per-edge condition. A row with true parity \(b_r\) has an odd number of satisfied literals.

Each pair of twin sites has identical open neighborhood in the primal graph, which joins two sites when they share a row. These neighborhoods are precisely the unions of the twin pairs belonging to the neighbors of the underlying base site. Whenever distinct base sites have distinct open neighborhoods, equality of the received bitsets recovers exactly the twin fibers. Order the two sites arbitrarily within each recovered pair. Group rows by their three fibers, and check that each group consists of exactly the four distinct patterns of one local parity. This procedure uses neither signs nor a supplied coloring. The same checker accepts a supplied pairing for bases with coincident neighborhoods.

XORing the four right sides over a base triple cancels all six site bits, each of which occurs twice. The observed syndrome is odd precisely on the groups with one hidden error. Define \(d_i=x_{i^0}\oplus x_{i^1}\). On a clean group the two rows with patterns \(t\) and \(t\oplus e_i\oplus e_j\) directly supply
\[
                       b_t\oplus b_{t\oplus e_i\oplus e_j}=d_i\oplus d_j .
\]
Recover these pair differences on the graph connecting the three fibers of every clean group. Traversing a spanning forest, or a parity union-find, fixes \(d_i\) up to one additive bit per component.

**Correction criterion.** Each odd group's three fibers belong to one clean component. For such a group, let \(\hat d_i\) be the recovered offsets. The four adjusted observations
\[
                   b_t\oplus\bigoplus_{i\in e} t_i\hat d_i
\]
agree at the three clean rows and differ at the corrupted row. Indeed the true parity at \(t\) is \(\bigoplus_{i\in e} x_{i^0}\oplus\bigoplus_{i\in e}t_i d_i\). Changing the three offsets by a common bit adds the same constant to all four rows since their local label parity is fixed. Selecting the unique minority therefore identifies the actual received row. This proves uniqueness of the matching on the input under the promise. It is valid with many disconnected clean components when no odd group crosses them.

Solve \(Ay=b\oplus\mathbf1_E\) by binary elimination. Every solution loses at most \(|E|\) original clauses, hence passes whenever \(|E|<3s/32\). If the full kernel has dimension at most two, score its at most four solutions and select a perfect one whenever the input has a perfect planting with that error set. The implementation verifies the parity error set and measures ordinary loss on the actual rows. A deterministic preliminary subsystem with nullity at most two can be used by testing all four candidate words against the entire input. Otherwise it solves the full system. The resulting assignments are **search outputs**. Complete Gibbs sampling on general signed inputs remains open. [Recognition, correction, elimination and native extension](../experiments/matching_errors_in_four_lift_quartets.py)

## Why the explicit source meets the criterion

In the cyclic construction with three shores of size \(2q\), the reduced coordinates form three shores of size \(q\). Each two reduced sites on different shores with distinct coordinates occur together. The third coordinate is determined by \((u,u+\delta,u+2\delta)\), with every nonzero slope allowed. The four lifts have precisely the allowed type parity. Two reduced sites in the same shore have different omitted-neighbor coordinates, while two in different shores have different adjacent shores. Thus their open neighborhoods are distinct, and all actual pairs of twin sites are recovered.

Each fiber meets at most two contaminated base triples, as the marked rows use distinct physical sites in that fiber. The first-to-second reduced shore adjacency starts as the complete bipartite graph minus a matching. After deleting contaminated triples it misses at most three neighbors per vertex. Two first-shore vertices have a common second-shore neighbor at \(q>6\), and every second-shore vertex has an incident edge. Every third-shore site retains at least \(q-3>0\) triples. The clean graph is connected on **every** matching. These facts justify the input-only correction even when the matching and literal signs are chosen after seeing the source.

The two-dimensional homogeneous kernel was proved from the three distinct slopes in each type. All corrected candidates are the planting translated by the four even whole-shore flips. Ordinary scoring selects a perfect word under the promised printing. The decoder reconstructs neither the additive coordinates nor the discrete logarithms used to generate the example. On the growing fixed-degree large-girth sources, the four incident triples required by this test can be absent. [Kernel proof and separate fixed-degree exclusion](pinning-one-vote-color-on-switched-matching-sources.md)

## A connected ambiguity with all literal signs fixed

Take \(k\ge3\) leaf triples \((A_i,B_i,C_i)\) with all \(B_i,C_i\) private. Join successive \(A_i,A_{i+1}\) cyclically through clean triples \((A_i,M_i,P_i)\), \((A_{i+1},M_i,Q_i)\) with private \(M_i,P_i,Q_i\) for each join. Use the four even lift patterns in every group. In clean groups make all literals negative. In leaf groups make all literals positive except for the first literal in the \(000\) row, which is negative. The received input is proper, linear and connected with \(12k\) rows and maximum site degree six.

Hold both physical bits at each \(A_i\) and all connector bits at zero. This satisfies the clean clauses with the required odd true-literal parity. The four observations at a leaf have odd syndrome. Choose any one of its four rows as the error. After that reversal the equations for the four free \(B,C\) bits are the even-consistency equations on a \(K_{2,2}\) cycle. They have two solutions, related by flipping both free fibers. All three unmarked rows have odd true-literal counts. If the marked row's \(A_i\) literal is false, its two free literals have equal truth values and one of the two solutions makes them both true. If the \(A_i\) literal is true, the marked row already holds. Therefore every choice extends to a perfect raw word. Choices in distinct leaves use disjoint actual sites. Conversely exactly one row in each leaf and none in the clean groups can be erroneous under the matching promise. This gives exactly \(4^k\) distinct error locations on a single signed formula. Under a uniform choice among explanations, any procedure given just the formula has recovery probability at most \(4^{-k}\), including a quantum procedure. A perfect word can be produced by taking any of the allowed fillings independently on every leaf.

## Reproducible controls

The checker tests all 512 one-row corrections across both lift parities, all six-bit words and all possible single-error locations. It also verifies all 1,024 matching explanations on a connected 60-row source. Twelve supplied-pair instances on noncyclic or partially deleted bases cover 1,728 ordinary rows and both original physical lifts over 76,032 clauses.

On the scrambled \(q=193\) instance, arbitrary allowed corners gave 386 recovered errors in 148,224 rows. Both native completions had zero loss over 6,521,856 clauses. At \(q=577\) the input used the balanced wrong-vote table, the full hidden matching, and a fresh site switch. All 1,154 corrected indices matched the separately retained ground truth. All raw names and private extension bits were generated. The native checker grouped the literal truth values and actual private packet bytes and evaluated the original 19- and 25-clause templates, accounting for every clause at the single shared anchor. [Complete archived checker](../experiments/check_matching_errors_in_four_lift_quartets.py)
