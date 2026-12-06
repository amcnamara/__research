# Half-clique on the complement of a bipartite matching input

**Theorem 1 (December 6, 2026).** Let \(w\) be the number of vertices in an ordinary undirected graph. A deterministic circuit deciding whether it contains a clique of size \(\lceil w/2\rceil\), with at most \(q\) shared internal NOT gates and fan-in-two AND/OR gates, needs
\[
       2^{\,\Omega(\sqrt{w/2^q})}
\]
gates whenever \(w/2^q\) is sufficiently large. A fixed final output complement may be free. For every fixed \(D\), circuits of size at most \(w^D\) therefore need
\[
                 q\ \ge\ \log_2 w-2\log_2\log_2 w-O_D(1).
\]
The bound already holds when all but one or two vertices lie in two publicly specified equal cliques, and the remaining vertices are isolated. This restricted decision is in P. The full graph language HALF-CLIQUE is NP-complete. Its lower bound here concerns the internal inversion budget.

The source of the quantitative estimate is the total bipartite-matching lower bound, which uses Rao's variable-gap monotone theorem. The graph identity below is the classical bipartite matching–vertex cover theorem applied to a complement. It supplies the dual of the entire matching decision under a fixed literal projection. [Total matching proof](shared-negation-lower-bounds-for-ordinary-bipartite-perfect-matching.md) · [Independent matching audit](first-inversion-restrictions-preserve-the-matching-deficiency.md) · [Rao, Theorem 1](https://homes.cs.washington.edu/~anuprao/pubs/matchinglowerbound.pdf)

## The numbered graph and both polarities

Put \(k=\lceil w/2\rceil\) and \(n=k-1\). Use vertices \(0,\ldots,n-1\) as the left clique and \(n,\ldots,2n-1\) as the right clique. Put the original positive matrix input \(Y_{ij}\) on edge \(\{i,n+j\}\). Give all within-shore edges label one and every edge incident to a remaining vertex label zero. There is one isolated vertex for odd \(w\) and two for even \(w\). The threshold is \(n+1\) in both cases. Each of the \(n^2\) original input bits occurs exactly once. This map uses only constants and positive wires.

Let \(X=\bar Y\) be the bipartite graph of *missing* cross edges. An actual clique within the two shores is precisely an independent set in \(X\). Its largest size is \(2n-\nu(X)\). Indeed, the complement of an independent set is a vertex cover, a matching lower bounds the size of every cover, and alternating reachability from unmatched rows of a maximum matching yields a cover of exactly that size. The isolated vertices have no effect on the maximum for \(n\ge1\). In particular the graph with permission matrix \(Y\) has a \(k\)-clique exactly when \(X\) lacks a perfect matching. Its decision on the positive wires \(Y\) equals \(\mathrm{PM}_n^*(Y)=1-\mathrm{PM}_n(\bar Y)\).

For a putative HALF-CLIQUE circuit, first substitute the stated constants and positive wires. Dualize the resulting De Morgan circuit by interchanging AND with OR and zero with one. Keep every input, shared NOT gate, outgoing wire and the optional final inversion. At every gate the new truth function is \(f^*(x)=1-f(\bar x)\), including at a NOT node. This produces a circuit of at most the original size and NOT budget deciding ordinary \(\mathrm{PM}_n\) on every matrix \(x\). The graph projection has no negated labels and the dualization introduces no input-inversion gates. Substituting \(n=\lceil w/2\rceil-1\) into the total matching theorem proves Theorem 1. The named-wire semantics and preservation of both gate counts are checked in Lean 4.19.0. The semantic proof uses `propext` and `Quot.sound`, and the size and inversion identity uses `propext`. [Formal circuit statements](../lean/MatchingHalfCliqueDual.lean)

Kardeş' Theorem 4.2 gives \(\log w-(4+\epsilon)\log\log w-O(1)\) by embedding recursive majority with matching leaves. At a fixed size exponent, choosing its leaf side as a large constant times \((\log w)^2\) also gives the coefficient four from the stated vertex count. Here, for example, \(q=\lfloor\log w-3\log\log w\rfloor\) already requires size \(2^{\Omega((\log w)^{3/2})}\). Andrades uses circuit duality to convert clique-versus-Turán tests into monotone matching-gap tests. The identity here transfers the size of a circuit with its internal NOTs on a full cube of cross-edge inputs. [Kardeş, Lemma 4.1 and Theorem 4.2](https://arxiv.org/html/2612.00464v1#S4) · [Andrades, §5](https://arxiv.org/html/2611.41792v1#S5)

## Other thresholds and a clique-size gap

For \(2\le k\le w\), set \(n=\min(k-1,w-k+1)\). Add a clique of \(k-n-1\) vertices joined to both shores. All remaining vertices are isolated. Its maximum clique has size exactly
\[
             (k-n-1)+2n-\nu(X)=k-1+(n-\nu(X)).
\]
Thus the same exponent applies with \(w\) in its numerator replaced by \(n\). For \(k=\lfloor(\log w)^{3\sqrt{\log w}}\rfloor\), this gives \(q\ge\log k-2\log\log w-O_D(1)\) at size \(w^D\). At the previously tested \(q=\lfloor(\log k)/4\rfloor\), it recovers size \(2^{\Omega(k^{3/8})}\). [Kardeş, Corollary 4.3](https://arxiv.org/html/2612.00464v1#S4)

More generally suppose a circuit must reject graphs of clique number at most \(k-1\) and accept graphs of clique number at least \(k-1+d\). The same dual circuit accepts all perfect matrices and rejects every matrix of deficiency at least \(d\). With \(b=\lfloor n/2^q\rfloor\), \(1\le d<b\), the resulting lower bound is \(2^{\Omega((b-d)/\sqrt b)}\) when the exponent parameter is sufficiently large. This uses the independent deficiency-preserving form of the matching restriction. [Exact deficiency and finite constants](first-inversion-restrictions-preserve-the-matching-deficiency.md)

## A shared error distribution and its exact upper control

Draw \(X\) and its matching label \(p\) from the circuit-independent distribution at side \(n\) and budget \(q\). The sampler writes \(Y_{ij}=1-X_{ij}\), writes the constant edges, and supplies the true HALF-CLIQUE label \(1-p\). This external graph generation is distinct from the positive-wire substitution inside the circuit proof. Any purported clique circuit with a specified error on these graphs gives a matching circuit with exactly that error by the dualization above. Throughout the size and budget range of Theorem 1 with the appropriate additive constant, the clique error is at least \(2^{-q-3}\). A polynomial list of independent labelled draws hits all the circuits simultaneously with high probability. Choosing the mixture over feasible depths gives a single law at each host size with the corresponding logarithmic loss from mixing.

On the fixed-depth test distribution a polynomial circuit with \(q+1\) NOTs is exact. Apply the circuit dual to the edge-count matching reader on the positive cross bits \(Y\). The total number of edges of the sampled graph is a fixed constant plus \(n^2-|X|\). Thus the supported weights are still equiprobable and alternate labels. A globally weight-only reader of the complete graph with \(q\) NOTs has optimum error \(1/4\), by the same disjoint-transition count and shared threshold construction. These exact and approximate upper controls apply to the stated support. An unrestricted polynomial algorithm for the entire public two-clique class computes maximum matching in its missing cross edges. [Sampler and edge-count proofs](a-single-test-distribution-for-bounded-negation-matching-circuits.md)

## Literal separating tests

The checker materializes each ordinary numbered edge and enumerates a maximum clique with no use of the matching partition inside its clique search. For sides one through four and both isolate counts, it checked 132,132 complete permission matrices. Of these 55,976 were YES and 126,028 had clique number \(k-1\) or \(k\). A separate augmentation or rook-placement oracle supplied the true rank of the missing edges. Another 1,330 examples exercised every nontrivial threshold at vertex counts four through seventeen. Literal signed clique circuits and their duals agreed on 2,728 complete assignments, covering 2,129 instantiated gates including 230 NOT gates. A further 512 independently generated complete test graphs gave 250 positive clique labels. [Graph writer and checker](../experiments/check_matching_duality_on_two_cliques_and_isolates.py)

On the shared eight-vertex input, vertices 6 and 7 are isolated. The missing cross edges form the path \(0,3,1,4,2,5\). The original graph has no four-clique. Enabling one missing edge in path order gives four-clique counts \(1,0,1,0,1\). The three unique witnesses in order are \((0,3,4,5),(0,1,4,5),(0,1,2,5)\). This is a decision and witness check on the ordinary graph.

Splitting a column number into two address parts was considered for the earlier recursive matching-leaf projection. On four rows whose only permitted columns are \(0,3\), both binary address projections allow both bit values at every row. Testing the parts independently accepts all 24 permutations, while the actual matrix has rank two and admits none. A primal split-address projection would have to charge a joint address check and an all-different witness. The total dual construction above uses two cliques, one positive permission per cross edge and only the stated padding.
