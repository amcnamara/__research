# Placing half-clique on permissions without negative span rows

**Theorem 1 (November 29, 2026).** Let a signed Boolean span program of \(s\) rows over a field \(K\) decide feasibility on every complete input to the fixed half-clique permission print at even side \(N\). A row may be free, enabled by \(x_e=1\), or enabled by \(x_e=0\). Let \(E\) consist of the edges having no negative row, and let \(w\) be the number of vertices incident to \(E\). For large \(w\),
\[
                 \log(s+2)=\Omega\!\left(\frac{(\log w)^2}{\log\log w}\right).
\]
In particular a polynomial-size program has \(w\le\exp(O(\sqrt{\log N\log\log N}))\). All edges incident to any of the other \(N-w\) vertices must have negative access. The estimate uses the established half-clique lower bound of Babai, Gál and Wigderson and an explicit restriction that works even when the available edges form a star or a matching. The paired matching host, on the other hand, admits polynomial-size signed programs even when every negative label in one entire row of its matrix is removed. [Fixed half-clique print and input representation](clique-permissions-on-a-fixed-three-occurrence-exact-cover-print.md) · [Paired matching print](monotone-pin-feasibility-with-a-public-edge-count.md)

## Positive restrictions and free rows

A span program accepts when its target is in the linear span of its enabled rows. On a restriction, rows for a constant bit are either discarded or made free. Quotienting by the span of all free rows and projecting the target removes free rows without an increase in row count. If no negative row is labelled by any surviving variable the resulting program is monotone, with arbitrary field coefficients intact. One can initially take the same quotient and discard zero rows before defining the support. We count labels after composing with the physical input map, so any input wire already carrying the complement of an edge contributes to its negative access.

For an initial comparison take a set \(I\) of even size \(r\) containing no internal negative-supported edge. Vary all its internal edges, join \(N/2-r/2\) stable universal vertices to \(I\) and isolate the others. This gives monotone \(r/2\)-clique on \(r\) vertices. A negative support graph with \(q\) edges has an independent set of size at least \(N^2/(N+2q)\), by admitting vertices earlier than all their neighbours in a random order and applying Cauchy–Schwarz. If \(q\) edges all touch \(b\) named vertices, removing those \(b\) gives the further bound \(N-b\). Round down to an even side. This induced restriction can return only two vertices when all the unnegated edges form a matching.

## A restriction using a private endpoint for each bit

In the graph of unnegated edges, take a spanning tree in each nontrivial component. Take its larger bipartition side as leaves. For each leaf designate one neighbour on the other side as its center. There are at least \(w/2\) leaves, each with a distinct edge. A center can serve many leaves. The selected edges form a disjoint union of stars even when the original graph has extra edges within a chosen side.

Choose an even \(r\ge4\) with \(r^2\le w/4\), of order \(\sqrt{w}\), and set \(k=r/2\), \(p=\binom r2\). Take \(p\) leaf edges and use just these as the variable permissions in a new graph on the same \(N\) **named** vertices. Everything else is held constant. For the logical source on \(r\) vertices use the following independent classes.

* In each of \(k\) classes, provide \(r\) choices of a source vertex. Choices in distinct classes are compatible exactly when their vertices differ.
* For each pair \(e=\{a,b\}\), provide a class with three choices. Its first choice forbids selecting \(a\) anywhere, its second forbids selecting \(b\), and its last allows both. These restrictions are fixed edges to the first \(k\) classes. Choices from different pair classes are compatible.
* Place the last choice for each \(e\) on its own leaf and put each used center in a singleton class. All choices are joined to all centers except that the edge between this leaf and its designated center is the variable \(x_e\). All centers are mutually joined. The other option vertices can occupy any remaining names.

With \(c\le p\) used centers the graph has \(V=kr+3p+c\) core vertices and \(L=k+p+c\) classes. A clique of size \(L\) uses every class, so it exists exactly when the source has a \(k\)-clique. On a valid selection choose an absent endpoint whenever there is one, and use the permitted leaf for each pair whose endpoints are both selected. Conversely two selected endpoints force their leaf and its variable edge. Add \(N/2-L\) mutually adjacent vertices joined to the core and isolate all remaining sites. This fits because \(L\le k+2p\le N/2\) and \(V-L=k(r-1)+2p\le N/2\). An \(N/2\)-clique is equivalent to the required transversal. Every logical bit is read as a single positive permission of the original host.

**External dependency.** Babai, Gál and Wigderson, *Superpolynomial Lower Bounds for Monotone Span Programs*, Combinatorica 19 (1999), Corollary 1.4, give \(r^{\Omega(\log r/\log\log r)}\) rows for the \(r/2\)-clique function over any field. Their Theorem 1.2 gives polynomial-size signed programs for ordinary undirected perfect matching over any field. We use the published theorems with their original Boolean input convention. Apply Corollary 1.4 after restriction and quotienting, and substitute \(r=\Theta(\sqrt w)\). This proves Theorem 1. The number of missing negative edge labels is at most \(\binom w2\). [Authors' paper, Corollary 1.4 and Theorem 1.2](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/GAL/SPAN/COMBINATORICA/final.pdf)

## A direct signed matching program

Here the physical permission matrix is bipartite of side \(n\). For each input \(X\) choose the entries of \(A_X\) as \(a_{ij}x_{ij}\), with coefficients fixed once for the side. The symbolic determinant on a matchable graph is nonzero over every field, because different permutation matchings yield distinct monomials with coefficients \(1\) or \(-1\). Over a field containing a finite subset of size greater than \(n2^{n^2}\), Schwartz's bound followed by a union bound fixes coefficients simultaneously for all graphs. A finite base field may use an extension of degree \(O(n^2)\). This is a nonuniform coefficient choice.

Use coordinates \(e_{ijk}\) and \(f_{ik}\) for \(1\le i,j,k\le n\). The target is \(\sum_i f_{ii}\). Include these rows.

| Row | Availability |
| --- | --- |
| \(-\sum_i e_{ijk}\) for each \(j,k\) | Free |
| \(e_{ijk}\) | \(x_{ij}=0\) |
| \(e_{ijk}+a_{ij} f_{ik}\) | \(x_{ij}=1\) |

The \(e\) coordinates force the coefficient of the enabled row at each \(i,j,k\) to equal one common \(y_{jk}\) for the pair \(j,k\). The remaining coordinates then say \(A_XY=I\). Thus \(2n^3+n^2\) rows over the larger field suffice. For a degree-\(d\) extension replace each row by its multiples by the \(d\) field-basis vectors, expressed in base coordinates, with the original label on every copy. Expand the target in the same coordinates. Membership is unchanged, so over the base field this costs at most \(O(n^5)\) rows. The paired physical construction fixes all other switches and preserves the matrix matching decision. [Physical matching bijection](monotone-pin-feasibility-with-a-public-edge-count.md) · [Field descent and the original determinant argument, §2.2](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/GAL/SPAN/COMBINATORICA/final.pdf)

All negatives in a specified matrix row \(i\) can be removed. OR together \(n\) copies, one for each possible partner \(j\). Restrict row \(i\) in that copy to its single enabled edge \(ij\), and require the positive input \(x_{ij}\) as a guard. A matching uses precisely one such edge. Guarded copies remain signed programs on all other rows. AND of programs uses independent direct-sum spaces with the tuple of the targets. For OR, start with the direct sum and identify their nonzero targets as a common line. If the common target belongs to the available span, projection back to the original summands gives multiples of the targets whose coefficients sum to one, so a nonzero multiple is reachable in some summand. The converse follows by embedding that accepting summand. Trivial constant branches can be simplified in advance. Row counts add in both constructions. The new program has polynomial size and leaves \(n\) distinct labels without negative access on \(n+1\) vertices.

## Finite controls and scope

The checker constructed private leaves on all 32,768 six-vertex support graphs, assigning 113,780 port edges in total. On hosts of sides 36 and 90 it evaluated 273 projected half-clique decisions with a generic maximum-clique search using greedy colouring bounds. All 63 one-bit changes affected exactly their two symmetric adjacency entries. The 248 positive controls yielded actual half-clique vertex sets, and nine of the corresponding side-36 assignments passed all 39,699 first-stage equations in total. Eight separately lifted full words on the side-four and side-six fixed physical prints passed 2,203,488 numbered clauses. The two negative endpoints were checked by direct graph search.

There were 1,072 prime-field signed matrix ranks, 1,660 simultaneous determinant checks during coefficient selection and 1,072 whole-row negative-removal checks. Another 16 ranks tested every two-by-two matrix after explicit descent from \(\mathbb F_4\) to \(\mathbb F_2\). [Compiler and switch rows](../experiments/signed_span_programs_on_fixed_graph_permissions.py) · [Independent checks](../experiments/check_signed_span_programs_on_fixed_graph_permissions.py)

The NP language here is exact feasibility of the fixed half-clique permissions. The result confines the required negative access of small signed linear representations. Unrestricted algorithms are free to read both values of every permission. A separation would require a theorem transferring ordinary polynomial-time decisions under \(P=BQP\) to the restricted representations at a controlled cost.
