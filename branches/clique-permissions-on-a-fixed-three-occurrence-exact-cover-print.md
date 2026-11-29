# Clique permissions on a fixed three-occurrence exact-cover print

**Theorem 1 (version 1, November 29, 2026).** For \(1\le k<N\), put \(B=\binom N2\), \(S=7B+1\) and \(m=24S\). There is a fixed signed proper ternary CNF on \(60m\) physical sites with \(154m\) clauses and maximum occurrence eight. Its reduced six-row exact-cover panels form a linear system of \(m\) triples in \(m\) variables, every variable occurring exactly three times. The only input is one positive permission per unordered pair of vertices. Permitting a named site to take value one when its edge is present gives a bijection between complete permitted physical words and \(k\)-cliques. Even the single family \(k=N/2\) at even \(N\) has NP-complete permission feasibility.

On this half-clique family, shared AND/OR/NOT circuits with at most \(\lfloor(\log_2\log_2 n)/6\rfloor\) NOT gates require superpolynomial size for hosts on \(N=2n\) vertices. The precise bound below uses the established clique theorem of Kazuyuki Amano and Akira Maruoka. After compiling the permissions, every graph has a directly constructible word failing at most **twelve** old clauses. Removing one edge from an isolated \(k\)-clique leaves minimum loss **one** for \(k\ge2\). Thus the projection gives a feasibility lower bound while its entire image admits words below the original strict \(3s/32\) loss threshold. [Compiler](../experiments/clique_permissions_on_a_three_occurrence_cover.py) · [Signed six-row construction](matching-after-contracting-signed-exact-cover-components.md)

## Building the signed triples

Choose a vertex bit \(y_i\) for each \(i\). The following three exact-one constraints compute an AND \(z=ab\) with a unique extension.

\[
 (\neg a,z,x),\qquad(\neg b,z,y),\qquad(x,y,t).
\]

They say \(a=z+x\), \(b=z+y\), \(t=1-x-y\). When \(a=b=1\), choosing \(z=0\) would require \(x=y=1\). In all four cases the equations determine every auxiliary bit. The fourth row \((\neg h,z,\neg t)\) gives \(h=a\lor b\), since \(z\) and \(1-t\) cannot both be one. Use a three-row gate for each edge bit \(z_{ij}=y_i y_j\). In a separate insertion sort of the \(y_i\), each of the \(\binom N2\) adjacent comparators places \(h,z\) in decreasing order. Write the sorted bits as \(d_1,\ldots,d_N\). The last row \((d_k,d_{k+1},d_{k+1})\) forces \(d_k=1,d_{k+1}=0\). This gives \(S\) rows and one completed network assignment per \(k\)-set. The repeated symbol in the last abstract equation gets distinct physical occurrences.

For each abstract row make six copies, assigning a fresh slot to every literal occurrence. For each underlying symbol \(v\) order its slots by original occurrence, then by copy index \(0,\ldots,5\) within the occurrence. If the cycle length is \(L=6d\), put \(h=L/3\) and append

\[
       (a_j,\neg a_{j+1},s_{j\bmod h}),\qquad j\in\mathbb Z/L .
\]

These rows require \(a_j\le a_{j+1}\) around the cycle. All slots agree and every slack is zero. Conversely each value of \(v\) extends uniquely. Each slot appears in one original copy and two cycle rows. Each slack appears on three disjoint cycle edges because \(h\ge2\). The copy rows are disjoint. Neighbors around a cycle have different copy indices, so a cycle edge meets a copy row in at most one slot, even if the original row repeats a symbol. Adjacent cycle rows share only their slot and rows sharing a slack have disjoint endpoints. Thus all triples are proper and pairwise linear. There are \(6S\) copy rows, \(18S\) cycle rows, \(18S\) slots and \(6S\) slacks. This supplies the claimed exactly-three-occurrence system without fixed ancillary pins.

For every triple put its signed ports at positions \(1,3,5\) of a six-cycle and new private bits at \(0,2,4\). Require exactly one on each consecutive triple. Subtracting adjacent equations identifies opposite literal truths. A valid port triple determines all private bits. The six-row reduction therefore returns one port choice per group, and different groups have no second shared port. In the original compiler, \(6m\) exact-one tables give \(18m\) clones and \(30m\) proper clauses. Each of the \(4m\) panel symbols contributes three linked representatives and six equality clauses. The resulting \(30m\) guarded implications use \(30m\) zero bits, fixed in triples by \(70m\) clauses. These counts give \(60m\) named sites and \(154m\) clauses. For each \(z_{ij}\) designate one literal clone of one occurrence slot as its programmable site. A missing edge permits only zero there. A present edge permits both states. All other sites have both states available. A chosen clone has five table occurrences and two implication occurrences. Inverting a fixed physical axis exchanges the two named states and leaves the permission bit positive. Relabelling sites and reordering clauses preserve the bijection. [Physical table printer](../experiments/signed_exact_cover_component_prints.py)

## A single host per size and its negation budget

Given a graph on \(n\ge2\) vertices and a requested \(2\le k\le n\), use the host on \(N=2n\) vertices with target \(n\). Add \(n-k\) vertices mutually adjacent and joined to all old vertices. Add \(k\) isolated vertices. A clique of size \(n\) avoids the isolated vertices and uses at least \(k\) old vertices. Any old \(k\)-clique extends by all the joined vertices. Each genuine edge bit is copied to just one permission. Every other permission is a constant. The half-clique decision is therefore NP-hard and membership follows by checking a word. The parsimonious statement of Theorem 1 refers to cliques in the graph whose permissions are presented.

For \(k=(\log_2 n)^{3\sqrt{\log_2 n}}\), Amano and Maruoka prove the size lower bound

\[
                 2^{\,(\log_2 n)^{\sqrt{\log_2 n}}/5}
\]

when the clique circuit uses at most \(\lfloor(\log_2\log_2 n)/6\rfloor\) negations. One may take \(n=2^{2^{6j}}\) for all sufficiently large integers \(j\), making the stated parameters integral. The positive projection above introduces no NOT gates. Gates may be shared and the depth is unrestricted. If a convention counts input constants, hardwiring and simplifying them introduces no new gates. The host has \(\binom{2n}{2}\) programmable bits and \(\Theta(n^2)\) physical rows. Explicit binary clause addresses take \(O(n^2\log n)\) bits. The size lower bound is superpolynomial in all three lengths. The NOT budget is stated in the original vertex parameter to preserve its floor. This is an established external dependency, published in *SIAM Journal on Computing* 35(1), 201–216 (2005). [Amano and Maruoka, published theorem](https://epubs.siam.org/doi/10.1137/S0097539701396959)

The paired host instead reduces to ordinary matching, even though its monotone circuits face a lower bound. Here removing the NOT restriction gives the ordinary half-clique circuit question. The project would need a superpolynomial lower bound for unrestricted circuits, or a valid reduction of that model to the proved NOT budget, to obtain a separation by this route. The external hypothesis \(P=BQP\) supplies no such circuit transformation in this proof. [Paired comparison](monotone-pin-feasibility-with-a-public-edge-count.md)

## Printing and pricing the permissions

For each named edge site \(z\) add three private bits \(g,h,t\) and the seven proper ternary clauses that force \(g=h=t=0\). Add \((\neg z,g,h)\) for a denied edge and \((\neg z,\neg g,h)\) for an enabled edge. Every graph now has the same ordered scopes, \(154m+8B\) old clauses, \(60m+3B\) sites and maximum occurrence eight. Only one literal sign per edge changes. With the core word fixed, minimizing the eight-clause groups costs exactly one per used denied edge. A nonzero private triple already pays a failed forcing clause.

If the graph consists of \(K_k\) on a chosen \(k\)-set and isolated vertices, the lifted clique word satisfies every clause. Delete one edge of that clique. The same complete word fails the one changed clause. Zero loss would give a \(k\)-clique in the modified graph, which is impossible. This proves an exact minimum over every physical site, including assignments that alter the core.

For an arbitrary graph set every vertex bit to zero and evaluate all gate values honestly. Only the six copies of the last abstract row have invalid ports. They have port truths \(000\). On each such panel assign two of the three private bits one. Exactly one triple having two private sites and one triple having one private site violate exact-one. Each violated exact-one table loses exactly one ordinary clause. All equality clones are consistent, all guards are zero and all graph permissions hold. Hence the directly constructed word has exactly twelve failures, independent of the graph. In particular

\[
 \operatorname{OPT}(G)\ \le\
 \min\!\left(12,\ \min_{|C|=k}\bigl[\tbinom{k}{2}-|E(G[C])|\bigr]\right).
\]

Here \(\operatorname{OPT}\) is minimum clause loss. Appending either registered five-row junction print preserves the optimized old loss at each fixed anchor by its pointwise identity. No global gap follows from this permission projection. [Pinned-anchor identity and integer row addresses](lean-pointwise-loss-for-both-five-row-printers.md)

## Reproduction

The checker enumerated 266,304 cycle words, 3,076 network assignments, 234,864 pairs of ports in the linearity checks and 4,306 graph projections. It scored 1,345,944 old rows, including a signed shuffle and the twelve-loss construction. Twelve independent Z3 decisions read only the literal DIMACS print with its compiled permissions. Eight returned models passed all 961,248 rows of their respective prints. On six vertices the triangle and its single-edge deletion have identical scopes on 391,896 clauses and the optimum changes from zero to one. Run the Python checker with the Z3 executable on \(\texttt{PATH}\). [Reproducer](../experiments/check_clique_permissions_on_a_three_occurrence_cover.py)
