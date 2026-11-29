# Linear dependency distance in a balanced clone table

The deterministic degree-30 hard reduction admits a choice of tables on which the shortest parity dependency has **linear weight within every individual star table**. Its row-dependency code has both positive rate and positive relative distance. The selection adds an exact distance test to the polynomial-time table search. It preserves the perfect YES word, the NO loss, the degree bounds and the growing girth of the ordinary output. The prior choice required only box discrepancy and a girth test. [Original table construction](growing-incidence-girth-at-the-hard-repair-shore.md) · [Regular-cover consequence for the prior choice](thirty-regular-parts-are-necessary-in-a-single-balanced-clone-table.md)

## The probability of a short parity dependency

Fix one smoothed base star of \(h=30\) rows with \(2h\) distinct exterior names. Use the same permutation model as the original reduction. There are \(C\) layers of \(N\) tuples for each color, with \(C\) fixed. In each layer each of the \(2h\) slots uses an independent uniform permutation of \([N]\). A tuple has its own private pivot. Its row \(i\) has that pivot and the two named clone coordinates in slots \(2i-1,2i\). Signs do not enter the binary row-support matrix.

For even \(2\le s\le N/2\), let \(Z_s\) count zero-sum subsets of \(s\) distinct rows in the untrimmed table. Then
\[
 \mathbb E Z_s\ \le\
 {CN\choose s/2}{hs/2\choose s}
 \left(\frac{s}{N-s+1}\right)^s
 \ \le\ \bigl[e h\sqrt{2eC}\sqrt{s/N}\bigr]^s .
\]
Every participating pivot must be used an even number of times, so its support lies in some set of \(s/2\) pivots. Padding with unused pivots and choosing \(s\) of their \(hs/2\) rows gives the two binomial factors. Odd \(s\) is impossible.

Fix one candidate set of rows, and consider a slot used \(t>0\) times. For parity to vanish, the \(t\) images must admit a pairing with equal images in each pair. Odd \(t\) is impossible. There are at most \(t^{t/2}\) pairings. For a prescribed pairing expose the two images of each pair consecutively. A pair in one layer cannot match. Otherwise its second image is uniform among at least \(N-t+1\) unused values in its own permutation. Its chance of equalling the first is at most \(1/(N-t+1)\) after every compatible preceding exposure. The slot contributes at most \((t/(N-t+1))^{t/2}\). Different slots use independent permutations and distinct named clouds. Their \(t\)'s sum to \(2s\), giving the first bound. The second follows from \(\binom ab\le(ea/b)^b\) and \(N-s+1\ge N/2\).

Take \(\delta=1/(1024h^2C)\). For \(s\le\sqrt N\), the bracket is \(O_{C,h}(N^{-1/4})\), so the sum of these expectations tends to zero. For \(\sqrt N<s\le\delta N\), it is below \(1/4\), since \(2e^3<54\). The resulting geometric tail tends to zero. As the number of colors is constant, all full tables simultaneously exclude dependencies through \(\lfloor\delta N\rfloor\) with probability tending to one. The proof also explains the need for independent layers. Duplicating one layer gives a four-row dependency using two row types in the two copies of any tuple. For any two complete layers, selecting the same two row types at every tuple in both gives a dependency of weight \(4N\).

## Deterministic selection and the actual rows

Intersect that event with the published box-discrepancy and short-return events, which also hold with probability tending to one. Deleting or trimming tuples removes whole groups of columns and preserves their distance bound. After trimming there are \(T=\lfloor(1-\tau)CN\rfloor\) tuples per color. A color is reused only for base stars with disjoint names. Each individual base star has exactly the distance certificate of its color.

The deterministic search can check sums of up to \(\lfloor\delta N/2\rfloor\) columns for a collision. Every dependency has even size since it uses each pivot evenly. Splitting it into halves gives a collision. Conversely two distinct equal-sum subsets produce a dependency on their symmetric difference. The test costs at most \(2^{hCN}\operatorname{poly}(N)\) per candidate and can be applied after trimming. Enumerating all candidates takes \(\exp(O_{C,h,b}(N\log N))\). With the original choice \(N=\max(N_0,\lceil\sqrt{\log(S+3)}\rceil)\), where \(S\) counts smoothed stars, the entire search is polynomial in \(S\). Increase the fixed \(N_0\) to make the simultaneous existence result apply. The implemented search takes the optional inclusive threshold \(\mathtt{max\_dependency\_weight}=\lfloor\delta N\rfloor\). [Table selection and signed row printer](../experiments/high_girth_tables_for_balanced_pivot_sources.py)

Put \(m=hT\) and \(v=T+2hN\). The code of dependencies of one retained table is the kernel of its actual \(v\)-by-\(m\) binary incidence representation, allowing vacant coordinates. Its dimension is at least \(m-v\), and its minimum distance exceeds \(\delta N\). Both ratios to \(m\) have positive fixed lower bounds at the chosen parameters. This assertion refers to a single table. The final connected construction retains a copy of each original component and the pure scoped hardness bound. Dependencies that traverse several different base stars do not enter the distance assertion.

## Consequences for approximate regular models

Consider any cover of this table by at most 29 row sets. One set \(J\) has \(u=|J|\ge30T/29\). The earlier density bound \(T/N>1740\) has fixed slack, so \(u-v\ge c u\) for some fixed \(c>0\). The true kernel \(V\) on \(J\) has dimension at least \(cu\) and distance \(d>\delta N=\Omega(u)\). Thus for any fixed class whose dependency codes admit no asymptotically good sequence, this part must eventually leave that class. If the class contains arbitrarily large free matroids and is closed under restriction, thirty parts still suffice, by putting one row from each pivot in each independent part. This statement also covers a fixed finite menu of such classes.

The premise about codes matters. Nelson and van Zwam's paper on arbitrary minor-closed coding classes states a structural hypothesis explicitly. Grace and van Zwam later gave dyadic counterexamples to the general structural assertion and explain the additional work needed for the coding application. Applying the preceding statement to every proper binary minor-closed class would require the corresponding coding conclusion over the binary field. [Nelson and van Zwam, Theorems 1.1–1.2 and Hypothesis 4.1](https://www.math.uwaterloo.ca/~apnelson/asympgood.pdf) · [Grace and van Zwam, discussion of the coding application, p. 28](https://arxiv.org/pdf/1712.07702#page=28)

There is a quantitative conclusion for any regular approximant on \(J\) using Knauer's regular-matroid theorem. For a proposed cycle space \(U\) on the same labels let
\[
 t=\max\{\dim U-\dim(U\cap V),\ \dim V-\dim(U\cap V)\}.
\]
Changing a binary matrix by rank \(q\) gives \(t\le q\), since its difference on either kernel has image of dimension at most \(q\) and kernel \(U\cap V\). The definition also covers graph descriptions using different row bases.

If \(t<cu/2\), then \(\dim U\ge cu/2\). Knauer's Theorem 1.4 gives a circuit basis for \(U\) with total weight at most \(K u\log u\). At least \(q\ge cu/4\) independent vectors have length at most \(L=\lceil4K\log u/c\rceil\). Their sums of up to \(j=\lfloor(d-1)/(2L)\rfloor\) terms must be distinct modulo \(U\cap V\). Otherwise their nonzero difference would be in \(V\) with weight at most \(2jL<d\). Hence
\[
     2^t\ \ge\ \sum_{i=0}^{\min(j,q)}{q\choose i}.
\]
Using \(j=\Theta(u/\log u)\) and \(q=\Omega(u)\) yields \(t=\Omega(u\log\log u/\log u)\). The same lower order holds immediately if \(t\ge cu/2\). A cover with at most 29 approximate regular parts therefore requires this much discrepancy inside a single selected part, even with independently chosen representations. The only use of the September 2026 regular-matroid preprint is its bound on basis congestion. [Knauer, *Logarithmic basis number of graphs and regular matroids*, v2, Theorem 1.4](https://arxiv.org/html/2609.02080v2)

For a finite sharp packing control, take a regular cycle space generated by \(q=2^t-1\) disjoint parallel pairs. On their cycle coefficients impose the \(t\) parity checks whose \(q\) columns are the different nonzero \(t\)-bit words. A nonzero surviving cycle uses at least three pairs, and three suffice when \(t\ge2\). Thus \(d=6,L=2,j=1\) and \(1+q=2^t\). This checks the syndrome charge at equality.

The finite verifier builds literal signed ordinary rows, enumerates all parity-even choices at the shared pivots and checks the certificate against direct row sums. For two layers, equal image sets at a slot with \(b\) selected positions in either layer have probability \(1/\binom Nb\). Unequal sizes have probability zero. This gives an independent exact check on every tested mask. It also checks deletion, duplicate layers, both table-search paths and the three finite tight Hamming examples. The table selection strengthens a property of the hard input family. It supplies no witness constructor for all its satisfiable inputs. [Independent finite checks](../experiments/check_linear_distance_in_balanced_clone_tables.py)

## Linear cost for graphic and cographic models

For the strengthened tables, a cover by at most 29 graphic or cographic approximants needs \(t=\Omega(T)\) in at least one piece of one table. A rank perturbation therefore costs a linear fraction of that table. A free reference on the same labels gives the matching order as an upper bound. This proof uses only elementary graph and vector-space arguments.

**Small-support subspaces.** Fix \(0<c,\alpha\le1\). Suppose a graph with \(u\) labeled edges has cycle space or cut space of dimension at least \(cu\). That space has a subspace of dimension \(\Omega_{c,\alpha}(u)\) supported on at most \(\alpha u\) edges, for all sufficiently large \(u\). Loops, parallel edges and disconnected graphs are permitted.

For cuts, take the stars of all but one vertex in each connected component. They are independent because a vertex subset with empty cut is a union of components. Their total weight is at most \(2u\). At least \(cu/2\) of the basis stars have weight at most \(4/c\). Taking \(\lfloor c\alpha u/8\rfloor\) of those gives the required space.

For cycles, choose a spanning forest. There are at least \(cu\) chords, including loops. Put \(p=\alpha/8\), \(K=\lceil100/(cp)\rceil\). First consider the chords in components with fewer than \(K\) tree edges. If they account for at least \(cu/2\) chords, choose
\(\lfloor\min(cu/2,\alpha u/(2(K+1)))\rfloor\) of their fundamental cycles. Each has at most \(K+1\) edges and its own unique chord, so their union and rank meet the claim.

Otherwise the large components contain at least \(cu/2\) chords. Traverse each of their spanning trees by a tour of its doubled edges. Divide the tour into consecutive pieces of at most \(K\) steps. A tree with \(e\ge K\) edges needs at most \(3e/K\) pieces. Thus there are \(B\le3u/K\) connected pieces in total, each using at most \(K\) tree edges. Assign each vertex to any one piece that contains it. If \(B<4/p\), the union of these trees has bounded size. Adding \(\lfloor\min(c,\alpha)u/4\rfloor\) large-component chords to it gives that many independent cycles supported on at most \(\alpha u\) edges for large \(u\).

For \(B\ge4/p\), choose \(s=\lfloor pB\rfloor\) different pieces uniformly. A chord is eligible when its two assigned endpoint pieces are selected. If the assignments coincide its probability is \(s/B\). Otherwise the probability is \(s(s-1)/(B(B-1))\). Both are at least \(p^2/4\). Some choice has at least \(\ell=\lfloor cp^2u/8\rfloor\) eligible chords. Include \(\ell\) of these and the tree edges in the chosen pieces. The support has at most \(Ks+\ell\le3pu+cp^2u/8<\alpha u\) edges. The union of the pieces has at most \(s\) components, and both chord endpoints belong to that union. Thus the new subgraph has cycle rank at least
\[
 \ell-s \ \ge\ (1/8-3/100)\,cp^2u-1 .
\]
Its cycle space embeds by zero extension in that of the full graph. This proves the small-support lemma.

Return to the piece \(J\) of size \(u\ge30T/29\). Its true kernel \(V\) has dimension at least \(c_0u\) and distance at least \(\alpha_0u\) for fixed positive constants. If \(t<c_0u/2\), its reference space \(U\) has dimension at least \(c_0u/2\). Apply the lemma with \(\alpha=\alpha_0/2\) and \(c=c_0/2\). The resulting linear-dimensional subspace has trivial intersection with \(V\), by the distance bound. Its dimension is a lower bound for \(\dim U-\dim(U\cap V)\). Together with the case \(t\ge c_0u/2\) this proves the linear charge. The finite verifier checks the tour sampling expectation and nullity inequalities on paths, stars, loops, parallel chords and disconnected graphs, together with the independent cut supports. [Graph controls](../experiments/check_small_graphic_supports_in_clone_tables.py)
