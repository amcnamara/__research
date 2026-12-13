# Required stars and triangles in signed prism line graphs

[The weighted ideal test](weighted-ideals-from-contradictory-occupation-signs-in-the-measured-prism.md) instead fits inconsistent occupation signs by recovering directed implications. Scrambled signed layers admit exact draws even with exponentially many extendable syndromes.

**Result for family 947.** In the [original two-name problem](deciding-sat-from-two-unobserved-physical-names-of-a-planar-prism.md), take a homogeneous measured prism with at least one surviving old ground. On **each** old shore either certify impossibility or recover a signed conflict system as in [the required-clique reader](recovering-required-cliques-in-the-two-name-sat-prism.md), with a simple line graph of conflicts. There is a polynomial reduction to counting unweighted perfect matchings on simple graphs. It permits arbitrary overlaps among the required cliques, including requests to select one side of a triangle. It recovers the relative mass of the two shores and all named fillings.

Using the stated external general matching approximation theorem, the [reader](../experiments/required_triangles_in_line_graphs_of_measured_prism_ports.py) samples the measured exterior at registered temperature within total variation \(\epsilon\) in expected classical time polynomial in the input length and \(1/\epsilon\), for rational \(0<\epsilon<1\). This includes the two addresses jointly. The graph and the meanings of occupation are inferred. An unsupported shore cannot simply be discarded. Arbitrary promised inputs remain open, as does the conditional objective under P = BQP.

## What to require in the recovered root

Keep the actual lists of twelve-site words from the original signed parity reduction. Each three-fill indicator must be fixed or a signed free bit after elimination. The [occupation test](../experiments/required_cliques_in_signed_measured_prism_conflicts.py) propagates constants and consistently orients the remaining bits. A missing binary corner gives a conflict, a two-key bijection requires one endpoint, and a ternary exact-one row requires one of three pairwise conflicting labels. Unary multiplicities and the lists on bijections give weights. On one shore the ground count is
\[
 C\sum_{S}\prod_{i\in S}\lambda_i
\]
over independent sets meeting all requested cliques. Here \(C\) includes the scalar factors and every unoccupied multiplicity. Each \(\lambda_i\) is the occupied to unoccupied ratio. Every varying column of a priced table divides at most three fillings into two nonempty classes. Thus each ratio is a power of two and \(\sum_i|\log_2\lambda_i|\le M\) for \(M\) original edges. The list restoration samples uniformly within each chosen key.

Use simple-root recognition component by component, giving an isolated label its own edge. This is the established [Roussopoulos algorithm](https://www.sciencedirect.com/science/article/abs/pii/002001907390029X), also used for [induced-degree witnesses](marked-line-graphs.md). The implementation checks two distinct endpoints per label, no parallel edges, and equivalence of intersection to every conflict. Each feasible \(S\) is now a matching of the root. **Any** such representation works because intersection, weights and requirements are all on the observed labels. For example, replacing each edge of \(K_4\) by its opposite preserves every pair relation while exchanging stars and triangles.

* If the requested edges have a common endpoint, mark it mandatory and forbid every edge at it outside the request. Keep all prohibitions when combining requests. Even for a singleton either endpoint suffices.
* Three pairwise incident edges with no common endpoint form a triangle. Require one of its three edges. Merge duplicate requests. Always reason on the full root with a separate list of forbidden edges, so that a forbidden side cannot change this classification.

For triangles \(abc,abd\) sharing \(ab\), mark \(a,b\) mandatory and forbid their incident edges leaving \(\{a,b,c,d\}\). Remove both triangles from the request list. Indeed if \(ab\) is used, both requests hold. Otherwise one edge to each of \(c,d\) is needed, necessarily from opposite endpoints of \(ab\). Conversely saturating both endpoints with no outside edge accomplishes exactly this. The possible extra edge \(cd\) is unrestricted by these two requests. This equivalence holds for **each matching**, so all other requirements and previous deletions can be left in place. Repeat until the residual triangles are edge-disjoint.

## An exact enumeration with one possible exposed vertex per group

Take the incidence graph of the remaining triangles against all root vertices, including isolated vertices. In a component with \(t\) triangles and \(v\) sites, a solution consumes \(2t\) distinct sites, since no selected edge can serve two of the triangles. Connectedness gives \(v+t\le 3t+1\). Reject \(v<2t\). Precisely two cases remain.

1. If \(v=2t+1\), the incidence graph is a tree. Try every site \(h\) as the only one left over. Give each triangle demand two, each site except \(h\) demand one, and \(h\) demand zero.
2. If \(v=2t\), the incidence graph has a unique cycle. Every site has demand one. Remove one cycle incidence, try both bits on it and subtract its contribution at both ends.

In either tree remove leaves toward a root. The residual demand of each removed leaf forces its last bit. Reject a value outside zero and one or an unmet demand at the end. The two sites chosen at a triangle select its side. Reject a forbidden side. Thus each specified hole has at most one internal arrangement, and each closed component has at most two. Conversely any valid demand solution uses exactly the right edges since no site is used twice. A mandatory site is allowed to be the hole **if it will be covered externally**. With no triangle a singleton has the empty internal arrangement.

The Lean file [RequiredPrismTriangles](../lean/RequiredPrismTriangles.lean) checks the shared-edge equivalence, the size consequence of the two inequalities, and uniqueness from a supplied elimination order and pin values. For the last lemma use one row per removed leaf, with its parent incidence as the key and the previously assigned incidences as the rest. The claims about obtaining the order and about the sampler are mathematical arguments here.

Multiply the scalar by the sum of products of the selected weights in each closed component. Draw such a component separately with those probabilities. For each tree introduce one vertex. For each feasible \(h\) let \(B_h\) be the internal weight product. Install these alternatives.

* One unpaired choice of weight \(B_h\) at that vertex if \(h\) is optional.
* For every allowed root edge \(i=hk\) between feasible holes of **distinct** trees, a joint choice of weight \(B_h\lambda_i B_k\) at the two vertices.

An edge within a tree cannot connect two spare sites. Each introduced vertex must receive exactly one choice. Every original solution gives a unique set of these named choices and closed arrangements by separating its internal triangle edges. Conversely expanding them gives the required matching, including saturation of all mandatory sites. This gives the exact relative weights even when distinct choices have the same endpoints.

## One unweighted graph per shore

Use the [parity slots and multiplicity paths](signed-two-use-prism-ports-as-general-perfect-matchings.md) after the preceding elimination. The number of unpaired choices taken is congruent to the number of introduced vertices modulo two. Send the unpaired ends to a single parity constraint with that value. Its chain of triangles has a unique completion for each compatible pattern. Parallel options are separated by paths with private vertices. For weight \(2^a\) use \(|a|\) doubling paths on the taken branch when \(a>0\) and on the unused branch when \(a<0\). In the latter case multiply the common scalar by \(2^a\). The selected choices are read from their own first edges. This realizes the per-choice weights with all normalization factors retained.

There are linearly many options in the number of labels, since each tree has at most one option per hole and each crossing edge occurs at most once. Each option has absolute exponent at most \(M\). The simple unweighted graph has polynomial order, at most quadratic in the original prism length. Empty internal tables, an inconsistent nullary parity, or failure of perfect matching feasibility certify an empty shore. Otherwise its mass is \(C\) times the closed and path scalars times the number of perfect matchings. Uniform list selection cancels the multiplicities, including on a binary bijection.

**Counting premise.** Use [Liu and Meng, October preprint, Theorem 1.1](https://arxiv.org/pdf/2610.26803v1#page=2), which credits the [September manuscript](https://github.com/openai/math/tree/main/preprints/A-Fully-Polynomial-Randomized-Approximation-Scheme-for-Perfect-Matchings-in-General-Graphs-September-23-2026), only on unweighted simple graphs. The general approximation claim uses this external theorem. The finite tests count by enumeration.

Let \(S\) be the sum of the resulting graph orders. As in the [two-use reader](../experiments/signed_prism_ports_as_general_perfect_matchings.py) set relative error \(\eta=\epsilon/(64(S+1))\), failure probability \(\epsilon/(64(S+1)^2)\) per fresh estimate. Check feasibility exactly and clip positive counts to the possible range. Sample the mate of a chosen vertex using the counts after deleting it and each possible partner, then iterate. There are at most \(2+S^2/2\) estimates counting both shore totals. Empty graphs count as one.

The original spin length is \(N=n+12M\), residual affine rank \(s\), compatible count \(D=2^{N-s}\), and \(q=(524643/134217728)^{2N+31}\). Race the cached ground sum clipped to \([1,D]\) against \(Dq\). In the first arm choose a shore using its computed mass and sample its matching. In the second arm draw a uniform compatible word and accept only a positive gap \(d\) with probability \(q^{d-1}\). Repeat on rejection. Exact counts would give weight one per ground word and \(q^d\) per excited word. This has at most \(1+Dq\) expected attempts even for erroneous estimates. Unranking occurs only on acceptance. The final affine lift is uniform and all lift multiplicities are equal.

Couple to a process replacing a bad fresh estimate by its true value. A union bound conditional on the prior calls costs at most \(\epsilon/32\). In the corrected process each normalization changes a probability ratio by at most \(e^{4\eta}\) in either direction. Count the race once since its accepted split uses the unchanged positive-gap total, then one shore choice and at most \(S/2\) matching choices. The total variation loss is at most \(e^{\epsilon/8}-1+\epsilon/32<\epsilon\), including the lift. Products and scales have polynomial bit length. Exact rational random choices use expected polynomially many fair bits.

## Comparisons on the same signs

In \(L(K_5)\) request either \(\{01,02,03\}\) or \(\{01,02,12\}\). Give label \(03\) activity \(w\), all others one. With a chosen edge, the remaining three sites allow the empty set or one edge. Counting the optional \(03\) correctly after \(12\) gives
\[
  Z_{\rm star}=8+4w,\qquad Z_{\rm triangle}=11+w.
\]
The corresponding counts with \(34\) present are two and three. Thus equal totals at \(w=1\) do not make the requests interchangeable. At \(w=4\) the totals are 24 and 15. The earlier common-neighbor procedure for a pair like \(01,02\) sees both \(03\) and \(12\), which are nonadjacent.

The growing examples use a dense simple root on \(r\ge7\) sites. Start with \(K_r\) and remove \(0(r-1)\) and \(1(r-2)\). In another sequence remove instead all \(i(r-1-k)\) for \(0\le k\le i<\lfloor r/3\rfloor\), \(r\ge10\). This allows a growing number of different vertex degrees. Permute the edge labels. Install one binary service at each pair of incident edges and one three-port service for either request above. Keep the binary services even for pairs in that request. The [actual port layout](../experiments/disjoint_name_pairs_at_the_original_planar_sat_floor.py) uses a neutral even chain per label. For \(h\) chain sites alternating the two phase choices gives \(2^{h/2}\) possibilities per bit. Reversing the first phase multiplies the occupied to empty ratio by four and divides the empty multiplicity by two. Reversing the second instead gives ratio \(1/4\) and doubles the empty multiplicity. The incidences are disjoint at the physical names.

Use \(4\) on \(03\), \(1/4\) on \(24\). In the second sequence add \(i(i+1)\) for odd \(3\le i\le r-2\), with the two activities alternating starting at \(1/4\). The following counts divide out **all** common factors, including the changes in empty multiplicity. The tests use signed logical joins on these growing hosts. Direct weighted enumeration and actual minor counts agree.

| Root | Labels | Joins | Star | Triangle | Width of both tested orders | Budget |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 19 | 302 | 124 | 79 | 18 | 12 |
| 8 | 26 | 521 | 749/2 | 461/2 | 25 | 13 |
| 9 | 34 | 821 | 2353/2 | 1405/2 | 33 | 13 |
| 10 | 43 | 1216 | 3949 | 2311 | 42 | 14 |
| 10 with growing deletions | 39 | 1000 | 22773/8 | 35217/16 | 38 | 14 |

Uniform complete roots alone have an elementary count by matching size. A bounded number of exceptional weights and deleted edges also permits conditioning and inclusion-exclusion. The reduction permits arbitrary simple roots and arbitrary realizable activity patterns. These comparisons are with the specified readers.

* Every root contains the displayed \(K_5\). Its five cycle edges give an induced odd hole in the conflict graph even with all the other chords present. Thus the direct fork- and odd-hole-free theorem does not cover this family. The common-neighbor test fails. The exact-one test rejects the three-key binary rows. Both the two-use bound and the private elimination test fail at high degree, with a live ternary service. The emitted finite controls check these refusals.
* These line graphs are prime for modular decomposition. For any connected simple root of minimum degree at least five, a module containing two disjoint edges must contain another edge meeting only one of them, yielding an incident pair. From \(ab,ac\) inside, choose \(bd,ce\) leaving \(\{a,b,c\}\) with distinct new endpoints. They distinguish the pair and must also be inside. A fifth neighbor \(f\) of \(a\) outside \(b,c,d,e\) gives an edge \(af\) distinguishing \(ab,bd\). Now \(bd,ce,af\) are disjoint. No outside edge meets all three. A proper module would be disconnected from the rest, a contradiction. This blocks even nested small-quotient enumeration.
* A degree-five remainder corresponds to \(m'\) edges of the root with endpoint degrees satisfying \(d_i+d_j\le7\) on each retained edge. Hence \(4(m')^2/r\le\sum d_i^2\le7m'\). There are \(\Theta(r^2)\) deletions, beyond a logarithmic exceptional budget. The original three-state elimination sees a subdivision of the conflict graph after contracting source paths, of width at least the maximum root degree minus one.
* The [whole-edge syndrome comparison](all-matching-sizes-from-shared-ports-on-the-measured-sat-prism.md) also fails in every order. Omit the three labels of the request when counting split trees. Each other label has the same source path with one leaf per incident binary service as in that comparison. Separate row supports and the full two-dimensional span of each binary service give one independent intersection direction per split tree. This holds even at services incident with a request label because the two leaf directions separate. Write \(m\) for the number of remaining labels. At the first cut with at least \(m/4\) finished, at most \(m/4+2\) have finished. These touch at least \(\sqrt{m/2}\) root sites. Untouched labels avoid every touched site since a shared service has already been read. Hence at least
\[
  3m/4-2-\tfrac12(r-\sqrt{m/2})^2
\]
trees split. Both sequences have \(m\ge (4/9-o(1))r^2\), so the lower bound is positive quadratic. Even restricting to actual completions, fix \(01\) selected and discard the \(O(r)\) incident labels. Among split labels each further selection removes at most \(2r\) candidates. A greedy matching of \(\lfloor cr\rfloor\) edges for a small constant \(c>0\) therefore gives \(\exp(\Omega(r\log r))\) different subsets after dividing out their orders. Each gives a different prefix syndrome by disjoint nonzero partial tree sums. This prices explicit syndrome storage.

## Numbered control and verification limits

Use four labels \(D=03,C=12,A=01,B=02\). Install every pair exclusion except \(DC\). Take activities \(4,1/4,1,1\) in this order. Give \(A,B\) and either \(D\) or \(C\) to the last exact-one service. The first choice permits precisely \(A,B,D,DC\), the second \(A,B,C,DC\), where a string denotes the selected labels. The common scalar is \(3^4 2^4=1296\). The ground counts are \(9072,4212\), and the probe reads \(D\) with probability \(5/7,4/13\). This small diamond admits either interpretation of the root. The role assigned by the recovered graph may change. Direct three-state elimination of width three and the small-quotient method both tie on this control.

Use the same unobserved pair under both readings on a given layout. A single logical link changes, replacing thirty of the 584 disjoint measured pairs. Neither probe name is measured or frame-pinned. Independently conditioning on each of the four assignments to the two names, in order \(00,01,10,11\), gives ground laws
\[
 (2,5,5,2)/14,\qquad (9,4,4,9)/26 .
\]
The count of compatible logical words is \(2^{209}\), with \(2^{6047}\) named lifts each. The two pins halve the lift count for a compatible logical word. The change to the ground law at registered temperature is at most \(2^{209}q<2^{-3200}\).

For a separate two-shore check remove the two locks. Route each row so the unique 1 of \((D,C,A,B)=(1,1,0,0)\), when present, meets the first-state port. Set the source signs to make this the automatic opposite-shore pattern. On that shore the comparisons are constant and all \(3^{18}\) fillings remain. The active shore has activities \(1/4,1/4,4,4\), giving \(1296(8+1/4+1/16)=133\cdot81\) in either reading. The smaller shore fraction is \(133/4783102\). The signed reconstruction agrees with the comparison on all four two-shore tests.

The [checker](../experiments/check_required_triangles_in_recovered_prism_line_graphs.py) parsed the unit-repeat signed files with the registered thermal parameter. It restored the named words, checked every observation and short clause, then allocated and rescored the amplified words. At \(N=228\), \(R=487\), \(P=389310\) the strict verifier cutoff is \(1094934.375\).

| Layout | Pair | Registered clauses | Loss with \(D\) requested | Loss with \(C\) requested |
| --- | --- | ---: | ---: | ---: |
| Bare | 413104, 449294 | 221906700 | 1081130 | 1078208 |
| Decorated | 503327, 593650 | 291982500 | 1132204 | 1053310 |

Here “requested” means included as the third member of the requested clique. These are individual unfiltered draws. Three pass and one fails. The theorem concerns sampling accuracy.

The same checker sums the weights for every output label set, expanding all actual perfect matchings of the small unweighted reductions. All 1024 triangle requirement subsets on \(K_5\) and 676 ordered request pairs on \(K_4\) gave 620 zeros and 2499 distinct within-test support points. Additional controls include a closed three-triangle cycle with two lifts, a seven-triangle Fano obstruction, a fan and a tree with seven possible holes. Run `python3 experiments/check_required_triangles_in_recovered_prism_line_graphs.py` with NetworkX and NumPy. Run `lean --trust=0 lean/RequiredPrismTriangles.lean` under Lean 4.19. Only the standard axioms occur in the three reports. The general matching mixing theorem, the complete reconstruction and the draw guarantee have no new formal verification here.
