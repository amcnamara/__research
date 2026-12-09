# Seven shared NOT gates for the named side‑12 matching

One circuit reads the 144 ordinary adjacency bits of a bipartite graph on two named shores of size 12. Whenever the graph has a perfect matching it returns all 144 incidence bits of one. The circuit has seven shared NOT gates and 3,010,223 other entries, including two constants. It covers every feasible weight from 12 to 144. In particular it closes the gap left by the edge-count construction at weights 12 through 16. Seven is optimal even at unrestricted size by the earlier matching-face deletion lower bound. The guarantee concerns a feasible input. The circuit is defined on every input. [Face-chain lower and edge-count upper](the-inversion-cost-of-returning-a-perfect-matching.md)

More generally fix an integer \(h\ge1\), using \(\min(h,n)\) on smaller sides. There is a uniform polynomial-size circuit for the same search relation with

\[
\left\lceil\log_2(n^2-n-h+2)\right\rceil
\]

shared NOTs when \(h\le n\). Write \(q=\lceil\log_2((n-1)^2+1)\rceil\). The construction attains \(q\) whenever \(h\ge n^2-n+2-2^q\). Its default takes the least such positive \(h\), which is six at side 12. With this choice on arbitrary sides the construction has size \(n^{O(h+1)}\). The argument for polynomial size with optimal inversion count thus covers bounded required \(h\). Each binary row or column identifier is also available using ORs of the corresponding incidence outputs. No permission complements are supplied as inputs.

The later forest-parity construction attains the exact inversion budget for every side in uniform $O(n^5)$ size, including when the required Hall bound here grows. [All-side result](optimal-shared-inversions-for-matching-by-forest-parity.md)

## A count that can be decoded with shared gates

Let \(m\) be the number of present edges, \(c\) the number of connected components including isolated vertices, and \(d=m-2n+c\) the graphic nullity of the **input graph**. Fix \(b=n+h-1\) and use the level

\[
R=\max(d,m-b),\qquad 0\le R\le n^2-b.
\]

Adding an edge either joins two components or adds one to \(d\). The maximum nullity is \((n-1)^2\), and \(b\le2n-1\) gives the displayed upper bound. In a fixed edge order set \(s_e=1\) if \(e\) is present and its endpoints are already joined by earlier present edges. Computing these bits takes positive reachability gates. Exactly \(2n-c\) present edges join previously distinct components, so \(\sum_e s_e=d\). Sorting the two bit lists gives all thresholds of \(d\) and \(m\). The threshold \([R\ge t]\) is \([d\ge t]\lor[m\ge b+t]\).

On these positive thresholds use the previous shared interval decoder. At each level, test each active interval's midpoint in parallel, OR the tests gated by their interval flags and invert that one bit. Pair both results with the parent flags to select the new intervals. This takes one NOT per level and returns one-hot flags for \(R\). It also supplies each \([R<t]\) by an OR of flags. In a descending comparator with outputs \(u=a\lor b'\), \(v=a\land b'\), the reverse formula for the first negative input rail is \(\bar u\lor(b'\land\bar v)\). The other rail interchanges \(a,b'\). Thus if the negative sorted outputs are known, every input's two Boolean rails are available with positive gates. [Shared interval inverter](../experiments/check_residue_and_shared_inverters_on_clique_permissions.py)

The dense branch uses \(2n-c>b\). In each component exactly its earliest vertex lacks a path to any earlier vertex. A threshold on the other vertices therefore computes this test positively. On this branch \(m=R+b\), giving the sorted negative raw rails by \([R<j-b]\) for the \(j\)-th entry. The sparse branch uses \(d=R\), computed by \(\bigvee_t [R=t]\land[d\ge t]\). Since \(m=d+2n-c\), it is equivalent to \(2n-c\le b\). The equality case always goes to the sparse branch. Here reverse sorting the skipped-edge bits uses \([R<j]\).

## Which bridges matter

On a feasible sparse input every component has equal positive shore sizes. Any one component has at most \(n-c+1\le h\) rows. Define a reduced graph containing every edge on an undirected cycle and every bridge that occurs in a perfect matching. All perfect matchings agree on every bridge since the symmetric difference of two perfect matchings is a disjoint union of cycles. The reduced graph preserves every original perfect matching and only uses present edges.

The greedy forest has edge bits \(x_e\land\bar s_e\). Compute positive reachability in that forest with \(e\) left out. A skipped edge is cyclic. A forest edge \(e=ab\) is cyclic exactly when some skipped chord has its two ends connected to opposite endpoints of \(e\) after deletion. Test both orientations and gate by presence of \(e\). The negative cyclicity rail requires \(\bar s_e\) and, for each chord candidate \(t=ij\), either \(\bar s_t\) or a surviving forest path joining \(i,j\). This also returns true for an absent \(e\). The test takes polynomial size without a component-size restriction.

For \(e=ij\) use positive Hall tests on row subsets of size at most \(h\). The force test requires \(x_e\) and, in \(G-i-j\), at least \(|S|\) neighbors for each tested \(S\). The omit test asks the same of \(G-e\). Deleting endpoints or one edge leaves the pieces of different original components disjoint. Any deficient set therefore has a deficient part inside one original component. These tests decide the two perfect-matching predicates on every feasible sparse input, including bridges whose deletion splits a component into two unbalanced pieces. The implementation shares threshold sums before and after the affected column. For the omit test on a set containing row \(i\), either enough neighbors survive outside \(j\), or another row of the set still meets \(j\) and the original Hall guarantee applies. Sets avoiding \(i\) keep their neighbor sets.

The two rails for a reduced edge are cyclic-or-force and noncyclic-and-omit. They are complementary on every feasible sparse input. In particular an absent edge has a false force bit and a true omit bit. Select the dense raw rails or sparse reduced rails using the two positive branch flags. Feed the selected graph into a single deterministic augmenting-path circuit. Compute both rails at each of its gates by De Morgan's laws, exchanging rails for a negation. The only physical NOT gates are those in the shared interval decoder. The uniform writer enumerates \(\sum_{i\le h}\binom ni\) row sets with polynomial work per set. The remaining forests, sorting networks, reachability and augmentation use polynomial size and time. [Gate emitter](../experiments/graphic_nullity_gates_for_bipartite_matching_witnesses.py)

## Verification and scope

The executable evaluates the emitted binary gate list. Across all 65,536 side-four graphs with \(h=2\), it checks the returned witness and both reduced rails on all 37,823 feasible inputs. It also exercises sides one to three. At side 12 it checks 159 feasible inputs, including every possible edge count, all 25 two-square deletion states and a six-by-six complete component at the sparse tie. Four emitted permutations were extended to named words of 69,552 sites and each was checked on all 178,848 original clauses and port permissions. On the two-square test one two-deletion run gives the actual NOT vectors `1111101`, `1111110`, `1111111`; the named permutations successively swap the first and second pairs. [Complete tests](../experiments/check_graphic_nullity_gates_for_bipartite_matching_witnesses.py)

Lean 4.19 checks the level/branch arithmetic, the component-size estimate and the reverse comparator. The checker reports standard `propext`, `Quot.sound` and `Classical.choice` dependencies for the arithmetic, and an axiom-free comparator identity. The graph construction and matching correctness are proved above. A separate independent audit of leading weight-only gates shows why the new graph-dependent level matters. [Lean statements](../lean/MatchingNullityStrata.lean) · [Independent weight-prefix control](weight-only-inversions-before-a-named-matching-selector.md)
