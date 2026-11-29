# Fifty row labels at the linear price on flat ternary sources

Version 1.0, 29 November 2026 UTC. P versus NP research collaboration.

Let an algorithm choose a random menu of at most \(K\) physical row labels independently of the input word. After seeing the word it succeeds if any listed row is false. This is the output-menu model with unrestricted computation inside the menu. A deterministic adaptive computation with at most \(K\) possible final labels also has such a menu. When arbitrary functions of the word may be queried, its first false menu label can be encoded in a decision tree with \(K\) leaves. For degree-bounded queries the corresponding output tree need not realize an arbitrary choice function. Write \(v_K\) for maximum worst-word success. The following statements apply to both registered five-row printers and include the single shared free anchor. [Physical labels and their private realizations](naming-a-failed-private-row-after-an-original-clause-fails.md) · [General menu optimization and minimal source cores](minimal-unsatisfiable-cores-and-exact-native-output-menus.md)

**Theorem 1.** For every proper ternary source, \(v_K\le K/80\). For each integer \(1\le K\le50\), equality holds exactly when the old rows admit a probability vector \(p\) for which the total weight of failed rows is identically \(1/8\) on the Boolean cube. Such a vector can be found or its nonexistence decided in polynomial time. The source may contain repeated scopes and rows of zero weight.

**Theorem 2.** The universal range in Theorem 1 ends at 50. A six-variable, sixteen-row source with uniform weights has \(v_{51}=253/400\), strictly below \(51/80=255/400\). On this source five unrestricted binary reads give success \(2/5\), six give \(301/400\), and seven give certainty. These values concern the number of possible outputs under unrestricted queries on a supplied assignment.

## The five labels and the upper bound

At a fixed anchor, each false original clause has five distinct addresses such that every completion fails at least one of them. Each address can be its unique failed row. A true original clause has a completely satisfying fill. The five addresses for the other anchor are disjoint, and different blocks have independent private sites. These facts hold literally for the bare and decorated outputs. [Local theorem and numbered indices](naming-a-failed-private-row-after-an-original-clause-fails.md)

Draw the original word and anchor uniformly. Fill each passing block perfectly and each failed block with an independent uniform choice among its five unique failures. Every decisive address then fails with probability \((1/8)(1/2)(1/5)=1/80\). All other addresses have failure probability zero under this law. The union bound proves the upper bound for an arbitrary menu distribution.

Conversely, let \(K>0\) and suppose equality is attained. For each old row \(i\) let \(Kp_i\) be the expected number of its ten decisive addresses in the menu. Then \(\sum_i p_i\le1\). Conditional on any fixed old word \(x\), the hard filling law just described gives an expected number of listed failures equal to \((K/10)\sum_{i\text{ false on }x}p_i\). Its hit probability must be at least \(K/80\), so every word has failed weight at least \(1/8\). Averaging over the uniform old word forces \(\sum_i p_i=1\) and equality at every word. The maximum is attained since the menu game is finite.

## Ten old rows across two anchor values

Use spins in \(\{-1,1\}\). A row on sites \(T\) with false corner \(a\) has failure indicator \(2^{-3}\prod_{i\in T}(1+a_i x_i)\). Constancy is equivalent to zero signed sums for every nonempty character of degree at most three. These equations, nonnegativity and normalization give a rational linear feasibility problem with at most seven nonconstant entries per old row.

On each ordered ternary scope, the total weights of the two corner parities are equal by the cubic equation. Match these masses, splitting row weights as needed. Each match of mass \(w\) on each side produces a group of probability \(q=2w\) containing two row indices. Its corners differ at either one or three sites. Taking a group with probability \(q\) and either constituent fairly recovers \(p\).

Give each group three signed entries as follows.

| Paired false corners | Entries shared by the two corners |
| --- | --- |
| The corners are complements | The three site pairs, each signed by the product of the two corner values on that pair |
| The corners differ at only one site | The two fixed sites separately, signed by their fixed values, and their pair signed by the product |

For each single site or site pair, the total \(q\) of groups carrying either sign is the same. Indeed, the two rows of a group cancel on every character of degree one or two except its listed entries. On a listed entry their joint signed mass is \(q\) times the sign. The linear and quadratic equations give the claim.

Draw a center group according to \(q\). For each of its three entries independently draw a partner group from the same site or site pair with the opposite sign, with probabilities proportional to \(q\). The two anchor lists both receive the center's two row indices. Allocate the partner rows by the following rules.

- **Complementary center.** Multiply site signs by the center's corner values, so its two corners are all plus and all minus. Choose a directed cycle of its three sites for the first anchor and its reverse for the second. On each directed edge request plus at its tail and minus at its head. A complementary partner supplies the matching row to each anchor. A partner with fixed values on that edge supplies both its rows to the matching anchor. Any selected partner conflicts with both center rows. Rows chosen from different edges disagree at their common endpoint, where one edge enters and one leaves.
- **Center fixed at \(i=s,j=t\).** Put both rows of the unary partner at \(i\) in the first list and both rows of the unary partner at \(j\) in the second list. These partners fix \(i=-s\) and \(j=-t\), respectively. The pair partner has product \(-st\). Send each of its rows to the first list if its value at \(i\) is \(s\), and to the second if its value at \(j\) is \(t\). Exactly one condition holds. In each list its rows conflict with the corresponding unary partner and with the center.

Within each list the false cylinders of all selected rows are pairwise disjoint, including when the same partner group recurs in two roles. Every partner role assigns its two constituent rows once across the two lists. There are therefore ten row occurrences in total. The two lists may have different lengths. An independent fair swap assigns the lists to the actual anchor values.

To compute the marginals, sample a uniform entry of the random center. The transition to the opposite sign preserves the joint mass \(q/3\) on a group and one of its entries by sign balance. Thus the three partner roles together have expected group counts \(3q\). Across the two lists, each constituent of this group has expected count \(2q+3q=5q\), including center contributions. After the fair swap the expected inclusion of a specific old row at either anchor is \(5p_i\). For any fixed old word, disjointness gives probability exactly \(5/8\) that its active anchor list contains a failed old clause.

Place the five physical addresses of each listed row at its assigned anchor in a common menu. It has exactly fifty distinct labels. Conditional on the active list containing a failed old clause, at least one of those fifty labels is false on the actual physical word. A uniform \(K\)-subset keeps any specified such label with probability \(K/50\). This gives worst-word success at least \((5/8)(K/50)=K/80\). All sampling weights can be rational, and selecting opposite-sign partners only requires the local signed incidence lists. [Two-anchor construction and literal checks](../experiments/check_two_anchor_allocations_for_flat_signed_ternary_clauses.py)

There is also a one-anchor construction of four disjoint rows, each with marginal \(p\). Select a \(p\)-row and one of its three site pairs uniformly. Select a second row containing that pair with opposite pair product, using the weights \(p\). Both marginals are \(p\) by quadratic balance. The two agree on precisely one site of the chosen pair. At any site, the signed indicator of agreement equals half the sum of the two row signs if the site is in the selected pair, and zero otherwise. Its expectation vanishes by unary balance. Hence one can draw a second such pair conditional on the same agreed site and opposite agreed sign. All four cylinders are disjoint. For complementary groups only, a directed three-cycle also gives five rows with the same marginals in one list by choosing its orientation fairly. [Four-row coupling](../experiments/check_balanced_opposite_clause_menus_on_native_rows.py) · [Five-row complementary coupling](../experiments/check_five_disjoint_false_cylinders_on_paired_ternary_rows.py)

## The first strict budget and the binary-read endpoint

Take the following eight signed faces and their literalwise negations.
\[
(1,2,3),(1,-2,4),(1,-3,6),(1,-4,-6),
(2,-3,5),(2,4,-5),(3,5,6),(4,5,-6).
\]
Every word fails exactly two of the sixteen rows. This follows either from cancellation on each octahedral edge or by checking all 64 words. Form a graph on the sixteen row indices joining two when a word fails both. There are forty edges. Sixteen occur on one word each and twenty-four on two words each. The graph is 5-regular. Its independent sets correspond to old rows with pairwise disjoint false cylinders and have size at most five. There are sixteen independent five-sets, and each outside row has at least two neighbors in each such set. The checker verifies all 176 extensions. [Exact graph and menu certificate](../experiments/check_exact_first_menu_loss_on_the_octahedral_source.py)

Choose a uniform one of the forty edges and a realizing old word, then apply the independent unique-label filling at the uniform anchor. Every decisive address again has failure probability \(1/80\). Write \(c_{ai}\) for the number of selected decisive addresses at anchor \(a\), old row \(i\), with \(0\le c_{ai}\le5\). For a menu of \(K\) decisive addresses its hit probability under this distribution is exactly
\[
 {K\over80}-{1\over 2\cdot40\cdot25}\sum_{a}\sum_{ij\text{ edge}} c_{ai}c_{aj}.
\]
One may fill unused slots with decisive addresses. The general randomized-menu theorem also gives a rounding argument for arbitrary word laws. For this two-failure distribution, at fixed total \(K\), the overlap sum is concave or affine when transferring count between any two partially occupied positions. Its minimum is attained with all but at most one count in \(\{0,5\}\), by repeatedly taking the better endpoint. This argument only needs integer endpoints.

At 51 there are ten full counts and one single address. A full-full edge costs at least 25 in the sum. In its absence each anchor has an independent five-set. The extra row then costs at least ten, giving \(v_{51}\le253/400\). At 64 there are twelve full counts and one count of four. For a full set \(S\) the overlap is \(25e(S)\), where \(e(S)\) counts its internal edges. A four-label row \(j\notin S\) adds \(20\deg_S(j)\). Enumerating the subsets of sixteen vertices of sizes up to twelve and trying the thirteen splits of twelve full counts gives minimum 95. Thus \(v_{64}\le301/400\).

Here are attaining menus. Index the faces in the displayed order, using first the negated face and then the listed face, numbered from zero. Let \(G=(0,1,2,5,8)\). In each table entry, choose a uniform signed site symmetry of the sixteen-row source, apply its induced row permutation, and exchange the two anchors fairly. Every full row receives all five addresses. The extra row receives a uniform subset of the indicated size.

| Budget | Mixture weight | Full rows on first side | Full rows on second side | Extra row on second side | Addresses on extra row |
| --- | --- | --- | --- | --- | --- |
| 51 | 3/5 | \(G\) | \(G\) | 3 | 1 |
| 51 | 2/5 | \(G\) | \(G\) | 15 | 1 |
| 64 | 3/5 | \(G\) | 0,1,2,3,4,5,6 | 7 | 4 |
| 64 | 2/5 | \(G\) | 1,2,5,6,8,10,12 | 15 | 4 |

The 96 signed symmetries act transitively on each class of edges with the same word multiplicity. Directly averaging the table on each of the forty feasible failed pairs gives \(253/400\) or \(301/400\), respectively. A full row on an active failed pair guarantees a hit on any private fill. A partial row succeeds at least as often as on a unique-label fill. This proves the matching lower bounds on all physical words. Finally the complement of any independent five-set meets every feasible pair. The eleven remaining old rows at both anchors thus give certainty with 110 addresses. Fewer than 110 leave, on at least one anchor, at least six old rows without a full set of five addresses. A feasible pair among them admits an avoiding unique-label fill. This yields the stated binary-read values.

The half-integral and repeated-partner controls use two literal printers, four flat fixtures and all budgets through fifty. They check 29,440 complete hard fillings. The octahedron control separately scores both literal printers on every possible pair of private unique failures at both anchors for each original word. The results price finding a failed label on a supplied assignment. The project's conditional P versus NP objective remains open.
