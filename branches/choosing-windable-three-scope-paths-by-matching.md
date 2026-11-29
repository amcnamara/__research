# Choosing windable three-scope paths by matching

Given center and end roles on a simple triangle-free cubic scope graph, an integral flow finds a cover by windable three-scope paths whenever one exists for those roles and the specified pin tests. The local admissible end pairs may overlap. On the connected family below, every scope has exactly 351 clauses and all three first signed sums tie, even across roles. The eight corner counts recover the roles. The matching then gives exact expected-polynomial draws of the complete cold physical law and randomized relative counting on both five-row printers and both source promises, under arbitrary source pins. In one subfamily every singleton and adjacent pair fails a winding inequality. [Equal-count predecessor](reading-three-junction-tiles-from-equal-count-signed-rows.md) · [Matching implementation](../experiments/degree_matching_for_three_junction_paths.py)

## From local tables to one compatible cover

The vertices are original ternary scopes. Each named source variable occurs in at most two distinct scopes and supplies their joining edge, or a private exterior bit when it occurs once. Given centers \(C\), use the remaining scopes as ends \(E\). At each center test every unordered pair of distinct adjacent ends forming an induced path. Sum its two shared variables at their literal weights, respecting supplied evidence. The unpinned exterior has five distinct named bits. Its windability test consists of sixty proper pin inequalities and a nonnegative solution of sixteen product equations in sixty fixed orbit columns. Every further exterior pin inherits a successful certificate. [Exact five-bit cone](summing-three-native-junctions-beyond-every-adjacent-pair.md)

For a cover intended to support all additional source pins, also test each possible pin of one interior bit. This splits off a binary end factor and leaves a ternary on the far side. For ternary values \(T\) the test is \(2\max p_i\le\sum p_i\) on its four complementary products. A supplied exterior pin on that ternary reduces it to at most two free bits. With both interior bits fixed the remaining factors are two binaries and a unary. Consequently the five-bit test and the indicated one-interior tests are sufficient. They are necessary as well. A failed far-side ternary is exposed by also pinning the other end's exterior variables, leaving a positive scalar multiple of that ternary. This reasoning permits a cover chosen specifically under already supplied pins. [Literal path and pin tests](../experiments/three_junction_winding_on_five_external_bits.py)

Let \(\mathcal M_c\) be the resulting menu at center \(c\). Empty menus fail. For a nonempty menu, every valid pair lies in its union \(U_c\) and contains its intersection \(I_c\). Conversely every two-element subset of \(U_c\) containing \(I_c\) is valid. There are at most three candidate ends. On three, a pair omits exactly one end, and an omitted end is allowed precisely when it is absent from some menu entry. With two ends there is only one possible pair.

Assign all \(I_c\) first and detect a repeated forced end. Check \(|E|=2|C|\). Each remaining center needs \(d_c=2-|I_c|\) different unused ends in \(U_c\). Build a source-to-center arc of capacity \(d_c\), arcs to its eligible ends of capacity \(|E|+1\), and end-to-sink arcs of capacity one. An integral flow saturating the demands is exactly a cover. Augmenting an integral unit at a time takes at most \(2|C|\) successful searches. The implementation uses a preflow algorithm and returns the selected physical edge names. If the maximum flow falls short, the centers \(S\) reachable in the residual graph demand more than \(|N(S)|\) remaining ends. Every eligible neighbor of \(S\) is reachable because the large arcs cannot be saturated. The capacity of the residual cut therefore proves \(\sum_{c\in S}d_c>|N(S)|\). Role count, empty menu and conflicting forced-end failures have their own direct checks.

There are at most three local pairs per center. Their constant-dimensional rational tests and this flow take polynomial bit time in the explicit source input. Distinct endpoints at every chosen path and complete coverage are verified when installing the tables. For fixed scope multiplicity, the contracted exterior winding sampler, private restoration and relative estimator have polynomial cost. For unbounded multiplicities the sampling conclusion additionally requires the polynomial defect-weight and weight-range controls of the winding construction. Role assignment on a general unlabelled input remains a separate problem.

Even when every singleton winds, a cover by exactly three-scope paths may fail for **every** role assignment. Subdivide one edge in each of \(K_{3,3}\) and two pentagonal prisms. Join the three subdivision vertices to a new central vertex. The result is connected, simple, cubic, triangle-free and has 30 vertices. Removing the center leaves lobes of orders \(7,11,11\), each nonzero modulo three. Only the path containing the center can meet more than one lobe, and it meets at most two. The untouched lobe cannot be covered. Larger prisms of the same size residues give a growing control. At each scope eight copies of one positive clause give a perfect YES input and a windable singleton, by the ternary complementary products. One full eight-corner batch gives a constant NO factor and loss \(s/8\). Ordinary degree-two exterior winding already samples both full laws. Requiring a three-scope partition is a genuine additional constraint on this representation.

## A genuinely ternary alphabet with identical first sums

For parameter \(j\), put the following numbers of forbidden clauses at each corner of Hamming weight \(0,1,2,3\), respectively,
\[
                    (0,\ 4+j,\ 6-2j,\ 9+3j).
\]
Use \(j=0\) at each center. The uniform-end example uses \(j=-1\) at each end. The second example permits end types \(A\) with \(j=1\) and \(B\) with \(j=-2\). Each scope contains \(39\) base clauses and each coordinate has signed sum \(11\), by \(3(4+j)+3(6-2j)+(9+3j)=39\) and \(-(4+j)+(6-2j)+(9+3j)=11\). YES repeats each base nine times. NO keeps it once and adds 39 copies of all eight forbidden corners. Thus every scope has total 351 on either input. Its absolute signed sums are all \(11g\) with \(g=9\) on YES and \(g=1\) on NO.

Subtract the smallest entry of the eight-corner histogram, divide by the gcd of the residual counts, and sort. In center, uniform-end, \(A\), \(B\) order the four profiles are

| Role | Sorted residual counts |
|---|---|
| Center | 0, 4, 4, 4, 6, 6, 6, 9 |
| Uniform end | 0, 3, 3, 3, 6, 8, 8, 8 |
| End \(A\) | 0, 4, 4, 4, 5, 5, 5, 12 |
| End \(B\) | 0, 2, 2, 2, 3, 10, 10, 10 |

This role calculation survives variable renaming, coherent bit switches and all literal or clause permutations. The sampler evaluates the actual signed tables after assigning roles. For a consistent frame the zero word attains the YES minimum zero. Every NO batch fails once, and zero attains the exact NO minimum \(s/9\) on \(s\) ordinary clauses. The native private lift preserves these minima, on opposite sides of the strict \(3s/32\) source verifier. [Literal loss, lift and verifier](sat-loss-at-five-row-private-junctions.md)

Let \(D_j(k)\) be the native factor at a word of weight \(k\) on the indicated scope. Up to a common scale it is the product of \(H_{|x\oplus z|}^{g a_{|z|}}\) over the eight corners \(z\), where the exponent multipliers \(a_{|z|}\) are the four displayed counts. The actual \(H\)'s come from the respective printer at \(t=2^{-256}\). With end types \(i,j\) the unnormalized exterior is
\[
 \sum_{u,v=0}^1 D_i(a+b+u)D_0(u+c+v)D_j(v+d+e).
\]
In both printers and at both powers, the uniform-end pair, \(AA\), and \(AB\) pass all sixty proper tests, the full cone and every hidden pin. \(BB\) fails a proper test already before either interior is pinned. In binary order \(abcde\) use difference mask 13 and representatives \(18,19,22,23\). The four complementary products have twice their maximum greater than their sum. The checker verifies the positive cone equations independently and tests the exact ternaries at both end pins. [Integer menu certificates](../experiments/check_degree_matching_for_three_junction_paths.py)

## A row choice with a square-torus minor

Use \(V=l^2\), even \(l\ge6\), and indices \(p=(i,j)\) modulo \(l\). Give each center \(C_p\) three possible ends \(P_p,S_p,S_{p-e_1}\). Join the \(P_p\)'s vertically in cycles and join each \(S_p\) to \(S_{p+(l/2,0)}\). This is a simple cubic scope graph with \(3V\) scopes and \(9V/2\) source variables. Each root has three neighbors and six distinct second neighbors disjoint from the first shell. At a center these are \(P_{p\pm e_2}, C_{p\pm e_1}, S_{p+(l/2,0)}, S_{p-e_1+(l/2,0)}\). At \(P_p\) they are \(S_p,S_{p-e_1},C_{p\pm e_2},P_{p\pm2e_2}\). At \(S_p\) they are \(P_p,P_{p+e_1},S_{p\pm e_1},C_{p+(l/2,0)},C_{p+e_1+(l/2,0)}\). Thus no triangle or four-cycle occurs. Contracting \(P_p,C_p,S_p\) together leaves the square torus plus the antipodal matching, giving treewidth at least \(l-1\).

Every \(P_p\) has just one center neighbor, so each center must choose it. The unused capacity forms a perfect matching on the alternating horizontal \(C,S\) cycle in each row. The two choices use all \(S_p\) at their own centers or all \(S_{p-e_1}\) at the following centers. With uniform ends every local pair is viable and all \(2^l\) global covers work. With all \(P\)'s of type \(A\) and all \(S\)'s of type \(B\), each menu consists of exactly the two pairs containing its \(P\). Again either row orientation works.

For a prescribed row direction, make \(P_{(0,j)}\) type \(B\) and make just its desired shared neighbor type \(A\). The other shared neighbor retains type \(B\). The forbidden \(BB\) pair forces that direction along the entire row. Independently prescribe either direction or leave it free in each row. Roles and first signed sums are identical across these choices. Requiring opposite directions at positions zero and three of one row gives a signed input on which the fixed-role universal cover is infeasible. Its perfect source witness on YES still exists.

With any feasible cover, boundary sampling sees \(5V/2\) free exterior sites without pins, each in two contracted factors. Each changed boundary bit affects at most 351 literal clauses in one factor, term by term. Its weight ratio in either direction is at most \(2^{256\cdot351}\). The two-disagreement repair bound and finite-chain correction of the five-bit theorem give exact expected-polynomial exterior draws and randomized relative counts. Restore both interior bits from the four terms consistent with actual pins, then the anchor, pads, path spins, helpers and decorations from the original clauses. This gives full microscopic \(C=1\) on either promise. On unpinned YES the original loss verifier passes with probability exceeding \(1-2^{-18s}\), and on NO it always fails. [Winding correction and full partition scales](summing-three-native-junctions-beyond-every-adjacent-pair.md)

## Full cost of stopping at two scopes

Take the uniform-end subfamily. Each singleton and every adjacent pair fails a proper winding test at both powers and printers. The following are the base-two floors of the largest positive deficit divided by the squared sum of the actual local table. There are no center-center edges on these tori.

| Printer | \(g\) | Center | End | Center–end | End–end |
|---|---:|---:|---:|---:|---:|
| Ordinary | 1 | −2316 | −1560 | −4649 | −3893 |
| Ordinary | 9 | −20842 | −14035 | −41837 | −35030 |
| Decorated | 1 | −2321 | −1563 | −4658 | −3900 |
| Decorated | 9 | −20888 | −14065 | −41915 | −35093 |

An arbitrary sign-informed chart may select any matching of adjacent scopes to contract, use windable exterior factors or a windable circuit with each exposed bit a distinct terminal, and complete every other named bit arbitrarily. Contracting its matching gives a simple graph since the scope graph has no cycle of length at most four. It has at least \(3V/2\) vertices and degree at most four, so at least \(3V/34\) vertices can be chosen at pairwise distance three or more. Condition on all exterior bits outside their incident edges. Their target tables are independent and each is the listed table multiplied by one unary per exposed coordinate. Distinct neighbors each see one free edge. Their unary odds are bounded by \(2^{256\cdot351}\), also when a neighbor sums a matched bit. Scaling each unary to minimum one leaves every complementary product in a given test multiplied by the same factor at least one. The squared total increases by at most \(2^{8\cdot256\cdot351}\) on four coordinates. Each conditioned mark retains normalized deficit greater than \(\delta=2^{-761000}\), since \(41915+8\cdot256\cdot351=760763\).

The specified product minus its three competing products is 1-Lipschitz in total variation on probability tables. After any conditioned prefix the next chart marginal winds, by pinning terminals and closing unobserved ones, or by the remaining local unary messages. The single-mark affinity is at most \(\sqrt{1-\delta^2}\). Tensoring the conditional bounds, projecting from the full native space, and using square-root subadditivity for mixture weights \(w_i\) gives
\[
                  C(\pi,Q)\ \ge\
             \frac{(1-\delta^2)^{-3V/34}}{(\sum_i\sqrt{w_i})^2}.
\]
Thus a polynomial menu of sign-aware singletons and pairs costs exponentially on each input of this subfamily, although exponentially many in \(l\) three-scope covers give exact draws. The bound concerns this exterior law and recovery model. General unknown-role inference and the conditional complexity-class objective remain open. [Conditional affinity and the full moment](reading-three-junction-tiles-from-equal-count-signed-rows.md)

## Reproduction

    python3 -B experiments/check_degree_matching_for_three_junction_paths.py
    python3 -B experiments/check_equal_count_three_junction_paths.py

Of 512 local menu systems on a small cyclic graph, exhaustive enumeration and flow agree on 120 feasible and 392 infeasible cases, including 60 directly verified deficient Hall sets. On \(K_{3,3}\) there are nine feasible assignments among the fifteen ways to choose two centers when all local pairs are allowed. On the side-six torus the unpinned 90-site winding schedule has a 356,695-bit step count. A separately pinned, switched and shuffled 37,908-clause draw restores all 379,243 named bits on the ordinary printer. The constants of the general unpinned polynomial schedule are large.
