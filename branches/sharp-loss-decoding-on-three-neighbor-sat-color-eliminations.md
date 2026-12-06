# Sharp loss decoding on three-neighbor SAT color eliminations

**Theorem.** Given the registered square construction for a proper ternary formula of maximum occurrence five, every assignment losing \(L\) of its regular proper clauses yields a named original assignment losing at most \(2L\) clauses. The factor two is optimal even for the ratio of the two minimum losses. Given its original variable and group names, the decoder runs in polynomial time and accepts arbitrary private bits. The parent construction used a factor of five to establish hardness with three neighbors per free color. [Independent decoder and executable controls](../experiments/check_arbitrary_words_on_three_neighbor_sat_eliminations.py) · [Parent construction and acquisition hypotheses](forced-color-lines-and-horn-words-from-numbered-sat-squares.md#independent-free-sites-of-degree-three-already-contain-bounded-occurrence-gap-sat)

## Decoding damaged rings

For each occurrence high in the final 30-row ring reprint, choose the legal binary mode removing the fewest presently served ports. An illegal high needs at most one removal. Enlarge the served set on each clause high to a legal pair, first dropping a port if it serves all three. Every dropped port affects a single low. The spares can all be set to zero. Each subsequent downward transition on a variable ring requires a failed linking low, and each clause false on its individual clone bits requires a failed nomination low. Distinct transitions and clauses use distinct lows. The number of descents plus false clone clauses is therefore at most \(L\). Operationally the decoder computes the occurrence bits directly from the three displayed high ports. [Ring repair and word maps](binary-low-clauses-and-service-choices-on-numbered-sat-expanders.md#the-hard-case-with-a-binary-clause-at-every-low)

Assign each old variable its occurrence, intermediate and partner endpoint rings, and the private rings and defining rows of its clamps and equality links. Assign each old clause its selector rings and the private rings and defining rows of its three literal links. A ring shared by several group equations has just one owner. The connecting partner cycle and extra guard rows require no owner. Mark the owner of a mixed ring or a false owned clone clause. Distinct marked owners have distinct tokens among the charged descents and false clauses.

An unmarked variable has a common Boolean value at its occurrences. Its ring values satisfy the clamps and equalities. For a marked variable \(v\) choose the bit satisfying the more frequent sign of \(v\) in the **original** formula, breaking ties arbitrarily. An unsatisfied clause with an incident marked variable charges one of its false occurrences there. Each marked \(v\) receives at most \(\min(d_v^+,d_v^-)\) charges. Any other unsatisfied clause must itself be marked. Otherwise its clean selector, private gates and three clean variable endpoints give a common color extending the three false literals, which the selector truth table excludes. Consequently

\[
 L_{\rm old}\ \le\ \#\{\text{marked clauses}\}
       +\sum_{v\ {\rm marked}}\min(d_v^+,d_v^-)\ \le\ 2L.
\]

This also gives factor one on any source where each variable has at most one occurrence of its minority sign. The decoder may ignore a violated inter-partner row. When its shared partner base ring is mixed, the variable owning that ring is marked.

## A matching unsatisfiable source

Take two clauses \((x,a_i,b_i)\) and two \((\neg x,a_i,b_i)\), using eight distinct terminal variables. For each terminal \(s\) add the four clauses \((\neg s,\pm h_s,\pm k_s)\) with both signs independently and a private pair per terminal. This gives 36 proper clauses on 25 names. Each terminal has degree five. With either choice of \(x\), two central clauses have a false \(x\)-literal. Each incurs its own unit cost, either in that clause or in its terminal guard if some terminal is true. All terminals false attain loss two, independently of all private assignments.

In the printed instance set the first two \(x\) copies true and the last two false, setting the terminal and pad endpoints false. Choose each intermediate bit from its predecessor. Every clause now has a true literal. The single change of \(x\) value between consecutive copies incurs one of the two equality-square failures and costs exactly one after completing the private values. The checker scores the full 2,614,560-row regular print and decodes its old word at loss two. Its regular minimum is one by the backward bound. The sign control making all four central \(x\) literals positive has a perfect word on the same unsigned structure. Further complete-word tests split base, partner, clamp-private and selector-definition rings, corrupt arbitrary individual ports, and independently sample every displayed bit.

For a single square at all 16 pairs of slopes, independent enumeration allowed every one of its 17 bits to vary. In 48 of the 1,024 fixed endpoint/private-color sectors, faulty definition bits lower the coherent price from two to one. In another 16 they lower it from four to three. Zero feasibility agrees throughout. The backward proof uses this zero criterion for an unmarked group. Across all signs of a ternary selector, all eight Boolean tuples, the four centers and three independently chosen private colors, the only-first-literal-true case requires the unobserved center color two.

## The two row scales

Let \(V\) be the number of used variables, \(m\) the number of original clauses, and \(I\) the number of consecutive occurrences on a variable's chain that have the same port direction. The compiler creates \(3m+I\) binary sites before partners, \(n=7m+2I\) endpoints in all and \(g=21m-2V+6I\) squares. The last count includes four squares per binary site, two per equality segment, and three per clause. The regular row count is exactly

\[
 30(4n+74g)=30(1582m-148V+452I).
\]

Since \(V\ge3m/5\) and \(I\le3m-V\), a fixed presentation has at most \(77{,}340m\) regular rows. An original loss fraction at least \(\delta\) thus gives regular loss fraction at least \(\delta/154{,}680\). When the producer can order the literals of each old clause, at most \(55{,}644m\) regular rows suffice, giving the stronger fraction \(\delta/111{,}288\). In independent uniform literal orders each adjacent pair of occurrences has equal directions with probability \(1/3\). Fix each clause's permutation minimizing equalities with its already fixed neighbors. Every still-random neighbor contributes conditional mean \(1/3\). This gives \(I\le(3m-V)/3\) deterministically on the unchanged signed clauses. Both row bounds address the qualitative perfect-versus-constant-loss premise on five-use SAT. [Feige, §2.1](https://thibaut.horel.org/submodularity/papers/feige1998.pdf#page=7)

The bare and decorated numbered verifier files introduce a further folded construction. Their strict cutoff on \(P\) physical pivots is \(45P/16\), with \(570P\) and \(750P\) microscopic rows respectively. The published 57,308-pivot finite Horn-positive has a perfect reconstructed pair and an existing bank pair with 9,432 failures per orientation, both below 161,178.75. Its constant section loses 162,105. These scores use selected packet weights. A transfer on the complete random family requires its separate reduction and precision hypotheses. The proper loss theorem supplies a gap for that reduction and an old-word decoder under the stated naming interface. It leaves the original one-sixteenth cutoff and unrestricted P versus NP unresolved.
