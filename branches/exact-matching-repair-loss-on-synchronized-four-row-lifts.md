# An exact reduction from clause loss to matching repair

On a connected linear tripartite system of signed ternary rows, let \(E(w)\) be the rows with an even number of true literals at a raw assignment \(w\). Define \(D(w)\) as the fewest rows one must delete from \(E(w)\) to make the remaining rows site-disjoint. This also equals the minimum Hamming distance from its indicator to any matching indicator, since adding rows cannot remove conflicts. Let \(K(w)\) count unordered pairs of intersecting rows in \(E(w)\).

From any nonempty ternary CNF with \(m\) clauses and ordinary failed-clause count \(V(x)\), construct such a system with maximum site degree 64. It comes with polynomial-time maps \({\rm enc},{\rm dec}\) satisfying

\[
 {\rm dec}({\rm enc}(x))=x,\quad
 D({\rm enc}(x))=2V(x),\quad K({\rm enc}(x))=3V(x),\qquad
 2V({\rm dec}(w))\le D(w),\quad 3V({\rm dec}(w))\le K(w).
\]

In particular the two minimum costs are exactly \(2\min V\) and \(3\min V\), including on every nonempty subset of old assignments when the new words are restricted by their decoded assignments. The inequalities hold for every raw word. The decoder reads neither a proposed repair nor an optimal matching. The source can simultaneously be signed so ordinary raw zero satisfies all its OR clauses. [Compiler and decoder](../experiments/robust_matching_repairs_on_four_row_lifts.py)

## Printing the tests

For each old clause, give each of its three literals a false indicator. A negative literal already has the corresponding input bit as its false indicator. For a positive literal use one local NAND with the input repeated to negate that bit. Intersect the first two indicators with an AND, then require their intersection AND the third indicator to equal the common zero. The clause contributes two to five gates. Following their deterministic indicated values makes only the final gate wrong in a failed clause. Conversely every failed clause requires at least one of its own gates to be wrong, for any intermediate settings.

Use the six-module, four-crossing-group gadget for \(z=c+xy\). A module of odd side \(q\) has \(3q\) fibers and \(q(q-1)\) clean groups \((a,b,2b-a)\) over \(\mathbb Z/q\) with \(a\ne b\). Each fiber has two actual raw sites. Each group prints all four even triples of these sites. The six gate modules have side five and logical labels \((R,x,R,y,z,z)\). Within an undamaged module the common twin difference carries the signal and its three shorewise high bits have even sum. A logical wire bit is its difference relative to the reference \(R\). Each gate has 496 raw rows including its odd crossing groups. Those groups use distinct active fibers, two per module. The exceptional minority address is 101 in the first group. [Gate equations and all four literal tables](boolean-gates-in-the-matching-errors-of-four-row-lifts.md)

For every wire including \(R\), put its \(t\) module occurrences on distinct vertices of a square Margulis–Gabber–Galil graph of side \(l=\lceil\sqrt t\rceil\), padding to \(l^2\) vertices. One hub module of side \(q\) represents each vertex. Join adjacent hubs by identifying one fiber. Use the simple graph obtained by dropping loops and merging parallel edges. Greedy coloring of its edges needs at most 15 colors since the degree is at most eight. Assign each color a different shore/coordinate pair from the first six coordinates per shore. The two modules across an edge share that fiber, and no fiber is used by another edge. For an occupied hub, identify its coordinate \(q-1\) on a passive shore of its assigned gate module with coordinate 4 in that gate module on the same shore. Thus every gate module has exactly one hub attachment. The output uses the literal four-row constraints everywhere. Choosing nonzero sign vectors of the appropriate parity also supplies the perfect ordinary zero word.

Distinct modules share at most one fiber. Active crossing fibers do not serve as seams. These facts preserve linearity, tripartiteness and proper rows. Wire graphs and gate modules are connected, and the common reference connects all gates. The true site degree is at most \(4(q-1)\), attained as an upper bound at a hub–hub seam. No constraint on old variable occurrences is needed. If there are \(G\le5m\) gates, there are \(6G\) gate occurrences. The inequality \(l^2\le2t\) follows from \((l-2)^2\ge0\) when \(t\ge(l-1)^2+1\). There are at most \(12G\) hubs, at most \([496+48q(q-1)]G\) raw rows and at most \((180+72q)G\) raw bits before identifications. All bounds are for the explicit printing.

## Local charges and the expander estimate

For each group \(e\) write \(n_e=|E(w)\cap e|\). Define

\[
 J=\sum_e(n_e-1)_+,\qquad I=\sum_e {n_e\choose2}.
\]

Any two rows of the same quartet intersect, so \(J\le D,\ I\le K\). A clean group has \(n_e=0,2,4\) and an odd group has \(n_e=1,3\).

Call a module mixed when its fibers do not all have the same twin difference. Every clean group with both difference values has exactly two errors. Its true parity at the four sites patterns is a nonconstant linear function plus a constant on the even two-dimensional plane. The module's \(q(q-1)\) triples partition the edges of the graph between distinct shores with unequal coordinates. Each vertex has degree \(2(q-1)\). A minority set of \(1\le b\le 3q/2\) vertices has at least \(b(2q-1-b)\ge2(q-1)\) crossing edges for all \(q\ge5\). The last inequality follows from \((b-1)(2q-2-b)\ge0\). Each mixed triple contributes exactly two cut edges. Thus a mixed hub costs at least \(q-1\) in both \(J\) and \(I\). An isolated minority fiber attains that count of mixed groups.

In a gate with any local error beyond the prescribed one per odd group, either a side-five module is mixed, a uniform clean group has four errors, or an odd group has three. The respective lower costs in \((J,I)\) are \((4,4),(3,6),(2,3)\). Thus every such gate costs at least two internal deletions and at least three internal pairs. A gate incurring neither type of defect enforces the Boolean equation whenever all its occurrences agree with their respective rounded wire differences.

The decoder ignores mixed hubs and takes the majority difference among uniform hubs on each wire, breaking ties at zero. It XORs each result with the rounded reference. To bound the mistakes, write \(F\) for the mixed hubs on one wire and use \(f=+1,-1,0\) on its two uniform values and its mixed vertices. Adjacent uniform vertices agree at the shared fiber, also along every parallel edge in the original degree-eight multigraph. The multigraph Dirichlet energy of \(f\) is at most \(8|F|\). If \(a\le b\) are the two good counts and \(n=l^2\), its unnormalized centered squared norm is

\[
 a+b-(b-a)^2/n \ \ge\ 4ab/(a+b)\ \ge\ 2a .
\]

Take the expression as zero when both counts vanish. The established spectral gap is at least \(g=8-5\sqrt2>12/13\). Loops do not affect this energy. Hence \(a\le4|F|/g\). The singleton graph has \(a=0\) directly. At most \((1+4/g)|F|\le(16/3)|F|\) occupied hubs can be mixed or disagree with the majority. Each supplies at most one gate occurrence. [Explicit generators and cut convention](strong-physical-cycle-preferences-on-a-signed-expander.md) · [Formalized spectral theorem](https://devel.isa-afp.org/thys/Expander_Graphs/Expander_Graphs_MGG.html)

Split the internal counts into gate and hub groups. Any failed decoded clause has a deficient gate or a gate touching a disagreeing or mixed hub. Counting gates once per clause gives both bounds

\[
 V({\rm dec}(w))\le J_{\rm gate}/2+
                  \frac{16}{3(q-1)}J_{\rm hub},\qquad
 V({\rm dec}(w))\le I_{\rm gate}/3+
                  \frac{16}{3(q-1)}I_{\rm hub}.
\]

Thus \(2V\le J\) already for \(q=13\), and \(3V\le I\) for \(q=17\). These computations use only the printed assignment and module incidence. They apply to suboptimal repairs and to edited error lists that do not themselves lift.

## Attaining both bounds

Given \(x\), propagate the indicated intermediate wires. Set each hub to the appropriate wire difference with all its high bits zero. In every gate solve any three of its four independent-up-to-one-check active-high equations. A satisfied gate then satisfies the fourth. A failed gate has exactly the complementary high bit at its fourth crossing. Its discrepancy set there changes from the single minority to the other three rows. In a gate module set the active high to its solved value, the passive attachment high to zero and the other passive high to their sum. All clean groups are correct, including across every hub interface.

The only collisions are the three pairs inside one triangle for each failed old clause. Its repair takes precisely two deletions. This gives \(J=D=2V(x)\) and \(I=K=3V(x)\) at the constructed word. The hub differences decode back to \(x\). Together with the preceding inequalities this proves the pointwise and minimum assertions, including the version restricted by an arbitrary predicate on the decoded assignment.

There is a third exactly preserved objective. Let \(H=|E(w)|=\sum_e n_e\) and \(O=4G\), the number of odd groups. Then

```math
 H-O=J+\#\{e\text{ clean}:n_e>0\}.
```

Consequently the minimum \(H\) among words decoding to any given \(x\) is exactly \(O+2V(x)\) at side \(q=13\). This baseline is strictly positive on every output. It can be removed from the Gibbs energy without computing the optimum.

At \(q=17\) there are at most \(67{,}760m\) raw rows. Under the perfect-completeness E3-SAT gap with NO loss at least \(3m/32\), the two repair optima are zero on YES and at least \(3m/16,9m/32\) respectively on NO. Both are a positive fraction of the actual printed rows. This uses Håstad's established Theorem 6.5 with error parameter \(1/32\). [Original gap theorem](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf)

## Direct checks

~~~sh
python3 experiments/check_robust_matching_repairs_on_four_row_lifts.py
python3 experiments/check_boolean_gates_in_four_lift_matchings.py
~~~

The first suite checks 33,583 clean-module cuts, 66,066 multigraph cuts, and 1,313 compatible damaged-hub labelings, including 256 with both good labels present. In the finite NO source with all eight corners forbidden, every old assignment incurs one loss. Its side-17 output has 241,280 literal rows and attains exactly two deletions and three collisions at all eight embedded words. Tests also cover random words, changes of individual twins and coordinated changes across the reference graph. Both native printers on the 60,512-row positive control give zero loss at ordinary zero and at the supplied matching word, across 5,325,056 printed clauses counting all four evaluations. The previous Boolean compiler's archive controls also pass with the shared group and active-high routines. [Literal controls](../experiments/check_robust_matching_repairs_on_four_row_lifts.py)
