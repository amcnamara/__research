# Packing polarized pivots at the ordinary verifier cutoff

For independent exterior components of a 15+15 formula, a fraction \(f_*=0.00164006734069406\ldots\) of fully polarized pivots brings the sharp expected loss down to \(3s/32\). It is NP-complete to decide whether a strict improvement is possible with the corresponding exact rate profiles. There is also an NP-hard gap for **all independent fair-site component laws** under a sufficiently small constant allowance above the minimum aggregate deficit. Both statements hold on connected, proper signed inputs on which the all-one exterior satisfies every ordinary clause. A full microscopic passing word can be supplied along with either input. [Sharp supporting plane and construction](concentrating-the-critical-row-deficit-on-whole-pivots.md)

Write \(H_0=0.0939040088981541\ldots\), \(D=s^{-1}\sum_e(1/4-q_e)_+\), \(D_*=f_*/8\) and \(P=s/30\). An exact profile assigns both banks rate \(1/4\) on every unmarked pivot. On a marked pivot one bank has rate zero throughout and the other rate \(1/2\). Individual exterior sites are fair. The graphic flat and signed parity tests in the preceding theorem recognize any prescribed set of marks and recover its orientations. Its loss per row is \((1-|M|/P)H_0\). These tests give an NP certificate for strict improvement.

## Three labels on two signed triangles

Place the same three distinct pivot labels on the edges of two distinct triangles. Give all three pivot literals positive sign in the first and negative sign in the second. All exterior literals are positive. Among these three labels an exact profile can mark at most one. Two selected edges force their chord into the graphic closure. If all three are selected, the required edge products in the two copies differ by a minus sign on each edge. Their triangle products have opposite signs, whereas any actual vertex spins have product \(+1\) around either triangle. Conversely a single selected edge is a matching in each triangle, and any marked pivot orientation extends.

For a row let \(\mu_e=\mathbb E X_aX_b=4q_e-1\). For any proposed marked profile write \(t_e=0\) on an unmarked label, and prescribe \(t_e=\pm1\) in opposite banks of a marked label. If at least two labels are marked, the sum of \(|\mu_e-t_e|\) over the six rows is at least two. With two marks in one triangle, the first two edge signs multiply to the third. Coupling to their two prescribed signs gives \(1\le|\mu_1-t_1|+|\mu_2-t_2|+|\mu_3|\) in each copy. With all three marked, one of the two target cycles has product \(-1\). Every spin word disagrees at least once on that cycle, contributing at least two in expectation. These inequalities allow arbitrary joint distributions of the three site spins.

## A three-dimensional matching instance with the same mark optimum

Use Petrank's published gap theorem for maximum three-dimensional matching of occurrence bound three. For some fixed rational \(0<\gamma<1\) it is NP-hard to distinguish a perfect matching of size \(m\), the size of each shore, from maximum matching at most \((1-\gamma)m\). A smaller rational positive constant than the guaranteed gap suffices. The occurrence bound and the gap at perfect completeness are both used. [Petrank, *The hardness of approximation: Gap location*, Computational Complexity 4 (1994), Theorem 4.4](https://csaws.cs.technion.ac.il/~erez/Papers/gap.pdf)

Use one pivot per input triple. For an element in three triples, put their three pivots in one doubled-triangle constraint. For an element in exactly two triples, with pivots \(p,q\), add fresh \(d,u,v\) and use two doubled constraints on \((p,q,d)\) and \((d,u,v)\). Elements of degree at most one need no constraint. If \(a\) is the number of degree-two elements and \(N\) the number of triples, there are \(P_H=N+3a\le12m\) pivots. Every original pivot occurs in at most three constraints. For every packing one can additionally mark its private \(u\) at each of the \(a\) doubletons. Conversely original marks form a matching and at most one of \(d,u,v\) is marked at each doubleton. Thus the exact maximum is \(\nu+a\), where \(\nu\) is the maximum input matching.

For padding, label the \(\binom L2\) edges of each of two \(K_L\) copies by common pivots. Use positive pivot signs in the first and negative in the second. Again all exterior literals are positive. Any two adjacent marked edges have a chord to which the signed triangle test applies. Thus the exact mark sets are precisely the matchings, of maximum size \(\lfloor L/2\rfloor\). The occupations \(305/\binom{610}{2}\) and \(305/\binom{611}{2}\) lie strictly above and below \(f_*\), respectively.

Fill unused slots with positive exterior pairs and the required pivot signs. To connect the whole received input, identify a private endpoint of one positive row at pivot \(p\) with a private endpoint of one negative row at its successor. Use distinct pairs at the two joins to an internal pivot. These new exterior components are paths of length two. They admit every partial signed prescription and give no additional closure requirement. All thirty contacts per pivot are distinct components. Each ordinary row has two positive exterior literals, even across joins. The pivots are recognized by degree thirty when the padding uses \(L=1024\). All exterior components then have at most 1,024 sites. The encoding has explicit polynomial length with linear size at the fixed constants. [Full row generator](../experiments/packing_extreme_pivot_profiles.py)

Let \(B=\binom{1024}{2}=523{,}776\) and \(b=f_*B-512=347.0279114\ldots\). Use
\[
 t=\left\lfloor\frac{(1-\gamma/2)m+a-f_*P_H}{b}\right\rfloor
\]
padding cells. The numerator is positive since \(N\le3m\), \(a\le3m\) and \(f_*<1/500\). There are \(P=P_H+tB<6100m\) pivots. With \(m\ge4b/\gamma\), the maximum \(\alpha\) of exact marks satisfies
\[
 \frac{\alpha}{P}\ge f_*+c\ \text{on matching YES},\qquad
 \frac{\alpha}{P}\le f_*-c\ \text{on matching NO},\qquad c=\gamma/24400 .
\]
Indeed the excess over \(f_*P\) on YES is at least \(\gamma m/2\). On NO it is at most \(-\gamma m/2+b\). Disjoint replication of the original matching instance takes care of any lower size bound and preserves the promise. Every subset of a feasible set stays feasible on these gadgets. This proves NP-completeness of existence of an exact profile with strictly passing mean, including with the perfect ordinary word supplied.

## A local error can be charged to deleted marks

Let \(\varepsilon=s^{-1}\sum_e|\mu_e-t_e|\) for any proposed set and its orientations. In the matching part, delete enough marks to leave at most one per doubled constraint. At most two deletions per originally violated constraint suffice, and its two triangles have total error at least two. Their row sets are disjoint. In a padding cell take a maximal matching of the proposed marked edges. Associate each omitted marked edge to the triangle it spans with an adjacent retained edge. At most two omissions are associated to a triangle. Every such triangle is violated and incurs at least two in its two copies. Each actual row occurs in \(L-2\) of these triangle pairs. Consequently a feasible mark set survives with
\[
                 \frac{\alpha}{P}\ \ge\ \frac{|M|}{P}-30\cdot1022\,\varepsilon .
\]
Every retained mark can use its original orientation. The selected edges in each separate component now form a forest that gains no additional row in its closure.

## Extracting marks from an arbitrary near-minimum fair-site law

Let \(\ell=\mathbb E F/s\), \(v=|\bar q-1/4|\), \(\Gamma=\ell-H_0(1-8D)\), and let \(g=2827113262629833/1441151880758558720>1/600\) be the verified minimum strict corner gap. Round each \(q_e\) independently between consecutive values \(0,1/4,1/2\), preserving its mean. Row independence at each star makes this conceptual rounding preserve \(\ell\), and linearity on each interval preserves \(D\). Let \(\beta\) be the probability, over a uniform pivot and rounding, of a corner outside the tight cases. Then \(\beta\le\Gamma/g\).

A tight corner is either intact or has a zero bank and only \(1/4\) or \(1/2\) on its other bank. Each intermediate \(1/4\) there accounts for \(1/4\) missing demand relative to full polarization. Averaged over all rows, bad stars can supply at most \(\beta/4\) excess demand. Therefore the fraction of rows occupied by these missing high slots is at most \(\beta+4v\). A star with any missing slot contains at least one such row, so the probability \(e\) of leaving the three ideal patterns, including the intact one, obeys \(e\le31\beta+120v\).

For an individual pivot let \(p_j\) be its three ideal-pattern probabilities and \(e_p=1-\sum p_j\). Splice the first coordinate of one independent rounded word into the rest of another. The spliced law is the same product law. If both original words were ideal and distinct, the result leaves the three patterns, because every pair of those patterns differs everywhere. Hence \(\sum_{j\ne k}p_jp_k\le e_p\). For \(e_p\le1/2\) this gives \(1-\max p_j\le e_p+e_p/(1-e_p)\le3e_p\). For larger \(e_p\) the same bound holds immediately. Choose the most probable ideal pattern at every pivot. Each rounded rate differs from this choice by at most \(1/2\), so its signed-product error satisfies
\[
            \varepsilon\le6(31\Gamma/g+120v),\qquad
            |\,|M|/P-8D\,|\le2\varepsilon .
\]
The second bound follows by comparing the negative parts of the rate deviations, which are 1-Lipschitz. This extraction uses only the thirty rates per pivot if they are supplied. The proof draws no conclusion about implementability of the independently rounded edge pattern.

## A constant gap under an aggregate sampling budget

Set \(\delta=c/10^{10}\), a fixed positive rational. On matching YES, for large enough \(P\) choose an exact mark fraction between \(f_*+2\delta\) and \(f_*+4\delta\). The resulting independent fair-site law has \(\bar q=1/4\), \(D\le D_*+\delta/2\), and \(\ell\le3/32-2H_0\delta\). On matching NO every independent fair-site law with \(D\le D_*+\delta\) and \(v\le\delta\) has \(\ell>3/32+H_0\delta\).

For the latter claim, suppose \(\ell\le3/32+H_0\delta\). The sharp plane implies \(8D\ge f_*-\delta\). Also \(\Gamma\le9H_0\delta\), so \(\Gamma/g<540\delta\). Combining the extracted pattern with the deletion bound gives
\[
       \alpha/P\ \ge\ f_*-\big[1+(2+30\cdot1022)\,6(31\cdot540+120)\big]\delta
                      \ >\ f_*-c .
\]
This contradicts the matching NO bound. Since every exterior component has a fixed maximum number of rows on the family, bounded differences now gives exponentially small strict passing probability on matching NO for every eligible law, and probability \(1-\exp[-\Omega(P)]\) under the certified law on matching YES. Exact conditional expectation returns a strict word from its given marked set. The constants in these tail bounds depend on the fixed upstream gap.

The NO conclusion also tolerates a small singleton imbalance. If each individual site has bit-one probability within \(\xi\) of one half, independently complement each whole component by a fair coin. On an edge the critical rate changes by at most \(\xi\), since the difference between its two equal-spin atom probabilities is the sum of the two signed singleton probabilities minus one. Consequently the normalized mean loss, total deficit and mean critical probability change by at most \(\xi\) each. For example, \(v\le\delta/2,\ D\le D_*+\delta/2,\ \xi\le H_0\delta/4\) still force \(\ell>3/32+H_0\delta/2\) on the matching NO instances.

## Counting exact supports on the original dense family

Let \(R\le n_E\) be the rank of the whole exterior graph. Every exact marked support \(M\) is generated by at most \(R\) pivot names. Start with no marked edges and add a pivot from \(M\) whenever some edge of that pivot lies outside the current graphic closure. Each step increments rank. The resulting closure equals the selected flat. Reading the pivot labels on its edges recovers \(M\). Thus the number of exact sets is at most \(\sum_{i\le R}\binom Pi\). On the unchanged compact SAT family, \(R/P\le\rho=1200\eta\). For a uniform set of size \(fP\), \(1/625\le f\le1/500\), the probability of being an exact support is at most \(2^{-P/75}\), for any pivot orientations. Indeed the numerator is bounded by \(2^{PH_2(\rho)}\) with \(H_2(\rho)\le\rho\log_2(e/\rho)<17\rho\), and the denominator is at least \(500^{P/625}\). This count uses the input scopes alone.

For independent Bernoulli-\(f\) marks there is also a direct estimate of how many unmarked row rates the selected paths force. Within each component the edges inherit independent marks because their pivot names are distinct. For each edge, connectivity of its endpoints through the other selected edges is independent of its mark. The expected number of unmarked edges outside the closure therefore equals \((1-f)/f\) times the expected number of bridges of the selected subgraph. There are at most \(R\) such bridges. At \(f\ge1/625\) the expected number of unmarked rows outside the closure is less than \(0.000746s\) on the dense family. Whenever the marked equations are consistent, every unmarked edge inside that closure is forced to rate zero or \(1/2\) under a fair-site law that fully polarizes the marks. The two-replica estimate additionally covers approximate profiles and biased sites. [Dense-image theorem](concentrating-the-critical-row-deficit-on-whole-pivots.md#random-marks-on-the-actual-compact-sat-reduction)

The hardness theorem concerns efficient use of a specified probability budget. Every ordinary input in its proof has a linear-time perfect word, and both full printers lift it. An algorithm producing a useful unrestricted exterior law on every original compact YES remains open.

The checker prices 33,075 signed triangle targets and two-copy distributions, repairs 33,860 clique mark sets, and tests 600 fractional stars in the extraction inequalities. It checks the true named profiles and their matching offsets on four signed formulas and both complete physical printers. Streaming the three fixed padding sizes checks 26,876,280 printed ordinary rows. [Exact checks](../experiments/check_packing_extreme_pivot_profiles.py)
