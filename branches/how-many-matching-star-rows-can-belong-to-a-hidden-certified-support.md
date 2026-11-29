# How many matching-star rows can belong to a hidden certified support?

The 30-occurrence SAT reduction cannot enter the certified-support constructor by keeping a quarter of its clauses and attributing the others to edits. This holds for every signing, every choice of the retained clauses, arbitrary hidden original clauses, and every reference with bounded density on the original names. On any supplied original support and reference there is a deterministic algorithm returning an actual word that witnesses the discrepancy. The score in this result is the unsigned cubic difference between the two supports. Finding a strict signed-clause pass on the full SAT reduction remains open. [Three-quarters edit constructor](the-three-quarters-edit-threshold-for-a-strict-passing-word.md) · [Thirty-occurrence reduction](gap-hardness-at-thirty-occurrences-on-the-repair-shore.md)

Let \(H,R\) be probability laws on proper unordered triples of \(N\) original names. Put \(d_e=H(e)-R(e)\), \(D(x)=\sum_e d_e\prod_{i\in e}x_i\), and \(\Delta=\max_{x\in\{\pm1\}^N}|D(x)|\). Every Boolean moment certificate for their cubic discrepancy upper-bounds \(\Delta\), because each genuine assignment is feasible. Choose any pivot shore \(P\). At each \(p\in P\), prescribe at most \(k\) disjoint exterior pairs \(M_p\), whose two names lie outside \(P\). Sharing between distinct pivots is unrestricted. Write \(S=\{\{p,a,b\}:ab\in M_p\}\).

## Two explicit bounds and a named witness

Let \(k_p=|M_p|\) and omit empty matchings. Then
\[
   \Delta\ \ge\ \sum_{p\in P} c_{k_p}\sum_{ab\in M_p}|d_{pab}|,\qquad
   c_j=4^{-j}\binom{2j}{j}.                                                \tag{1}
\]
If the union of the three corresponding exterior matchings is bipartite for every three-pivot triple with \(d_e\ne0\), (1) holds with
\[
   a_j=4^{-\lfloor j/2\rfloor}\binom{2\lfloor j/2\rfloor}{\lfloor j/2\rfloor}
\]
in place of \(c_j\). At \(k=30\), \(c_{30}>0.10257\) and \(a_{30}>0.14446\). On the growing-girth SAT family the stronger bound applies: every union has at most 90 exterior edges, and a simple exterior cycle of length at most 90 gives an original clause-incidence cycle of length at most 180. This argument permits arbitrary extra hidden triples joining three pivots. [High-girth construction](growing-incidence-girth-at-the-hard-repair-shore.md)

Color each exterior name independently with two equiprobable colors. Give each exterior name an independent fair spin \(X_a\). Set the pivot spin to the majority of \(\operatorname{sgn}(d_{pab})X_aX_b\) over its bichromatic prescribed pairs, with an independent fair tie. Zero weights may be dropped. Finally choose two global fair signs \(u,v\). Multiply spins of the first exterior color by \(u\), the second by \(v\), and every pivot by \(uv\). Only terms containing one name of each of the three kinds survive the four-gauge average.

For a fixed coloring and pivot, the selected pair products are independent fair signs. A nonselected exterior pair has zero correlation with the pivot. Flip a free exterior name in the pair, or jointly flip both names of a selected edge containing exactly one endpoint of the test pair. Either operation reverses the tested product and preserves the pivot law. On the selected pairs, symmetry gives the same signed expectation per pair. Before fixing colors each of the \(j\) masked products has distribution \((\epsilon+\epsilon')/2\) for independent fair signs, and these masked products are independent within the matching. The sum of their correlations with the selected majority is the expected absolute sum. For \(2j\) fair signs this absolute mean is \(2j\binom{2j}{j}/4^j\), by telescoping the binomial sum. Dividing by \(2j\) gives \(c_j\). The expected total is exactly the right side of (1), also with different weight magnitudes. For equal magnitudes no rule for the pivot can improve the mean of this masked local experiment, by the pointwise absolute-value bound.

On the bipartite-union promise, omit the colors, use every matched pair and dispense with the final gauge. Zero-pivot and two-pivot triples integrate to zero under a simultaneous reversal of all exterior spins. For a three-pivot term, flip one side of a bipartition of its own matching union, reversing all three majority signs in distribution. Ties are independent and unbiased. For one pivot the preceding pair test still applies, now giving the expected absolute sum of \(j\) fair signs divided by \(j\), namely \(a_j\). The bipartition used for a single term need not extend to other pivots. The premise matters. Take three one-pair pivots on the three edges of an exterior triangle. With the uniform three star edges as host and a unit reference on the three pivots, the product of their full local decisions is identically one. Their expected signed discrepancy is zero. The four-gauge construction on the same two laws guarantees at least \(1/2\).

The two-color algorithm first fixes each exterior color by conditional expectation of the right score. At a pivot the unresolved crossing indicators remain independent, even if one endpoint is fixed. Conditional on \(j\) more crossings their expected total weight is \(j\) times the mean unresolved absolute weight. This gives a one-dimensional binomial sum. Once colors are fixed, consider each projected term \(pab\). Temporarily assign its two exterior signs in every compatible way. The selected products with both endpoints fixed are known; all other selected products remain independent fair signs. This binomial sum evaluates the term's conditional expectation, including arbitrary off-matching terms. Fix exterior signs successively, optimize each pivot on its actual projected linear field, and choose the best of the four gauges. Every comparison is rational and polynomial in the input size and \(k\). An evaluable rational reference can be expanded on all \(\binom N3\) triples.

The full version can also be derandomized. A single term depends on the majorities of at most three matchings. For fixed \(k\) its expectation under any partial assignment can be evaluated by enumeration of at most \(6k+3\) sites. The implementation integrates a forest by keeping its root spin and the three partial signed edge sums. Each sum ranges from \(-k\) to \(k\). When a cycle remains, condition on one cycle vertex and repeat. This takes polynomial time for variable \(k\) on local forests, and for fixed \(k\) on every input. After exterior signs are fixed, settle fair pivot ties one at a time by conditional expectation of the actual cubic. The output gives its literal signed discrepancy. [Both witness algorithms](../experiments/hidden_ternary_supports_under_matching_stars.py)

If \(R\le B K_N\) for uniform proper triples, then \(R(S)\le BkN/\binom N3\). If a fraction \(f\) of original **occurrences** were retained as distinct matching-star rows, \(H(S)\ge f\). Consequently (1) gives
\[
             \Delta\ge c_k\bigl(f-BkN/\tbinom N3\bigr),                    \tag{2}
\]
with \(a_k\) on the bipartite-union promise. Lost original names, new received names and an unknown relabeling change none of these statements. Apply them to the retained pairs on their original names. In particular a hidden original within \(3m/4\) edits must have \(\Delta>0.0256-o(1)\) at thirty, or \(>0.0361-o(1)\) on the growing-girth family. These bounds exceed the tolerances required by the edit constructor.

## A quadratic bound on the retained fraction

There is also a size constraint for *any* unweighted host, allowing repeated original triples. If \(H\) counts \(m\) occurrences, \(R\le B K_N\), and \(\Delta\le\beta\le1/4\), then
\[
       \frac Nm\le16B\left(\frac{81}{2}\beta+
                          \sqrt{\frac{3NB}{\binom N3}}\right)^2.            \tag{3}
\]
In particular \(f\le kN/m\) for any retained family of at most \(k\) rows per designated pivot. For fixed \(B,k\) and growing \(N\), the resulting bound is \(O(kB(\beta+O(\sqrt B/N))^2)\). This counting argument permits repeated exterior sites and requires no local matching. It covers the original-variable count even when many other received names were newly introduced.

To prove (3), set \(L_i=(\sum_{e\ni i}d_e^2)^{1/2}\). Color names independently into three equiprobable parts \(P,A,C\). Conditional on \(i\in P\), each of its rows has its other two sites in \(A,C\) with probability \(2/9\). The expected restricted Euclidean norm is at least \(2L_i/9\): its square has mean \(2L_i^2/9\) and its maximum norm is \(L_i\). Give \(A,C\) independent fair signs. The resulting linear field \(Z_i=\sum_{a,c}d_{iac}X_a X_c\) has variance \(s_i^2=\sum_{a,c}d_{iac}^2\) and fourth moment at most \(9s_i^4\). Conditional on the \(C\) signs the standard expansion of a linear sign sum gives a fourth moment at most three times its variance squared. The triangle inequality in \(L^2\) for the sum of squared coefficients and the same linear fourth-moment estimate give the second factor of three. Hölder then yields \(\mathbb E|Z_i|\ge s_i/3\). Optimize every pivot sign and use the four gauges to isolate the tricolored terms. Averaging gives \(\Delta\ge(2/81)\sum_i L_i\). This is a direct real mixed-norm estimate for the cubic on one common Boolean word. The related multilinear Littlewood inequalities have sharper constants for independent arguments. [Pellegrino, mixed Littlewood inequalities](https://arxiv.org/abs/1501.00965)

Write \(n_e=mH(e)\) and \(d_i^{\rm occ}=\sum_{e\ni i}n_e\). Integrality gives \(\sum_{e\ni i}n_e^2\ge d_i^{\rm occ}\). By Cauchy–Schwarz,
\(\sum_i(\sum_{e\ni i}R(e)^2)^{1/2}\le\sqrt{3N\sum_e R(e)^2}\le\sqrt{3NB/\binom N3}\).
The triangle inequality therefore bounds \(\sum_i\sqrt{d_i^{\rm occ}}/m\) by the parentheses in (3).

Let \(U=\{i:d_i^{\rm occ}>36Bm/N\}\), so \(|U|\le N/(12B)\). Set signs outside \(U\) to one and average independent fair signs on \(U\). Only triples avoiding \(U\) survive. Hence \(H(\text{touch }U)\le R(\text{touch }U)+\beta\le3B|U|/N+\beta\le1/2\). At least half the occurrences have all three sites outside \(U\). Their incidences give
\[
       \sum_i\sqrt{d_i^{\rm occ}}\ \ge\
       \frac{3m/2}{\sqrt{36Bm/N}}
          =\frac14\sqrt{mN/B}.
\]
Combining the two inequalities proves (3).

The power of \(\beta\) is attained for the true wordwise discrepancy. Fix \(k\ge2\), take an odd side \(s>2k\), and use \(N=3s\) names in three shores. Plant \(k\) perfect matching layers with rows \((p_i,a_{i+j},b_{i+2j})\) for \(0\le j<k\), with indices modulo \(s\). These scopes are pair-linear, the union is connected using \(j=0,1\), and every pivot has \(k\) disjoint exterior pairs. Complete to \(D\) layers by independent uniform partitions into triples, where \(D\ge\max(4k/\beta,4096/\beta^2)\) is the least such integer. The deterministic layers cost at most \(2k/D\le\beta/2\) of discrepancy against \(K_N\). For a fixed word, exposing the random permutations changes a conditional expected unnormalized sum by at most four per position, by a coupling transposing two names. There are at most \(DN\) positions. Azuma's inequality at deviation \(\beta DN/6\) and a union bound over \(2^N\) words give the other \(\beta/2\) with probability tending to one. Coincident triples across layers have expectation \(O(D^2/N)\), so simplicity also holds with probability tending to one for fixed \(D\). The resulting connected regular host with \(B=1\) contains a fraction \(k/D=\Theta(k\beta^2)\) of planted star rows for fixed \(k\) and small \(\beta\). This construction proves a wordwise comparison. A low-degree Boolean certificate for it would be an additional requirement.

The executable controls compare 324,644 literal pair products, 6,824 local integrations, and directly scored global witnesses on hosts with arbitrary extra triples. Both algorithms attain discrepancy two on the 30-row fixture with a shifted off-matching reference. The planted 30-layer design has 5,490 distinct pair incidences on 183 names. [Reproducible checks](../experiments/check_hidden_ternary_supports_under_matching_stars.py)
