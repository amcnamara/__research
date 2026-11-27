# One nearly filled row can hide the marked sector at every polynomial tilt

On a complete planar bounded-occurrence exact-one reduction there are exponentially more packings missing **one particular row** and nonmonochromatic words overfilling **that same row** than there are perfect covers, on every input. This remains true when all other rows are required to hold exactly. In those conditional ensembles the actual guard marginal tends to one half on both YES and NO at any polynomial reward for the last unit of load. Each such conditional ensemble itself has a simple direct sampler. This tests the proposed one-dimensional approach to the strongly coupled probe, in which a genuine perfect cover is the common endpoint of the two load distributions. [Two endpoint laws](packing-and-nae-endpoints.md)

Let \(t\) be the guard. Use \(d\) ordinary input bits including constant guard-one padding, and \(j\) extra bits. An acceptance circuit returns \(C=1\) exactly when all extra bits are zero and the old guarded condition holds. The condition has one guard-zero word and \(H=64\,\#\mathrm{SAT}\) guard-one words. Take \(j\) at least the original encoding length plus \(d+1\); the construction is polynomial. Before circuit evaluation there are \(M=2^{d+j}\) possible inputs in either guard sector. Write \(B_0=1,B_1=H\). In particular \(B_0+B_1\le 2^{d+1}\) whatever the formula.

Use deterministic parsimonious proper exact-one logic, including a free selector \(z\). Compute \(C\lor z\). A final proper triple on three distinct variables reads \((C\lor z,z,0)\) using its own forced zero. All other gates and wires have unique consistent values given the raw inputs and \(z\). Planarize using the deterministic crossover, and split high-occurrence sites by a planar ring of equality copies with their own scalar pins. Use a separately named occurrence of each terminal at the final row. These constructions preserve the unique filling of *every* raw word before imposing that one row, in particular the cost when it fails. [Gate and routing realization](planar-contextual-exact-one.md) · [Three-occurrence splitting](apex-cuts-exact-one.md#one-direct-edge-on-a-simple-unweighted-graph)

For \(z=0\) the port has occupancy one at \(C=1\) and zero at \(C=0\). For \(z=1\) its occupancy is always two. Let \(m\) be the number of printed triples. With all other triples exact, in guard sector \(t\) there are precisely

| Word at the final port | Total load | Count |
|---|---:|---:|
| Perfect | \(m\) | \(B_t\) |
| Packing with a vacancy | \(m-1\) | \(M-B_t\) |
| Nonmonochromatic word with one excess | \(m+1\) | \(M\) |

Thus even on every YES input the ratio of one-defect words to all perfect covers grows exponentially in the chosen raw padding length. These same honest words remain in each chart if other rows are allowed to deviate. Give an imperfect row \(i\) a multiplicative penalty \(1/\zeta_i\), \(\zeta_i\ge1\), in its respective chart, with perfect words retaining weight one. For the displayed words only the penalty at the designated port matters. If that \(\zeta\) is polynomial in the printed size, the perfect probability in each chart is exponentially small even when all the other penalties can be arbitrarily large. The exponential here is in the underlying input/padding size; the planarizer has polynomial size and can have quadratically many rows.

For the conditional ensembles with every other row exact, the real mark can be computed in terms of the unknown counts. Their sector normalizers are

\[
      Z^{\rm pack}_t=M/\zeta+(1-1/\zeta)B_t,
          \qquad Z^{\rm NAE}_t=M/\zeta+B_t.
\]

Each gives \(|\Pr(t=1)-1/2|\le \zeta(B_0+B_1)/(4M)\). Thus no choice of a polynomial scalar reward gives a constant gap in this mark even after exact completion of the other gates. If the physical two-edge probe factors are applied, their bounded two-sector reweighting and the affine probe readout preserve the vanishing difference. The two **unnormalized** sector counts differ by \(B_t/\zeta\). Exact subtraction at \(\zeta=1\) would recover the witness count from background counts of order \(M\).

These conditional ensembles have polynomial-time sampling at every polynomial rational \(\zeta\). In the packing chart sample all raw bits, including the guard, uniformly, set \(z=0\), evaluate the gates, and retain a passing port with probability one or a vacancy with probability \(1/\zeta\). In the nonmonochromatic chart additionally choose \(z\) fairly, reject the zero-occupancy case, and apply the same penalty to occupancy two. Expected trial counts are at most \(\zeta\) and \(2\zeta\), respectively. All accepted words have the exact intended distribution. These algorithms exploit the supplied routing and gate descriptions.

For a pair with the same raw dimensions and \(H=0\) versus \(64\), either returned guard bit is a Bernoulli variable with separation \(O(\zeta/M)\), with both parameters bounded away from zero and one. If observations consist only of those guard bits, even adaptively choosing the chart and \(1\le\zeta\le Z\) gives KL divergence \(O(TZ^2/M^2)\) after \(T\) independent-oracle calls, by the chain rule and the Bernoulli divergence bound. Constant classical distinguishing advantage then needs \(\Omega(M^2/Z^2)\) such observations. This observation model excludes direct inspection of the acceptance circuit. Enforcing the final port exactly removes the exhibited nuisance configurations. The remaining operation is generating an actual input accepted on the marked branch.

The checker constructs unique gate lifts and computes the site-load sums directly. For four nuisance bits the YES control had 2 perfect words, 62 honest vacancies and 64 honest excesses; the NO control had 1, 63 and 64. A planar control with 203 crossings, 3,324 sites and 2,534 proper bounded-occurrence triples retained the prescribed port occupancy on all 16 tested raw settings. [Checker](../experiments/near_perfect_port_counts.py)
