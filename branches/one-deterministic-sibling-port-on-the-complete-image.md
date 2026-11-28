# One deterministic occurrence port on the complete SAT image

On the doubled incidence reduction one can specify **one pin mask and one existing raw port** whose physical marginal separates the two SAT promises. Leave all centers, the entire second copy and all selectors, gates and ternary spins free. On every sufficiently large input at any originally permitted fixed compiler strength, the probability of a one at the chosen port is at least \(1-160\lambda-2^{-N/2}\) on YES and at most \(3\lambda+2^{-N/2}\) on NO. The proof allows every legal physical layout. In particular one conditional bit with total variation error at most \(1/4\) on both promises suffices for bounded-error decision. The strength parameter satisfies \(\lambda\le2^{-96}\).

The measured occurrence can be prescribed in advance if its variable has another occurrence and its clause has a different variable. The proper three-literal frontend of the short-window reduction meets the second condition in every row. If all variables occur only once, the rows are disjoint and satisfiability is decidable directly. More generally, if every nonunary proper clause contains only degree-one variables, the nonunary rows and the unary-only stars can be decided separately. This allows the usual bounded-occurrence frontend with short rows as well. [Doubled incidence construction](two-conditional-updates-on-the-full-spin-reduction.md) · [Proper frontend and sector comparisons](a-short-window-of-native-port-queries.md)

## Constructing the mask from the printed clauses

Write \(w(p)\) for the Hamming weight of a completed first port array and \(v(p)\) for the minimum number of raw failures in that copy over its central bits. The latter is the number of failed old tests on the ports plus the sum, over variables, of the minority counts among their occurrences. In the standard zero gauge, \(w-v<0\) at zero and \(w-v\ge0\) at all ones. One port flip changes \(w-v\) by at most three. Take the first nonnegative point along the printed sequence of flips from zero to one, giving \(0\le w-v\le2\). The sums and changing clause counts can be maintained in linear time. [Calibrated anchor and full mass bounds](anchoring-one-port-array-on-the-complete-reduction.md)

Choose an eligible port \(y\) at a printed variable with \(d\ge2\) occurrences, whose center is \(z\). Pin the \(d-1\) other occurrences of this variable to one. In the old clause containing \(y\), set a port belonging to a different variable to the value that makes its literal true. Leave \(y\) free. All other first-copy ports keep the calibrated values. The port labels are Boolean values, while the helper's setting accounts for its literal sign. The old clause containing \(y\) now passes at either value. The two completions of this mask each differ from the calibrated word in at most \(d+1\) bits, so their excesses \(e=w-v\) lie in \([-3(d+1),\,2+3(d+1)]\). No physical coefficient, clause or slot is changed. [Mask constructor](../experiments/one_deterministic_sibling_port.py)

Write \(\kappa=\log_2(1/\lambda)\), \(s\) for the number of incidence clauses per copy and \(g\) for their published gap. For each of the two completions, let \(A,P\) be the active- and passive-majority contributions to its physical mass, assigning selector ties to passive. The anchored likelihood comparisons give
\[
 \mathrm{YES}:\quad P/A\le (C_P/2)^N 2^{-\kappa e},\qquad
 \mathrm{NO}:\quad A/P\le C_A^N2^{-\kappa(gs-e)},
\]
where \(C_P<2^{1/32},\ C_A<4.1,\ \kappa gs\ge3N\). Thus the wrong sector has conditional probability at most \(2^{-N/2}\) for sufficiently large \(N\) at fixed degree and strengths. Summing over \(y\) gives the same bound when the measured port is free. This comparison keeps the other copy's entire unresolved SAT instance in the physical law.

## How the sibling distinguishes the phases

In the passive-majority sector the free port has odds of one at most \(3\lambda\). Its own passive pin and the three passive gate sums give this bound after deleting and restoring their incident bridges and accounting for the probability of minority selectors. The comparison applies with all other first-copy ports fixed. [One-port likelihood comparison](a-short-window-of-native-port-queries.md#one-port-likelihood-at-original-strengths-on-every-layout)

In the active-majority sector compare the two cells with \(y=0\), distinguished by \(z=0,1\), to the single cell \(y=z=1\). For an affected raw pin require its selector to be active. For every disagreement used below require the selector of its failed implication to be active. At fixed values of \(y,z\), each such selector agrees with the majority with probability at least \(31/32\), even after earlier specified selectors have been fixed to that majority. In fact removing the connected minority component of the next selector respects all the earlier pins. The usual component sum for its probability is unchanged. Consequently a set of \(j\) requirements has probability at least \((31/32)^j\); no independence assumption enters.

Restrict the old cell to these selector requirements. Compare at identical selectors and identical unaffected bits. At homogeneous or mixed selectors a satisfied raw clause has isolated gate sum in \([1,1+\lambda]\); a failed clause with its selector active has sum \(2\lambda\); any other gate sum is at most \(1+\lambda\). These are the literal five-row tables, up to common scales. All changed raw pins pass at their required active selectors. Remove the bridges incident to the affected private pairs so that their gate sums decouple. Restoring \(q\) deleted bridges costs at most \(\rho^q\) in the comparison, including when those gates were interleaved with distant packets. All affected raw tests pass at the comparison word \(y=z=1\), since every sibling is one and the helper satisfies the old clause.

* For \(y=0,z=1\), only \(y\) changes. Its own center implication fails. Require its selector and the port-pin selector active. There are at most \(32a\) incident bridges from the one raw pin and three gates, so \(\rho^{32a}\le2\). Using the bound two on all other isolated old sums, the mass of this old cell divided by that of \(y=z=1\) is at most \(16(32/31)^2\lambda\).
* For \(y=z=0\), both bits change. All \(d-1\) siblings disagree with their center. Require the selectors of their failed implications and both changed raw pins active. At most \(2d+1\) gates and two pins change. Since \(\rho^{2[a(5+16J)+1]}\le2\), \(J\ge1\), restoring the at most \((20d+14)a\) incident bridges costs at most \(2^d\). Using \(2\lambda\) on each of the \(d-1\) failed directions and at most two on each remaining old gate gives mass ratio at most
\[
    2^{3d+1}\lambda^{d-1}(32/31)^{d+1}.
\]
For \(d\ge2\) the largest of these upper bounds occurs at \(d=2\), since successive ratios equal \(8\lambda(32/31)<1\).

Adding the bounds gives active odds of zero below \(160\lambda\), uniformly in \(d\). The denominator contains the entire \(y=z=1\) cell, including all selector choices dropped in the first step of the comparison. Together with the wrong-phase estimate this proves the claimed physical marginal.

The error of reading this one bit has order \(\lambda\) on **both** promises for sufficiently large inputs. To see the lower bound, require the measured pin and all three of its gate selectors to agree with the majority. The union bound retains at least \(7/8\) of the mass in each fixed-\(y\) cell of either sector. At active selectors at most one of the three clauses can fail, since the helper makes the old test true and the two implications cannot both fail. Holding the center fixed, the product of the three isolated gate sums is therefore in \([2\lambda,(1+\lambda)^3]\) at either bit value. Restoring bridges and the excluded selector choices costs at most \(16/7\) in either direction. Thus the active odds are between \(\lambda/2\) and \(2/\lambda\). The passive odds are between \(\lambda/3\) and \(3\lambda\), and the full odds are a weighted mean of the sector odds. In particular \(\Pr(y=0)\ge\lambda/(2+\lambda)\) and \(\Pr(y=1)\ge\lambda/(3+\lambda)\) even at the favorable mask. Repeated independent draws can reduce decision error further.

## Computational consequence

The deterministic constructor and one marginal estimate to additive error \(1/4\) suffice to decide SAT by comparison with \(1/2\). An estimator in P would give P = NP. A uniform bounded-error quantum estimator or sampler of this ordinary conditional bit on both promises would put SAT in BQP; under the external premise P = BQP this would give P = NP. YES-only bit accuracy cannot verify a witness. The unresolved step is producing the bit for the coupled residual. The constructor itself reads only incidences and clause signs.

Run the following from the repository root.


```sh
python3 -B experiments/one_deterministic_sibling_port.py
python3 -B experiments/deterministic_sibling_port_readout.py
```

The second control checked 768 local gate products, 128 independent selector patterns, twelve shuffled microscopic bridge comparisons, 620 proper-ternary anchor edits and 384 conditional minority estimates. [Independent rational controls](../experiments/deterministic_sibling_port_readout.py)
