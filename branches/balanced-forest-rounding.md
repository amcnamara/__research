# Forest rounding on the balanced ten-symbol verifier

On every instance of the doubled, bounded-occurrence clause-to-variable verifier, the locally uniform LP tables give forest samples that miss the original rejection budget with probability \(1-\exp(-\Omega(m))\). This holds for every spanning forest of the **native** incidence graph, even after choosing the best Boolean response to all sampled clause symbols. It also holds for feasible tables with total clause entropy deficit \(o(m)\). The obstruction applies to every YES output of this specified postcomposition without attaching extra clauses or tests. [Definition and soundness of the ten-symbol verifier](balanced-projection-residual.md#a-projection-verifier-with-the-same-minimum-loss)

## A fair vote and its correlation across a clause

Write \(m\) for the number of clause vertices **after** doubling, \(n\) for the number of used variables, and \(c\) for the number of connected components. Each clause has three distinct variables. Every variable has positive even degree and the maximum incidence degree \(\Delta\) is fixed. The verifier has \(3m\) native tests and a NO assignment fails at least \(\gamma m\) tests for a fixed \(0<\gamma\le1/8\).

Give the two copies of each weight-one satisfying triple separate labels, and one label to each weight-two or weight-three triple. Choose the uniform ten-label law at every clause and a fair bit at every variable. On an incidence use the supported table that projects its clause coordinate to the incident Boolean value, reversing it if required by the literal. These are consistent, zero-loss LP tables. For each incidence the ten allowed pairs have equal mass. They simultaneously maximize the sum of individual incidence entropies over the zero-loss face.

Fix a forest on the native graph in advance of sampling. Root each tree, draw its root from its LP marginal, and along each oriented edge draw from the LP conditional given the parent. Components use independent randomness. The resulting tree law is independent of the rooting, since it is the product of the tree's edge tables divided by each internal marginal raised to its degree minus one. Write \(X_{Cv}\in\{-1,1\}\) for the vote that the sampled symbol at clause \(C\) gives to variable \(v\), in the variable's own sign convention. For any two different literal coordinates of one uniform clause the \((00,01,10,11)\) frequencies are \((2,3,3,2)/10\). Each vote is fair, and switching between different coordinates within this clause multiplies the conditional signed expectation by \(-1/5\), up to the known literal sign.

Consider two distinct incidences at the same variable \(v\), coming from clauses \(C,C'\). The clauses are distinct even when their printed predicates coincide. If \(C,C'\) are in different forest components their votes are independent. In one component, reroot at \(C\) and follow the unique path to \(C'\). Crossing a retained incidence transports its bit exactly. Changing coordinates inside an intermediate clause, or from a measured endpoint coordinate to a different path coordinate, multiplies the correlation magnitude by \(1/5\). Write \(z_1,\ldots,z_k\) for the variable vertices on that simple path, in order. They are distinct. Each of the \(k-1\) intermediate clauses switches coordinates, and each endpoint switches if its path variable differs from \(v\). The number of switches is therefore
\[
                 k-1+\mathbf1[z_1\ne v]+\mathbf1[z_k\ne v].
\]
If either measured incidence is missing and \(k=1\), the sole path variable differs from \(v\) and both endpoints switch. For \(k\ge2\) the first and last path variables are distinct, so there is at least one endpoint switch in addition to an intermediate switch. Thus every connected selected pair has at least two switches, and an independent pair has zero correlation. Consequently, **if either incidence is missing**, then
\[
    \left|\mathbb E[X_{Cv}X_{C'v}]\right|\le1/25,\qquad
    \Pr[X_{Cv}\ne X_{C'v}]\ge12/25.
\]

Pair the incidences disjointly at each variable and retain every pair containing a missing forest edge. At degree \(d\) with \(t\) retained incidences there are at least \((d-t)/2\) such pairs. Before duplication the incidence graph has \(m/2+n\) vertices, \(3m/2\) edges and the same \(c\) components. Hence \(n\le m+c\). The sampled forest retains at most \(m+n-c\) edges, so at least \(3m-(m+n-c)\ge m\) incidences are missing. There are at least \(m/2\) selected pairs. After the clause symbols have been drawn, *every* Boolean response incurs at least one failure for each selected pair with opposite votes. In particular this lower bound survives optimizing all the shared Boolean variables simultaneously.

## A local certificate for opposite votes

A root clause uses an independent uniform ten-way seed and a root variable a fair bit. A nonroot variable copies the signed vote of its parent clause. At a nonroot clause, express the incoming bit in that clause's own literal coordinates. Fix the order of the two other ports. The following coupling uses a fresh uniform seed in \(\{1,2,3,4,5\}\).

| Incoming bit | Seed 1 | Seed 2 | Seed 3 | Seed 4 | Seed 5 |
|---|---|---|---|---|---|
| 0 | 01 | 01 | 10 | 10 | 11 |
| 1 | 00 | 01 | 00 | 10 | 11 |

Within each row use the two distinct symbols in a repeated triple's two positions. Each of the five compatible labels is then sampled exactly once. For **each fixed outgoing port** the five seeds give four constant maps of the incoming bit and one nonconstant map. The nonconstant seed may differ between the two ports.

For each vote trace its dependence toward the root, without examining seeds below it. At an incoming port just copy the parent bit. At a different port inspect its five-way seed. A constant map determines the vote immediately, including the sign changes and maps already traversed. At a root read its seed directly. Stop with an unresolved vote if two distinct switched clauses have both supplied nonconstant maps before a root resolves it. The two candidate ports and clauses up the ancestor chain are fixed by the forest and the queried port, and their seeds are independent. Thus the unresolved probability is at most \(1/25\). Only the starting clause can pass directly to its parent without switching. At every later nonroot clause the trace arrives through a child variable, different from that clause's parent variable. Thus all inspected seeds lie within native graph distance five of the initial clause. A second vote's trace may share seeds with the first. No independence of the two traces is needed.

Let \(Y\) count selected pairs whose votes are both resolved by this rule and disagree. A union bound gives probability at least \(12/25-2/25=2/5\) per selected pair. Write \(Z\) for the minimum number of failed native incidences over all Boolean responses to the sampled symbols. Pointwise \(Z\ge Y\), and
\[
                      \mathbb E Y\ge m/5.
\]

There are at most \(m+n\le5m/2\) independent seeds, using \(n\le3m/2\) from the minimum variable degree. Changing one seed affects at most \(L=3\sum_{j=0}^5\Delta^j\) pair indicators because each affected indicator uses a vote within distance five, each clause has three votes, and each vote was paired only once. The bounded-differences inequality applied to these independent seeds gives
\[
 \Pr[Z<\gamma m]\le\Pr[Y<\gamma m]
 \le \exp\!\left(-\frac{4(1/5-\gamma)^2}{5L^2}\,m\right).
\]
The slack is at least \(3m/40\). This estimate is uniform in the chosen forest, its roots, the literal signs and the tie rule for optimizing Boolean responses. An input-dependent distribution over forests chosen before the sample satisfies the same bound.

## Entropy required to change this conclusion

Allow arbitrary locally consistent tables on the zero-loss face of this same verifier. Write \(q_C\) for a clause marginal, \(q_v\) for a bit marginal, \(h_C=\log10-H(q_C)\) in natural logarithms, and \(h=\sum_C h_C\). A supported incidence table is determined by its clause marginal because the projection is functional. Each \(q_v\) is its incident clause law projected onto that bit. We compare the forest law \(Q\) for these tables to the uniform-table forest law \(P\).

For an individual label \(\ell\), \(\left|q_C(\ell)-1/10\right|\le z_C=\sqrt{2h_C}\). This follows by expanding \(\sum_\ell q_\ell\log q_\ell\) about the uniform vector. Its Hessian has diagonal \(1/q_\ell\ge1\), and the linear term vanishes on the simplex. Limits handle zero masses. At a transition from a variable to its child clause the conditional probability of a compatible label is \(q_C(\ell)/q_v(x)\), versus \(1/5\) in \(P\). On positive-probability paths and when \(z_C\le1/40\), the conditional density ratio is at most
\[
                    \frac{1+10z_C}{1-10z_C}\le\exp(24z_C).
\]
For larger \(z_C\) the ratio is at most five, hence its logarithm is at most \(40\log(5)\,z_C\). The reverse clause-to-variable transitions are deterministic under both laws. A root clause's log density ratio is at most \(10z_C\). For a root variable, use any incident clause to see \(2q_v(x)\le1+10z_C\). This applies even to isolated forest vertices because the native variables all have incident clauses.

A clause is charged at most once for its own draw and three times for root variables. Consequently there is an absolute constant \(K\) such that on every forest
\[
             Q(\omega)\le P(\omega)\exp\!\left(K\sum_C\sqrt{h_C}\right)
             \le P(\omega)\exp(K\sqrt{mh})
\]
for each sampled configuration \(\omega\). Summing over the original success event proves exponential failure whenever \(h=o(m)\). Each clause contributes its entropy to exactly three native incidence tables, so an additive \(o(m)\) error in the maximum incidence-entropy objective on the zero-loss face suffices. A method that succeeds with inverse-polynomial probability on a growing family while otherwise following this forest rule must incur a linear entropy deficit there. This condition alone does not give a biased law with the required success probability.

## A test using the actual biases and pair correlations

There is a second certificate for biased feasible tables. Suppose every variable has one-probability in \([p,1-p]\) for a fixed \(p>0\). For each ordered pair \(i,j\) of distinct clause ports, bound
\[
 \left|\Pr[X_j=1\mid X_i=1]-\Pr[X_j=1\mid X_i=0]\right|\le\alpha<1.
\]
These quantities are available directly from the tables. Along a path, the differences multiply because each binary kernel acts affinely on a one-probability. A selected pair at variable \(v\) has both marginals equal to \(b=q_v(1)\). Its probability of disagreement is \(2b(1-b)(1-\delta)\), where \(\delta\) is the conditional difference for the whole path, or zero for independent trees. The two-switch count gives \(|\delta|\le\alpha^2\) for every selected pair.

To resolve a vote locally, couple the two possible parent rows of a nonroot clause as follows. Choose one of its two other ports fairly, and couple that bit under the two rows to agree with its maximum probability. Given the two resulting bits, complete each row to its full clause label using the specified conditional law. Pre-sample this entire pair of potential outputs as one independent seed at the clause. For each port the induced map is nonconstant with probability at most \(r=(1+\alpha)/2<1\). This remains valid when the two full rows have disjoint supports. Stop tracing after \(k\) switches, with unresolved probability at most \(r^k\). The expected number of certified, disagreeing selected pairs is at least
\[
                    m\,[p(1-p)(1-\alpha^2)-r^k]
\]
whenever the bracket is positive. If \(p(1-p)(1-\alpha^2)>\gamma\) with fixed slack, choose fixed \(k\) making this expectation exceed \(\gamma m\) by a fixed multiple of \(m\). The inspected radius is at most \(2k+1\), so the same bounded-differences argument gives exponential failure. For example, choose one representative for each of \(100,010,001,111\), with probability \(1/4\) each at every clause. The bits are fair and pairwise independent, giving \(p=1/2,\alpha=0\), although the total entropy deficit is \(m\log(10/4)\).

## Scope of the scoring rule

Polynomially many fresh trials, with each next forest and tables selected using previous trials and satisfying one of the same uniform bounds, still have exponentially small total success. A procedure that changes the law by conditioning on the completed word, or that replaces sampled clause symbols afterward, requires a separate analysis. For example, take disjoint all-positive triples and duplicate each clause as prescribed. At degree two choose a Boolean majority with ties to one. It is the coordinatewise OR of the two sampled local symbols, which satisfies that triple for every pair of symbols. Replacing both symbols optimally against these Boolean values makes every native test pass. Thus a further clause-response step can change success to probability one on this input family of the balanced verifier. Its behavior on the full reduction image remains open.

The checker enumerated 108 signed forests and 86,400 atoms. The observed missing-pair disagreement probabilities were exactly \(12/25\) and \(1/2\). It also verified the reset probability on all 57,600 seed pairs for the 2,304 choices of two port transitions. [Exact finite checks](../experiments/balanced_forest_rounding.py)
