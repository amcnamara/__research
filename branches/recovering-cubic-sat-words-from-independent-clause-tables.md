# Recovering cubic SAT words from independent clause tables

Given explicit independent probability tables on the eight raw words of each clause of a cubic exact-one instance, a deterministic algorithm recovers a satisfying assignment whenever the tables put enough mass near a solution. Fix a hard budget \(h\) of clause edits and a promised lower bound \(\rho>0\) on the mass within that distance of **any** verified occurrence word. The edits and the target assignment may depend on the complete sample and the input. The algorithm takes \(\exp(O(h))\operatorname{poly}(m,1/\rho,\text{input bit length})\) time on every input, including NO inputs. It requires neither samples nor an editor. For \(h=O(\log m)\) and inverse-polynomial \(\rho\) it returns a perfect word on every covered YES instance of the original planar reduction. Obtaining suitable tables from the input is the remaining construction problem. [Planar reduction and native witness lift](planar-hardness-of-pinned-even-factors-on-cubic-permissions.md) · [Bell measurements giving clause tables](correcting-bell-outcomes-on-the-planar-cubic-sat-reduction.md)

## An exact solution with large probability

Let \(q_j\) be the normalized distribution of the raw three-bit word at clause \(j\). For a satisfying assignment \(x\) let \(x_j\) denote its singleton word there and \(w_x=\prod_j q_j(x_j)\). Denote the exact total success probability by \(P=\sum_x w_x\). Then

\[
      \sum_{x\text{ satisfying}}w_x^{1/3}\le1,\qquad
      \max_x w_x\ge P^{3/2}\quad(P>0).
\]

For the first inequality, set \(Z=\sum w_x^{1/3}\). When \(Z>0\), draw \(X\) with probabilities \(w_x^{1/3}/Z\). Each variable occurs at three distinct clauses. The entropy chain rule in a common variable order gives \(\sum_j H(X_j)\ge3H(X)\), since conditioning on fewer preceding variables can only increase each bit's conditional entropy. At each clause \(H(X_j)+\mathbb E\log q_j(X_j)\le0\) by relative entropy, including when \(q_j\) assigns mass to nonsingletons. Thus \(\log Z=H(X)+\frac13\sum_j\mathbb E\log q_j(X_j)\le0\). Factoring \(w_x=w_x^{1/3}w_x^{2/3}\) gives the second inequality. More generally a minimum of \(d\ge2\) independent tables containing each variable gives powers \(1/d\) and \(d/(d-1)\), provided each local record determines its own variable restriction. The entropy argument is a finite form of the fractional-cover product inequality. [Finner, *A Generalization of Hölder's Inequality and Some Probability Inequalities*, Annals of Probability 20 (1992)](https://doi.org/10.1214/aop/1176989534)

When \(P\ge\rho\), enumerate all locally singleton product words with weight squared at least \(\rho^3\). At any prefix, multiplying by the largest possible singleton probability at every remaining clause gives the exact maximum descendant weight. Each surviving prefix extends to one of at most \(\rho^{-3/2}\) leaves. The search takes \(O(m\rho^{-3/2})\) visited nodes up to a constant factor, with polynomial arithmetic and verification per node. Three identical clauses on three variables, each independently uniform on its three singletons, give \(P=1/9\) and largest verified atom \(1/27\). This attains the exponent for cubic inputs. The finite equality control has nonplanar incidence.

## Recovery after informed edits

Write \(Y_j\) for the independent raw clauses. For variable \(v\), let \(B_v\) indicate disagreement of its three received occurrence bits and \(a_v=\Pr(B_v=0)\). Let \(B=\sum_v B_v\). A successful repair of \(h\) clauses implies \(B\le3h\), since one changed clause touches three variable stars. Each independent clause is read by three of the \(B_v\). Generalized Hölder on the independent clause draws gives

\[
 \rho\,2^{-3h}\le\mathbb E\,2^{-B}
 \le\prod_v(\mathbb E\,2^{-3B_v})^{1/3}
 =\prod_v(1-\tfrac78(1-a_v))^{1/3}.
\]

For this read-three case, integrate one clause variable at a time, applying ordinary Hölder with exponent three to the three factors containing it. The resulting factors are their conditional cubed means to the one-third power. Further integrations telescope to the displayed bound. Taking logs gives \(\sum_v(1-a_v)\le(24/7)(3h\log 2+\log(1/\rho))\).

Choose the most likely complete symbol \(b_j\) at each clause, permitting nonsingleton modes. If \(p\) is the probability of a 1 at one occurrence of \(v\), agreement on its entire star has probability at most \(\max(p,1-p)\). The other two bits lie in independent clauses and their all-zero and all-one events are disjoint. At a clause the word of bitwise majorities has mismatch probability at most the sum of its three minority probabilities, by the union bound. Its mode \(b_j\) can only improve that probability. Consequently

\[
 M=\sum_j(1-q_j(b_j))\le3\sum_v(1-a_v).
\]

Let \(D\) count clauses at which \(Y_j\ne b_j\). The exact exponential moment is \(G=\mathbb E\,2^D=\prod_j(2-q_j(b_j))\le e^M\). For \(t=\lfloor\log_2(G/\rho)\rfloor\), the bound \(\Pr(D>t)\le G/2^{t+1}<\rho\) ensures that at least one repairable draw lies within \(t\) clauses of \(b\). Some verified word therefore lies in the ball of radius \(t+h\) around the **computed** mode vector. This also holds with bitwise-majority clause baselines using their own \(G\).

Let \(\ell=\lceil\log_2(1/\rho)\rceil\). Search to radius

\[
 H=\min\left\{m,\ h+\lfloor\log_2(G/\rho)\rfloor,\
                         \left\lfloor(223h+79\ell)/7\right\rfloor\right\}.
\]

The third bound follows by substituting the two preceding moment estimates. It also caps work on inputs where the success promise fails. For a nonsingleton clause, branch on replacing it by each singleton. Otherwise take a variable with inconsistent copies and branch on changing one of its three incident clauses to a singleton. Lock a changed clause on that branch. If the current locked entries agree with a particular verified word in the ball, a violated local condition contains an unlocked entry in which the two words differ. One branch moves this entry to its correct value. Thus at most \(H\) changes suffice on a successful branch. A node with no violation gives the original assignment directly. At most nine children per node prove the stated running time. The all-zero probability of exact success can coexist with certain success after edits, as the point-mass tests demonstrate. [Deterministic capped searches](../experiments/recovering_cubic_sat_words_from_independent_clause_tables.py)

## Coherent sums and the cost of the representation

Suppose the normalized raw state is explicitly represented as \(\Psi=\sum_{t=1}^K c_t\bigotimes_j\psi_{tj}\) with normalized local vectors. Give the algorithm the tables \(|\psi_{tj}|^2\) and an upper bound \(W\ge\sum_t|c_t|\). If \(\Psi\) has mass at least \(\rho\) on the event of being within \(h\) edits of a verified word, some summand's product law has event mass at least \(\rho/W^2\). Apply the triangle inequality after the orthogonal projection onto that event. Running the deterministic search on each component with this smaller floor recovers a word. Polynomial \(K,W,1/\rho\) and logarithmically many edits suffice. Local table approximations changing the summed clause total-variation errors by at most half the promised component floor preserve half that floor by product coupling.

There is an exact obstruction to inferring a small \(W\) just from a small preparation circuit. On the subspace spanned by the verified words \(|Rx\rangle\), the injective tensor norm of \(\sum_x c_x|Rx\rangle\) across clause registers equals \(\max_x|c_x|\), and its projective tensor norm equals \(\sum_x|c_x|\). For every unit product vector, \(\sum_x |\prod_j\psi_j(x_j)|\le1\) by the preceding cover inequality and \(w^{1/2}\le w^{1/3}\) on \([0,1]\). A single computational word attains the injective bound. For the projective lower bound, pair against the vector with coefficient \(c_x/|c_x|\) on each nonzero entry and use its injective norm one. The computational expansion attains that lower bound.

For a connected plane cubic control, take \(r\) six-clause prisms. In each distinguish variable 0 before applying offsets. At each consecutive join exchange two incidences, one of this variable on either side, using different old occurrences for the left and right joins at an internal cell. This is the planar two-edge sum across chosen edges of the cubic bipartite incidence graphs. The received formulas are positive, cubic and connected. In any satisfied endpoint cell the sum of its six clause totals differs from three times its own true-variable count by the difference of the two neighboring interface bits. That difference must be zero modulo three and is in \(\{-1,0,1\}\). In an internal cell the corresponding discrepancy is the sum of the two neighboring bits minus twice its own, in \([-2,2]\). Hence all interface bits agree. Conversely uniform interfaces restore each of the original clauses. When that bit is one each cell has one local solution. When it is zero each cell independently has two. Thus \(S=2^r+1\).

The uniform superposition on the \(2^r\) interface-zero words needs projective norm \(2^{r/2}\). It has an exact constant-depth preparation on this connected family. The two local words differ on twelve occurrence bits in each cell. Prepare one Hadamard control on an output bit per cell, copy it to the other eleven differing bits, and add the fixed first word. Different cells' changed sites are disjoint and each cell has constant size. This exposes the cost of a low-norm *product representation* in the stated reduction.

## What would decide the complete source

A polynomial-time procedure supplying the displayed tables and a known inverse-polynomial floor on every YES, at \(h=O(\log m)\), suffices for a deterministic polynomial-time decision of the NP-complete planar source. Conversely, if \(P=NP\), standard witness self-reduction supplies point masses on a solution. Even within diagonal wire gauges one may give the correct place weight \(u\ge4m\) and the other two weight 1, with \(u\) a fourth power of a power of two. On a YES input this guarantees mass at least \((1+2/u)^{-m}>1/2\). A bounded-error quantum algorithm producing suitable tables with constant success would give a BQP decider after the deterministic extraction and original verification. Under the external premise \(P=BQP\) this would imply \(P=NP\). A general table producer remains open.

The checker compares 30,890 full raw outcomes, 320 neighborhood budgets, 400 exact cube-root inequalities and 144 coherent event bounds. It verifies the connected solution count by enumerating 266,304 underlying assignments, and exercises certain repairs from five zero-exact-mass laws. Three recovered assignments, including one on the joined 912-vertex graph, give zero loss across 16,120,559,568 numbered native rows. [Independent exact controls and original printers](../experiments/check_recovering_cubic_sat_words_from_independent_clause_tables.py)
