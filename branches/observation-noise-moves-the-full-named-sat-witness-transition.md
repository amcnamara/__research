# Observation noise moves the full named SAT witness transition

With independent sign flips of rate \(q=1/1025\), the polynomial-time affine sampler on the genuine retained SAT equations gives the full named Gibbs law through grid cell **2775**, with exponentially small total-variation error. The same construction prepares its positive square-root amplitudes in quantum polynomial time. This adds 109 cells to the all-sign guarantee. Every retained equation is present and the algorithm reads its received sign. The noise locations, honest word and socket-type names are private to the proof. [Implemented draw and row reader](../experiments/hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction.py) · [Original all-sign sampler](one-affine-solve-prepares-the-genuine-hot-sat-state.md)

The original verifier has its **noisy** transition between cells **2777 and 2778**. On typical good YES, native passage at 2777 or any warmer grid point has exponentially small probability even after whole-fiber repair. At 2778 and every colder supplied point, a true draw gives a passing native word except with probability \(\exp[-2\cdot10^{-8}m]\) for sufficiently large inputs. The clean transition is 2666/2667 on the same received scopes. The fixed-slice calculation reaches 2775 for any target fixed before the noise. Exposing the surviving signed sockets extends the actual algorithm through 2777 for the original folded signs. Efficient sampling in the native passing region remains open. [Final two genuine cells](surviving-signed-sockets-at-the-last-noisy-sat-cell.md) · [Clean transition and fiber geometry](the-native-witness-changes-at-two-adjacent-retained-sat-temperatures.md) · [Previous noisy endpoint](one-cold-included-row-after-the-hot-bulk-of-the-genuine-sat-restriction.md)

Use \(P=n_0L=59522N\) full stars, \(D=3571320\) signed sockets at each of the \(N\) exterior sites, and \(n_0\le L^{1/4}\). Select \(M=\lceil1.04N\rceil\) full stars offline and prune every row incident to a selected degree above 128. Write \(A\) for the \(m\) survivors. Extend the independent flips to the raw selection. After removing a common site gauge the clean target is constant across copies of each base star. For the sampling theorem even an arbitrary pre-noise target \(h^0\) is allowed. The noisy signing is \(h=h^0+e\), the received loss is \(|Ax+h|\), and \(w_j\) is the original zero-indexed grid weight. Set \(t=(1-w)/(1+w)\). All success assertions concern a typical joint draw of the original matching, selection and flips, intersected with the original successful lift and generalization events. The sampler and its running time are defined on every received input.

## What an affine draw needs from its hard equations

For \(K\) a Bernoulli-\(t\) selection of retained row indices put \(\nu(K)=|K|-\operatorname{rank} A_K\) and \(W_h(K)=2^{\nu(K)}{\bf1}\{A_Kx=h_K\text{ is soluble}\}\). The true subset law has density \(W_h/S_h(t)\) relative to this product selection, with
\[
 S_h(t)=\mathbb E_K W_h(K)=1+\sum_{b\ne0:\ A^\top b=0}(-1)^{b\cdot h}t^{|b|}.
\]
Given \(K\), the true word is a uniform solution. Given the true word, each correct row enters independently with probability \(1-w\). The bounded-time algorithm takes the product selection, solves its equations by elimination, and uses a fair named fallback on inconsistency. Put \(\delta_t=\Pr_K[\nu(K)>0]\) and \(B_h(t)=\mathbb E_K[W_h(K){\bf1}_{\nu(K)>0}]\). The two subset laws are proportional on the independent event, with identical conditional law there. Their TV is at most \(\delta_t+B_h(t)/(1-\delta_t)\), since \(S_h(t)=1-\delta_t+B_h(t)\). The kernel giving the word is the same. Preparing the positive joint amplitudes and erasing the subset with the known \(K\mid x\) Bernoulli rotations costs polynomial time and takes at most a square root of this error in trace distance. The exceptional fallback can be flagged coherently. This uses the earlier reversible implementation. [Conditionals, finite precision and coherent comparison](one-affine-solve-prepares-the-genuine-hot-sat-state.md#a-bounded-time-draw-and-a-reversible-preparation)

On typical genuine scopes, \(\delta_t\le\exp[-\Omega_D(L)]\) through **2903**, uniformly over signs. To see it, first select raw indices with an additional independent probability \(t_1=0.96152>t_{2903}\). In each original base star there are between \(c_-(60/D)L\) and \(c_+(60/D)L\) raw rows for \(c_-=1.039999\), \(c_+=1.04+10^{-11}\), except with probability \(\exp[-\Omega_D(L)]\). The thicker random subset has at most \(0.99999(60/D)L\) per star with the same confidence, since \(t_1 c_+<0.99999\). Condition on these counts and positions before matching.

The signed-pool site sum with activity one is exactly \(2^\nu\). The mode-conditioning and Hölder calculation from the hot proof bounds its raw expectation by \(\exp[o(L)]\) times the exponential of \(N\) times the supremum of
\[
 H(z)-\log2+0.99999\log[1+(1-2z)^{60}],\qquad 0\le z\le1/2 .
\]
Here \(H\) denotes natural binary entropy. This supremum is zero. At \(z\ge0.01\) the entropy deficit is at least \((1-2z)^2/2\). Below \(0.01\) the derivative of the last term is below \(-17\), and the endpoint deficit exceeds \(e^{-17}\). Thus the raw log kernel count exceeds any fixed \(\eta L>0\) with exponentially small probability. Each of the \(o(L)\) repaired row masks changes rank by at most one, and pruning cannot increase row nullity. On the genuine expansion event each nonempty dependency has size above \(b=\Theta_D(L)\). Thin the thicker subset again, retaining with probability \(t/t_1\). Its chance to keep any dependency is at most \(\exp[2\eta L](t_{2903}/t_1)^b\) on the small-nullity event. Take \(\eta\) sufficiently small. Markov passes the joint bound to the conditional probability on typical fixed geometries. The argument uses the small-nullity event rather than an unconditional exponential moment over unbounded type counts. [Signed-pool calculation](one-cold-included-row-after-the-hot-bulk-of-the-genuine-sat-restriction.md#the-signed-matching-and-the-unsigned-partition)

Already, averaging over the independent sign noise gives \(\mathbb E_e S_{h^0+e}(t)\le S_0((1-2q)t)\). The latter is \(1+\exp[-\Omega_D(L)]\) through 2694 by the all-sign estimate at \(T=0.94738\). Since \(B_h\) is nonnegative, this suffices for typical *normalized* sampling. To reach 2775 we retain the observed number of noisy rows in each base star.

## Counting even socket occupancies

Let \(M_i\) be the raw count in base star \(i\). Fix an indexed subset containing \(j_i=M_ix_i\) of its rows. For each base site type \(v\), let \(n=n_v\) be its number of named clones, \(a=D/2\) the number of sockets of each sign on each clone, and \(T_\pm\) the two selected occurrence counts. The matching sends these positions to uniform \(T_\pm\)-subsets of the respective \(na\) sockets. Set \(p_\pm=T_\pm/(na)\), \(\lambda=(T_++T_-)/n\). If we prescribe the parity at every clone, the probability that all prescriptions hold is bounded by a polynomial in \(P\) times \(\exp[nG(\lambda)]\), where \(G(0)=0\) and
\[
 G(\lambda)=\lambda\log\lambda-\lambda+\log\cosh z-\lambda\log z,\qquad
                                  z\tanh z=\lambda .
\]

To prove this, start from independent selection in the two pools at rates \(p_\pm\) and condition on their totals, both binomial modes. Tilt both selection odds by a common multiplier \(y\ge1\). On these exact totals the likelihood cost, apart from the inverse mode probabilities, is at most \(\exp[n\lambda(y-1-\log y)]\), using \(\log(1+(y-1)p)\le(y-1)p\). When \(yp/(1-p)<1\) the parity mean of one tilted socket is \((1-p-yp)/(1-p+yp)\le e^{-2yp}\). The even probability for a clone is at most \((1+e^{-2y\lambda})/2\), and this also bounds its odd probability. The clones are independent under the tilted product law. Set \(y=z/\lambda\). Here \(\lambda\le60c_+\), \(z<\lambda+1\), and \(yp_\pm/(1-p_\pm)\le z/(a-\lambda)<1\). Substitution gives \(G\), also the infimum of the displayed expression defining \(G\) over \(z>0\) before imposing \(z\tanh z=\lambda\). In particular \(G'(\lambda)=\log\tanh z\) is increasing, so \(G\) is convex. Two convenient upper bounds are
\[
 G(\lambda)\le\log[(1+e^{-2\lambda})/2],\qquad
 G(\lambda)\le \tfrac12\lambda(\log\lambda-1).
\]
These follow from \(y=1\) and from \(\log\cosh\sqrt\lambda\le\lambda/2\), respectively.

For type \(v\), put \(B_v=\sum_{i\ni v}M_i\) and \(s_v=B_v/(60n_v)\in[c_-,c_+]\). Convexity bounds its log price \(n_vG(\sum_{i\ni v}M_ix_i/n_v)\) by the sum with individual \(G(60s_vx_i)\) and weights \(n_vM_i/B_v\). Since \(G(0)=0\), \(G(60s x)/s\) is increasing in \(s>0\). Summing over the 60 distinct types per star gives the upper log price \(\sum_i M_iG(60c_+x_i)/c_+\).

This calculation also counts dependencies of the repaired, pruned input. A set closed there had raw boundary in a Hamming ball of radius at most 120 times the switch cap. That cap is \(O_D(L^{15/16})\); the logarithm of the ball size is \(o(L)\). The preceding probability bound works for each prescribed boundary. Pruning only removes allowed row subsets when we upper bound absolute coefficients. The product of mode costs over types and the number of group-count profiles add \(\exp[O(n_0\log(P+1))]=\exp[o(L)]\).

## The signed coefficient on each noise slice

Condition on \(d_i\) flips among the \(M_i\) raw addresses of star \(i\). All \(|d_i/M_i-q|\le10^{-11}\) with probability \(1-o(1)\). These constraints concern independent noise, including the extension to pruned positions. For a group of size \(M_i=n\) with \(d\) flips the expected parity character of a fixed \(j\)-subset is
\[
 \kappa(j)=\binom nd^{-1}\sum_k(-1)^k\binom jk\binom{n-j}{d-k}.
\]
Character orthogonality gives \(\sum_j\binom nj\kappa(j)^2=2^n/\binom nd\). Hence, with \(\eta=10^{-11}\), its absolute value is at most a polynomial in \(n\) times
\[
 \exp\!\left[n\min\{0,(\log2-H(j/n)-H(q-\eta))/2\}\right].
\]
The independent-slice character is the product of these coefficients. Take \(t_2=t_{2775}+10^{-6}\). After counting indexed row sets at each \(x_i\), the exponential cost per row in a group of density \(x\) is bounded by
\[
 H(x)+x\log t_2+\min\{0,(\log2-H(x)-H(q-\eta))/2\}
                       +G(60c_+x)/c_+ .                           \tag{1}
\]
This quantity is nonpositive throughout \([0,1]\). For \(0<x\le0.001\), the small-\(\lambda\) bound gives at most \(x[29\log x+30\log(60c_+)-29]<-100x\). Split the next interval at \(0.01,0.1,0.2\). On each piece the maximum endpoint entropy plus the even-occupancy bound at its left endpoint is negative. For \(x\ge0.2\), optimize \(H(x)/2+x\log t_2\) over the whole interval \([0,1]\). The upper bound becomes
\[
 \tfrac12[\log(1+t_2^2)+\log2-H(q-\eta)]-(\log2)/c_+ +e^{-24}<-0.000011 .
\]
The optimized dense expression is already positive at 2776, even at exact \(q,c=1.04\).

It follows that the expected unsigned sum of \(t_2^{|b|}\prod_i|\kappa_i(j_i)|\) over all retained dependencies, including zero, is \(\exp[o(L)]\). In taking the matching expectation one may use the upper envelope in (1) simultaneously for all allowed counts \(d_i\). With exponentially small exceptional probability this sum costs at most \(\exp(\eta' L)\) for any fixed \(\eta'>0\). The distance \(b=\Theta_D(L)\) and the gap between \(t_{2775}\) and \(t_2\) make its *nonzero* part at the actual grid activity \(\exp[-\Omega_D(L)]\).

Condition on such a geometry and on the noise counts. Now \(\mathbb E_e B_{h^0+e}(t)\) is \(\delta_t\) plus the nonzero signed character sum with these slice coefficients. The absolute estimate and Markov imply exponentially small \(B_h(t)\) for typical received noise, completing the named sampler and pure-state proof. This statement holds simultaneously on the finite grid. On the extended compact activity interval it also holds between grid points. Use a mesh of width \(1/m\), since each product-subset probability changes by at most a constant factor between adjacent mesh points. The same argument permits any fixed polynomial list of row deletions chosen independently of the flips. A true addressed miss probability is \(1-\Pr_{\rm true}(i\in K)/(1-w)\), within exponential error of \(w/(1+w)\). The original all-sign result covers the endpoint \(w=1\).

## On which of these words does the original verifier pass?

Write \(\mu=2.8171202669\ldots\) for the mean optimized star loss under fair sites. Consider first \(2667\le j\le2777\). For a fixed named word, let \(y_v\) be the absolute bit bias within type \(v\), and \(\bar y=\sum_v n_v y_v/N\). Use the independent placement of its site bits within each signed pool at the cloud density, then condition on the actual totals at the usual \(\exp[o(L)]\) cost. On a selected base row the product of the 60 biases, with the clean sign, gives the signed parity mean \(a\). Normalize the raw weight of a row to \(1+t(-1)^{\rm miss}\). Replacing the empirical flip fraction by \(q\) in this group's expected log product costs at most \(\eta M_i\log256\), after fixing the flip positions. The resulting normalized factor per row is \(f(a)=(1+ta)^{1-q}(1-ta)^q\).

For both this calculation and the colder tilt below we use a concave factor \(f(a)=(1+A_1a)^{1-q}(1-B_1a)^q\) with \(f(0)=1\), \(f'(0)<1\) and \(2f'(1)>1\). It is increasing, and \(2u f'(u)\ge u f'(0)\ge f(u)-1\) on \(0<u\le1\). Therefore \(f(a)\le1+\tau\sqrt{|a|}\), \(\tau=f(1)-1\). Hölder over the sixty incidences yields the per-site upper exponent
\[
             H((1-y)/2)-\log2+c_+\log(1+\tau y^{30}).           \tag{2}
\]
In the warm interval \(0.939<\tau<1\), and \(c_+\log(1+\tau)-\log2<-2.235\cdot10^{-5}\), worst at 2777. For \(y\le0.1\), (2) is at most \(-0.49y^2\), and for \(0.1\le y\le0.97\) at most \(-0.05y^2\). When \(z=(1-y)/2\le0.003\), the derivative of the log term with respect to \(z\) is below \(-24\). For \(0.003\le z\le0.015\), \(H(0.015)+c_+\log[(1+\tau0.994^{30})/(1+\tau)]<0\). Together these give (2) at most \(-2.1\cdot10^{-5}y+2.3\cdot10^{-10}\) everywhere. For \(\bar y\ge10^{-4}\), the loss in exponent exceeds \(1.86\cdot10^{-9}N\). Empirical flip fractions, repairs and pruning increase the normalized raw weight by at most \(\exp[(8.62\cdot10^{-10}+o(1))N]\), using the pruning fraction \(2.5\cdot10^{-10}\) and cost \(1/(1-t)\) per deleted row.

For \(\bar y<10^{-4}\), price the verifier on the **unselected** full rows before conditioning the pools. These rows and the selected factors use independent positions for the fixed word. A coupling to fair bits costs at most half the sum of the sixty absolute biases in expected optimized loss, since a single bit moves the loss by at most one. The unselected mean sum is at least \(\mu(P-M)-DN\bar y/2> (2.8135+0.00054)P\). This remains true after any fixed translation constant on each type. To reach the strict verifier after \(N/60000\) further site edits requires a pre-edit sum at most \(2.8135P+o(P)\), also accounting for the separated repairs. Independent unselected losses are in \([0,15]\). Their Hoeffding cost exceeds \(10^{-4}N\) in log magnitude for large inputs. This absorbs the shell, conditioning and pruning allowances. Summing word shells, taking Markov on the restricted normalized numerator, and using \(S_h(t)\ge1-\delta_t\) shows native passage has probability \(\exp[-\Omega_D(N)]\) here. The comparison applies to the \(2^{O(n_0)}\) coherent translations simultaneously. Every retained preimage within \(10^{-8}m\) changed parities lies within \(10^{-5}N\) bits of such a translation on the typical geometry. Even after another \(N/200000\) site edits and arbitrary pivot and private completion the stated bound holds. Warmer indices through 2666 inherit the all-sign exponential obstruction. [Distance to coherent words and exact native lift](the-native-witness-changes-at-two-adjacent-retained-sat-temperatures.md#the-entire-retained-fiber-and-a-change-of-its-parities)

For \(2778\le j\le4095\) use \(s=1.00025\). Multiply each true received weight by \(s\) whenever the **clean** row fails. The independent-placement mean on a group is \(b_0 f(a)\), with
\[
 b_0=((1+sw)/2)^{1-q}((s+w)/2)^q,\quad
 A_1=(1-sw)/(1+sw),\quad B_1=(s-w)/(s+w),\quad b_0 f(1)=w^q.
\]
The warm calculation is the case \(s=1\) with the row normalization restored. Throughout both intervals \(f(1)>1.939\), and \(2f'(1)=f(1)[1-(1-q)sw-qs/w]>1\), using \(w\ge1/256\). The clean aligned mass ratio \(f(1)=w^q/b_0\) decreases with \(w\) here, since \(q/w\le256q<(1-q)s/(1+sw)\). At the warm edge of the cold interval already \(c_+\log f(1)-\log2>2.12\cdot10^{-6}\). The same bounds for (2) consequently place its supremum below \(c_+\log f(1)-\log2+5\cdot10^{-11}\). Also \(f(1)<2\).

Let \(Z_s=2^{-N}\sum_x w^{|Ax+h|}s^{|Ax+h^0|}\). The shell bound, the identity \(b_0 f(1)=w^q\), and \(c_+N-M\le10^{-11}M\) bound its log by \(-N\log2+Mq\log w\), plus the shell and count allowances, \(\eta M\log(256s)\) for the group noise, \(o(M)\) for repairs and \((M-m)\log256\) for pruning. On good YES the honest full clean miss fraction is at most \(30\cdot2^{-50}\). Sample concentration and the typical noise count give its received loss at most \((q+5\eta)m\), including the change of denominator in pruning. Its single atom lower bounds \(Z_h(w)\). The resulting upper log ratio per retained row is
\[
 m^{-1}\log(Z_s/Z_h(w))\le
 \frac{5\cdot10^{-11}+\eta[\log2+\log(256s)]+2.5\cdot10^{-10}\log256}
 {1-2.5\cdot10^{-10}}+5\eta\log256+o(1).
\]
Subtract the right side from \((\log s)/10000\) to get more than \(2.32\cdot10^{-8}-o(1)\). Exponential Markov and the parent generalization theorem give the claimed native passage. The two adjacent true noisy states across the boundary have exponentially small overlap by measurement of the passing event. At cell 2778 a uniform noisy native draw on typical good YES would suffice for SAT decision by backtracing and checking the complete original word. A uniform addressed reader at this temperature also suffices at the published noisy absolute tolerance \(0.0007\), since the observed YES mean is below \(q+0.000101\) and the good NO minimum exceeds \(0.00285\). Such an acquisition algorithm would put SAT in BQP in the quantum case and give \(P=NP\) under the external premise \(P=\mathrm{BQP}\). The reader proved here covers the warmer cells. [Generalization and decision margins](one-cold-included-row-after-the-hot-bulk-of-the-genuine-sat-restriction.md#a-cold-draw-survives-observation-noise)

## Exact and finite controls

The checker verifies the scalar margins by rational log enclosures, all 2,469 slice coefficients through size 18 against Parseval, 1,024 direct averages of dependent hard sets, and 1,232 tilted signed occupancy bounds. A numerical control checks convexity at 2,049 occupancy prices. With one damaged retained sign on the renamed 61-site control, the full algorithm gave losses 57 and 74 on 38,760 bare clauses at cells 2667 and 2775, and 25 and 33 on 51,000 decorated clauses. Independent exact conditional draws at 2777 and 2778 gave 49/53 and 64/56 on the respective printers. These finite controls have short dependencies. The asymptotic passage distinction uses the genuine folded matching. [Noisy site sampler controls](../experiments/check_where_observation_noise_moves_the_named_sat_transition.py)
