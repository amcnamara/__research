# Exponential mean time to a native pass from microscopic zero

Start the actual uniform microscopic heat bath from zero on every Boolean and ternary site of the connected positive consecutive-triple cycle. Let \(\sigma\) be the first time its raw word fails fewer than \(\gamma n/2\) original clauses. For every fixed \(0<\gamma\le1/8\), every original admissible strength \(a,J,K\), and every legal clause order, selector placement and physical ring order,
\[
 \Pr_0\!\left(\sigma> e^{a n/12000}\text{ sweeps}\right)\ge e^{-104n},
 \qquad
 \mathbb E_0\sigma\ge e^{(a/12000-104)n}
\]
for all sufficiently large \(n\). Here time is continuous with one rate-one clock per site. The mean in ordinary single-site updates is exactly \(S\) times the continuous mean, for \(S\) microscopic sites. The upper bound for exact satisfaction gives \(\mathbb E_0\sigma=e^{\Theta(n)}\) in both units. At the smallest strength covered, \(a/12000-104>8\). At \(\gamma=1/3500\) it exceeds 5800. The lower bound comes from an exponentially rare early history. It leaves the probability of passing within polynomial time on a typical cold run open. [Original strengths and physical graph](interior-selector-marginal.md) · [Exact-witness upper bound](exact-witness-times-in-the-joint-scan.md) · [Finite-time native exclusion](recent-selector-writes-before-a-cold-cycle-pass.md)

## A stationary comparison for a crossing

Let \(A_0\) be the event that **all Boolean sites** are zero, with the ternary colors free. A passing raw word has Hamming weight greater than \(n/4\), since a one can satisfy at most three clauses. A single-site path from \(A_0\) must therefore visit \(E=\{|x|=\lfloor n/4\rfloor\}\). Write \(s=-\log\lambda=a\log(5120/5118)>a/2560\). The two homogeneous-sector estimates give
\[
                   \pi(E)/\pi(A_0)\le \exp[-(a/10240-4)n].
\]
Indeed the all-Boolean-zero assignment contributes at least \(b_-^M\) in reduced units. On \(E\), \(k=\lfloor n/4\rfloor\) and the native loss is at least \(n-3k\ge n/4\). With \(v=1.01(1+\zeta)\), \(N\le3n\), the passive contribution divided by \(b_-^M\) is at most \([2v^3(1+\lambda)^4]^n e^s e^{-sn/4}\). The active contribution is at most \([16v^3(1+\lambda)2^{1/4}]^n e^{-sn/4}\). Both bracketed factors are below \(e^{7/2}\) at \(\zeta\le1/6400\), \(\lambda\le2^{-96}\). The remaining factor \(1+e^s\) fits in \(e^{n/2}\) for large \(n\) at each fixed strength. [Clamped physical word and shell comparison](passive-start-raw-word-chains.md)

In stationarity the expected entrance rate into \(E\) equals its departure rate, which is at most \(n\pi(E)\) because only raw rings change membership. The honest chain started at \(\pi(\cdot\mid A_0)\) is dominated on paths by the stationary chain divided by \(\pi(A_0)\) and starts outside \(E\). Thus at \(T=\exp(a n/12000)\), its chance of visiting \(E\) by \(T\) is at most \(nT\pi(E)/\pi(A_0)\le e^{-a n/100000}\). The compiler gives \(a>169000/\gamma\ge1352000\), and \(a(1/10240-1/12000-1/100000)>5\).

## Coupling the colors while the Boolean word changes

In the actual cold process require silence of all Boolean clocks through time 17. There are \(2n+2N\) such sites. Since \(N=\lceil\sqrt{2n}\rceil^2\le2.01n\) eventually, this event costs at most \(103n\) in negative log probability. During the hold all native clauses stay false. The conditional first color configuration evolves with the Boolean word fixed at zero.

Couple this color layer \(X\) to a second one \(Y\) started at the conditional thermal law given the all-zero Boolean word. Use the same Boolean word for both layers at all times, even after the hold. At each ternary ring use a common independent field draw with probability \(\theta=(341/342)^2\). Otherwise use a common quantile of the two residual laws. All unary fields are shared, and each trit has two incident edge weights in \([341,342]\), so the field component is available in both layers. With equal neighbors the two conditional laws coincide. If \(d_i(t)\) is the probability of disagreement at site \(i\), its upper derivative is at most
\[
             -d_i+(1-\theta)(d_{i-1}+d_{i+1}).
\]
It follows that \(d_i(t)\le e^{-ct}\) with \(c=49/50<1-2(1-\theta)\), measured from the original time zero. This inequality remains valid when either layer supplies the shared Boolean writes based on its current colors. The shadow layer has marginal \(\pi(\cdot\mid A_0)\) on release at time 17. [Field components and the microscopic ternary contraction](native-loss-through-refreshed-zero-triples.md)

Consider three laws on the clock records, shared Boolean word and two color layers after release. All start with the joint law just constructed. Under \(P\), use the honest Boolean conditional from \(Y\). Its second layer and Boolean path have the stationary comparison initializer above. Under \(R\), use the honest conditional from \(X\). Its first layer and Boolean path have exactly the actual law after the early silence. The comparison law \(Q\) uses the first layer as well. For \(J\ge64\) only, it writes zero at every selector ring during the first \(b=\lceil2\log(1+J)\rceil\) units after release. For \(J<64\) put \(b=0\). Raw bits, gates and rewards evolve throughout this extra interval. The two-color transition at every ternary ring is the same function of the augmented state under all three laws.

On a fixed horizon, relative entropy between two of these records equals the sum over the Boolean clocks of the time integrals of their expected conditional Bernoulli relative entropies under the numerator law. Indeed the marked ring times have the same law, and the conditional likelihood ratios multiply only at Boolean rings. The expected sum over rings integrates against the rate-one intensities. Here the records retain physical outcomes and clock identities, with the auxiliary random numbers implementing the probabilities integrated out.

If two write-one probabilities have log odds \(u,v\), their Bernoulli relative entropy is at most \(|u-v|\) by the derivative of \(\log(1+e^u)\). For a shared Boolean state, changing the colors of a private pair changes its log-odds contribution by at most \(2\ell\), where \(\ell=\log(342/341)<1/341\). Each of its endpoints disagrees with probability at most \(e^{-ct}\). These facts control the entire future Boolean path using only pairs read at a Boolean ring, independently of the lengths of intervening spacers.

Per raw bit there are at most \(13a\) relevant pairs, per gate at most \(5a\), and per reward \(a\). Altogether these cost at most \(21an\) pair incidences. Each of the at most \(3n\) selectors reads at most \((16J+6)a\) pairs, including the probe. Integrating to infinity bounds the part of \(D(Q\Vert P)\) from the clocks where \(Q\) uses ordinary first-layer conditionals by
\[
       \frac{4\ell}{c}a n e^{-17c}
                \big[21+(48J+18)e^{-cb}\big]< a n/450000 .
\]
The bracket is at most 3063 for \(J\le63\). For larger \(J\), \(e^{-cb}\le(1+J)^{-1.96}\) gives a bracket below 87. This avoids paying an entropy cost proportional to an unrestricted \(J\).

## The cost of holding only selectors longer

While \(Q\) forces a selector write of zero, the relative entropy paid at that ring against either honest conditional is \(-\log\Pr(0)\). All other selector labels are then zero. Each vertex has at least four nonloop equality incidences, counting multiplicities. In each of the two coordinate directions the two consecutive shear shifts cannot both vanish; each nonzero shift supplies an incoming and an outgoing incidence. A flip to one therefore creates at least four violated equality bundles, each of size \(aJ\).

For a private work pair put \(H={\bf1}_{u=0,v\ne0}-{\bf1}_{u=v\ne0}\). Its false-to-true weight ratio is \((342/341)^H\). At any \(t\ge17\), both endpoints have refreshed with last field-component marks with probability \((1-e^{-t})^2\theta^2\), independently across copies. On this event the conditional reference mean of \(H\) is \(-2/15\). Else use the upper value one. This exogenous upper envelope works for either starting color word and both coupled layers simultaneously. Its mean is below \(-1/10\) already using \(t=8\). The sum for an equality bundle thus exceeds \(-aJ/20\) with probability at most \(e^{-aJ/800}\). This application at an independent selector clock holds throughout the prescribed hold and subsequent selector clamp, including after the raw bits and gates have moved.

Outside at most sixteen such envelope exceptions, the log odds of one are at most \(\ell[-4aJ/20+5a+1]\le-\ell aJ/10\). The maximum adverse contribution from work and probe was bounded without a condition on their colors. On the exception, \(-\log\Pr(0)\le17aJ\) even at the worst endpoints. Since \(\ell\ge1/342\), the expected per-ring cost is at most
\[
             e^{-aJ/3420}+272aJ e^{-aJ/800}.
\]
There are at most \(3n\) selector clocks and \(b\le3J\). The integrated clamping cost is less than \(n/1000\), uniformly in \(J\ge64\) and \(a\ge1352000\). For example replace each \(e^{-x}\) by \(24/x^4\). Both resulting bounds decrease in \(a,J\) and their sum after multiplication by \(9J\) is below \(2.38\cdot10^{-6}\) at the two lower endpoints. Hence on the full time interval of length \(T\) after release,
\[
                 D(Q\Vert P)<a n/400000,\qquad D(Q\Vert R)<n/1000 .
\]

For any event \(H\), data processing to its indicator gives \(D(U\Vert V)\ge U(H)\log(1/V(H))-\log2\). Apply this first to visiting \(E\) under \(Q,P\). The stationary crossing estimate gives \(Q(\text{avoid } E)>2/3\) for large \(n\). Apply the same inequality to avoiding \(E\) under \(Q,R\). It gives \(R(\text{avoid }E)\ge\exp[-(3/2)(n/1000+\log2)]\ge e^{-n}\). Including the first seventeen sweeps proves the advertised tail. The passage-time mean lower bound follows by multiplying that tail by \(T\). For the upper bound, from any state a specified minimum raw cover can be set to one by its own updates in \(\exp[O(n)]\) mean time. The independent exponential holding times of the homogeneous honest chain give the exact conversion of means to discrete updates.

The checker verifies the entropy and shell constants by rational bounds, checks all 19,018 selector degrees through side 38 and 2,390 native shell words, and replays three full microscopic pin rings with different connector twists. For 378 coupled ternary update tables it checks both marginals. The free and forced Boolean path laws on those rings reproduce the direct microscopic projections and the entropy bound on 24 projected histories. [Reproducer](../experiments/check_cold_native_passage_time.py)

    python3 -B experiments/check_cold_native_passage_time.py
