# Fair local words on growing exterior balls of the signed SAT lift

**December 10, 2026.** Let \(P\) count the received thirty-row pivot stars on a successful nonfallback signed lift, at the registered exterior degree \(D=3{,}571{,}320\). Write \(g\) for a length through which the compiler removed every cycle of the pivot–exterior incidence graph. Give each exterior site an independent random seed of arbitrary law. Its output spin can be any fair function of the seeds within radius \(r\) in the graph of exterior pairs. If \(4r+2\le g\), either exterior orientation, even after separately optimizing every pivot, has expected loss at least **\(2.8140819180P\)**. The verifier requires strictly less than \(2.8125P\). The probability that either orientation passes is at most \(2\exp[-\Omega(P^{31/32})]\) throughout the compiler-certified range. The functions, their laws and their neighborhoods may be chosen using all received signs and names.

This includes a growing family of actual YES prints. The registered compiler accepts connected layouts with the stated cycle exclusion with positive probability on growing YES sources. The honest assignment repeats a satisfying base assignment through every same-type signed socket switch and component join. Its active exterior literals are opposite on every row. The stronger local obstruction here extends the earlier radius-one test to unbounded radii. A shared remote spin can randomize the honest exterior and its complement while keeping both perfectly satisfying. Computing that exterior from arbitrary input clauses remains the constructive problem. [Registered signed compiler and YES transfer](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md) · [Earlier radius-one test and fallback](fair-radius-one-exterior-rules-on-the-registered-sat-rows.md) · [Original physical completion](lean-pointwise-loss-for-both-five-row-printers.md)

## Native geometry

Use \(H\) for the bipartite graph joining a pivot to its sixty exterior sites. Use \(G\) for the graph joining the two exterior names in each row. Each pivot contributes a matching in \(G\), and \(|V(G)|=N=60P/D\). A nonbacktracking walk in \(G\) lifts to a nonbacktracking walk of twice the length in \(H\). Consecutive edges cannot use the same pivot. Consequently every radius-\(r\) ball in \(G\) induces a tree when \(H\) has no cycle of length at most \(4r+2\).

At a pivot \(p\), take the union of the two endpoint balls of one row. Any seed there is reached from \(p\) by a walk of length at most \(2r+1\) in \(H\). Its first incidence is to one of that row's endpoints. If the first exterior edge traverses \(p\), remove the initial backtrack and start at the other endpoint of the same row. The remaining walk is nonbacktracking. A repeated vertex or two distinct routes to the same seed would give a cycle of length at most \(4r+2\). Distinct rows consequently have disjoint seed sets. These facts can also be checked directly on a received graph with shorter incidence girth. They play different roles in the proof.

The constant in the girth hypothesis has a real boundary. Take two different rows at \(p\) and join one endpoint of each by a four-edge exterior path through four other distinct pivots. Complete every star with private exterior pairs. The incidence girth is ten. At radius two both endpoints may copy the central path seed. Using two further independent fair mates gives simultaneous critical probability \(1/8\), while the product of the two row probabilities is \(1/16\). Each radius-two exterior ball in this example is still a tree.

## Two bounds on squared correlations

Write \(\rho_{uv}=\operatorname{Cov}(Y_u,Y_v)\) for adjacent spins. The following direct estimate also applies to any centered site functions of variance at most one:
\[
                        \sum_{uv\in E(G)}\rho_{uv}^2\le 2N.                \tag{1}
\]
Expand each output in its orthogonal components \(f_{v,S}\) for nonempty subsets of its independent seeds. Components on different subsets are orthogonal, including across sites. Assign each support \(S\) one root \(s\in S\) using the same naming order everywhere. Every output using this support belongs to the tree \(G[B_r(s)]\). Direct that tree away from \(s\). For an edge \(uv\), let \(a_{uv}\) be the sum of the absolute inner products on common supports whose tree directs the edge from \(u\) to \(v\). Cauchy–Schwarz and \(\sum_S\|f_{u,S}\|^2\le1\) give
\[
 a_{uv}^2\le\sum_{S:\,u\ \mathrm{is\ the\ parent\ of}\ v}\|f_{v,S}\|^2 .
\]
For each \(v,S\) there is at most one parent. Thus \(\sum_u a_{uv}^2\le1\). Now \(|\rho_{uv}|\le a_{uv}+a_{vu}\) proves (1). A single seed broadcast to a whole six-clique has squared edge sum fifteen and only six sites. The forest condition matters.

For binary outputs the finite hypergraph entropy theorem of Csóka, Harangi and Virág gives a stronger bound. Every subset \(U\) of one seed's visibility ball induces a forest, so the number of graph edges touching \(U\) is \(D|U|-|E(U)|\ge(D-1)|U|\). Their Theorem 2.4 therefore gives \(\sum_{uv}H(Y_u,Y_v)\ge(D-1)\sum_v H(Y_v)\), with entropies in nats. It follows that \(\sum_{uv}I(Y_u;Y_v)\le N\log 2\). For binary spins the total variation distance from the product of their marginals equals \(|\rho_{uv}|/2\). The relative-entropy bound \(I\ge2\,\mathrm{TV}^2\) gives
\[
                       \sum_{uv\in E(G)}\rho_{uv}^2\le2N\log 2.           \tag{2}
\]
This application allows site-specific nonlinear functions and nonidentically distributed independent seeds. The invariant regular-tree covariance estimate and the finite entropy theorem are published ingredients. [Csóka, Harangi and Virág, Theorem 2.4](https://arxiv.org/pdf/1811.09560) · [Backhausz, Szegedy and Virág](https://arxiv.org/abs/1305.6784)

## The optimized loss makes the radius extension possible

Use spin convention \(+1\) for bit one, and occurrence sign \(+1\) for a positive literal. At a fair exterior pair \(e=uv\) the probability both literals are false is \(q_e=(1+\sigma_u\sigma_v\rho_{uv})/4\). It is the same for the complementary orientation. At each star the thirty critical indicators are independent by the row-cone calculation. Write \(F(q)\) for the expectation of the smaller of its two independent bank counts. Its value at the uniform vector \(q_0=1/4\) is \(\mu=2.8171202669446\ldots\). Every one of its thirty partial derivatives there equals
\[
 \gamma=\Pr[X_{14}<X'_{15}]
        =\tfrac12-\tfrac14\sum_{j=0}^{14}
                    [\tbinom{14}{j}3^{14-j}/4^{14}]^2
        =0.45658382976766\ldots .
\]
Here \(X_i\sim\mathrm{Bin}(i,1/4)\) and the primed bank is independent. Adding a single critical indicator raises the minimum exactly when its remaining bank is smaller. Conditioning on the extra bit of \(X'_{15}\) proves the formula.

The polynomial \(F\) is affine in each argument. Its mixed partials are averages of mixed finite differences of \(\min(i,j)\), each of absolute value at most one. Its Hessian has zero diagonal and row absolute sums at most 29 throughout the probability cube. Taylor's theorem bounds the remainder around \(q_0\) by \((29/2)\sum_e(q_e-q_0)^2\). With \(c=1\) from (1) or \(c=\log 2\) from (2), the mean of \(\rho_e^2\) over all \(30P\) edges is at most \(4c/D\). For each orientation we get
\[
       \frac{\mathbb E L}{P}\ \ge\
             \mu-15\gamma\sqrt{c/D}-\frac{435c}{4D}.                     \tag{3}
\]
The elementary floor is \(2.8134657391\ldots\), and the binary entropy floor is \(2.8140819180\ldots\). The linear and quadratic terms separately charge scattered small correlations and correlations concentrated on a few stars. A first-order approximation alone would have left the concentrated case unpriced.

Exact exterior sign balance also allows small biases. Put \(b^2=N^{-1}\sum_v(\mathbb EY_v)^2\). The linear-in-bias contribution to the sum of the thirty-row linear terms vanishes on the full print, separately for each orientation. The average absolute endpoint mean product is at most \(b^2\). Its root mean square is at most \(b\), since the squared means are at most one. The sum of the two signed endpoint means has root mean square at most \(2b\). Apply (1) to the centered functions and use the triangle inequality in the squared remainder. This gives
\[
 \frac{\mathbb E L}{P}\ge
 \mu-\frac{30\gamma}{4}(b^2+2/\sqrt D)
       -\frac{30\cdot29}{32}(3b+2/\sqrt D)^2 .
\]
For \(b\le1/700\) the resulting floor is \(2.8127127627\ldots\). The theorem permits concentrated biases under this root-mean-square condition. It gives no constraint on a general deterministic word.

## Tail, native comparator and finite controls

One seed reaches at most \(B_r=1+D\sum_{j=0}^{r-1}(D-1)^j\) sites and at most \(K=DB_r\) pivot costs. Each cost is in \([0,15]\). Apply the read-\(K\) product inequality and the bounded-variable exponential estimate, as in the radius-one proof. If the certified mean exceeds the cutoff by \(\delta P\), the chance either optimized word passes is at most \(2\exp[-2\delta^2P/(225K)]\). This covers polynomially many adaptive trials with fresh seeds when each conditional trial obeys the assumptions. Postselection on the realized seeds can change the law. Editing \(a\) exterior sites after seeing the sample costs at most \(Da\) in this estimate. [Read-\(k\) inequalities](https://arxiv.org/abs/1205.1478) · [Original one-step tail argument](fair-radius-one-exterior-rules-on-the-registered-sat-rows.md)

The signed compiler starts its length at eight. If the length loop increased to \(g>8\), its last increment required \(D^{8g}\le L\) for its copy count \(L\le P\). Thus \(D^r\le P^{1/32}\) whenever \(4r+2\le g\). At \(g=8\) the allowed radius is bounded by one. Since \(B_r=O_D(D^r)\), the stated stretched-exponential tail follows. This is a statement about fresh local proposals on growing successful signed layouts. The coherent YES word is available as an existence comparator. On the actual compiler fallback, the two receiving shores can each see a common opposite-shore seed and have both complete words perfect at radius one. Its rows fail the disjoint-cone test. [Sizing and fallback routines](../experiments/regular_socket_lifts_of_balanced_pivot_rows.py) · [Signed fallback](../experiments/exact_exterior_sign_balance_on_the_complete_pivot_reduction.py)

On the degree-two socket the finite input has incidence girth eight and thirty disjoint exterior cycles of length 120. Direct inspection at radius four finds disjoint row cones and at most ten pivot costs reading any seed. The nonlinear rule uses five seeds per site, including seeds four steps away. Its exact mean is \(338.2134356911\ldots\) against \(337.5\). Four independent tapes on each 68,400- and 90,000-clause file gave optimized pairs \(340/343,\ 328/340,\ 341/333,\ 337/357\). The earlier signed planar pair solver applied to the very same received clauses returns **0/0**. Both 17,100- and 22,500-clause fallback files give 0/0 for every tested shore choice. Degrees and probabilities on those small files are distinct from the registered analytic threshold. The checker also audits 390 direct nonlinear edge moments, 673 corner differences, 160 inhomogeneous bank laws, the girth-ten collision and five registered sizing calls. [Reproducible literal checker](../experiments/check_growing_exterior_balls_on_registered_sat_stars.py) · [Earlier weighted pair solver](planar-frustration-in-recovered-sat-pivot-frames.md)
