# Recovering a single cubic SAT witness from distant ring probes

November 29, 2026. A product-input local circuit on a concentrically padded planar cubic exact-one instance yields a deterministic search for an original witness if its measured word comes within \(H\) bit edits of *any* perfect word with probability at least \(p\). The witness can depend on the entire measured word. Write \(d\) for circuit depth, \(L\) for the number of rings in each original clause, \(B=L-\lfloor d/2\rfloor>0\), and \(b=\lceil\log_2(1/p)\rceil\). If \(B\ge16(d+1)\), a center computable from one-site probabilities to additive error \(1/8\) is within
\[
             \left\lfloor 8\,\frac{H+(d+1)b}{B}\right\rfloor
\]
of a satisfying assignment. In particular the rounded center itself passes if \(8(H+(d+1)b)<B\). For every nonempty band there is also a bound \(O(H/B+b+1)\). These statements use the received signed incidence and count edits on the padded Boolean variables. A final herald on separate registers may select the good outputs. Its acceptance probability times the conditional good mass is a valid \(p\). [Original ring encoder](cubic-sat-witnesses-in-long-planar-tubes.md) · [Uniform joint-law heralding on the same geometry](heralding-joint-sat-witnesses-across-planar-rings.md)

## Independent observations of the old variables

Take a proper signed source with \(m\) variables and \(m\) clauses, each having degree three. For each original clause and each layer, the encoder introduces three new Boolean variables. The three peripheral clauses at this layer each read one incoming literal and the two outgoing variables in the other slots. The cap demands exactly one at the final triple. On any perfect assignment the cap's singleton propagates backwards through all rings unchanged, so each copy in a slot equals the original signed literal. This holds for every choice of a satisfying original assignment.

Match the original variables to distinct incident clauses. For each set of variables its \(3|S|\) incident edges terminate in at least \(|S|\) different clauses, so bipartite matching finds all these ports in polynomial time. At a matched clause observe the assigned slot at each of the \(B\) deep layers and undo its sign. Give the old sites height zero, the three peripheral clauses at layer \(\ell\) height \(2\ell-1\), the three new variables height \(2\ell\), and the cap height \(2L+1\). All edges change height by one. Different clause disks meet only at height zero. A radius-\(d\) cone from a deep variable therefore stays in its own disk and contains at most \(6d+4\) vertices. Cones in different matched disks are disjoint. Within a disk, the levels in each one residue class modulo \(d+1\) also have disjoint cones.

Use a product input across incidence vertices and depth-\(d\) layers of disjoint local gates or channels along incidence edges, with fixed local dimension \(D\). Disjoint backward cones have jointly independent measured outputs, by pulling the product of the local measurement operators backwards and taking its product-state expectation. Compute each marginal to error \(1/8\) by simulating only its cone. The cost per site is \(D^{O(d+1)}\operatorname{poly}(N)\) for a polynomial-size gate description on the padded input of length \(N\). Standard finite precision suffices. Composing trace-preserving channels adds their local approximation errors in trace norm, so polynomially many gates require only logarithmically many extra accuracy bits. The circuit description and initial states must be available at that precision. Let \(z_i\) be the rounded average of the reported, sign-corrected marginals in the disk matched to \(i\). Across its \(B\) sites the expected number of agreements with \(z_i\) is at least \(3B/8\).

## A failed-clause tree bounds the probability of distant witnesses

Suppose \(z\) has distance at least \(t\ge1\) from every satisfying assignment. At the root choose a failed original clause. Branch on changing one of its three variables. At later nodes branch only on variables still equal to \(z\). For any fixed solution \(w\), as long as each chosen change agrees with \(w\), a failed clause contains another such change. Thus the tree at depth \(t\) has at most \(3^t\) lists of \(t\) distinct variables, and every solution differs from \(z\) at all variables on at least one list. The same tree up to a given radius returns an actual witness when one occurs there.

Fix one such list. Let \(A\) count all agreements with the center over its \(Bt\) marked sites. A padded word within \(H\) edits of the corresponding encoded solution must have \(A\le H\). Partition the levels into \(q=\min(B,d+1)\) classes so that equal-class measurements are independent. For \(0<u\le1\), apply Hölder with exponent \(q\) to the product of \(u^{A_j/q}\) over classes, and evaluate each class by independence. Arithmetic-geometric mean over the sites gives
\[
 \mathbb E u^{A/q}
 \le \left(\prod_{i,\ell}[1-(1-u)\Pr(X_{i\ell}=z_i)]\right)^{1/q}
 \le [1-\tfrac38(1-u)]^{Bt/q}.
\]
Markov's inequality and the union over the tree give
\[
 p\le 3^t\left[u^{-H}(5/8+3u/8)^{Bt}\right]^{1/q}.
\]
For \(H=0\) one may take \(u\downarrow0\). Taking \(u=1/2\), use \((13/16)^4<1/2\) and \(3<4\). When \(B\ge16q\) the displayed bound is at most \(2^{H/q-Bt/(8q)}\). Taking \(t=\lfloor8(H+qb)/B\rfloor+1\) gives a contradiction. This argument never enumerates the set of solutions or assumes that different levels are mutually independent.

The scale of the two terms can already be seen at depth zero. Use a positive planar cubic source with a unique word. Give \(s\) chosen original variables and all their \(1+3L\) copies probability \(1/4\) of the correct value and set all others correctly. The center is wrong on exactly \(s\) sites and the perfect mass is \(4^{-s(1+3L)}\). Alternatively flip all \(B\) matched sites for each of \(s\) chosen variables deterministically. Then \(H=sB\) and \(p=1\) suffice while the center has distance \(s\). Signs can be undone slot by slot. [Unique planar control and ring construction](../experiments/parsimonious_tubes_for_planar_cubic_sat.py)

## Recovery for a short band

Choose a deep level uniformly and independently in each matched disk. The sign-corrected readings \(X_i\) are jointly independent, with their true means equal to the averages used above. Conditional on any near padded word, choose one witnessing perfect assignment. The expected number of disagreements with that assignment on the random probes is at most \(H/B\). Thus for \(H>0\), the product law \(Q\) comes within \(h=\lfloor2H/B\rfloor\) of the satisfying set with probability at least \(\alpha=p/2\). For \(H=0\) take \(h=0,\alpha=p\).

Let \(r_i=\min(Q_i(0),Q_i(1))\) and \(\mu=\sum r_i\). Every exact-one row requires odd signed parity. Its failure probability \(\delta_C\) is at least each \(r_i\) in that row, by the product formula for parity bias. Summing and using cubic regularity gives \(\sum_C\delta_C\ge\mu\). With \(V\) the number of parity failures, the read-three Hölder inequality gives
\[
  \mathbb E_Q 2^{-V}
       \le\prod_C(1-7\delta_C/8)^{1/3}\le e^{-7\mu/24}.
\]
The first inequality follows by integrating out one independent input at a time and applying ordinary Hölder to the at most three incident factors, each raised to its third power. An \(h\)-edit word has at most \(3h\) parity failures, so \(\mu\le(24/7)(\ln(1/\alpha)+3h\ln2)\). At a site misrounded by the estimates, \(r_i\ge3/8\), hence \(\lambda=\mathbb E d(X,z)\le5\mu/3\). Independence gives \(\mathbb E 2^{d(X,z)}\le e^\lambda\). If \(a=\lceil\log_2(1/\alpha)\rceil\), the event \(d(X,z)>\lceil(47a+120h)/7\rceil\) has probability at most \(\alpha/2\), using the integer next distance. Its complement therefore contains an \(h\)-near word. Search from \(z\) up to radius \(h+\lceil(47a+120h)/7\rceil\). For \(H=0\), applying the same read-three inequality to the indicators of passing parities gives \(p\le e^{-\mu/3}\) and the simpler radius \(6b\). [Finner's generalized Hölder inequality](https://doi.org/10.1214/aop/1176989534) · [Existing bounded-support search](../experiments/short_support_physical_parity_tables.py)

The resulting deterministic cost for radius \(R\) is \((D^{O(d+1)}+3^{R})\operatorname{poly}(N)\). A uniform classical generator of such circuits on **all** YES instances, with polynomial padding, \(d=O(\log N)\) and a guaranteed \(R=O(\log N)\), would already put the original NP-complete decision problem in P. Only a genuine passing word is returned on either promise side. If the generator instead uses an efficiently sampled shared seed, condition on that seed before computing the marginals. If the overall good mass is \(p\), probability at least \(p/2\) of the seeds have conditional good mass at least \(p/2\). For inverse-polynomial \(p\) this gives one-sided randomized polynomial time under the same radius conditions. A polynomial explicit menu can be enumerated deterministically. On the earlier independent-cell source a common random seed produces a perfect word with certainty, although the product of its unconditional one-site marginals passes with probability \(2^{-3r}\). The circuit existence hypothesis on every satisfiable input remains open. [Moore and Robson's cubic planar NP-completeness theorem](https://arxiv.org/abs/math/0003039) · [Independent-cell construction](heralding-joint-sat-witnesses-across-planar-rings.md)

## The heaviest actual product witness

For arbitrary independent binary marginals \(Q\) on any proper signed cubic exact-one system, let \(p=Q(W)>0\) for the set \(W\) of satisfying assignments. There is a single \(w\in W\) with
\[
 Q(w)\ge p^\beta,\qquad
 \beta=1+\frac{\ln3}{2\ln(3/2)} .
\]
This exponent is sharp over the cubic class allowing repeated proper clauses. Three copies of the same triple and independent Bernoulli \(1/3\) inputs give \(p=4/9\) and heaviest mass \(4/27\). The sharpness example has incidence \(K_{3,3}\). Earlier clause-table bounds price an independent draw of a whole three-site record per clause. [Independent clause tables](recovering-cubic-sat-words-from-independent-clause-tables.md)

To prove the bound, put \(c=2\ln(3/2)/\ln3\). For a ternary distribution \(a=(a_1,a_2,a_3)\) with entropy \(H\),
\[
                 \sum_i H_2(a_i)\ \ge\ (1+c) H(a).
\]
Indeed put \(f(x)=-(1-x)\ln(1-x)+cx\ln x\). The desired difference is \(\sum f(a_i)\), with boundary values \((1-c)H(a)\ge0\). At an interior extremum \(f'(a_i)\) is constant. Since \(f''(x)=[c-(1+c)x]/[x(1-x)]\), there are at most two possible coordinates. At a local minimum two coordinates cannot both lie on the strictly concave side, by varying them oppositely. The uniform point gives equality. The remaining possibility is \((1-2t,t,t)\) with \(0<t<1/3\). Its sum \(g(t)\) vanishes at both endpoints, and
\[
              g'(t)/2=\ln[(1-t)/(2t)]+c\ln[t/(1-2t)].
\]
The sign of \(g''(t)\) equals the sign of \(c-1+(2-c)t\), which changes from negative to positive. Here \(g'(0+)=+\infty\) and \(g'(1/3)=0\), so \(g\) rises and then falls and stays nonnegative.

Condition \(Q\) on \(W\) to get \(\nu\). Each row marginal is supported on the three signed singletons and has entropy \(H(a)\). The chain rule in a common variable order gives \(3H(\nu)\le\sum_C H(\nu_C)\), since removing preceding variables from a conditional entropy only increases it. The ternary inequality therefore gives \(\sum_i H(\nu_i)\ge(1+c)H(\nu)\). From the product log likelihood,
\[
 \ln(1/p)=\sum_i [H(\nu_i)+D(\nu_i\Vert Q_i)]-H(\nu)
 \ge c H(\nu).
\]
The conditional mean of \(-\ln Q(X)\) is \(H(\nu)+\ln(1/p)\le\beta\ln(1/p)\). Some actual witness meets the asserted mass.

With explicit rational factors, enumerate product words by decreasing mass and check each returned word. A prefix heap uses its modal completion as an upper bound. Each prefix popped before the first witness extends to an atom of at least the heaviest witness's mass, giving at most \((m+1)p^{-\beta}\) popped prefixes. A known lower bound \(p_0\) permits a finite cutoff \(p_0^3\) on NO inputs. For estimated marginals with error \(\epsilon\), replacing each reported probability by \((\hat q_i(x)+\epsilon)/(1+2\epsilon)\) dominates the true atom within factor \((1+2\epsilon)^m\), assuming complementary reported probabilities in \([0,1]\). Accuracy \(1/(2m)\) costs only a constant in the guaranteed success mass.

The checker evaluates independent full statevectors and the truncated causal cones on the same noncommuting gates. It also compares exact product and correlated edit tails, reconstructs the unique planar control and scores actual complete bare and decorated words at both anchor values. [Extraction and circuit evaluation](../experiments/matched_ring_probes_for_planar_sat_witnesses.py) · [Independent literal and probability controls](../experiments/check_matched_ring_probes_for_planar_sat_witnesses.py)
