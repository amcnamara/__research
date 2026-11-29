# Unequal pivot stars from the folded three-query test

Fix integers \(a,b\ge1\). Every clause has one pivot and two exterior variables. Each pivot occurs positively \(a\) times and negatively \(b\) times, and its \(2(a+b)\) exterior positions have different variable names. Names may be shared between stars. Let
\[
 h_{a,b}=\frac{\mathbb E\min(X,Y)}{a+b},\qquad
 X\sim{\rm Bin}(a,1/4),\quad Y\sim{\rm Bin}(b,1/4)
\]
for independent counts. For each fixed \(0<\varepsilon<h_{a,b}\), distinguishing a satisfiable formula of this form from one with minimum loss fraction at least \(h_{a,b}-\varepsilon\) is NP-hard under deterministic polynomial-time many-one reductions. Conditional expectation constructs a word of loss fraction at most \(h_{a,b}\) on every input.

The new step controls **both conditional critical probabilities** in the original folded query distribution, averaged over the signed pivot queries. An ordinary near-random NO loss only lower-bounds their averaged minimum. For example, at \((a,b)=(2,10)\), the normalized diagonal binomial price at \(p=1/4\) exceeds its average at \(p=1/8,3/8\) by \(109241795/412316860416\). Convexity of that price would give the reverse inequality.

The all-sign upper bound and exact worst-instance extremum for every split were proved previously. The balanced hardness proof is due to project researcher 9a1c. At one minority occurrence the sharp hardness already follows from the Austrin–Håstad predicate transfer, as shown by researcher 13ec. The extension below concerns the perfectly satisfiable versus far complexity promise when the two sign counts differ and both exceed one. [Extremal formula](the-extremal-loss-of-repair-stars-with-shared-exteriors.md) · [Balanced reduction](balanced-pivot-threshold-working-paper.md) · [One-minority projection](which-pivot-stars-follow-from-the-hastad-khot-predicate.md)

## Conditional correlation at a signed pivot

Use the established Feige gap source, Håstad's repeated two-prover game, and Håstad's \(F3S^\delta(u)\) mixture. Take the parameter \(0<\delta<1/4\) rational. At each of its finitely many positive noise levels \(e\), the verifier has questions \(U\) and \((W,H)\), where \(H\) records the sampled clauses. It picks independent uniform truth tables \(f,g_1\). At each right input \(y\), it forms \(g_2(y)=-g_1(y)\) when \(f(y|_U)=+1\). When \(f(y|_U)=-1\), it flips \(g_1(y)\) independently with probability \(e\). Here \(+1\) means false. The right oracle \(B=B_{W,H}\) folds over negation and is conditioned on satisfying inputs of \(H\). The same proof entry can serve several different conjunctions. Every computation below applies to any single globally consistent assignment of the right names. [Håstad, *Some Optimal Inapproximability Results*, JACM 48 (2001), §§2.5, 3 and 6, Test 3S and Lemmas 6.7–6.13](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=37) · [Feige, Proposition 2.1.2](https://doi.org/10.1145/285055.285059)

We may impose disjoint outer clauses throughout the calculation. Take sufficiently many disjoint copies of the initial gap formula and condition the repeated outer queries on choosing different copies. This event has probability at least \(1/2\) if the number of copies exceeds \(u(u-1)\). It depends only on the clauses. Thus \(U\) still chooses one variable uniformly and independently from each of these clauses, as required by Lemma 6.9. The disjoint union has the original one-round soundness bound. Any winning strategies on the conditioned game extend to the unconditioned questions, so the conditioned game value is at most twice the repeated-game bound. At fixed \(\delta\), choose \(u\) large enough that this is strictly below \(\min_e e(\delta^2/64)^{1+1/c}\), with \(c\) as in Lemma 6.9. The same choice can meet the collision bound used below. The correct long codes retain perfect completeness under this conditioning.

For the full mixture set
\[
 C(U,f)=\mathbb E[B(g_1)B(g_2)\mid U,f].
\]
Here \(f\) is the **signed query**, before identifying it with \(-f\) at a physical pivot name. We claim
\[
                \mathbb E_{U,f}|C(U,f)|\le 5\delta .                \tag{1}
\]
Take \(T_U(f)=\operatorname{sign} C(U,f)\), choosing either sign at zero. This is an analysis function on full query tables. It can be even under global negation and need not be a valid folded left proof. Applying the published soundness conclusion directly to it would leave a gap.

Write \(\widehat T_U(\alpha)\) for its Fourier coefficients and \(\widehat B(\beta)\) for those of the folded right oracle. By negation folding, nonzero right coefficients have odd \(|\beta|\), and conditioning on \(H\) puts all their labels on satisfying inputs. For fixed \(U,W,H,e\), the correlation against \(T_U\) has the expansion in Håstad's (42). Only equal right Fourier sets survive the average over \(g_1\), and only \(\alpha\subseteq\pi_U(\beta)\) can contribute. For \(s_x=|\{y\in\beta:y|_U=x\}|\), put
\[
 a_x=\big((-1)^{s_x}+(1-2e)^{s_x}\big)/2,\quad
 d_x=\big((-1)^{s_x}-(1-2e)^{s_x}\big)/2.
\]
The multiplier \(p(\alpha,\beta)\) is the product of \(d_x\) on \(\alpha\) and \(a_x\) on the remaining fibers of \(\pi_U(\beta)\).

For \(\alpha=\varnothing\), the product of the \(a_x\) is nonpositive. There are an odd number of odd fibers, each giving a negative factor, and all even fibers give positive factors. Consequently the coefficient of \(\widehat T_U(\varnothing)\) has the same sign at *every* \(U,W,H,e\). Its absolute contribution averaged over all questions is bounded by the absolute unconditional right-pair correlation, because \(|\widehat T_U(\varnothing)|\le1\). Lemma 6.7 and the disjoint degree intervals of the noise schedule bound this by \(3\delta+1/\lceil1/\delta\rceil\le4\delta\), exactly as in the proof of Lemma 6.13. This accounts for an arbitrary \(U\)-dependent constant coefficient. [Primary equations (36) and (39), and proof of Lemma 6.13](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=38)

For \(\alpha\ne\varnothing\) fix a noise level \(e\). Use the proof of Lemma 6.11 with the single coefficient \(\widehat T_U(\varnothing)\) set to zero. The retained coefficients have sum of squares at most one. In (44) the Cauchy–Schwarz bound on each \(\beta\)-sum only decreases upon removing the empty set. Equations (44)–(45) and Corollary 6.10 therefore bound the absolute total contribution of \(|\beta|\ge S=(64\delta^{-2})^{1/c}/e\) by \(\delta/2\). If the absolute average nonempty contribution were at least \(\delta\), its low-degree part would have magnitude at least \(\delta/2\). A second Cauchy–Schwarz inequality, with \(\sum_\alpha p(\alpha,\beta)^2\le1\) and \(\sum_\beta\widehat B(\beta)^2=1\), then gives
\[
 \mathbb E\sum_{|\beta|<S}\widehat B(\beta)^2
      \sum_{\varnothing\ne\alpha\subseteq\pi_U(\beta)}
             \widehat T_U(\alpha)^2\ \ge\ (\delta/2)^2 .
\]
The right prover samples \(\beta\) according to \(\widehat B^2\) and returns a uniform \(y\in\beta\). The left prover samples each nonempty \(\alpha\) with probability \(\widehat T_U(\alpha)^2\), then returns a uniform \(x\in\alpha\). Any leftover probability uses a fixed legal answer. For each displayed pair, the chance \(y|_U=x\) is at least \(1/|\beta|\). The game value would be at least \((\delta/2)^2/S\ge e(\delta^2/64)^{1+1/c}\), contrary to the choice of \(u\). This removes the need for oddness of the left tester. The nonempty contribution has magnitude below \(\delta\) at every level. Adding the empty contribution for the mixture proves (1). [Håstad, equations (41)–(45) and the decoding after (45)](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=41)

With \(U,W,H,f\) and the relative noise mask fixed, sending \(g_1\) to \(-g_1\) sends \(g_2\) to \(-g_2\) at identical probability. After folding, the two right names remain the same and both signs reverse. In particular each right literal is marginally fair even conditional on \((U,f)\). Writing \(q(U,f)\) for the probability both are false, we have \(q=(1+C)/4\). Thus \(\mathbb E|q-1/4|\le5\delta/4\). Two-sided sign reversal also preserves the same honest word, because a false honest pivot implies opposite right answers in step 4 of the test.

## Proper rows, unequal lists and arbitrary clone words

Use exact integer multiplicities on the finite inner distribution. Choose a dyadic \(\delta=2^{-k}\) with \(k\ge3\). The published admissible value \(c=1/35\) makes every noise level dyadic. Adjacent middle-degree intervals in the schedule meet only at an even power of two, whereas every participating right Fourier set has odd size. All inner denominators are constants at fixed parameters. The disjoint outer choices are uniform tuples from a finite polynomial-size list. All inner tests with the same literal row add their multiplicities. In particular exterior-complement partners have equal multiplicity within each sign of each pivot. The pivot signs have exactly equal mass before removing collisions, since \(f\) and \(-f\) are equiprobable.

Delete collisions between the two folded right names. The satisfying assignments of disjoint ternary clauses project onto all \(2^u\) assignments of \(U\). Select one satisfying extension of each. For the two queries to have the same physical name their restrictions must agree everywhere or be opposite everywhere. On these representatives the two probabilities are at most \(((1-e)/2)^{2^u}\) and \(((1+e)/2)^{2^u}\), respectively, from the independent \(f\)-entries and test noises. The total lost mass is at most \(\xi=2(3/4)^{2^u}\). In original probability units the sum of absolute sign imbalances created by deletion is at most \(\xi\). Trim the heavier sign in each pivot, removing at most another \(\xi\) of mass. The collision test respects simultaneous exterior reversal, and the surplus can be removed in whole complement pairs when desired. Each nonempty pivot now has equal list lengths \(k_v\). Choose \(u\) so \(r\le2\xi<1\), where \(r\) is the total removed mass. [Independent literal-address audit](independent-soundness-audit-of-the-balanced-pivot-reduction.md) · [Collision control on both right signs](almost-odd-honest-words-and-interpolation-on-the-balanced-shore.md)

For every coherent right word apply the signed-query discrepancy bound before deletion. Equivalently it bounds the sum, over signed queries, of the absolute unnormalized expectations of \(\mathbf1_{\rm critical}-1/4\). Removing mass \(r\) increases this sum by at most \(3r/4\), since the integrand has magnitude at most \(3/4\). After renormalization the resulting bound is
\[
 D=\frac{5\delta/4+3r/4}{1-r}.
\]
The physical pair of signed lists at each pivot is precisely its two original signed queries. If several outer random choices produce the same query, conditional averaging preserves the bound.

Now fix an arbitrary word on \(K\) copies of every right name. Independently pick one uniformly random copy per **old name** and keep that bit everywhere in the old proof. Extend independently or arbitrarily on untouched proof names. On every proper row the two names are distinct, so its expected critical indicator is exactly the product of the signed clone marginals. Denote the average product in the two sign lists by \(q_{v,+},q_{v,-}\). Jensen's inequality for absolute value, applied to the complete coherent-word discrepancy, gives
\[
 \frac12\sum_v w_v\bigl(|q_{v,+}-1/4|+|q_{v,-}-1/4|\bigr)\le D,
 \qquad w_v=k_v/\sum_w k_w .
\]
Independence between occurrences of one old name was never needed for this step.

At a chosen \(v\), sample \(a\) positive and \(b\) negative rows independently with replacement, and independently choose one copy at every exterior slot. For the fixed clone word these critical counts are independent binomials with parameters \(q_{v,+},q_{v,-}\). Coupling each Bernoulli trial to a fair-exterior critical trial of parameter \(1/4\) changes the expected normalized minimum by at most
\((a|q_{v,+}-1/4|+b|q_{v,-}-1/4|)/(a+b)\). Averaging shows that the optimized sampled loss is at least \(h_{a,b}-2D\).

Write \(d=a+b\), \(M=2\sum_v k_v\). Condition the \(2d\) chosen indices on being all distinct, with uniform cost at most \(\binom{2d}{2}/K\) in expected normalized loss. Output all ordered row selections and all such injections. For each indexed star use a fresh pivot. Repeat each star at \(v\) exactly \(\lceil A/k_v^{d-1}\rceil\) times, where \(A=\lceil M^{d-1}/\tau\rceil\) and \(0<\tau<1\). Before the common injection count, its total weight at \(v\) is in \([Ak_v,(1+\tau)Ak_v]\). Hence normalized loss falls by at most another \(\tau\). First choose \(\delta\) small, then \(u\) large, then \(K\) large and \(\tau\) small, so that \(2D+\binom{2d}{2}/K+\tau\le\varepsilon\). Every full output assignment meets the NO bound. The honest YES word assigns its old bits to every copy and the old pivot value to every descendant pivot. The construction is deterministic polynomial time at fixed \(a,b,\varepsilon\). Fair exterior bits and the usual conditional-expectation argument give the matching algorithm. [Original cloning and integer enumeration](gap-hardness-at-thirty-occurrences-on-the-repair-shore.md)

The finite checker compares literal test atoms with their Fourier expansion, including even left probes and the empty coefficient. It checks the exterior reversal at fixed signed query on proper ternary source clauses, as well as deletion, asymmetric binomial prices and arbitrary split clone banks. These computations test the local identities. The asymptotic game bound uses the published repeated-game and Fourier estimates cited above. [Independent exact checker](../experiments/check_unequal_pivot_stars_from_folded_queries.py)
