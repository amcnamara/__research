# Rounding a four-residue star profile on the complete folded SAT reduction

Let \(P\) be the number of pivots and \(s=30P\) the number of ternary clauses. Form the signed \(P\)-by-\(N\) exterior matrix \(C\) from the received instance. Its row at a pivot sums all sixty exterior entries with their literal signs. A deterministic polynomial-time algorithm takes a named attainable profile \(y\in(\mathbb Z/4)^P\) and returns a Boolean word on the microscopic printer. It passes the original strict \(3s/32\) loss threshold whenever \(y\) agrees with the constant two on at least **50.2% of the deterministic complete base** or **51% of the stars of a successful regular lift**. It also suffices to supply just that many named target equations forming a consistent subsystem. The signed lift has degree \(D=3{,}571{,}320\), exact positive and negative socket quotas, and logarithmic old girth. The additional estimates hold together with the original gap with probability at least \(3/4\) over its compiler at the registered sizes. These claims use the genuine folded tuple law on both promises. [Complete printer](the-whole-signed-exterior-word-in-a-pivot-star.md) · [Regular matching and sizing](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md)

On YES a perfect honest exterior, encoded by \(t=2x-1\), misses fewer than \(30\cdot 2^{-50}P\) equations. On NO every quaternary labeling misses more than \(0.49998P\) base equations or \(0.4965P\) regular equations on the joint event. Those same lower bounds hold for **every all-even labeling on either nonfallback promise**. At the support-preserving genuine cores the exact target is inconsistent on both promises, on the quaternary coherence event for the lift. Its exceptional all-odd fallback has its own explicit perfect assignment. [Honest parity](one-exterior-parity-per-pivot-on-the-complete-regular-reduction.md) · [Quaternary coherence event](four-valued-signed-star-sums-and-the-excess-over-quarter-deletion.md)

## The signed channel at the two faces

Fix an indexed exterior coloring \(t\) and a compatible Boolean word \(x\). Residues one and three prescribe bits one and zero. Residues zero and two allow either bit. In the ideal test fix the old folded pivot \(v=(U,\{f,-f\})\). Its two signs are equally likely and have the same conditional law of the right question \(R\) and noise level \(e\). On the satisfying label domain of \(R\), let \(F=\{y:f(y|_U)=+1\}\), \(O=F^c\), \(r=1-2e\). The test draws a uniform \(g_1\). It flips all entries in \(F\) and independently flips those of \(O\) with probability \(e\) to get \(g_2\). The opposite face exchanges \(F,O\). Reversal of both right queries negates both literal signs at unchanged raw names. [Håstad, Test 3S and Lemma 6.9, JACM 48 (2001)](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=37)

At a folded right address let \(a(g)\) be its unsigned name, \(\epsilon(g)\) its literal sign, and take independent uniform copy indices \(j\) at the two slots. Define three real responses on raw right functions by
\[
 A(g)=\mathbb E_j\cos(\pi t_{a(g),j}/2),\qquad
 B(g)=\epsilon(g)\mathbb E_j\sin(\pi t_{a(g),j}/2),\qquad
 X(g)=\epsilon(g)\mathbb E_j(2x_{a(g),j}-1).
\]
\(A\) is even under \(g\mapsto-g\), and \(B,X\) are odd. Denote the conditional pair products by \(A_\sigma,B_\sigma,X_\sigma\), for example \(A_\sigma=\mathbb E[A(g_1)A(g_2)\mid v,\sigma]\). Let \(p_v\) be the marginal even-color probability at either endpoint in either face. Uniformity of the two endpoints and Jensen give mean squared masses of \(A,B\) bounded by \(p_v,1-p_v\) at this pivot. The mean of the first character of the signed row sum is real by reversal and equals \(\phi_\sigma=A_\sigma-B_\sigma\). Fifteen independent pairs from each face give the mean real star character \((\phi_+\phi_-)^{15}\). For sum \(S\) modulo four its target indicator is \([1-2\Re i^S+(-1)^S]/4\).

The eigenvalue on a right Fourier set \(\beta\) is \(K_\beta(f)=(-1)^{|\beta\cap F|}r^{|\beta\cap O|}\). It follows by averaging the independent entries of \(g_1\) and the conditional flip mask. Its product with \(K_\beta(-f)\) is \((-1)^{|\beta|}r^{|\beta|}\). In particular
\[
 |K_\beta(f)-(-1)^{|\beta|}K_\beta(-f)|
       =|r^{|\beta\cap F|}-r^{|\beta\cap O|}|\le1.
\]
Averaging the Fourier squares gives \(|A_+-A_-|\le p_v\) and \(|B_\sigma|\le1-p_v\). Thus \(A_+A_-\ge-1/4\), even when unsigned exterior names bear an arbitrary marking.

On NO the shared signed right response obeys \(\mathbb E_v(|B_+|+|B_-|)\le10\delta+4q\), with \(q\) the folded-name collision probability before trimming. To see this for a soft \(B\), independently choose a sign with its prescribed mean at each raw name and extend oddly. On distinct names the expected product is the given product. On a collision the difference is at most two. Apply the signed-query bound to each shared Boolean labeling and integrate. Since \(z^{15}\) is 15-Lipschitz on \([-1,1]\), the ideal mean real star character is bounded below by \(-4^{-15}-15(10\delta+4q)\). For all-even labels \(B=0\) identically on both promises. The character indicator then bounds ideal agreement above by \(1/2+2^{-31}+(15/2)(10\delta+4q)\) on NO, with the last term absent in the all-even sector. The square of the first character needs only its upper bound one here. For an all-odd honest word, \(S=2\) exactly when the sixty exterior truths have odd parity. This gives completeness from the signed honest row count. [Signed soundness on shared right addresses](unequal-pivot-stars-from-the-folded-three-query-test.md) · [Shared-address audit](which-questions-a-folded-pivot-tester-may-see.md)

## The two noise faces constrain the Boolean price

For \(k=|\beta|>0\), when \(ek<\delta\) the displayed difference costs at most \(2ek\). When \(ek\ge(2\delta^{-2})^{1/c}\), the projected-set estimate at disjoint outer clauses gives \(\mathbb E_{U,f\mid R}|K_\beta(f)|\le 2(ek)^{-c}\) for \(c=1/35\), also at the opposite face. This bound concerns the squared norm of the kernel and applies to either parity of \(k\). In the uniform mixture of \(m=\lceil1/\delta\rceil\) levels \(e_i=\delta\theta^{i-1}\), \(\theta=\delta^{1+2/c}2^{-1/c}\), at most one level lies between the two ranges. Give that level price one. The small and large tails are geometric. Their combined average with the middle term is at most
\[
 \big[1+2\delta/(1-\theta)+2\delta^2/(1-\theta^c)\big]/m < 2\delta
 \qquad(0<\delta\le 1/8).
\]
For \(k=0\) the difference is zero. Apply this bound with the squared Fourier coefficients of \(A\) and \(X\) at \(R\). They are independent of the designated left names and noise level given \(R\), with total mass at most one. Taking absolute values before averaging over the two opposite faces of a folded name costs at most the corresponding mean absolute eigenvalue difference. Thus on **both** SAT promises
\[
 \mathbb E_v d_v\le 2\delta,\qquad \mathbb E_v o_v\le 2\delta,\qquad
 d_v=|A_+-A_-|,\quad o_v=|X_++X_-|.
\]
The averaging over face pairs equals averaging over raw \(f\) since each absolute gap is invariant under interchanging the two faces. [Published projection lemma](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=40) · [Kernel norm estimate (2) and the complete schedule](which-questions-a-folded-pivot-tester-may-see.md)

Let \(q_\sigma=(1+X_\sigma)/4\) be the probability of two false exterior literals, using reversal fairness. For each signed pair with quaternary sum \(S_2\),
```math
       2\,{\bf1}_{\rm equal\ Boolean\ truths}+\Re i^{S_2}
            \le 1+\#\{\text{even endpoints}\}.
```
For two odd colors equality holds. With a single even color the real character vanishes. With both even the left side is at most three. Consequently \(q_\sigma\le(1-\phi_\sigma+2p_v)/4\). On an independently drawn star its expected optimized loss fraction is
\[
 \ell_v=H(q_+,q_-),\qquad
 H(a,b)=\mathbb E\min(\operatorname{Bin}(15,a),\operatorname{Bin}(15,b))/30,
\]
with independent binomials. Put \(h(p)=H(p,p)\). Then \(H(a,b)\le h((a+b)/2)\). Indeed every binomial upper tail \(T_j(p)\) is log-concave in \(p\). Its derivative is proportional to the log-concave beta density \(f_j(t)=t^{j-1}(1-t)^{15-j}\). The ratio \(T_j(p)/T'_j(p)=\int_0^p f_j(p-y)/f_j(p)\,dy\) increases with \(p\). For each fixed \(y\) the ratio of densities increases by log-concavity, with the endpoints obtained by continuity. Apply midpoint log-concavity to each product \(T_j(a)T_j(b)\) in the sum for the minimum. Coupling the thirty Bernoulli inputs by independent uniform thresholds also makes \(h\) 1-Lipschitz. We obtain
\[
        \ell_v\le h(1/4)+o_v/8,\qquad
 h(1/4)=27065987806868645/288230376151711744.
\]

Put \(\Delta_v=1+(\phi_+\phi_-)^{15}\). If the product of the two means is negative, write \(z=\sqrt{-\phi_+\phi_-}\). Their separation is at least \(2z\), whereas \(|\phi_+-\phi_-|\le d_v+2(1-p_v)\). The positive mean is at least \(z^2\) since the magnitude of the negative one is at most one. Paying only the critical count of the positive-mean bank therefore gives \(\ell_v\le(3-2z-z^2+d_v)/8\).

Take \(c_0=941/10000\), \(z_0=81/100\). Rational arithmetic gives
\[
 (3-2z_0-z_0^2)/8<h(1/4)<c_0(1-z_0^{30}),\qquad
 c_0(1+2z_0)>1/8.
\]
When the product is nonnegative, \(\Delta_v\ge1\) and the binomial cap suffices. For negative product and \(z\le z_0\) use the same cap. For \(z_0\le z<1\), dividing by \(1-z\) shows that \((3-2z-z^2)/8\le c_0(1-z^{30})\) is equivalent to \((3+z)/8\le c_0\sum_{j=0}^{29}z^j\). It holds at \(z_0\) and the derivative of the right exceeds \(1/8\). At \(z=1\) both undivided sides vanish. In all cases
\[
 \ell_v\le c_0\Delta_v+(d_v+o_v)/8.
\]
Accordingly, for the actual random integer critical minimum \(L\) and star sum \(S\), the ideal mean of \(J=L/30-c_0(1+\Re i^S)\) is at most \(\delta/2\). Its range width is \(w=1/2+2c_0=0.6882\).

## Finite printing and regular signed pools

The registered complete construction permits \(\delta,q,\rho\le2^{-25}\), where \(\rho\) bounds relative integer rounding of proper-row masses, and smaller fixed values for its \(2^{-48}\) whole-word budget. The TV distance \(u\) from the ideal joint old-pivot/sign/row law to the retained balanced law is at most \(q+\rho+q/(1-q)+\rho <4.01\cdot2^{-25}\). The two face signs have equal weight in both laws, including conditionally at retained pivots. For each sign, the mean conditional row TV over retained pivot weights is at most the TV of its joint law plus the pivot-marginal TV. Coupling the pivot and the 15 draws on each side thus costs at most \(61u\). Coupling distinct exterior indices costs \(\binom{60}{2}/K\). The relative ceiling multiplicities and exceptional omission connectors cost their TV and mass respectively. The last three costs may each be bounded by \(2^{-25}\) at the registered parameters. Whole-star exterior complementation is evaluated by applying the same bound to \((-t,1-x)\). The bounds hold for every compatible base coloring and assignment. These estimates give mean \(J<10^{-5}\) and the claimed deterministic \(0.50002\) agreement ceiling in the soundness and all-even cases. [Finite proper-row balance and relative weights](almost-odd-honest-words-and-interpolation-on-the-balanced-shore.md) · [Kernel-preserving connectors](repeated-star-parities-rigidify-the-full-signed-socket-lift.md)

On the lift fix any compatible labeling of the exterior clones. Each site has six possibilities. Within each signed group first take independent slots at their empirical joint color/bit proportions. The counts imposed by a uniform socket bijection are a multinomial mode with probability at least \((1+60P)^{-5}\). Indeed a multinomial has at most \((1+60P)^5\) count vectors, and moving a unit from an empirical count towards a deviating count cannot increase its probability starting at the empirical vector. The groups are independent. Each clone has the same number of sockets of either sign, giving the same distribution of raw labels for either sign of its type. Every base star uses distinct types. Its expectation in this experiment thus agrees with that of the base star under independent labels at the distinct base names. Averaging gives the preceding bound on the sum of means, although individual stars may have different means.

The unrepaired independent stars are independent. Within each fixed star the thirty critical-pair indicators are independent Bernoulli variables of potentially different means. Changing one changes \(L\) by at most one. Tensorizing variance, each coordinate contributes at most \(1/4\) to \(\operatorname{Var} L\), so \(\operatorname{Var}(L/30)\le1/120\). The standard deviation of \(J\) is at most \(1/\sqrt{120}+c_0<0.1854\). With \(g=0.0015\), independent bounded-variable Bernstein, conditioning the \(G\) pre-replication signed groups and union over \(6^{60P/D}\) labels give the exponent per star at least
\[
 \frac{g^2}{2(0.1854^2+wg/3)}-\frac{60\log 6}{D}
      -5\frac{G\log(1+60P)}P > 2\cdot 10^{-6}.
\]
The parent size test bounds the single group rate by \(5.01\cdot10^{-12}\). Fewer than \(2\tau P\) accepted switches, \(\tau=2^{-48}\), touch fewer than \(4\tau P\) stars. Each changes the total score by at most its range per touched star. Since \(1+\Re i^S\le2{\bf1}_{S\ne2}\), the normalized optimized loss on all compatible rounds satisfies
\[
 \frac{\sum L}{30P}\ \le\ 0.1882\,\frac{d_H(Ct,2\mathbf1)}P+
 \begin{cases}10^{-5}&\text{complete base},\\
 10^{-5}+0.0015+4\tau&\text{successful regular lift}.
 \end{cases}
\]
Substitution at \(0.498\) and \(0.49\), respectively, gives the strict claimed threshold. For the target-agreement ceiling the independent indicators have width one, four colors per site and three free counts per signed group. Hoeffding at displacement \(0.00347\) leaves rate \(2(0.00347)^2-60\log(4)/D-3(5.01\cdot10^{-12})>7\cdot10^{-7}\). Repairs add at most \(4\tau\). Combining these tails with the original \(13/16\) event leaves at least \(3/4\) jointly, including the all-even control on the true inputs. [Concentration and variance inequalities](https://www.upf.edu/documents/298368705/0/mlss_conc.pdf/5adccbb9-df87-e6db-f227-65c569084326?t=1745857895203) · [Signed group size bound](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md)

## Exact consistency, reconstruction and controls

On the support-preserving base suppose that every star sum is two. In a complete tuple replace one index by a spare to force each old right name to have one common color across its copies. Varying a row in either sign bank forces one common signed row sum \(z_\sigma\) among all its choices. Its exterior-complement partner gives \(-z_\sigma=z_\sigma\), hence \(z_\sigma\in\{0,2\}\). Each genuine sign list contains a triangle whose signed literals are opposite on all three edges under one forced-label dictator. Gauge its vertices by those Boolean signs. Every edge sum then becomes a difference of its vertex colors up to sign. Since \(-z_\sigma=z_\sigma\), orient the differences around the triangle and add them to obtain \(3z_\sigma=0\), hence \(z_\sigma=0\) for each face. This contradicts \(15(z_++z_-)=2\). The same proof applies after the lift whenever every repeated quaternary profile has coherent preimages. [Two actual signed triangles](reading-pivot-bits-from-five-received-row-parities.md) · [Signed socket coherence](four-valued-signed-star-sums-and-the-excess-over-quarter-deletion.md)

Given the displayed full or partial equations, eliminate odd unit pivots over \(\mathbb Z/4\), solve the residual even system over \(\mathbb F_2\) and back-substitute. A consistent subsystem of the indicated size yields a full attainable profile automatically. Take any resulting exterior, fix any compatible bits at its even colors and choose the cheaper polarity at every pivot. Read the physical signs, fill the private variables and verify the output in polynomial time. The inputs to this decoder are the received clauses and named equations. An additive \(1/5\) distance estimate on the promises would decide SAT. A uniform bounded-error procedure obtaining a consistent subsystem of the stated size on reduced YES instances would construct a passing word on successful draws. The fixed fallback has a directly available word. Conversely, SAT in BQP allows the threshold feasibility decisions and polynomial self-reduction with amplification. Producing the required consistent subsystem on unrestricted reduced YES inputs is open. Any consequent use of \(P=\mathrm{BQP}\) still needs such an algorithm. [Named full and partial decoder](../experiments/reading_a_named_boolean_word_from_four_residue_star_sums.py)

The exact checker evaluates 128 Fourier sets on the seven satisfying labels of one proper ternary clause. A two-clone all-even right response \((\chi_F+\chi_{O\cup\{u\}})/2\), with \(|F|=4,\ |O|=3,\ u\in F,\ r=3/4\), gives the two face means \(37/256,-111/1024\), or \(21/146,-127/1170\) after rejecting equal folded names. A full star of independent rows at this fixed old name can therefore have all-even acceptance strictly above one half. The checker also evaluates 48 signed color laws, tests modular elimination on 160 systems, and rejects the exact target on a 4,320-equation real two-face triangle fixture. A 122-star omission control with two even sites has an attainable profile agreeing on 118 stars. Two independently hidden physical prints with 69,540 and 91,500 signed clauses scored 60 and 2 from the full profile. Giving just the 118 target equations on this omission example produced losses 373 and 439, both above the cutoff of 343.125. It is a finite example outside the folded reduction. On a connected two-sheet cyclic control, switching one equally signed exterior endpoint between sheets preserves the local \(15+15\) format. An all-odd labeling meets every modular equation and its compatible Boolean rounding loses 1,708 rows on each of 139,080 and 183,000 microscopic clauses, above the strict cutoff on 7,320 original rows. This supplies a finite obstruction to extending the conversion to general connected signed stars. Lean 4.19.0 checks **roundedPair** without axioms and **targetCharacter** with **propext** and **Quot.sound**. The Fourier, probability and complexity arguments above are paper proofs. [Exact checks](../experiments/check_four_residue_profiles_on_two_signed_folded_faces.py) · [Lean statements](../lean/FoldedFourResidueRounding.lean)
