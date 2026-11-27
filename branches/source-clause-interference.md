# Interference between protecting rotations on the original 3SAT sites

Start at a known Boolean word \(a\), use a nonempty mask \(u_j\) drawn from at most three sites of an original proper signed clause, and apply the circuit
\[
                   U=\prod_j e^{i\theta_j X^{u_j}} .
\]
Here \(X^u\) flips exactly the selected bits. The rotations commute and have standard Clifford parity-computation, single rotation, and uncomputation circuits. Measuring the original sites in the computational basis gives a word without postselection. The initial word, available masks, and angles are inputs to the analysis. Merge identical masks by adding their angles. The construction below tests and synthesizes local parity protection in this circuit; selecting jointly feasible protectors for every YES of a complete reduction remains open. [Original affine protection criterion](affine-nae-concentration.md)

## What an exact protecting rotation can achieve

For any parity mask \(s\), let \(M_s=\{j:s\cdot u_j=1\}\), \(\chi_u(x)=(-1)^{u\cdot x}\), and \(r_j=\theta_j/\pi\). In the output word \(Y\),
\[
 \mathbb E\chi_s(Y)=\chi_s(a)\;\mathbb E_{x\ {\rm fair}}
                 \exp\!\left(2\pi i\sum_{j\in M_s}r_j\chi_{u_j}(x)\right).
\]
Indeed moving \(Z^s\) through the circuit doubles exactly the anticommuting rotation angles. Evaluating the remaining commuting \(X\)-diagonal expression on \(|a\rangle\) is a uniform average. Translation of \(x\) by \(s\) conjugates every phase in the sum, so the result is real.

To guarantee \(s\cdot Y=b_s\), set \(v_s=(b_s+s\cdot a)\bmod 2\). A mean of unit phases has the required extremal real value if and only if every phase is \((-1)^{v_s}\). Write each \(\chi_u(x)=\prod_{i\in u}(1-2x_i)\) on Boolean coordinates. A multilinear polynomial is integer-valued at every Boolean input precisely when all its coefficients are integers, by inversion on the subset lattice. The entire exact protection requirement for this \(s\) is
\[
 \sum_{j\in M_s}r_j\equiv v_s/2\pmod1,\qquad
 (-2)^{|T|}\!\sum_{j\in M_s:\,T\subseteq u_j}r_j\equiv0\pmod1
             \quad(\emptyset\ne T\subseteq u_j\text{ for some }j\in M_s).
\]
These are a polynomial-size system across any supplied list of target parities. In particular a clause with forbidden row \(f_e\) passes whenever the selected nonempty \(s_e\) in its scope has \(b_{s_e}=1+s_e\cdot f_e\bmod 2\). The same angle can enter any number of protection equations.

There is a weak-angle threshold. For any seen mask \(u\in M_s\), the sum of angles divided by \(\pi\) on its visible supersets is a multiple of \(2^{-|u|}\). Inverting these upper sums makes the net angle of **each** visible mask an integer multiple of \(\pi/8\) at arity three, or \(\pi/2^w\) at maximum arity \(w\). Thus strictly smaller nonzero net rotations cannot participate in an exactly pinned parity. Merging identical masks is essential to this statement. For a quantitative bound choose a visible inclusion-maximal mask \(u\) of size \(k\). If the output parity misses its desired value with probability \(\varepsilon_s\), the phase in the preceding average differs from its target sign in root-mean-square norm by \(2\sqrt{\varepsilon_s}\). Take the multiplicative finite difference in the \(k\) coordinates of \(u\), multiplying the translated phases or their inverses with alternating exponents. A telescoping product and the triangle inequality in squared-mean norm bound its distance from one by \(2^{k+1}\sqrt{\varepsilon_s}\). Only the term on \(u\) itself survives the difference by maximality, with exponent \(\pm2\pi i\,2^k r_u\chi_u(x)\). Therefore
\[
                         \varepsilon_s\ge 4^{-k}\sin^2(2^k\theta_u).
\]
Arbitrary angles and cancellations on the other visible masks are allowed in this estimate.

To synthesize a circuit for prescribed protectors, the equations above can be solved on the torus \(\mathbb R/\mathbb Z\) by integer Smith normal form. Each visible angle can equivalently be represented by \(p_j\pi/8\) and the protection conditions solved over \(\mathbb Z/8\); invisible angles do not affect the requested checks. The torus form also accepts polynomial-bit affine congruences such as fixed rotations, one tied angle across several gates, or \(4r_j=1/2\bmod1\) demanding an odd eighth-turn. Unimodular row and column transformations reveal the constant consistency conditions and solve each surviving one-dimensional congruence; rational solutions have polynomial bit length. If continuous angles are implemented to error \(\xi\) per gate, the final vector changes in norm by at most the sum of these errors. With unrestricted independent angles and no other requirements, feasibility alone has a simpler explanation: the output always lies in \(a+\operatorname{span}\{u_j\}\), and angles zero or \(\pi/2\) can reach any one word there deterministically. The full equations distinguish fixed or tied weak rotations and classify all the perfect protections of a given circuit.

The eighth-turn threshold is attained with eight **distinct** masks of size at most three. On four sites set \(s=e_1+e_2\) and take every \(u\) with \(s\cdot u=1\). Each contains exactly one of sites one and two, and any subset of the last two, so these are protecting-mask choices from the two three-site scopes \(134,234\). Give all eight angle \(\pi/8\). The Walsh-diagonal phase of \(U\) is minus one precisely at \(x=0,s\), because the sum of its eight characters is \(+8,-8\) there and zero elsewhere. Transforming back gives probability \(9/16\) on \(a\), \(1/16\) on each of the other seven words in \(a+s^\perp\), and zero outside. In particular if \(s\cdot a\) opposes the forbidden parity of a clause on these first two sites and a third one, that clause passes with certainty. Independent classical mask flips at rates \(\sin^2(\pi/8)\) instead miss that parity with probability \((1-\cos(\pi/4)^8)/2=15/32\). This is an actual nonuniform coherent word law on a protected affine set. It is not necessary to infer the chosen parity from a measurement.

## Direct protection of a forbidden three-bit row

An exactly passing circuit need not pin any nonzero parity of the clause. At the eighth-turn gate grid there is a constructive local certificate that covers this case. Write \(\theta_j=\pi p_j/8\) and \(\zeta=e^{i\pi/8}\). On a clause with scope \(I\) and forbidden row \(f\), fix an exterior Walsh-coordinate assignment \(z\). On the eight local three-bit words \(w\) form
\[
   L_{z}(w)=(-1)^{(a_I+f)\cdot w}
          \,\zeta^{\sum_{j:\,u_j\cap I\ne\varnothing}p_j\chi_{u_j}(w,z)} .
\]
By partial Fourier transform in the three sites and Parseval on the discarded sites, the clause failure probability is \(2^{-6}\mathbb E_z|\sum_w L_z(w)|^2\). Rotations disjoint from the clause contribute only a common unit phase for each \(z\); the average need only range over the exterior neighbors in the displayed formula. Consequently the clause is perfectly protected exactly when **for each exterior pattern its eight local words admit a pairing into opposite phases**. In fact, if the multiplicities of the successive sixteenth roots are \(n_0,\ldots,n_{15}\), their sum is zero if and only if \(n_j=n_{j+8}\) for \(0\le j<8\). The minimal polynomial of \(\zeta\) is \(z^8+1\) (Eisenstein at two after shifting the variable by one). This proves necessity as well as sufficiency.

For each supplied pair \(w,w'\) at each supplied exterior pattern solve
\[
  \sum_{j:\,u_j\cap I\ne\varnothing} p_j\,
         \frac{\chi_{u_j}(w,z)-\chi_{u_j}(w',z)}2
  \ \equiv\ 4\big(1+(a_I+f)\cdot(w+w')\big)\pmod8.
\]
All dot products on signs can be evaluated modulo two. These linear congruences synthesize **a single set of shared angles** realizing the entire list of protection pairings, or certify that list inconsistent. At bounded mask occurrence there are only constantly many exterior assignments per original clause; the joint system has polynomial size. With these choices the actual circuit outputs a satisfying word on every draw if all clauses are covered. Failing to synthesize one particular collection of pairings leaves open other collections. If a small set of clauses is left uncovered, its total count gives a raw worst-case loss budget. When all nonempty submasks of the original scopes are available, existence of a compatible collection for all clauses is equivalent to satisfiability. Given a satisfying word, singleton half-turns prepare that word, so the root counts provide pairings. Conversely a successful collection prepares a nonempty distribution supported on satisfying words. The remaining constructive problem is selecting compatible pairings from the input. A deterministic polynomial constructor for pairings covering all but strictly fewer clauses than the original NO threshold would give deterministic gap decision by solvability of its linear system, and quantum sampling would directly produce a low-loss word on that native instance.

For a strict comparison on the same output law, use one all-positive OR on three sites, initialization \(000\), and mask integers \(1,\dots,7\) in little-endian binary notation. Coefficients \((1,2,2,1,-3,0,0)\) in eighth turns give exact output support \(\{2,3,4,5,6,7\}\). The eight-root test cancels the forbidden row. This six-word support has full affine span, so there is no deterministic nonzero parity of the measured triple. Equality constraints that require these specific gate settings are feasible under the local pairing criterion, but cannot produce a fixed protecting parity for this law.

The pairing equivalence applies at **every dyadic grid** \(\theta_j=p_j\pi/L\) with \(L=2^k\), \(k\ge1\): the minimal polynomial of a primitive \(2L\)th root is \(z^L+1\). Replace modulus eight in the divided congruence by \(L\) and its right side four by \(L/2\). There are only eight word phases to compare, even if the modulus is much larger. Perfect OR protection at finer angles is possible without a single deterministic protecting parity. In fact one circuit has output support **exactly the seven satisfying words** of the positive clause, initialized at its forbidden word. Pair the Walsh inputs as \((0,1),(2,4),(3,6),(5,7)\), and assign to pair \(j=0,1,2,3\) the two opposite phases \(e^{i\pi j/4},-e^{i\pi j/4}\). At the zero output each pair cancels. The four XOR differences \(1,6,5,2\) span the three-bit space, so at every nonzero output at least one pair now adds with equal signs. Distinct pairs lie on independent eighth-root directions over the rationals, so that coefficient is nonzero. To implement these input phases up to a common scalar, their exponents in units \(\pi/4\) in binary order are \((0,4,1,2,5,3,6,7)\). Walsh expansion of these exponents gives the seven physical mask rotations \((-2,-2,0,-7,-3,3,-3)\pi/16\) on masks \(1,\dots,7\). Every mask is contained in this one original clause. This construction preserves its entire satisfying set as measurement support, without a claim of equal probabilities.

## Fitting weak angles to approximate clause cancellations

The same pairing data can certify a subgap **mean** even when the local cancellations cannot all be exact. For every listed pair at exterior condition \(z\), supply a winding integer \(k_{e,z,w,w'}\) and put \(\sigma=(a_{I_e}+f_e)\cdot(w+w')\bmod 2\). With arbitrary real \(r_j=\theta_j/\pi\), form the affine residual
\[
 \ell_{e,z,w,w'}(r)=
 \sum_j\big(\chi_{u_j}(w,z)-\chi_{u_j}(w',z)\big)r_j
                  -(1+\sigma+2k_{e,z,w,w'}).
\]
Only gates touching the clause enter. The two unit phases sum to a complex number of magnitude \(|1-e^{i\pi\ell}|\le\pi|\ell|\). Applying Cauchy–Schwarz to the four pair sums for each forbidden row gives
\[
       \mathbb E_U V\ \le\ \frac{\pi^2}{16}
          \sum_e\mathbb E_z\sum_{\{w,w'\}} \ell_{e,z,w,w'}(r)^2.
\]
Thus a specified collection of pairings and windings gives an ordinary rational least-squares problem over **one shared angle vector**. Tied rotations and rational convex box constraints on their strengths preserve convexity. At bounded mask occurrence the number of rows is polynomial; rational unconstrained least squares is exact by linear equations, and standard convex quadratic minimization over a bounded rational polytope gives any needed inverse-polynomial accuracy. A solution whose price is below the original budget by fractional slack prepares an actual polynomial-time sampler with a passing word at least the fractional slack divided by the threshold fraction, by Markov's inequality. Approximate rotations suffice within that slack. For a fixed proposed angle vector the best winding per pair is a nearest integer and the cheapest of the 105 pairings of eight words is found by enumeration. A uniform certificate construction on all YES, or a uniform angle construction attaining this score, also allows deterministic gap decision by evaluating this upper bound.

A single proper positive clause has a nearly sharp coherent repair starting from the **failing word** \(000\). Take the four masks \(1,3,5,7\) on its three sites, with tied angles \((-\beta,\beta,\beta,\beta)\). Their phase exponent on a Walsh input is \(\beta\chi_1(-1+\chi_2+\chi_4+\chi_2\chi_4)\), where the three site masks in this notation are \(1,2,4\). The parenthesis is always \(2\) or \(-2\). The amplitude back at zero is therefore \(\cos(2\beta)\), by averaging the two values of the first Walsh bit. The original clause fails with probability exactly \(\cos^2(2\beta)\). At \(\beta=\pi/4\) it passes with certainty, while independent flips with the same individual gate strengths give a uniform triple and failure \(1/8\). Pair every local Walsh word with its first-bit flip using the windings at \(\beta=\pi/4\). If the gate strengths are capped at \(\beta\le\pi/4-\pi\delta\), \(0<\delta<1/4\), the constrained least-squares fit chooses the cap. Its four residuals have absolute value \(4\delta\). The certificate is \(4\pi^2\delta^2\) and the actual failure is \(\sin^2(2\pi\delta)\). The ratio tends to one as \(\delta\downarrow0\).

## Charging interference to the tested clauses

Let \(A\) have columns \(u_j\). Expanding the exact moment gives
\[
 \frac{\mathbb E\chi_s(Y)}{\chi_s(a)}
   = \sum_{C\subseteq M_s:\, A\mathbf1_C=0}
       (-1)^{|C|/2}
       \prod_{j\in C}\sin(2\theta_j)
       \prod_{j\in M_s\setminus C}\cos(2\theta_j).
\]
Each eligible \(C\) is even by taking its syndrome's product with \(s\). This identifies coherent cycles that can affect a *particular* test, including when the full collection of masks has many other dependencies.

Partition the rotations into groups. In each group start at zero, apply its rotations coherently, and measure a shift. Consider the classical law \(Q\) that samples these group shifts independently and XORs them into \(a\). Its moment expansion retains exactly the terms above in which \(A\mathbf1_{C\cap B}=0\) in **every** group \(B\). This follows by multiplying the separate group moments. Write \(e_s\) for the sum of absolute values of the omitted terms; thus no internal interference is charged, and signs can alternatively be retained to determine the exact difference. For the original clauses with scopes \(I_e\), Walsh expansion of their single forbidden rows gives
\[
 \big|\mathbb E_{U} V-\mathbb E_Q V\big|
       \le \frac18\sum_e\ \sum_{\emptyset\ne s\subseteq I_e} e_s .
\]
If every local \(M_s\) has all its dependencies inside the direct sum of the group kernels, the raw means agree exactly even if global word distributions differ. If each group has logarithmically many touched sites, its shift table can be computed directly in polynomial time. This includes one-mask groups, which give independent Bernoulli flips. With bounded original occurrence and a bounded number of merged masks from each clause, each \(M_s\) for a true-clause test has constant size, so the displayed error charges can also be calculated directly at arbitrary angles.

Whenever the coherent circuit's mean is below budget by more than this charge, a deterministic algorithm returns a word on the **same** original 3SAT instance. Evaluate the conditional mean under \(Q\) from the seven clause characters, multiplying the characteristic functions of the still-independent groups and the signs of the XOR shift already fixed. For each group choose a supported shift minimizing the conditional mean, then continue. Every choice can only lower the mean and the final loss is integral. One can equally compute the exact surrogate mean directly and check whether it is below budget. The construction accepts a polynomial-size explicitly supplied group table as well. A fixed positive fractional slack tolerates inverse-polynomial numerical errors per choice. In particular for a group on \(O(\log n)\) sites one may compare *all* its shifts, even when certifying exponentially tiny nonzero probabilities would be difficult: the minimum over all shifts is still at most the weighted average, and all later means depend only on that fixed shift, not its original probability. This variant constructs a word without claiming it belongs to the original circuit's support.

There is a distinct consequence without a small interference charge. For a bounded-occurrence source with bounded mask occurrence, choose \(W_e\) to be the clause's sites together with the support of every rotation touching that clause. Its conjugated failure projector lives on \(W_e\), because all the other rotations commute past it and cancel. Color the footprint intersection graph with \(L=O(1)\) colors. The measured failure indicators of one color are jointly independent: expectations of all their products factor in the original product state. Hölder across colors and the bounded-variable Hoeffding moment bound within each color yield
\[
                   \Pr[V\le\mathbb E V-b]\le\exp[-2b^2/(Lm)] .
\]
Thus inverse-polynomial success below \((g-\delta)m\) on a YES forces the **actual** mean below \((g-\delta/2)m\) for all sufficiently large instances. Its local exact moments or inverse-polynomial numerical approximations are deterministic polynomial computations even when cross-group interference is extensive. A polynomial-time circuit constructor with the robust tail on every YES would therefore give **P = NP** by comparing that mean to the original NO threshold. Original SAT self-reduction gives a witness if desired. With the small charge above, the group algorithm returns a passing word directly on the current instance. The exact checker includes a modular solver that synthesizes one tied odd eighth-turn on all eight masks from the supplied exterior pairings and rejects a contradictory angle prescription. Arbitrary nonlocal phase masks and growing footprint degree are outside this last concentration argument. [Finite controls](../experiments/source_clause_interference.py)
