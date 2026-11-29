# Prior entanglement in the folded right-pair test

On the repeated classical gap games, a spectator who receives no message needs entanglement of order \(u\) across the right-register cut to predict a folded pair product by a fixed amount above the noise bound. The lower bound holds for the relative entropy of entanglement, allows unlimited shared classical randomness and applies to the actual shared proof addresses. It also controls a complete signed star measured on registers entangled before any query. A finite ten-clause experiment gives an unconditional correlation gain greater than \(1/25\) from a single Bell pair with fixed right devices. [Shared-address vector theorem](shared-right-vectors-in-the-folded-pivot-test.md) · [Finite quantum checks](../experiments/check_entangled_spectators_in_the_folded_test.py)

## The measurement induced by the right addresses

Fix a finite-dimensional state \(\omega_{VE}\) before the questions. The right register \(V\) has a fixed Hermitian involution at each named raw address. The readout measures the two queried involutions successively using their spectral projectors and the Lüders update. Folding negates the involution when it negates an answer. The spectator keeps \(E\), knows \(U,e\) and the fresh left table \(f\), and may perform any measurement. The spectator can also use local randomness \(Y\) drawn from \(U,e\), independently of the clause question \(R\) conditional on those data. Let \(\chi\) denote the greatest mean correlation between its signed answer and the product of the two right answers. Let \(v\) be the classical value of the outer repeated game and \(v^*\) its supremum over finite-dimensional entangled strategies.

Write \(A_R(g)\) for the folded right observable and use normalized Fourier coefficients on the uniform sign cube over the satisfying labels of \(R\). Then
\[
 W_{R,\beta}=\widehat A_R(\beta)^2,\qquad
 W_{R,\beta}\succeq0,\quad \sum_\beta W_{R,\beta}=I,\quad
 W_{R,\beta}=0\quad (|\beta|\text{ even}).
\]
The sum follows by expanding the two factors in their displayed order and using character orthogonality. Oddness follows from folding. Define
\[
 \sigma_{R,\beta}=\operatorname{Tr}_V[(W_{R,\beta}\otimes I)\omega].
\]
Cyclicity inside the partial trace permits inserting \(\sqrt W\) on each side. Thus these are positive unnormalized states summing to the same marginal \(\omega_E\) for every \(R\). At a fixed pair \(A,B\) the signed effect of the two outcomes is \((AB+BA)/2\), by summing the ordered projector products \(P_s^A P_t^B P_s^A\) with coefficients \(st\). The uniform first table cancels unequal Fourier indices in both orders. The signed spectator block after the two right queries have been averaged at fixed \(R,U,e,f\) is consequently
\[
          X=\sum_\beta K_\beta(f)\,\sigma_{R,\beta}.
\]
Here \(K_\beta\) is the scalar noise kernel. At projection \(x\) of multiplicity \(s>0\), its factor is \((-1)^s\) for \(f(x)=+1\) and \((1-2e)^s\) otherwise. Simultaneously reversing both right queries leaves their law unchanged and swaps both outcomes, including their spectator blocks. Summing all four outcomes leaves \(\omega_E\) by trace preservation on \(V\). Each block is therefore \((\omega_E+stX)/4\). In particular the trace distance of the two bits and spectator from fair bits times the observed marginal, retaining \(U,e,Y,f\), is \(\chi/2\). This identity concerns the spectator after the measured right register is discarded. [Signed pair convention and scalar noise estimates](which-questions-a-folded-pivot-tester-may-see.md#the-channel-at-a-fixed-right-fourier-set)

## Two ways to bound the spectral decoder

Put \(c=1/35\) and let \(M_\delta\le2\delta/3\) be the schedule's bound on the empty left coefficient, with \(0<\delta\le1/8\). Suppose \(\omega\preceq B\zeta\) for some separable state \(\zeta\) on \(V:E\). Then
\[
 \chi\le M_\delta+3\,\mathbb E_e
       \left(\frac{\min(v^*,Bv)}e\right)^{1/37}.                         \tag{1}
\]
One may use \(v^*\) alone without a separable comparison.

Indeed, at every public record take a Hermitian contraction \(T(f)\) attaining the trace norm of the averaged signed block. For \(S\ge1/e\) and \(|\beta|<S\) put
\[
 D_\beta=\sum_{\emptyset\ne\alpha\subseteq\pi_U\beta}
           \widehat K_{\beta,\alpha}\widehat T_\alpha,\qquad
 F_\beta=\sum_{\emptyset\ne\alpha\subseteq\pi_U\beta}\widehat T_\alpha^2.
\]
Give larger sets \(D_\beta=F_\beta=0\) in this small-set computation. Parseval gives \(\sum_\alpha\widehat T_\alpha^2\preceq I\). Vector Cauchy–Schwarz and \(\|K_\beta\|_2\le1\) give \(D_\beta^2\preceq F_\beta\). The absolute small-set nonconstant contribution is bounded by the square root of
\[
            p_F(\omega)=\mathbb E\sum_\beta
                \operatorname{Tr}\omega(W_{R,\beta}\otimes F_\beta)
\]
at that noise level. This follows by applying the state Cauchy–Schwarz inequality to each normalized \(\sigma_{R,\beta}\), then averaging over its trace and over the questions. The empty coefficient costs at most \(M_\delta\) after the schedule average. The nonempty large-set contribution costs at most \(2(eS)^{-c}\) at level \(e\). These two estimates apply before giving the spectator the normalized states, since the mass \(\operatorname{Tr}\sigma_{R,\beta}\) depends on \(R,\beta\) alone and the tested contractions have norm at most one. [Noise and operator estimates](quantum-clause-information-before-a-folded-pivot-query.md#one-row-and-its-operator-valued-left-test)

The right prover measures \(W_{R,\beta}\) and returns a uniform label of \(\beta\). The left prover samples \(Y\) and measures the effects \(\widehat T_\alpha^2\) with a leftover outcome. For nonempty \(\alpha\) it returns a uniform element of \(\alpha\), using a fixed default otherwise. Every counted pair of outcomes gives agreement probability at least \(1/S\). Only the right prover uses \(R\), and only the left prover uses \(U\). Thus \(p_F(\omega)\le Sv^*\). On a separable state both provers can sample the product decomposition with a common classical seed and simulate their local measurements, giving \(p_F(\zeta)\le Sv\). Positivity gives \(p_F(\omega)\le BSv\) under the displayed domination. Combining the small and large terms and choosing \(S=e^{-1}(e/\min(v^*,Bv))^{1/(1+2c)}\) when \(\min(v^*,Bv)\le e\) proves (1). At the other levels the nonconstant term is at most one.

A related lower comparison holds for any outer strategy that has one clause-side label measurement per *named scope* \(W\), supported on assignments satisfying every possible conjunction at \(W\). Suppose its reported label and the variable prover's answer \(x\) agree under projection with probability \(q\). Dilate each scope measurement to a projective measurement on a common ancilla in a fixed initial state. This can use a different local unitary at each scope. At a raw address measure the sign of its mask on the scope's label projectors. Each pair comes from one scope and uses two functions of this same projective measurement. Thus it has the joint law obtained by reading a single label \(y\) there. The spectator outputs \(-f(x)\). For \(x=y|_U\) its average correlation is \(1-e\), and for unequal points it is zero by independence of the two fresh table entries. Hence \(\chi\ge(1-\bar e)q\), where \(\bar e=\mathbb E e\). This comparison preserves actual shared raw addresses.

## Entropy and Schmidt tails

Let
\[
 E_{\rm rel}(\omega)=\inf_{\zeta\ {\rm separable}} D(\omega\Vert\zeta)
\]
in nats. With \(S\ge1/e_{\min}\), \(0<h<1\) and \(Sv<h^2\),
\[
 \chi\le M_\delta+2(e_{\min}S)^{-c}+h+
           \frac{E_{\rm rel}(\omega)+\log2}{\log(h^2/(Sv))}.             \tag{2}
\]
To see this, perform the right spectral measurement \(W_{R,\beta}\). On the spectator apply \(P_\beta=\mathbf1_{\{|D_\beta|>h\}}\), using all the question records for this comparison. The input state is independent of these records. Since \(h^2P_\beta\preceq F_\beta\), the binary experiment succeeds with probability \(p_0\le Sv/h^2\) on every separable input, even for the tester optimized on \(\omega\). Write \(p\) for its success on \(\omega\). Relative-entropy monotonicity gives \(D(\omega\Vert\zeta)\ge d(p\Vert p_0)\ge p\log(1/p_0)-\log2\). The low contribution is at most \(h+p\). Taking the infimum proves (2), including a zero reference probability by support containment. The comparison itself uses just one classical message from the right to the spectator and public coins. In particular it also witnesses the same lower bound through a one-way local binary measurement against every separable reference. [Lindblad, CMP 40 (1975)](https://doi.org/10.1007/BF01609396) · [Vedral and Plenio, PRA 57 (1998)](https://arxiv.org/abs/quant-ph/9707035)

At a pure state with Schmidt probabilities \(\lambda_i\), take the separable reference \(\sum_i\lambda_i|ii\rangle\langle ii|\) in Schmidt bases. Its relative entropy cost is the Schmidt entropy. Joint convexity and optimization over pure decompositions give \(E_{\rm rel}\le E_F\), the entanglement of formation. A separable state can have large classical information about \(\beta\) in its spectator. The separable comparison in (2) charges zero for all such shared randomness. For the rank bound the same reference dominates the pure state after multiplication by its Schmidt rank, by scalar Cauchy–Schwarz. Mixtures of Schmidt rank at most \(D\) therefore obey (1) with \(B=D\). If a pure decomposition has mean Schmidt probability \(t\) beyond its first \(D\) terms, normalizing the truncated vectors changes the state by trace distance at most \(\sqrt t\). Add \(2\sqrt t\) to the right side of (1). [Bennett, DiVincenzo, Smolin and Wootters, PRA 54 (1996)](https://doi.org/10.1103/PhysRevA.54.3824)

For \(v\to0\) at fixed schedule, choose \(w=\sqrt{\log(1/v)}\), \(S=\exp(w)/e_{\min}\) and \(h=\exp(-w)\). Thus \(\chi\ge M_\delta+\eta\) at fixed \(\eta>0\) forces \(E_{\rm rel}\ge(\eta-o(1))\log(1/v)\). On repeated classical NO games with \(v\le 2c_0^u,\ c_0<1\), this requires \(\Omega(u)\) nats. At any sufficiently small fixed \(\kappa>0\), it also requires a positive mean tail beyond \(\exp(\kappa u)\) Schmidt terms in every pure decomposition. The constants depend on the fixed noise schedule and advantage.

## Initially entangled rows in a complete star

Give row \(i\) its own \(V_i\) in any joint state on \(V_1\cdots V_d E\) fixed before the star. Its two named observables act on \(V_i\); distinct rows may even have different devices. Retain an optional external spectator \(E\), the old pivot and the levels. Write \(G_i\) for any one-row bound above applied to the bipartition \(V_i:(V_{-i}E)\). For \(d=a+b\) fixed, proper-row deletion of total mass \(r\), bank size \(K\) and integer distortion \(1+\tau\), the trace distance from a uniform exterior word times the actual public and spectator marginal is at most
\[
       (1+\tau)\left[\sum_i G_i+2(d+1)r\right]+\binom{2d}{2}/K.           \tag{3}
\]
Before trimming, replace a row by fair bits and discard its register. Expose the other outer records and levels, which can be sampled given the current variable question, independently of its clause question. All other actual row measurements and fair draws can now be applied as a channel on \(V_{-i}E\) and the public data. Its parameters may use the common public pivot, so the other rows can use the required signs of the same table. This contracts the one-row distance. Passing from uniform signed \(f\) to its canonical or complementary half costs a factor at most two on \(\chi/2\). Telescoping costs at most \(\sum_iG_i\). The construction uses the original joint state throughout each comparison. An unobserved local measurement preserves the marginal of every other register.

For the copy banks, select a random coherent index at each old name separately for each row before the test. Legal surviving rows have distinct names in their two slots, and therefore coincide in law with independent slot choices after averaging. Replacing the old pivot law by its trimmed law costs at most \(r\); conditioning the \(d\) draws on retention there costs at most \(dr\) on average. Attaching the state and measuring contracts distance. Comparison with the new marginal costs at most twice the sum of these errors. Integer reweighting and the probability of a repeated index give (3). The proof permits joint final observations of all emitted bits and \(E\). In particular, after setting the noise and print errors below a desired fixed signal, at least one row cut needs \(\Omega(u)\) relative entropy of entanglement on the repeated NO instances. [Full trimming and injection calculation](quantum-clause-information-before-a-folded-pivot-query.md#one-message-about-a-complete-star)

## A two-setting experiment on ten actual clauses

Use two disjoint ternary scopes, each with five clauses forbidding \(0,1,2,3,4\). On each scope use the two common satisfying labels 5 and 6. Their least significant bits differ. The projectors for these two labels are the \(+1,-1\) eigenspaces of \(X\) on the first scope and \(Z\) on the second. Every named right mask reads its sign at the measured label. All five clauses on a scope can address the same names. Look at the event that the chosen site is its low bit and \(f\) is nonconstant. Its probability is \(1/6\); the test scores zero outside it. There is no mark about the clause. No right query is postselected.

For axis \(P=X,Z\), the two complementary nonconstant \(f\)'s give signed right effects \(-eI\pm(1-e)P\) after averaging all right queries. A Bell pair and the matching transposed measurement attain \(1-e\), averaged over these two experiments. Even knowing the right axis outcome could only attain \(1-e\) in this average, so it is optimal. For a separable prior and these fixed devices, reveal the classical term in its product decomposition to the spectator. In a right qubit state with Bloch coordinates \(r_x,r_z\) the average optimum on the two axes is
\[
 \tfrac12\big[\max(e,(1-e)|r_x|)+\max(e,(1-e)|r_z|)\big].
\]
Taking the maximum over the unit disk gives \(\max(e,1/2,(1-e)/\sqrt2)=(1-e)/\sqrt2\) for \(0<e\le1/8\). This follows by enumerating which axes use the second branch. A pure bisector state attains equality. The unconditional gap with the fixed devices exceeds \(1/25\) at every scheduled level, including the outside-event zeros. The growing-game separable upper bound quantifies over all right devices. Here the finite comparison fixes the two displayed dictionaries. A qubit device using only traceless involutions would have scalar anticommutator at every pair and could reveal no product information to the spectator.

Run the exact checker with the project Python interpreter.

    python3 -B experiments/check_entangled_spectators_in_the_folded_test.py

It constructs noncommuting shared raw observables, checks every ordered Lüders block on every shift of five seven-point domains, reconstructs positive-noise conditional correlations from the steered Fourier effects, and tests the two-scope Bell and classically correlated controls.
