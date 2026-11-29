# Local spectra of a global state printing compact SAT words

Fix any wiring of the compact SAT cover that retains its whole exterior components and degree and row counts. Give each large component a subsystem of one arbitrary state \(\rho\). Its local positive operator-valued measurement (POVM) emits an entire word on its \(n_C\) named sites, uniform marginally. Local private ancillas can be incorporated into the POVM. Measurements may depend on the entire signed input. They use one fixed local readout per component and no communication during the readouts. Small components, pivot bits and native private sites may be filled after all large words are observed.

If every local reduced state is maximally mixed on a support of dimension \(\exp(o(N))\), strict passage has probability \(\exp[-\Omega(S)]\), with \(N=\Theta(\sqrt{\log S})\). The same holds under a corresponding lower bound on the positive local eigenvalues. For arbitrary local spectra of fixed rank \(d\ge2\), the largest possible fresh success on each perfect input is \(\exp[-\Theta(N)]\). The lower bound uses a supplied reference. The operator argument applies even to cover wirings for which the pointwise comparison to the base tuple cost has not been proved. On the compact source and typical original spreads the separate clone-bias argument gives a bound of this latter order at **every** dimension, as well as a stronger obstruction to mean passage. [Compiler geometry](clone-bias-in-arbitrarily-correlated-compact-sat-words.md) · [Components and the binary-label construction](a-biased-shared-bit-at-the-compact-sat-verifier.md)

## A filter charged by actual incident rows

Use \(S\) ordinary clauses, cutoff \(a=3/32\), \(k\) large components, \(R\) rows in the other components, and maximum exterior occurrence \(\Delta\). Write \(m_C\) for the number of rows of a large component and \(h=h_{15}(1/4)\). Let \(F\) be the optimized loss after retaining only the large rows, and \(A=\{F\le aS\}\). Set \(g=h-a-R/(4S)>0\). Under independent uniform complete words, the projection of \(A\) onto the words outside a set \(J\) of components is contained in the sublevel of the optimized loss on the still-retained rows. If \(\sum_{C\in J}m_C\le\lambda S\) with \(0<\lambda<4g\), its product probability is at most
\[
                  u_\lambda=\exp[-(g-\lambda/4)^2S/\Delta].         \tag{1}
\]
Each missing row costs at most the mean \(1/4\) of its virtual fair critical indicator in the baseline comparison. The changed-bit influence bound on the retained rows is \(\sum_v d_v^2\le2\Delta S\). This proves (1) for every \(J\) separately. [Fair-product loss estimate](a-biased-shared-bit-at-the-compact-sat-verifier.md)

Compress every local system to the support of \(\rho_C\), which leaves every output probability unchanged. Choose positive cutoffs \(\tau_C\le1\), write \(G_C=1_{\rho_C\ge\tau_C}\), \(B_C=I-G_C\), and \(r_C=\operatorname{tr}(\rho_C B_C)\). For the word effect \(E_C(x)\),
\[
      G_C E_C(x)G_C\preceq \frac{2^{-n_C}}{\tau_C}G_C.               \tag{2}
\]
Indeed the largest eigenvalue of its positive compression is at most its trace, and \(\tau_C\operatorname{tr}(G_C E_C(x)G_C)\le\operatorname{tr}(\rho_C E_C(x))=2^{-n_C}\). The same proof works for nonuniform output marginals with their own masses on the right.

Let \(P_J\) be the product of \(B_C\) on \(J\) and \(G_C\) elsewhere. Write \(M_A\) for the sum of the product word effects over \(A\). It is a positive contraction. For a fixed \(J\) of incident mass at most \(\lambda S\), enlarge \(A\) to the cylinder over its projection outside \(J\). The local effects on \(J\) then sum to the identity. Equations (1) and (2) give
\[
        \|P_J M_A P_J\|\le u_\lambda \prod_{C\notin J}\tau_C^{-1}.
\]
In particular one can use the actual independent projection probability in place of \(u_\lambda\), and cap the right side at one. Let \(P\) sum the few-incidence projectors and \(P^\perp\) the others. For every \(v\), Cauchy–Schwarz applied to \(\sum_J\|M_A^{1/2}P_Jv\|\) bounds \(\|M_A^{1/2}P\|^2\) by the sum of these diagonal-block norm bounds. There are at most \(2^k\) nonzero blocks. On the other hand, diagonal measurement of the local spectral flags defines a classical distribution with means \(r_C\), so
\[
              \operatorname{tr}(\rho P^\perp)\le
                    \frac{\sum_C m_C r_C}{\lambda S}.
\]
The flags need never be measured in the word-generating procedure. Restore all off-diagonal interference by applying the Hilbert–Schmidt triangle inequality to \(M_A^{1/2}(P+P^\perp)\rho^{1/2}\). This gives the explicit comparison
\[
 \sqrt{\Pr_\rho(A)}
 \le
 \exp\!\left[\frac{k\ln2+\sum_C\ln(1/\tau_C)-(g-\lambda/4)^2S/\Delta}{2}\right]
       +\left(\frac{\sum_C m_Cr_C}{\lambda S}\right)^{1/2}.          \tag{3}
\]
Only the second term charges the small-eigenvalue mass. Total subsystem count and total Hilbert-space dimension alone would miss the incidence weights.

If every local minimum positive eigenvalue is at least \(\tau_C\), there is a single block. Directly from (2), for any event of product probability \(u\) its probability is at most \(u\prod_C\tau_C^{-1}\). Thus \(\sum_C\ln(1/\tau_C)\le g^2S/(2\Delta)\) suffices for exponential suppression in \(S\), including locally maximally mixed states of ranks \(\exp(o(N))\) since \(k=O(S/N)\).

For arbitrary spectra of maximum rank \(d\), take \(\lambda=2g\) and \(\tau_C=\exp[-g^2S/(16\Delta k)]\). At large sizes \(k\ln2\le g^2S/(16\Delta)\), and \(r_C\le d\tau_C\). Squaring (3) gives
\[
          \Pr_\rho(A)\le
           2e^{-g^2 S/(8\Delta)}
               +(d/g)e^{-g^2 S/(16\Delta k)}.                       \tag{4}
\]
For fixed \(d\), and also \(\log d=o(N)\), this is at most \(\exp[-\Omega(N)]\). A diagonal shared bit of mass \(2^{-M}\), \(M=\max_C n_C=O(N)\), attains the matching order given a passing word. One can instead use the pure state \(\sqrt{1-2^{-M}}\,|0\cdots0\rangle+\sqrt{2^{-M}}\,|1\cdots1\rangle\) with diagonal word POVMs and the same branch-dependent private coins. This has local rank two for at least two readers. Local rank counts all shared information arriving at the reader, including a shared classical register even when the total state is separable. [Exact uniform marginals and bounded-time output](a-biased-shared-bit-at-the-compact-sat-verifier.md)

## Entropy cost of lowering the mean on any such wiring

For measured large words \(X_1,\ldots,X_k\) with joint law \(P_X\) and marginal laws \(P_i\), let \(U\) be the independent uniform law. In nats,
\[
 D(P_X\Vert U)=\sum_i D(P_i\Vert U_i)+\sum_{i=2}^k I(X_i;X_{<i}).
\]
For each \(i\) the measurement on the earlier subsystems gives an ensemble on \(i\) averaging to \(\rho_i\). Its accessible information is bounded by \(S(\rho_i)\) by Holevo's theorem. Ordering a component of largest entropy first gives the upper bound \(\sum_iD(P_i\Vert U_i)+\sum_i S(\rho_i)-\max_i S(\rho_i)\). For conditionally independent classical readers of one label \(J\), the last two terms can instead be bounded by \((k-1)H(J)\) by data processing. [Holevo, Problems of Information Transmission (1973)](https://www.mathnet.ru/eng/ppi/v9/i3/p3)

The independent bit-exposure martingale for \(F\) has conditional ranges at most \(d_v\), giving
\(\log\mathbb E_U\exp[z(\mathbb E_UF-F)]\le z^2\sum_vd_v^2/8\).
The variational bound on the tilted mean and optimization over \(z>0\) yield \(\mathbb E_{P_X}F\ge hS-R/4-\sqrt{D(P_X\Vert U)\sum_vd_v^2/2}\). Thus mean loss at most \(aS\) requires
\[
 \sum_iD(P_i\Vert U_i)+\sum_i S(\rho_i)-\max_iS(\rho_i)
                    \ \ge\ g^2 S/\Delta .                           \tag{5}
\]
With uniform words this requires average local entropy \(\Omega(N)\), or shared label entropy \(\Omega(N)\) in the classical model. Equation (5) applies to nonuniform outputs as written. On a compact or typical spread input the marginal entropy deficit requirement from the clone argument holds even when unlimited shared entropy is available. The lower mean bound and the rare-success upper concern different operational tasks. The polynomial repetition count of the rare construction presumes a way to set its reference.

## Noncommuting finite checks

On three two-site readers, use the state \((3|000\rangle-4|111\rangle)/5\). For local spectrum \((p,1-p)\), put \(z=2p-1\) and use four word effects
\[
 E_x=\tfrac14\left[I+(-1)^{x_0}X/3+(-1)^{x_1}(Z-zI)/4\right].
\]
They sum to \(I\), are positive, have uniform word marginals and include noncommuting effects. In a full 15+15 signed star, free two positive exterior pairs and one negative pair. Clamp the other rows to give one positive and two negative critical pairs. After optimizing its pivot, the native word fails the strict threshold exactly on the all-zero triple of free two-bit literal-truth words. All 64 words were completed and literally scored on each renamed printer. The true passing probability is \(8838941/9000000\). Dephasing in the local spectral basis gives \(981549/1000000\), smaller by exactly \(1/1800\). Thus erasing the interference in (3) could change a real verifier probability.

The checker also used a locally maximally mixed state and two four-term states with complex amplitudes and diagonal local reductions. It verified 256 joint atoms, 2,872 positive-semidefinite diagonal-block bounds, 3,072 coherent tail inequalities and 1,024 cutoff profiles with rational arithmetic. The actual native comparisons evaluated 36,480 and 48,000 clauses across the clamped words of the two printers. [Word effects, block tests and native controls](../experiments/check_local_spectra_of_correlated_sat_words.py)
