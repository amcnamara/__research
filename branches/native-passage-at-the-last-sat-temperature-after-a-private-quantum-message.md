# Native passage at the last SAT temperature after a private quantum message

On a typical successful YES restriction, one normalized cold word still gives a passing original assignment after a private quantum message is chosen from the site frame. At the actual last grid weight this holds both cleanly and with independent sign noise of rate \(1/1025\). Write \(H\) for the mean hot relative entropy visible in the retained rows. At message dimension \(d\) with \(d\log(d+1)=o(m)\), the probability of native failure on such a restriction is \(O(H/m)+e^{-\Omega(m)}\). A one-bit message attains the order \(H/m\) even on the original optimized native score. If the hot deficit is uniformly \(o(m)\) in every frame, the failure probability is exponentially small. The assertions concern the law of a normalized sample. Its efficient preparation across both promises remains open. [Ordinary cold cell and verifier](one-cold-included-row-after-the-hot-bulk-of-the-genuine-sat-restriction.md) · [Private-message measurement model](normalized-sat-thermometry-after-a-private-quantum-message.md)

## Controlling the random denominator

Fix the received sixty-site matrix \(A\), its target \(h\), and \(m>0\) retained rows. Denote the true named site cube by \(U\) with uniform probability and let \(g\sim U\) be a new independent uniform translation. At inverse temperature \(0<\beta\le6\) set \(W(y)=\exp[-\beta|Ay+h|]\), \(Z=\mathbb E_U W\), and let \(\pi\) have density \(W/Z\) relative to \(U\). A sender who knows \(g\) prepares \(\rho_g\) for a fixed POVM \((E_x)\) on dimension \(d\), giving hot output law \(\mu_g(x)=\operatorname{Tr}(\rho_gE_x)\). Private ancillas and private coins may be included. Sender and receiver have no initially shared seed or entanglement. The heating uses \(W(x+g)\) on this same hot law. The party doing the backtrace knows the frame and uses the canonical word \(y=x+g\).

More generally allow \(k\) common classical blocks of the visible measurement of dimension at most \(d\) after suppressing identity multiplicities. For bounds on arbitrary full-word events assume this structure on the full word POVM, or use the unrestricted full dimension. If only the effects summed by \(Ax\) have this structure, the following proof applies to events measurable in \(Ay\). This latter version already suffices for the retained-loss and profile tests. Set \(D=kd\) and \(K=k(1+8d)^{2d}\). Define
\[
 h_g=D_{\rm KL}(A_*\mu_g\Vert A_*U),\qquad
 H=\mathbb E_g h_g,\qquad v=\frac{\sum_i d_i^2}{2m}\le3840 ,
\]
where \(d_i\) is the retained occurrence of site \(i\). All entropy units are nats. Fix \(\eta>0\), let \(u=\eta^2/(4v\beta^2)\), and put \(a=um/4-\log(2D)\). For a fixed canonical event \(E\) write \(P_g(E)\) for its normalized programmed cold probability. Then
\[
 \mathbb E_g P_g(E)
 \le \Pr_g(h_g>a)+K e^{-um}+4D e^{\eta m}\pi(E).                 \tag{1}
\]
The first term is at most \(H/a\) when \(a>0\). The exceptional-frame probability for \(P_g(E)>z\) has the same bound with the *last* term divided by \(z>0\). The exceptional set used to control the denominator is common to all events at this temperature.

To prove this, first use one fixed hot law \(\omega\), and set \(R_{\omega,g}=\sum_x\omega(x)W(x+g)/Z\). The probability measure \(U(g)R_{\omega,g}\) is the convolution of the cold site law with the hot law, with the hot density first averaged on the fibers of \(A\). Its relative entropy to \(U\) is at most \(D_{\rm KL}(A_*\omega\Vert A_*U)\) by convexity under translations. Changing frame bit \(i\) changes \(-\log R_{\omega,g}\) by at most \(\beta d_i\). The entropy form of bounded differences gives
\[
 \mathbb E_U[-\log R_{\omega,g}]
 \le \beta\sqrt{vm\,D_{\rm KL}(A_*\omega\Vert A_*U)}.
\]
Indeed the mean of this log variable under \(UR_{\omega,g}\) is nonpositive, and its centered log moment generating function under \(U\) is at most \(t^2\beta^2vm/4\). Consequently, whenever the fixed visible deficit is at most \(um\), the mean is at most \(\eta m/2\), and \(\Pr_g(R_{\omega,g}<e^{-\eta m})\le e^{-um}\). The tail follows by minimizing the same exponential bound. [Fixed-prior convolution proof](reading-the-included-row-free-energy-under-translations-of-one-frozen-site-prior.md#the-entropy-estimate-from-actual-site-degrees)

In each quantum block take a \(1/(4d)\)-net of pure vectors. For a net point \(b\) remove half the block's maximally mixed measurement law from its output law pointwise, keep the positive part, then normalize it to \(\omega_b\). It has at least half its mass before normalization. Each pure state in that net ball dominates \(\omega_b/2\) pointwise by the operator-norm bound on its projector. This gives \(K\) possible laws, fixed before the frame. At a *fixed* \(g\), decompose the program into its block and spectral labels and round them to the net. The entropy chain rule first pays at most \(\log D\) for those labels. Keeping the half-mass minorant pays at most another \(\log2\) for the latent branch bit. Thus
\[
 \tfrac12\,\mathbb E[ D_{\rm KL}(A_*\omega_b\Vert A_*U)\mid g]
       \le h_g+\log(2D).
\]
This is an inequality on the spectral probabilities of the given mixed state. It applies before any thermal renormalization. [Pointwise minorants and the entropy decomposition](normalized-sat-thermometry-after-a-private-quantum-message.md#quantitative-dimension-bound)

On every frame with \(h_g\le a\), at least half the spectral probability has a minorant of deficit at most \(um\). Outside a set of uniform frames of mass \(K e^{-um}\), all of those fixed low-deficit laws simultaneously have partition ratio at least \(e^{-\eta m}\). On the intersection the actual mixed partition ratio \(R_g\) is at least \(e^{-\eta m}/4\). This uniform comparison permits the sender to choose the state after seeing the frame.

Finally take the fixed reference law \(\tau\) obtained by measuring the maximally mixed state of the reduced direct sum (dimension at most \(D\)). Every programmed law is pointwise at most \(D\tau\). Hence the *unnormalized* ratio restricted to \(x+g\in E\) has frame mean at most \(D\pi(E)\), by uniform translation. Divide on the good frames by the preceding lower bound for \(R_g\), and bound the probability by one on the other frames. This proves (1) and, by Markov on the good frames only, its exceptional-frame version. When block reduction is available only on the visible outcomes, perform the whole proof on the row image, summing all terms at fixed \(Ax\).

## Applying the bound to the true reader

At the last registered cell \(w_{4095}\), and also at \(w=1/256\), the parent theorem bounds the genuine Gibbs probability of \(L_{h^0}(y)\ge m/10000\) by \(e^{-0.000030m}\) on typical good YES restrictions. Here \(h^0\) is the uncorrupted signing, while \(W\) uses the received signing. On the original generalization event every remaining word extends to at least 51% correct full parities and passes the strict verifier after restoring site names, setting the all-odd colors, optimizing pivots and filling the microscopic clauses. Choose \(\eta=10^{-5}\) in (1). If \(\log K=o(m)\), both exponential terms vanish exponentially and \(a=\Omega(m)\). This proves the claimed native bounds. It also gives exponentially small conditional bad mass on all but an \(O(H/m)+e^{-\Omega(m)}\) fraction of frames, by taking \(z=e^{-10^{-5}m}\). The parent compiler and restriction exceptions retain their own probabilities. [Clean and noisy tilted loss calculation](one-cold-included-row-after-the-hot-bulk-of-the-genuine-sat-restriction.md)

The mean received loss on these YES inputs is at most \(q+10^{-7}+10^{-4}+\mathbb E_gP_g(E)\), where \(q=0\) or \(1/1025\). On the good NO restrictions *every* named word loses more than \(0.00285m\), including outputs of a frame-dependent message. Thus when \(H=o(m)\), the original thresholds \(0.0015\) clean and \(0.0019\) noisy still separate the last-cell mean at absolute response tolerances \(0.0012\) and \(0.0007\), respectively. Choose the included address uniformly and independently of the fixed POVM and hot preparation. Fresh independent trials estimate the mean. An efficient bounded-error quantum implementation on the required inputs would imply SAT in BQP and hence \(P=NP\) under the external premise \(P=\mathrm{BQP}\). The normalization algorithm for general signed inputs remains an additional requirement.

One finite budget is \(m\ge10^{24}\), unrestricted dimension \(d=512\), and mean visible deficit \(H\le100\). At \(\beta\le6\), using \(v\le3840\) and \(\eta=10^{-5}\) gives \(um\ge10^{24}/(552960\cdot10^{10})\), \(\log K<9216\), and \(H/a<0.00000222\). The whole right side of (1) is below \(0.000003\) for the genuine bad event. The large size arises from preserving the numerical exponential slack of the original cell.

## A sharp one-bit frame control on the original word

On a fixed legal signed regular lift use **all** \(N\) named exterior sites, including the sites with no retained row. Let \(r=\operatorname{rank}A\). Choose any marked set \(T\) of frame probability \(\alpha\), for example an initial interval in the binary order of the \(N\)-bit frame. The sender transmits its membership bit in two orthogonal states. The receiver's single fixed POVM emits the zero site word for one state and a private uniform word for the other. The mean visible deficit is exactly \(H=\alpha r\log2\). On \(T\) the canonical word is exactly \(g\) at every finite temperature. On every other frame its normalized canonical law is the genuine \(\pi\).

For an unconditioned uniform exterior the sixty literal positions at each original star are on distinct sites. Its two fifteen-pair critical counts are independent \(\mathrm{Bin}(15,1/4)\) variables. With both pivot values optimized the expected original loss per pivot is
\[
 \sum_{j=1}^{15}\Pr(\mathrm{Bin}(15,1/4)\ge j)^2
 =\frac{405989817103029675}{144115188075855872}
 >45/16+0.0046.
\]
The strict native cutoff is \(45/16\) losses per pivot. With \(P\) original pivots and exterior degree \(D_0=3571320\), changing one site changes the total optimized loss by at most its degree, and the sum of degrees is \(60P\). Bounded differences gives probability at most \(\exp[-2(0.0046)^2P/(60D_0)]\) for a uniform exterior to pass, after even its best private completion on either printer. Since \(P=59522N\) and \(m\le\lceil26N/25\rceil\), this is \(e^{-\Omega(m)}\). The bound is on the unconditioned frame, so intersection with any \(T\) leaves at least \(\alpha-e^{-\Omega(m)}\) failure probability. No assumption about uniformity conditional on the mark is required. The retained clean loss of a hot exterior is independently bounded below by \(m/4\) except with probability \(e^{-m/61440}\), by the same argument with mean \(m/2\) and the retained degrees. [Actual degrees, distinct slots and minimum private completion](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md)

A basis of \(r\) rows covers at most \(60r\) nonzero site columns, and those sites have at most \(128\) retained occurrences each. Thus \(m/128\le r\le m\). Taking \(\alpha\) near \(H/(r\log2)\) up to one frame atom proves the \(H/m\) order for fixed positive budgets and for polynomially decreasing or growing sublinear budgets. Already a bounded mean deficit can give reciprocal-linear native failure. A one-percent mark puts the mean of the clean uniform-address response above \(0.0025-o(1)\) by the hot retained-loss bound. At a visible deficit uniformly sublinear in every frame, the exponential upper bound in (1) applies.

A second one-bit control makes a prescribed genuine row fail on every frame. Send its frame parity and let the receiver privately draw uniformly from the named affine fiber forcing the designated canonical error. Its visible deficit is \(\log2\) on *each* frame. Its normalized law is the ordinary Gibbs law conditioned on that one error. It omits every word on the other side, which has positive genuine mass, so the reverse second moment is infinite. It still satisfies the native-passage result and the uniform-address decision. Both controls keep the hot program fixed for all measurements within a frame.
