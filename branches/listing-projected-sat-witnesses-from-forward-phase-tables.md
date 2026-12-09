# Listing projected SAT witnesses from two forward phase tables

A circuit applies two Boolean phases \(G(x,y),D(u,v)\) with a Walsh transform of both \(m\)-bit registers after each phase, starting at the uniform state. The SAT decoder receives the entire second output \(b\) and the affine readout \(L_b a+c_b\) of the first. The independent finite register operations, the maps \(L_b,c_b\) and the final original-clause verifier must be computable in polynomial time. Let \(N=2^m\). This note grants the signed two-phase amplitude identity and the earlier projected Maiorana–McFarland reader with access to its inverse reference or cheap work-vector overlaps. Schwarz and Van den Nest's Theorem 10 lists heavy events given additive approximations to the requisite marginals. Here the input supplies just ordinary evaluations of the two signs. [Two-phase identity](listing-witnesses-after-two-formula-derived-sat-phase-tables.md) · [Projected reference proof](quantum-source-fingerprint.md#classical-list-recovery-for-nonlinear-maioranamcfarland-references) · [Schwarz and Van den Nest, Theorem 10](https://arxiv.org/pdf/1310.6749)

Suppose \(G(x,y)=\gamma(y)(-1)^{p(y)\cdot x}\). Its sign at zero and the \(m\) unit vectors computes \(\gamma(y)\) and \(p(y)\) at any chosen \(y\). Put \(n_u=|p^{-1}(u)|\). For a known positive integer \(L\), let \(\lambda\) upper-bound \(N^{-1}\sum_{u:n_u>L}n_u\). This is the fraction of starting addresses in large fibers. Neither the fibers nor their sizes are given to the reader.

**Forward-only projected listing.** Fix a requested probability \(\rho>0\), a cutoff \(0<\beta<1\), and a margin
\[
  0<s\le\sqrt{\rho}-\sqrt{\lambda+L\beta^2}.
\]
With probability at least \(1-\epsilon\), an ordinary randomized algorithm lists every projected label of probability at least \(\rho\). Its runtime is polynomial in the ordinary input and address lengths, \(1/s,1/\beta,1/\rho,\log(1/\epsilon)\). In particular, a polynomial \(L\) and an inverse-polynomial lower bound on \(\sqrt{\rho}-\sqrt{\lambda}\) suffice. Many-to-one \(p\), densely supported second-row spectra and exponentially many first-register outcomes per label are allowed.

Write \(d_u(t)=\mathbb E_v D(u,v)(-1)^{t\cdot v}\). For fixed \(b\) the full amplitudes are the Walsh coefficients of the scalar function
\[
 f_b(u)=\sum_{p(y)=u}\gamma(y)d_u(y+b).
\]
For \(T_\beta(c)=\operatorname{sign}(c)(|c|-\beta)_+\), form \(f'_b\) by the same formula with \(T_\beta(d_u)\). If \(n_u\le L\), then \(|f_b-f'_b|(u)\le\beta n_u\). Its contribution to the squared mean error is at most \(L\beta^2\). If \(n_u>L\), Cauchy–Schwarz and row Parseval give \(|f_b-f'_b|^2(u)\le n_u\sum_t|d_u(t)-T_\beta(d_u(t))|^2\le n_u\). Thus
\[
 \|f_b-f'_b\|_{2,\mathrm{unif}}^2\le\lambda+L\beta^2.
\]
Walsh transform and orthogonal restriction to any projected label are contractions in these normalized coordinates. If the desired projected probability is at least \(\rho\), the squared norm of the corresponding slice of \(\widehat f'_b\) is at least \(s^2\).

Generate possible \(b\)'s by sampling uniform \(y\), computing \(u=p(y)\), listing the \(\beta\)-heavy Walsh coefficients \(t\) of \(D(u,\cdot)\), and inserting \(y+t\). If \(m_u\) of the \(y\) in a fiber have \(|d_u(y+b)|>\beta\), then Cauchy–Schwarz gives \(|f'_b(u)|^2\le m_u\), including \(m_u=0\). Hence each wanted \(b\) is hit with probability at least \(s^2\) on the simultaneous successful local lists. There are at most \(1/\rho\) relevant labels. Take \(O(s^{-2}\log(2/(\rho\epsilon)))\) trials and cap every noisy row list at \(O(\beta^{-2})\).

For a chosen \(u\), list the \(\beta/2\)-heavy \(t\)'s on its second row and evaluate \(p(t+b),\gamma(t+b)\) **forward** for those retained. This computes a bounded approximation to
\[
 f'_b(u)=\sum_t T_\beta(d_u(t))\gamma(t+b)\mathbf1[p(t+b)=u],
 \qquad |f'_b(u)|\le 1/\beta .
\]
Estimate signed cell coefficients to accuracy \(c s\beta^2\) with independent ordinary sign queries. Threshold and clip the resulting sum to \([-1/\beta,1/\beta]\). On a good list with all estimates accurate its error is at most \(s/8\) for a sufficiently small absolute \(c\). Budget \(s\beta/32\) failure per evaluation. The mean function of fresh independent bounded calls has uniform error less than \(s/4\). After multiplying each call by \(\beta\), the desired slice of the transform of its mean has mass at least \((3\beta s/4)^2\).

For rows \(r_1,\ldots,r_j\) of \(L_b\), let \(h\) be this last bounded mean function. The prefix mass at bits \(z\) is
\[
 \mathbb E_{u,k}(-1)^{z\cdot k}h(u)h(u+\textstyle\sum_i k_i r_i),
\]
where \(u\) and \(k\in\mathbb F_2^j\) are independent uniform. This follows by expanding both Walsh transforms; it also holds for redundant rows and \(j=0\). Use independent calls for both factors even if the addresses coincide. The bounded prefix estimator lists the heavy slices with polynomial caps, then puts back \(c_b\). For a zero-row readout the single candidate is the empty word. Direct verification removes extraneous candidates. Every generated address has \(m\) bits. The reader can reject on bad caps and has the time bound on arbitrary inputs. If this interface covers every uniquely satisfiable hashed formula with inverse-polynomial verified mass on polynomially many projected labels, Valiant–Vazirani isolation gives SAT in RP, and hence \(P=NP\) under \(P=BQP\). That coverage remains open.

## A hidden large fiber can carry exactly its share of the output

Fix \(t\) tag bits, \(\lambda=2^{-t}\), and write \(y=(j,z)\). For \(j\ne0\) take \(p(y)=y,\gamma=1\); for \(j=0\) take \(p(y)=0,\gamma(y)=g(z)\). Choose \(D(u,v)=1\) at \(u\ne0\), and \(D(0,v)=d(v_{\rm body})\). The outside branches return \(b=y\) since the second-register transform, identity phase and transform compose to the identity. On the zero tag, \(u=0\) stays fixed until the last first-register transform. The normalized body is precisely the usual two-phase circuit for \(g,d\), the measured tag of \(b\) is zero, and \(a\) is uniform independently on that branch. The zero tag has total mass exactly \(\lambda\).

Take the archived random partial-spread bent sign \(P\) on \(\mathbb F_q^2\), \(g(z)=P(z+w)\), \(d=P^*\). The body returns \(w\) with certainty. For the projection retaining \(b\) alone, the label \((0,w)\) has mass exactly \(\lambda\); every complete word above it has mass \(\lambda/N\). Classical queries to \(G,D\) simulate using a constant number of the three radial sign queries. In the existing ideal-transcript coupling, a list of size \(k\) hits uniform \(w\) with probability at most \(k/q^2\) before the first collision. With \(h\) queries the collision allowance is at most \(\binom h2/q+h/q^2\). Thus polynomial-size classical forward lists with constant success require \(\Omega(\sqrt q)\) queries even at \(\rho=\lambda\) and fixed \(t\). This oracle conclusion prices additive heavy-label acquisition directly. It makes no computational lower claim about an explicit SAT formula. [Archived radial oracle coupling](quantum-source-fingerprint.md#a-radial-reference-with-a-publicly-computable-dual)

Exact rational checks covered 316 forward laws, 5,824 complete amplitudes, 10,544 prefix masses with independent or redundant output rows, and 17,664 individual atoms of 24 tagged hidden-shift controls. [Exact checker](../experiments/check_projected_phase_masses_on_hidden_forward_fibers.py)

## The measured first-register rank prices concentrated fibers

Put \(H_b=\operatorname{rowspan}(L_b)\), \(r=\dim H_b\), and let \(J=\{u:n_u>L\}\). If \(J\) occupies at most a fraction \(\kappa\) of every coset of \(H_b\), its contribution to the discarded norm *after projection* is at most \(\sqrt{\kappa\lambda}\). Indeed the conjugate of a nonempty Fourier slice by Walsh transform averages a translate of its character over \(H_b\). For an error \(e\) supported on \(J\), its projected squared norm on a coset \(C\) is
\[
 {1\over N |H_b|}\left|\sum_{u\in C\cap J}\chi_{a_0}(u)e(u)\right|^2
 \le {\kappa\over N}\sum_{u\in C\cap J}|e(u)|^2 ,
\]
where \(a_0\) is any representative of the label. Summing gives the claim. Thus one may also take \(s\le\sqrt\rho-\sqrt L\beta-\sqrt{\kappa\lambda}\) in the same forward reader. A valid uniform bound across the desired \(b\)'s suffices. In the tagged radial experiment, reporting \(r\) independent first-register parities gives mass exactly \(\lambda/2^r\) to each of those labels above the hidden \(b\). There is one bad frequency site, so this price is attained. Constant or logarithmic \(r\) still permits inverse-polynomial labels with an exponential oracle obstruction.

## Measuring the XOR of both halves of a received SAT word

Let \(m=2h\) with even \(h\ge4\). Begin with the counted-fiber CNF of the preceding result, with an actual circuit \(K\) on the low \(m-2\) bits driving its final calibration gate. Add the \(h\) signed original units fixing the upper half of its first primary word \(A\). The raw receiver infers \(m\) from the number of observations, identifies these original units, validates all the old gates, and reconstructs the first phase's original row sign and slope \(s=\pi(y+B)\) from the low-weight observation grid. The two nuisance frequencies \(u_*,u_*+1\) are given by the width. On the quarter of the original slopes starting with \(11\), the received \(K\) decides which nuisance frequency is used with positive sign. Every other slope stays at \(s\); multiply its old sign by
\[
 \eta(s)=(-1)^{Q(s_{\rm lo}+s_{\rm hi})},\qquad
 Q(z)=z_0z_1+z_2z_3+\cdots+z_{h-2}z_{h-1}.
\]
The second phase is the original dual character on ordinary rows. On the two nuisance rows multiply that character by the full \(m\)-bit paired quadratic phase in \(v\). These two second-row Walsh spectra are dense with magnitude \(N^{-1/2}\). The reported first output is \(a_{\rm lo}+a_{\rm hi}\); all its physical measurement bits participate. Given this label and \(b\), the signed primary pins recover the proposed \(A\) and the decoder fills every original and embedded circuit wire. [Received phases and original completion](../experiments/received_projected_sat_words_on_hidden_and_large_fibers.py)

All regular frequencies contribute only to \(b=B\). Their effective signed function there is \(\chi_A(u)\eta(u)\) restricted to the three ordinary quarters. The full function \(\chi_A\eta\) has norm one and Fourier support on the slice \(a_{\rm lo}+a_{\rm hi}=A_{\rm lo}+A_{\rm hi}\). Its inner product with the regular contribution is \(3/4\). The two nuisance frequencies can change this scalar by at most \(\sqrt{2\lambda/N}\), since \(|f_B(u)|\le\sqrt{n_u}\) and their total preimage size is \(\lambda N=N/4\). The wanted projected mass is therefore at least \((3/4-\sqrt{1/(2N)})^2>9/20\).

Every coefficient of \(\eta\) has magnitude at most \(2^{-h/2}\), by the paired quadratic transform on \(h\) bits. The quarter indicator is an affine-subspace indicator of Fourier \(\ell_1\) norm one; multiplying by its complement costs at most two in that norm. At any \(a,b\), the complete amplitude is consequently at most \(2\cdot2^{-h/2}+\sqrt{1/(2N)}\) in absolute value. Every full outcome is exponentially light as \(m\) grows, including the outcomes decoding to the witness.

The general forward bound uses \(L=1,\lambda\le1/4,\beta=1/8,s=1/8\). At this cut the two dense rows vanish exactly. On the true label the retained norm is at least \(21/32=(7/8)(3/4)\), and every retained cell has magnitude at most \(7/8\). A specialized reader can use these two improved parameters with the same forward phase queries. The formula determines the second-row clipped list in polynomial time: evaluate the one ordinary frequency, or, on a dense row below a requested cut, return an empty list. When a smaller cut retains the dense row, its total size is at most \(1/\beta^2\). The input derivation grants no inverse to the changed \(p\). Finding whether \(p^{-1}(u_*)\) is empty can already decide satisfiability of arbitrary \(K\), by the bijection of the pristine slopes and the embedded gate construction. The original pristine structural witness reader still succeeds on the same signed inputs.

A competing reader is given an enumeration of each fiber. Draw uniform \(y\) and set \(u=p(y)\). Conditional on \(u\), propose uniform \(v\) and accept with probability \(|\sum_{p(y')=u}\gamma(y')\chi_v(y')|^2/n_u^2\). By Parseval this costs \(n_u\) proposals in expectation and samples the pre-final address exactly, since \(D\) changes only its sign. Across the source the average is \(\sum_u n_u^2/N\ge N/32\), from the two nuisance fibers alone. To implement bounded prefix correlations, write \(V_z\) for the signed scaled pre-final amplitude from that enumeration. For a Fourier shift \(\Delta\), sample \(z\) from the squared amplitudes and use an independent coin to translate it by \(\Delta\). The bounded reply \(2V_z V_{z+\Delta}/(V_z^2+V_{z+\Delta}^2)\) has expectation equal to the desired autocorrelation. This grants exact conditional rejection and charges both supplying the fibers and using them. It gives an actual same-input comparator for the forward test.

On two 17,122-clause files with opposite embedded unit tests, full gate multiplication gave the correct projected probability \(4609/8192\) and \(9/16\), respectively. The largest complete probabilities were \(2401/65536\) and \(9/256\). The general forward reader evaluated 65,536 literal second-phase entries per file, returned a complete zero-loss word and rejected its three other completions by 297, 852 and 1,073 clauses. The specialized prefix reader and enumerated-fiber comparator also passed. The latter built the inverse lists by scanning all 256 starting addresses, made 16,968 draws using 154,137 proposals, and had exact mean cost \(35/4\) proposals per draw. The two correct word maps each fail two clauses on the other's file. A final-pin NO control cost one. At \(m=16\) the specialized prefix search used 52,496 effective queries and 587,724 named first-phase bit evaluations; it returned all 61,486 variables with zero failed clauses out of 227,054. The ordinary structural candidate also passed. [Forward reader](../experiments/forward_projected_words_after_two_sat_phase_tables.py) · [Raw clause and sampling check](../experiments/check_projected_witness_returns_on_received_phase_formulas.py)
