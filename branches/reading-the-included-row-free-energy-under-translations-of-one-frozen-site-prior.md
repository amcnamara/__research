# Averaging normalized thermometry over translations of one site prior

For the complete retained SAT rows, one independent random site translation per trial restores the genuine included-row decision when the hot law has sublinear entropy deficit. The law may omit the low-loss assignments on the unshifted YES input. More generally its dependence on the random translation may carry a sublinear number of bits. The estimator still needs bounded-precision, normalized included-row responses to translated energies on the same physical carrier. The original signed-input oracle alone does not supply this operation. [Genuine included-row reduction](temperature-averaged-included-row-loss-on-the-full-signed-sat-restriction.md) · [Correct-syndrome hot-weight counterexample](checking-the-true-syndrome-and-the-hot-weights-of-the-retained-sat-rows.md)

## Translating the Hamiltonian of an already prepared carrier

Fix the received \(m>0\) nonzero signed rows \(h+Ax\) on \(N\) named sites. Write \(u\) for uniform measure on the site cube, \(L(x)=|h+Ax|\), \(B=\log256\), \(Z=\mathbb E_u e^{-BL}\) and \(F=-\log Z/(Bm)\). A hidden hot prior on sites has density \(a\ge0\) with \(\mathbb E_u a=1\). Hidden auxiliary variables may first be marginalized when the queried energies use only these sites. Prepare this carrier on the received input. Choose an additional private uniform site translation \(g\), then retune the energies to \(L_g(x)=L(x+g)\). In one frame the site prior is common to all temperatures and included-row addresses. At inverse temperature \(\beta\) the normalized response for row \(i\) is its translated failure probability under weights \(a(x)e^{-\beta L_g(x)}\).

Let \(Z_{a,g}=\mathbb E_u a(x)e^{-B L_g(x)}\) and \(F_{a,g}=-\log Z_{a,g}/(Bm)\). Differentiating the finite sum shows that \(F_{a,g}\) is the integral average of the mean included-row failure on \([0,B]\). Every \(F_{a,g}\) lies in \([0,1]\), even when \(a\) has zeros. The true uniform-prior endpoint is invariant under every \(g\). Thermodynamic integration is the established path-sampling identity. The estimates here concern how the gauge averaging and the degree cap affect this particular SAT reduction. [Gelman and Meng, *Statistical Science* 13 (1998), §§2–3](https://doi.org/10.1214/ss/1028905934)

Let \(f(x)=e^{-BL(x)}/Z\). The translated mass ratios and their mean satisfy
\[
 R_g=Z_{a,g}/Z=\mathbb E_u f(x)a(x+g),\qquad \mathbb E_g R_g=1 .
\]
Thus \(Q(g)=u(g)R_g\) is the law of the XOR of independent genuine cold and candidate hot site words. Only \(a_0=\mathbb E_u[a\mid Ax]\) contributes to this convolution. Define the visible entropy deficit \(H_a=\mathbb E_u a_0\log a_0\), using natural logarithms and \(0\log0=0\). Convexity, applied to translates of \(a_0\) mixed by the cold distribution, gives \(D(Q\Vert u)\le H_a\). Also \(H_a\le\log K\) for \(K=\mathbb E_u a^2\), by Jensen under the hot prior. Two exact identities are
\[
 \mathbb E_g F_{a,g}-F=\frac{D(u\Vert Q)}{Bm},
 \qquad
 F-\mathbb E_Q F_{a,g}=\frac{D(Q\Vert u)}{Bm}.
\]
In particular random translations of any fixed genuine-site proposal can only increase the mean integrated loss.

### The entropy estimate from actual site degrees

Let \(d_j\) be the number of retained rows containing site \(j\), and set \(C=\sum_j d_j^2/(2m^2)\). Reversing that site in \(g\) changes every \(L_g(x)\) by at most \(d_j\), so changes \(F_{a,g}\) by at most \(d_j/m\) for every prior. For any cube function \(v\) of these bounded differences and any law \(P\) on the cube,
\[
 \left|\mathbb E_P v-\mathbb E_u v\right|\le\sqrt{C D(P\Vert u)} .
\]
Indeed expose the independent site bits successively. The conditional martingale increment has range at most \(d_j/m\). Hoeffding's exponential estimate iterated over sites gives \(\log\mathbb E_u e^{t(v-\mathbb E_u v)}\le t^2C/4\). Jensen under \(P\) bounds \(t(\mathbb E_P v-\mathbb E_u v)\) by \(D(P\Vert u)+t^2C/4\); use both signs and minimize over \(t>0\). This also covers a zero entropy or zero influence by continuity.

Apply this bound at \(P=Q\) and use the two endpoint identities. On every fixed signed matrix,
\[
 0\le\mathbb E_g F_{a,g}-F
 \le\sqrt{C D(Q\Vert u)}-\frac{D(Q\Vert u)}{Bm}
 \le\sqrt{C H_a}.
\]
Each genuine retained mask contains sixty distinct sites and every site has degree at most 128. Thus \(\sum_jd_j^2\le128\sum_j d_j=7680m\), and the last error is at most \(\sqrt{3840H_a/m}\). A sublinear visible Shannon entropy deficit gives vanishing error. A polynomial hot collision bound suffices. This conclusion uses just one new random frame for one random row and temperature on each fresh trial.

For proposals close to uniform at the hot point there is also a dimension-free estimate. Put \(\eta=\tfrac12\mathbb E_u|a_0-1|\). Convolution gives \(\mathbb E_u(1-R)_+\le\eta\) and \(R\ge e^{-Bm}\). The chord bound for \(-\log R\) on \([e^{-Bm},1]\) gives
\[
       0\le \mathbb E_g F_{a,g}-F \le \eta/(1-e^{-Bm}).
\]
The audited \(0/1/2\) prior has exponentially small \(\eta\) on the large genuine matrices despite giving loss above one quarter on its chosen unshifted YES instance.

### How much dependence on the translation changes the answer

Allow an index \(J\) to select a site prior after learning something about the uniform frame \(G\). Conditional on that selection and frame, the selected prior must still apply to the entire row and temperature experiment. All information in this calculation is conditional on the original received carrier, including its observed signs. For each index apply the bounded-difference inequality to \(G\mid J\), and average using Cauchy–Schwarz. The mean loss changes from independently pairing the same distribution of priors and frames by at most \(\sqrt{C I(J;G)}\). In particular
\[
 -\sqrt{C I(J;G)}
 \le \mathbb E F_{a_J,G}-F
 \le \sqrt{C\,\mathbb E H_{a_J}}+\sqrt{C I(J;G)} .
\]
A menu of at most \(2^b\) priors costs at most \(b\log2\) in this bound, irrespective of how the translation selects one. Sublinear entropy deficit and sublinear information about the frame preserve the genuine mean. This finite-cube argument applies the information bound for adaptive choice to a normalized partition on the actual retained incidence matrix. [Russo and Zou, AISTATS 2016](https://proceedings.mlr.press/v51/russo16.html)

Full tracking has a concrete failure. For the audited wrong hot density \(a_{\rm bad}\), choose \(a_g(x)=a_{\rm bad}(x+g)\). Substitution gives precisely its original false partition and loss curve in every frame. These are genuine named configurations and all true syndrome checks hold. On the large good YES event the false mean exceeds \(1/4\) while the true value is below \(0.121\). Each selected density is hot-close to uniform. The displayed information bound forces this tracking choice to reveal \(\Omega(m)\) nats about the frame through its actual visible density. Committing the prior independently before revealing the row toggles, or bounding its permitted information about them, prevents this counterexample. A single fixed prior concentrated on one site word illustrates the separate entropy requirement. Its translated row-failure mean is exactly \(1/2\) on every nonzero matrix after averaging \(g\), at every temperature.

## Bounded precision on the original 4,096 weights

Use the existing dyadic \(w_j\) in each of \(J_0=4096\) equal intervals of \(\beta\) on \([0,B]\). The table is within \(2^{-28}\) in weight of each geometric midpoint, as certified by integer comparisons at power \(2J_0\). Its inverse temperature is therefore within \(256\cdot2^{-28}\) of the midpoint by the mean value theorem. The mean included failure \(U(\beta)\) has derivative \(-\operatorname{Var}(L_g)/m\); its range is contained in \([0,1]\) for every prior. In each interval the step errors to the left and right of its sample have opposite signs and are individually at most the longer side times the drop over the interval. Summing the drops shows that the uniform grid mean differs from the integral by at most
\[
     \gamma=\frac1{2J_0}+\frac{256}{2^{28}B}<0.000123.
\]
The hot value \(U(0)\) may differ from one half. The same fixed table covers every prior.

Bind the received retained matrix and its optional noisy signs, choose the extra \(g\) independently, and ask for the translated failure at a uniform row and grid point. A numerical response in \([0,1]\) or a bit with the specified conditional mean suffices. Suppose the mean absolute Bernoulli error at each good native source is at most \(0.0012\) clean, or \(0.0007\) at independent label noise \(1/1025\), averaged over this complete experiment. Give empty or very short restrictions a clipped score. On \(m<M/2\) the probability is at most \(2\cdot10^{-9}\) by the parent deletion bound. On the remaining restrictions suppose the uniform bounds above make the translation error at most \(0.00005\). This holds eventually for uniformly sublinear mean visible entropy deficit and translation information on those restrictions. The expected true endpoints at each good print are below \(0.120192310\) on clean YES and above \(0.123048725\) on clean NO. At the noisy rate they are below \(0.121168\) and above \(0.1230511\), respectively. Adding the translation, grid, response and short-sample allowances still leaves the thresholds \(0.12162\) clean and \(0.1221\) noisy, with room for sampling error \(0.00003\). These bounds average the offline restriction and any noise at each good print; they do not classify every individual restriction.

Independent bounded trials give the stated sampling precision with \(O((0.00003)^{-2}\log(1/\delta))\) queries for failure \(\delta\). Small source sizes below a fixed uniform cutoff can be solved exhaustively. A uniform polynomial classical reader with these promises gives SAT in RP by the parent reduction, Boolean self-reduction and final verification. The corresponding polynomial quantum reader gives SAT in BQP. The translated normalized readout is an additional algorithmic premise. [Genuine margins and amplification](temperature-averaged-included-row-loss-on-the-full-signed-sat-restriction.md) · [One-frame experiment](../experiments/thermometry_under_translations_of_one_site_prior.py)

## A finite-confidence estimate on one fixed matrix

A second procedure gives an estimate of \(F\) for a specific received restriction and uses no site-degree hypothesis. Freeze \(a\), suppose \(K\ge\mathbb E_u a^2\), and put \(p=1/(4K)\). Jensen in the convolution gives \(\mathbb E R^2\le K\). Since \(\mathbb E[R\mathbf1_{R\ge1/2}]\ge1/2\), Cauchy–Schwarz gives \(\Pr(R\ge1/2)\ge p\). Markov gives \(\Pr(R>8/p)\le p/8\). With exact endpoints, the minimum over \(T\) independent frames is in
\[
 [F-\log(T/\delta)/(Bm),\ F+\log2/(Bm)]
\]
with probability at least \(1-\delta-(1-p)^T\). This explains the \(O(K\log(1/\delta))\) budget in a best-frame test.

An order statistic tolerates a fraction of bad reports. Suppose the mean absolute response bias in a frame is at most \(\epsilon\) except on a set of frames of probability \(p/8\). A global mean absolute bias at most \(p\epsilon/8\) suffices; a uniform per-frame bound \(\epsilon\) also suffices. Draw \(T=\lceil128p^{-1}\log(4/\delta)\rceil\) frames, take \(t=\lceil\log(4T/\delta)/(2s^2)\rceil\) independent bounded readings per frame, and return rank \(\lceil pT/2\rceil\) from below. Simultaneous sampling error is at most \(s\) except with probability \(\delta/2\). Before sampling, the probability of falling below \(F-\log(8/p)/(Bm)-\gamma-\epsilon\) is at most \(p/4\); at least \(7p/8\) of the frames are below or equal to \(F+\log2/(Bm)+\gamma+\epsilon\). Multiplicative binomial tail bounds at \(pT/2\) cost at most \(e^{-pT/12}+e^{-pT/20}\). Consequently the returned estimate has absolute error at most
\[
              \log(8/p)/(Bm)+\gamma+\epsilon+s
\]
with failure at most \(\delta\). Taking \(\epsilon=0.0012,\ s=0.000020,\ \delta=0.000005\) and \(\log(8/p)/(Bm)\le0.000035\) fits the clean margin even after averaging clipped failed estimates and short restrictions. This variant charges all the repeated normalized queries on the same frozen carrier. [Implemented order statistic](../experiments/thermometry_under_translations_of_one_site_prior.py)

On the exact four-cell audit the unshifted false integrated loss was \(0.3150116390\), the uniform-prior value \(0.0624999928\), and the frozen-prior average over all 4,096 translations \(0.0754122497\). Of these frames 3,596 had \(R_g\ge1/2\). The finite hot variation was \(125/1024\) and the second moment \(1.244140625\). The maximum quadrature discrepancy on five selected translated spectra was below \(3.71\cdot10^{-9}\). The translation that carries the prior along reproduced exactly the same false endpoint. These small matrices test the identities and common-carrier code; the asymptotic decision guarantee uses the genuine retained degree and entropy bounds. [Exact convolution, entropy and full-grid checks](../experiments/check_frozen_site_translations_on_the_retained_thermal_curve.py)

On the expanding genuine matrix, the original positive-only row controls realize just the identity visible frame. A balanced carrier with both signs per logical row realizes every frame, and a sublinear-rank set of unmodifiable signs still suffices. A public menu of subexponentially many frames can be defeated by one fixed hot prior. The independent local-stationarity test uses reversible short site moves at a selected temperature. On its connected native control the residual of every small move can be exponentially weak while the correct-orbit integrated loss is wrong. [Signed implementation and random-bit cost](which-signed-controls-realize-site-translations-on-the-retained-sat-rows.md) · [Independent normalized local-update audit](normalized-site-updates-on-the-correct-sat-error-orbit.md)
