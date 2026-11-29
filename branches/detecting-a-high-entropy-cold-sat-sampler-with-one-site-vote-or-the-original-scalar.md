# Detecting a high-entropy cold SAT sampler from local votes and the original scalar

The efficiently sampled false spectrum has a diagnostic on the genuine retained SAT scopes. At weight \(1/256\), any genuine uniform-prior Gibbs law gives a named site a strictly improving flip with probability at most \(1/257\). A hot-uniform site word has probability at least \(1/4\) at every site with independent incident rows. On the strong retained event, a proposed cold law with sublinear site entropy deficit keeps this second probability within \(o(1)\) on average. A joint read of the incident errors thus detects the explicit tracking sampler with constant sample complexity. Two incident bits already give a smaller gap exceeding twice the registered \(0.0012\) numerical tolerance. A separate row-basis bound screens its near-fair integrated answer using just the original scalar interface. [Computable tracking law and its site entropy bound](computing-a-gauge-tracking-thermal-spectrum-on-genuine-sat-site-words.md) · [Independent normalized site-update audit](normalized-site-updates-on-the-correct-sat-error-orbit.md)

## The exact distribution across a site flip

Fix any signing and site \(j\) of degree \(d_j>0\). Let \(K_j\) count failed incident rows on one full named word. Flipping \(j\) takes \(K_j=k\) to \(d_j-k\) and increases the total loss by \(d_j-2k\). The flip is a bijection on the site cube. For the genuine common-weight Gibbs law,
\[
     \Pr(K_j=d_j-k)=w^{d_j-2k}\Pr(K_j=k)\qquad (2k\le d_j).
\]
Consequently \(\Pr(2K_j>d_j)\le w\,\Pr(2K_j<d_j)\le w/(1+w)\), including any mass at ties. At \(1/256\), this is \(1/257\) on every site and every signing. A true sample or a joint distribution on that site's actual incident records suffices to measure the event.

Now test by binary elimination that each used site's incident rows are linearly independent. The genuine minimum dependency size exceeds 128 for sufficiently large inputs on the strong sample event, so the test passes there. Under uniform hot sites the \(d_j\) failed-row bits are independent and fair, even with arbitrary received signs. The probability of a strict failed majority is at least \(1/4\): for odd \(d_j\) it is \(1/2\), and for even \(d_j\ge2\) the central binomial probability decreases from \(1/2\).

Let \(n_a\) be the number of used sites and \(S_j\) the union of the site supports of the rows incident to \(j\). A site \(v\) occurs in at most \(1+59d_v\le7553\) such windows. The relative entropy chain argument from the tracking sampler gives, for every site law \(P\),
\[
 \sum_{j\ {\rm used}} D(P_{S_j}\Vert u_{S_j})\le7553\,D(P\Vert u).
\]
Data processing to the incident failures and Pinsker's bound show that the mean total variation of these joint incident laws from their hot laws is at most
\(\varepsilon_{\rm loc}=\sqrt{7553D(P\Vert u)/(2n_a)}\). The count \(n_a\ge60m/128\) follows from the incidence budget. The same loss bound on local marginals uses the smaller visible entropy deficit if only the proposed error law is specified on the genuine orbit: lift it uniformly in each site fiber. All measured row events are unchanged.

Therefore a proposed law with \(D(P\Vert u)=o(m)\) has a strict failed majority with probability at least \(1/4-o(1)\) for a uniform used site. For a uniform-site choice made after obtaining the word, no extra conditioning on the unknown sample enters. When \(\varepsilon_{\rm loc}\le0.025\), threshold \(0.1\) and \(60\log(2/\delta)\) independent bounded vote observations distinguish it from genuine weight \(1/256\) with error at most \(\delta\) by Hoeffding. Conversely every genuine cold site law on these scopes has
\[
      D(P\Vert u)\ge
       \frac{2n_a}{7553}\left(\frac14-\frac1{257}\right)^2
           > 7.5\cdot10^{-6}m .
\]
This applies to the entropy visible in the error orbit as well. It is an extensive entropy requirement for every signing with the stated local independence. The computed tracking sampler has cold deficit at most \(\log(2/\alpha)=O(\log m)\) when its floor has the certified inverse-polynomial mass. The deterministic-band variant also has sublinear cold deficit. Both are exposed by the vote experiment.

## Two incident row bits from the same full-temperature state

At a uniformly chosen used site, select two of its incident rows independently with replacement. Their signed successes are \(s_1,s_2\in\{-1,+1\}\), where a success is \(+1\). Both bits must correspond to the same Gibbs word. Put \(X=(d_j-2K_j)/d_j\) and \(\gamma=(1-w)/(1+w)\). The flip identity pairs each positive value of \(X\) with the opposite one at relative mass at most \(w\). Thus on a genuine Gibbs word
\[
                   \mathbb E X\ge\gamma\mathbb E |X|
                                   \ge\gamma\mathbb E X^2 .
\]
Conditionally on the word, the two readings have mean \(X\), and their product has mean \(X^2\). For \(w=1/256\) define the bounded score
\[
 Y=\frac{\gamma s_1s_2-(s_1+s_2)/2+\gamma}{1+2\gamma}.
\]
It equals one for two failures, zero for a mixed pair, and \((2\gamma-1)/(1+2\gamma)\) for two successes. Its genuine mean is at most \(\gamma/(1+2\gamma)=255/767\). At hot with independent incident rows \(\mathbb E X=0\) and \(\mathbb E X^2=1/d_j\). The excess over the genuine ceiling is at least
\[
               \frac{255}{767\cdot128}>0.00259737.
\]
The proposed law's average score differs from hot by at most \(\varepsilon_{\rm loc}\). When this is at most \(0.0001\), the two possible means are separated by more than twice \(0.0012\). For example threshold \(255/767+0.00125\) tolerates that numerical error on each law and leaves a positive sampling margin. A reported bit with conditional mean \(Y\) is enough. Individual probabilities at two addresses on separate draws omit the \(X^2\) observation.

## A ceiling for every signing on the registered scalar

The same near-fair false law can be screened even if the apparatus supplies only a random single-row failure at the original random common temperature. Let \(r=\operatorname{rank}A\). Choose a basis of \(r\) rows by elimination. On those rows independently choose the failures with probability \(p=w/(1+w)\), and lift uniformly over the site's solution fibers. Put \(u=1-2p\). For any nonbasis row \(i\), its fundamental dependency has \(1+\ell_i\) rows and intended signed parity \(b_i\). The mean failure of this row under the trial site law is exactly \((1-(-1)^{b_i}u^{\ell_i})/2\). The trial law's site entropy deficit is \(rD(\operatorname{Bern}(p)\Vert\operatorname{Bern}(1/2))\).

At the endpoint \(w=e^{-B}=1/256\), nonnegativity of the relative entropy of this trial law to the genuine Gibbs law bounds the genuine \(F=-\log Z/(Bm)\) above by its trial loss per row plus its site entropy deficit divided by \(Bm\). The basis terms combine to give
\[
 F\le \frac{r}{m}\frac{-\log[(1+w)/2]}B+
           \frac1{2m}\sum_{i\notin{\rm basis}}(1-(-1)^{b_i}u^{\ell_i}).
\]
The expression is input-computable and can use the actual fundamental lengths and signs. Replacing the logarithmic coefficient by \(1/8\) gives a rational upper bound. If the minimum row dependency has size \(d\), all \(\ell_i\ge d-1\). Since at most \(60r\) sites are covered by the basis, and these sites cover all \(60m\) incidences at degree at most 128, \(r/m\ge1/128\). In particular
\[
          F\le \frac12-\frac3{8\cdot128}+\frac12(255/257)^{d-1}.
\]
For \(d\ge2048\), the genuine **4,096-weight grid mean** is below \(0.497193\), including the genuine \(1/8192\) quadrature error. The computed popular-floor law has mean at least \(0.49995\) for all sufficiently large good preparations because its floor is \(m/2-o(m)\). Threshold \(0.49855\) therefore tolerates mean absolute numerical error \(0.0012\) on each side, with a sampling allowance \(0.0001\). This works on either native SAT promise under the stated, controllable restriction event. A sharper estimate uses the signed rational basis certificate per received input. For example \(r/m\ge0.68\) with long fundamental dependencies lowers the ceiling below \(0.246\), which can also test a proposed risk above one quarter. The unrestricted original decision needs precision in the \(0.12\) range; the uniform ceiling alone does not deliver that precision. [Basis certificate and local vote estimators](../experiments/auditing_high_entropy_cold_samples_on_signed_sat_scopes.py)

Exact enumeration checked 1,536 pairs of mirrored multiplicities over all signings of a four-bundle complete graph at three temperatures. On the four-cell tracking control the probability of a strictly improving site at \(w=1/256\) was \(6.03031\cdot10^{-8}\) for genuine Gibbs and \(0.31137818\) for the actual computed candidate. The two-read scores were \(0.32985661\) and \(0.39500792\). A separate length-128 circuit tested both signs of the fundamental dependency against the exact partition formula. The analytic and finite tests use the reference law on exactly the same full matrix. The independent metastable local-update examples need a different entropy or incidence regime; the vote test here has an explicit sublinear-deficit premise. [Exact local and variational comparisons](../experiments/check_local_majorities_and_the_genuine_temperature_ceiling.py) · [Metastable local-update obstruction](normalized-site-updates-on-the-correct-sat-error-orbit.md)

Lean 4.19.0 checks **sideRatio** on integer-weighted flip pairs for every positive integer loss difference and **improvingCap** after including an arbitrary tied mass. For rational \(w=p/q\), weighting each pair by the common base energy and clearing denominators gives exactly this representation of the two sides. Running **lean lean/ColdIncidentVotes.lean** under the pinned compiler reports **propext** for **sideRatio** and **propext**, **Quot.sound** for **improvingCap**. The entropy, two-read and variational bounds are paper proofs. [Lean declarations](../lean/ColdIncidentVotes.lean)
