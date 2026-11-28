# Checking the free copy of the fixed-strength endpoint ring

A draw from the augmented endpoint ring gives a verifiable search result on every YES. Keep only the central variables \(z\) of the second SAT copy and count failures of the old clauses at \(z\). If there are \(s\) incidence clauses in that copy and \(g\) is its published NO gap, then
\[
 \Pr_{\rm YES}\{\operatorname{loss}(z)\ge gs/2\}
          \le 8\,2^{-3N/64}.
\]
Every NO center word has loss at least \(gs\). The bound holds on all sufficiently large inputs of the proper doubled reduction, at every originally permitted fixed strength and for every original ring order covered by the endpoint construction. It applies directly to both the fresh-pair realization and the single-ring splice. No accept/reject correction is needed to read the central word. [Endpoint ring and its two realizations](a-fixed-strength-port-readout-from-the-two-window-endpoints.md) · [Clamped mass bounds](anchoring-one-port-array-on-the-complete-reduction.md)

## Moving a loss event through the endpoint comparison

Write \(p_\star=p_K\) for the all-one-window endpoint and \(Z_\star\) for its original clamped mass. Here \(K\) counts window ports and \(N\) counts original selectors. Let \(w(x)\) count the ones of the first-copy port array \(x\) and \(v(x)\) its minimum first-copy incidence loss over the centers. A change of one port changes \(w\) by at most one and \(v\) by at most two, by the formula for failed old tests plus central minority counts. We have \(w(p_\star)\ge v(p_\star)\). Set \(\kappa=\log_2(1/\lambda)\).

Let \(H_u\) denote the event \(\operatorname{loss}(z)\ge u\). At every second-copy incidence word, old loss at its centers is bounded above by its incidence loss. Conversely, taking every port equal to its center achieves the old loss. In particular \(H_u\) guarantees at least \(u\) failed second-copy incidence clauses. These statements allow real \(u\) with the ordinary integer-valued test.

Let \(Z_{H_u}(x)\) be the original clamped mass restricted to this event. For a common compiler factor \(B\), the passive part is at most \(BC_P^N\lambda^{w(x)}\) and the active part is at most \(BC_A^N\lambda^{v(x)+u}\). A satisfying extension in the second copy gives \(Z_\star\ge B2^N\lambda^{v(p_\star)}\) on YES. The original constants satisfy \(C_P/2<0.51\) and \(C_A/2=2\rho^{D_0}(1+\zeta)<2.021\). If \(x\) is within \(h\) port flips of \(p_\star\), these estimates give
\[
 \frac{Z_{H_u}(x)}{Z_\star}\le
 \lambda^{-2h}\left[0.51^N+(2.021)^N2^{-\kappa u}\right].             \tag{1}
\]
The passive contribution uses \(w(x)\ge w(p_\star)-h\) and the active contribution uses \(v(x)\ge v(p_\star)-2h\). No probability of a particular witness enters this inequality.

Work in the one-majority sector of the new expander. Its minority set \(S\), including possible padding sites, and its outside pin errors \(D\) give \(h=|S|+|D|\) as an upper bound on actual port flips. The endpoint proof bounds the augmented weight at these defects, divided by the clean one-endpoint weight, by \(\rho^3(8\lambda)^h\). Its raw input to this bound was exactly \(\lambda^{-2h}\). The remaining factors compare only new controls. For the event \(H_u\) insert (1) in place of the raw input. In the single ring the two connector bounds hold for each tuple of old and new endpoints and hence also after restricting the **old** center word. Their ratio costs the same one factor \(\rho^3\). For fresh pairs this factor is one. The hot-sector normalizer is at least the clean endpoint weight. Summing the available supports gives
\[
 \Pr(H_u\mid\text{new majority one})
 \le\rho^3(1+8\lambda)^{4N}
                \left[0.51^N+(2.021)^N2^{-\kappa u}\right].           \tag{2}
\]
The exponent \(4N\) bounds the number of new expander sites plus outside ports. The bound thus applies before any rejection step. The separate splice correction restores the exact original residual conditional on the accepted port word.

On YES the probability of new majority zero is at most \(4\,2^{-\kappa K/64}\), where \(\kappa K\ge3N\). For \(u=gs/2\), the original coarse size limit \(N\le32s\) and \(\kappa g\ge96\) give \((2.021)^N2^{-\kappa u}<0.72^N\). Since \(\rho^3<2\) and \((1+8\lambda)^4<1.001\), (2) is at most \(4(0.721)^N\). Adding the probability of the wrong majority proves the first display.

## Precision needed of a proposed center-word generator

Let \(\pi_2\) be the second-center marginal. A uniform polynomial-time generator with total variation error at most \(1-1/q(N)\) from \(\pi_2\) on every YES, for a fixed polynomial \(q\), has inverse-polynomial probability of passing the verified test for all sufficiently large inputs. On NO no output can pass, regardless of the generator's accuracy. Amplification therefore puts SAT in BQP for a quantum generator, or in RP for a classical one. The classical conclusion implies NP = RP. Under the external premise P = BQP, the quantum conclusion would give P = NP. Generating the endpoint bit accurately on YES alone would not give this certificate: the constant output one has that property without providing any center word.

There is also a guarantee for generators that corrupt many of the sampled bits. In the proper three-literal frontend \(s=7m\) for \(m\) old clauses. There are at most \(12m\) raw sites after doubling and \(14m\) raw clauses, so the square allocation gives \(N\le\lceil\sqrt{26m}\rceil^2\le28m=4s\) for all sufficiently large \(m\). Applying (2) with \(u=2N/\kappa\) gives
\[
  \Pr_{\pi_2}\{\operatorname{loss}(z)\ge 2N/\kappa\}
       \le 8\,2^{-3N/64},\qquad 2N/\kappa\le gs/12 .
\]
Let \(d_i\) be old occurrence counts. If on YES there is a coupling of the proposed word \(Y\) with \(Z\sim\pi_2\) for which
\[
             \mathbb E\sum_i d_i{\bf1}_{Y_i\ne Z_i}\le 7gs/8,
\]
then the old clause loss of \(Y\) has mean at most \(23gs/24+8m2^{-3N/64}\). Changing bit \(i\) changes at most \(d_i\) tests. Markov's inequality now gives \(\Pr(\operatorname{loss}(Y)<gs)\ge1/24-o(1)\). Only \(Y\) is needed to run the verifier. The stated coupling is a sufficient accuracy guarantee, and the noise may be dependent on the word or concentrated at selected sites.

A greedy incidence forest of whole printed clauses followed by an exact uniform satisfying assignment has exponentially small probability of reaching even \(gs\) on a connected proper YES family. The construction uses the same occurrence splitting, ternary padding and final gauge as this verifier. [Counterexample and implication solver on the same input](sampling-a-forest-of-printed-sat-clauses.md)

## A computable reference for the augmented partition

Let \(Z_{\rm aug}\) be the full augmented partition and \(Z_P\) its restriction to **original** passive selector majority. Dropping the active term in (1) gives the same hot-sector bound for the entire original-passive event, with just \(0.51^N\) in brackets. Adding the wrong new-majority probability shows
\[
       Z_P/Z_{\rm aug}\le 6\,2^{-3N/64}\qquad\text{on YES}.
\]
On the specified proper complete image the two exact endpoint comparisons on NO give \(Z_P/Z_{\rm aug}\ge1-2^{-4N}\) for all large inputs. The passive law is exactly samplable at both promises on the elementary packet layout. [Passive gas and exact NO algorithm](passive-and-no-sampling-on-the-augmented-port-window.md)

On that layout \(Z_P\) has a deterministic constant-relative approximation. Use the two passive chart prefactors multiplied by their dilute gas partition counts, calculated to fixed small relative error by certified insertion ratios. The only double representation or excess mass comes from failing the canonical global majorities. The probability of such a rejection in either chart is at most \(4r/(1-64^2r)\), \(r=2^{-28}\). Thus the sum of the two unfiltered chart weights is within a factor \(1/(1-4r/(1-64^2r))\) of the retained mass. Restore the known common transfer scales. This already gives additive error less than one bit in \(\log_2 Z_P\), with no ultra-high-precision partition estimate. [Chart ratio enclosures](exact-chart-choice-from-small-insertion-ratios.md)

Consequently an estimator on both promises for \(\log_2 Z_{\rm aug}\) to additive error \(N/64\) would decide SAT by subtracting the computed passive log partition. On YES the true contrast is at least \(3N/64-\log_2 6\); on NO it is at most \(-\log_2(1-2^{-4N})\). Threshold \(3N/128\) separates the estimates for large \(N\). This asks for an additive error linear in the number of original selectors and uses a partition reference computable from the same augmented instance.

The endpoint prior and the local splice rejection control the relation to the original model. An algorithm for generating the second-center words on all YES inputs remains open. The independent checker compares event-restricted original and augmented native transfers on 1,024 raw configurations, 96 conditional-odds bounds, and six exactly corrected residual event cells. Short repetitions exercise the finite physical identities. Run `python3 -B experiments/free_copy_from_augmented_window.py` for the controls and the rational estimates used in (2). [Finite checker](../experiments/free_copy_from_augmented_window.py)
