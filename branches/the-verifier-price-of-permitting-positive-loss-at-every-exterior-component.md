# The verifier price of permitting positive loss at every exterior component

**Theorem, November 29, 2026 UTC.** Take the unchanged compact distinct-contact 15+15 SAT reduction at \(\eta=2^{-25}\), with \(s\) ordinary clauses and \(P=s/30\) pivots. Assign any nonnegative integer ceiling \(d_C\) to each exterior component. Its bad event is that the **actual minimum loss** at its named pivot boundary exceeds \(d_C\). Join two components when a common pivot is essential to both threshold events and its activation directions oppose. Use a full-support product prior on the pivots and the true marginal event probabilities. Even satisfying just the two-vertex inequalities of Shearer's criterion forces the following total ceilings on both SAT promises.

| Smallest permitted probability of either pivot bit | Necessary \(\sum_C d_C/s\) |
| --- | --- |
| \(1/2\) | \(>0.115690\) |
| \(0.45\) | \(>0.107470\) |
| \(0.40\) | \(>0.096876\) |
| \(99/256\) | \(>0.093873\) |
| \(1931/5000=0.3862\) | \(>0.093754\) |

Every entry exceeds the strict verifier threshold \(3/32=0.09375\). The ceiling, every local truth table, all signs and the bias magnitudes can depend on the complete input. This rules out an arbitrary redistribution of the allowed verifier loss as an escape for such moderate priors. Under **any** prior with total ceilings at most \(3s/32\) and passing the two-event tests, the average absolute bias away from one half exceeds \(0.04388\). More than 6.1% of the pivots must put one value below 0.45, and more than 1.56% must put one value below 0.40. At fair bits and verifier-sized ceilings, a vertex cover of the mutually opposed failures above probability one half must contain **more than \(0.1755s\) rows**. Greedy matching consequently exhibits at least \(0.08775s/w\) component-disjoint failing pairs at maximum component size \(w\). [Original zero-loss resampling question](what-a-whole-component-resampling-prior-reveals-about-the-sat-word.md) · [Compact reduction and true binary minima](choosing-compatible-local-words-on-the-complete-balanced-printer.md)

## Inessential rows can all be activated at once

Let \(f_C(A)\) be the minimum binary loss when precisely the row set \(A\) is active, and \(D_C(y)\) the rows on which both exterior literals are false at \(y\). Thus \(f_C(A)=\min_y |A\cap D_C(y)|\) and \(\tau_C=\min_y|D_C(y)|\). Each component has distinct pivot names, so the indicator of \(f_C>d_C\) is increasing in its literal activation bits. A row is essential if some one-bit change toggles **this particular threshold**. Compute these indicators and all their influences by exact enumeration on the original component widths.

Let \(R\) be the components with failure probability above one half, \(L\) the rest, \(U\) any vertex cover of the opposite-essential edges in \(R\), and \(I=R\setminus U\). Let \(p=m_I/s\) be the row fraction in \(I\). At a pivot there is only one sign among all its essential occurrences in \(I\). Choose that sign and choose either when no occurrence there is essential. Let \(B\) be the rows in \(I\) carrying the selected sign. Every other row in \(I\) is inessential, including when the same pivot is essential elsewhere. Write \(b=|B|\).

For any \(C\in I\) and any exterior word \(x\), activate all rows outside \(D_C(x)\). The boundary admits \(x\) at cost zero. Now activate all rows outside \(B\) too. The threshold indicator still permits the boundary, because each added coordinate is inessential at every boundary. Only \(B\cap D_C(x)\) could remain inactive. Every exterior filling therefore incurs at least \(\tau_C-|B\cap D_C(x)|\) loss there. Averaging over fair private exterior bits \(x\), each row is critical with probability one quarter. This gives
\[
               \sum_{C\in I}d_C\ \ge\ \sum_{C\in I}\tau_C-b/4 .        \tag{1}
\]
The proof uses the signed unateness of these threshold events. General common Horn outer relations need only permit suitable meets of feasible boundaries and have a different lower bound. [Earlier worst charges for paid Horn relaxations](the-original-loss-of-the-least-horn-relaxation-on-the-complete-compact-input.md)

## A lower quantile at every remaining component

Let \(q_v\) be the prior probability of bit one. Choose a floor parameter \(\lambda\in(0,1/2]\) and measure the total excess bias
\[
       H_\lambda=\sum_v (\,|q_v-1/2|-(1/2-\lambda)\,)_+ .
\]
For \(C\in L\), the union over all \(2^{n_C}\) exterior words of the events that the word loses at most \(d_C\) has probability at least one half. One such word \(y\) has event probability at least \(2^{-n_C-1}\). Choose any \(\tau_C\) of the rows in \(D_C(y)\). Their active count \(N\) is a sum of independent bits on actual distinct contacts. Its mean is at least \(\lambda\tau_C-h_C\), where \(h_C\) is the sum over the chosen rows of the positive deficits of their activation probabilities below \(\lambda\). Since \(\Pr(N\le d_C)\ge2^{-n_C-1}\), the one-sided Hoeffding inequality gives
\[
        d_C\ge\lambda\tau_C-h_C-\sqrt{\tau_C(n_C+1)\ln2/2}.
\]
This also holds at \(\tau_C=0\). Only one literal sign of each pivot has activation probability below \(\lambda\), with exactly fifteen occurrences in the entire formula. Thus \(\sum_L h_C\le15H_\lambda\). Also \(\sum_L\tau_C\le m_L/4\), and \(\sum_L(n_C+1)\le3n_E/2\) since each component contains at least two sites. With \(n_E\le40\eta s\), Cauchy–Schwarz bounds the sum of square-root errors divided by \(s\) by \(\sqrt{(15/2)\eta\ln2(1-p)}\). The full nonnegative deficiency \(\sum_C(m_C/4-\tau_C)\le18\eta s\) pays for the deficiencies in (1) and in the low-event bound together. [Hoeffding, JASA (1963)](https://doi.org/10.1080/01621459.1963.10500830) · [Bulk inequalities on the received clauses](choosing-compatible-local-words-on-the-complete-balanced-printer.md)

## The exact signed mark profile at a prescribed row fraction

Mark all sites of components in \(I\) and no others. At pivot \(v\) write \(Y_v\) for the difference of its positive and negative marked side counts. Then \(b/s\le[p+\sum_v |Y_v|/s]/2\). For \(X,X'\) independent \(\operatorname{Bin}(15,p)\) define \(j(p)=\mathbb E|X-X'|/30\). The original compact printer obeys
\[
                     \frac1s\sum_v|Y_v|\le j(p)+81\eta .                \tag{2}
\]
The mark fraction matters for nearly symmetric priors. Taking a uniform maximum over all fractions loses part of the final verifier margin.

Here is the transfer in (2). In the independent signed-list reference experiment, condition on the folded old pivot and the common preceding exterior coloring. The two mark counts are independent binomials with parameters \(u_+,u_-\). Before trimming the mark on the first unsigned exterior address has the same mean at both pivot signs. Equal-fraction trimming and the actual weighting give \(\mathbb E|u_+-u_-|\le r/(1-r)\), \(r\le\eta\). The normalized absolute difference at the final print and the reference differ by at most \(40\eta\), by the published signed mark comparison. For the single mark on the first address, average the thirty first-slot indicators. This bounded function of the same marks has the same transfer estimate. Its final mean is \(p\), since both endpoints of each retained row are marked together. These statements hold for arbitrary final component markings. They use the injective star, square-cloud and color-table comparisons including the final joins and degree disclosure. [Two signed-list estimates and the \(40\eta\) transfer](the-original-loss-of-the-least-horn-relaxation-on-the-complete-compact-input.md) · [First-address marking on the original reduction](horn-orientations-of-feasible-pivot-boundaries-on-the-compact-balanced-printer.md)

Couple both binomials to common parameter \(u=(u_++u_-)/2\). The change in normalized mean absolute difference is at most \(|u_+-u_-|/2\). The function \(j\) is one-Lipschitz by coupling the thirty Bernoulli entries. It is also concave and symmetric on \([0,1]\). Indeed \(\pi^{-1}\int_0^\pi(1-\cos kt)/(1-\cos t)\,dt=|k|\) for integers \(k\), by integrating the squared finite geometric sum. The expected cosine for \(X-X'\) is \([1-2p(1-p)(1-\cos t)]^{15}\). The base is nonnegative. For each \(t>0\) the integrand defining \(j\) is increasing and concave in \(p(1-p)\), hence concave in \(p\). Jensen's inequality and \(|\mathbb E u-p|\le40\eta\) now give (2), including the trimming and final-star corrections.

Adding the high and low estimates yields the general bound
\[
\begin{split}
\frac{\sum_C d_C}{s}&\ge F_\lambda(p)-\frac{H_\lambda}{2P}
                 -\frac{1}{s}\sum_{C\in U}(\lambda m_C/4-d_C),\\
F_\lambda(p)&=\frac{\lambda}{4}+
       (1/8-\lambda/4)p-\frac{j(p)}8
       -\sqrt{(15/2)\eta\ln2(1-p)}-(18+81/8)\eta .
\end{split}                                                            \tag{3}
\]
For any data passing the two-vertex tests use \(U=\varnothing\). Under a genuine pivot floor \(\lambda\), \(H_\lambda=0\). For general priors the required excess follows by subtracting \(3/32\) and multiplying by two. A pivot below floor \(\lambda\) contributes at most \(\lambda\) to \(H_\lambda\). For arbitrary verifier-sized fair data the last term in (3) prices any cover and is bounded above in absolute benefit by \(m_U/(8s)\). Each edge of \(R\) violates the polynomial \(1-\Pr(E_C)-\Pr(E_D)>0\).

The table uses an integer certificate on 4,000 equal intervals. In each interval take the left endpoint for the nonnegative linear coefficient and for the upper square-root error, using \(\ln2<0.694\). Use the larger of the two endpoint \(j\)-values. Symmetry and concavity give monotonicity on each side of the mesh point \(1/2\). The two binomial counts use integer numerators and common denominator \(4000^{30}\). Integer square roots rounded upwards at \(10^{-11}\) precision give rigorous lower values. The checker also compares the threshold-specific inessential changes, low-probability deficits and signed reference mixtures with actual finite tables. The local checks covered 299,808 threshold boundaries, 93 half-mass quantiles, 372 excess-bias comparisons and 507 reference mixtures. A general constructor for the strict word on reduced YES instances remains open. [Rational margin certificate and literal checks](../experiments/check_cost_of_avoiding_local_loss_ceilings.py)
