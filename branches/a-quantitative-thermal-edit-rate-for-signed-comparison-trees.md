# An explicit edit rate for full Gibbs moments on signed comparison trees

At the registered activity \(t=2^{-256}\) on either native printer of the spaced signed SAT lift, suppose a polynomial menu of polynomial-bond tree charts emits the nineteen comparisons on each of at least \(15P/16\) retained stars. Even after informed edits of **one in \(2^{864}\)** of the retained comparison blocks, every full completion matching those edited profiles has
\[
                          C(\pi,Q)\ \ge\ 2^{\,2^{-853}P}
\]
for all sufficiently large \(P\) on the successful socket event. Each chart may choose its own retained stars, signed bases and tree using the input. The same bound holds for polynomial selection after the draws. The constants price the full reverse second moment using a perturbed target law. The separate total-variation result uses the smaller edit rate given by direct finite energy. [Tree chart model and finite probability bound](thermal-comparison-profiles-on-signed-star-trees.md)

## Perturb the original exterior bits

Work on the source marginal, including the pivot bits. For a clause truth triple \(x\), let \(K_t(x)\) be the exact private-summed factor on the chosen printer. The full source marginal \(\pi_0\) is proportional to the product of those factors. The shared anchor gives the same factor in either orientation. Define
\[
 \rho=\max_{i,\ x_i=0}\frac{K_t(x\ \mathrm{with}\ x_i=1)}{K_t(x)} .
\]
Changing one literal from false to true can only repair microscopic clauses at a fixed private word, so each ratio is at least one. The signed lift has exactly \(D/2\) positive and \(D/2\) negative occurrences per original exterior site. Along a flip of one such bit, at most \(D/2\) local factors decrease, each by a ratio at most \(\rho\). Consequently the source weight can fall by at most \(\rho^{D|e|/2}\) after flipping a set \(e\) of exterior bits. This uses the signed balance of the original print. [Registered signed incidence counts](zero-loss-native-moments-on-the-full-signed-regular-sat-reduction.md) · [Exact clause weights and named completions](../experiments/winding_at_signed_five_row_junctions.py)

Independently draw an old source word from \(\pi_0\) and Bernoulli flips with common rate \(0<\theta\le1/2\) on all \(N=60P/D\) exterior bits. We condition the flips on a public event of probability \(g\) defined below, and denote the resulting perturbed source law by \(S\). The conditional flip law is still independent of the old word. Thus \(S\) is a mixture of permutations of \(\pi_0\) and \(H(S)\ge H(\pi_0)\). After conditioning, the expected number of flips is at most \(N\theta/g\). From the weight ratio and the entropy inequality,
\[
     2D_{\rm KL}(S\|\pi_0)\le DN\theta\log_2(\rho)/g
                               =60P\theta\log_2(\rho)/g.                 \tag{1}
\]
All entropies and divergences are in bits. If \(Q_0\) is the proposal's source marginal, projection and Jensen's inequality give
\[
 \log_2 C(\pi,Q)\ \ge\ \log_2 C(\pi_0,Q_0)
    \ \ge\ D_{\rm KL}(S\|Q_0)-2D_{\rm KL}(S\|\pi_0).
\]
Indeed evaluate \(\pi_0(x)^2/(Q_0(x)S(x))\) under \(S\) before applying the logarithm. Thus a controllable entropy cost under the actual target can pay for using a reference with many more distinguishable comparisons.

## Simultaneous entropy under every proposed tree

Use the grouped pieces of each chart from the parent proof. For each of its \(K_j\) nonroot pieces choose \(\ell_{ji}\) pivot columns of the common comparison map, where \(\ell_{ji}\) is the dimension shared with the previous pieces together. These columns correspond to original exterior bits. Their sets \(I_{ji}\) can overlap across pieces and charts. All are fixed before drawing the reference flips. Write \(m=\sum_j K_j\), \(L_\theta=\log_2((1-\theta)/\theta)\), and take
\[
    u=\sqrt{19a\,\log((m+1)(P+1)^2)}
\]
with the natural logarithm in this tail bound. Require at least \(\theta\ell_{ji}-u\) flips on each \(I_{ji}\). Every \(\ell_{ji}\le19b\le38a\). The independent-coin Hoeffding inequality and a union bound give \(g\ge 1-(P+1)^{-2}\), with empty sets imposing no condition.

For a specified common tag \(y\), fix the old source word and all noise bits outside \(I_{ji}\). Invertibility determines one setting on that entire set. If it can pass the conditioning event, its unconditioned probability is at most \(2^{-\ell_{ji} h_2(\theta)+uL_\theta}\), using its minimum flip count. Integrate over the original outside distribution and divide by \(g\). This proves the same maximum-atom bound divided by \(g\) on every tag under \(S\). It uses the probability of the joint event before conditioning, so it permits arbitrary correlations between different required sets in the conditioned noise.

Insert this mass cap into the signed-tree entropy proof. In the notation of that proof it gives
\[
\begin{split}
 \log_2 C(\pi,Q)\ \ge\ 
 &\min_j\big\{(19n_j-r_j)h_2(\theta)-2B_j-n_jh_A(\delta_j)
                      -K_j(uL_\theta-\log_2 g)\big\}\\
 &-K_{\max}\log_2 R-60P\theta\log_2(\rho)/g .
\end{split}                                                            \tag{2}
\]
For selection after seeing all draws add the previous \(\log_2 R\) payment. This accounts both for the realization of the noisy reference and for the chart posterior given the returned source word. The \(B_j\) terms use probability-table bond ranks, including the squared ranks for measured quantum amplitudes.

For fixed \(\theta>0\), \(K_j\le P/a\), \(\log R=o(a)\) and \(\max B_j=o(P)\) make the bond, label and truncation costs \(o(P)\). Indeed \(u/a\to0\). Put \(c=19(15/16)-60/D=8481877/476176\). For fixed \(\delta_j\le\delta<1-1/A\), (2) bounds the lower limit of \(\log_2 C/P\) by
\[
     c\,h_2(\theta)-60\theta\log_2\rho-h_A(\delta).
\]
Maximizing in \(\theta\) gives \(c\log_2(1+\rho^{-60/c})-h_A(\delta)\). A single received exterior edit can change the comparisons of at most \(D\) stars. Hence a budget of \(\delta n_j/D\) such edits also fits the block budget when applied to a consistent emitted profile.

## Original numerical constants

The 24 exact private-weight ratios over printers, truth choices and literal positions satisfy \(t\rho<267/1000\) at \(t=2^{-256}\). The largest scaled ratios round to \(0.2222222222\) bare and \(0.2666666667\) decorated. Exact integer comparisons give
\[
 (267/1000)^{10}2^{19}<1,\qquad
 60(256-19/10)<856c,\qquad c>17 .
\]
Thus \(\rho^{-60/c}>2^{-856}\). On \(0\le z\le1\) the concavity chord gives \(\log_2(1+z)\ge z\). At \(\delta=2^{-864}\), the elementary entropy bound is \(h_A(\delta)\le(864+2+19)2^{-864}\). Substitution gives a lower limit strictly greater than \(2^{-853}\). Every comparison is at fixed activity and precedes the sufficiently-large-\(P\) conclusion.

The checker also compared 3,072 source-weight changes on two signed-balanced native printers at three activities. Thirty-six conditioned mixtures satisfied the entropy direction by exact partial sums of their ordered masses. For three overlapping sets, the truncated finite reference had mass \(305/729\); 3,048 affine atoms obeyed the conditional cap. Sixty-four exponentiated variational comparisons used exact rational arithmetic. [Exact slopes, conditioned flip tests and constants](../experiments/check_thermal_flip_reference_for_signed_star_trees.py)

~~~sh
python3 -B experiments/check_thermal_flip_reference_for_signed_star_trees.py
~~~
