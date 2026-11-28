# How much private randomness must choose the terminal laws?

Consider the connected XOR path with \(k\) independent differences and 24 output copies per difference. Let \(P\) denote either the uniform clean repeated-output law or the fixed-strength physical output marginal. Before each whole block, a controller chooses a label from a countable menu. Its choice probabilities and the menu can depend on all printed clauses, past labels and emitted blocks. The named kernel generates the next block from a product-weighted symmetric binary terminal law, with ordinary summation over hidden sites and with previous observations optionally pinned. Every remaining random choice of kernel is included in the label. The emitted values may come from the kernel's own randomness.

Write \(a_j\) for the probability of the label actually chosen at step \(j\), conditional on the entire preceding control and output history. The budget in bits is \(B=\mathbb E_Q\sum_{j=1}^k-\log_2 a_j\). It charges the conditional Shannon entropies under the sampler's actual distribution, including paths that fail to resemble the target. For the clean moment or the full physical moment with any completion, respectively,
\[
 B\ \ge\ \frac{k}{8}
      \left(C^{-1/2}-3\,2^{-k/8}\right)_+^2 .                         \tag{1}
\]
Consequently, for \(1\le M\le k^D\) and any fixed \(D\), the minimum budget for \(C\le M\) is \(\Theta(k/M)\) on both targets. Bounded moment requires linear expected private label entropy. A polynomial moment can coexist with vanishing expected label entropy. The upper construction for the physical target uses its exact marginal probabilities. [Connected family and fixed strengths](product-weights-on-repeated-terminal-witnesses.md#transfer-to-the-full-positive-spin-law) · [Finite menus and segment counts](refreshing-terminal-laws-on-the-xor-path.md)

## Truncating the information in a causal trace

Let \(\nu\) be a product over whole blocks. Suppose the affinity \(H(\nu_j,K)=\sum_x\sqrt{\nu_j(x)K(x)}\) is at most \(d\) for every available conditional block kernel \(K\) at every reachable history. Let \(Q_{\le L}\) be the output subprobability of traces with \(\prod_j a_j\ge2^{-L}\). For every \(L>0\),
\[
 H(\nu,Q_{\le L})\le 2^{L/2}d^k,\qquad
 \|Q-Q_{\le L}\|_1\le B/L.                                          \tag{2}
\]
For a fixed output \(w\) and label trace, put \(A=\prod_j a_j\) and \(T=\prod_j K_j(w_j)\), both evaluated on this history. On a retained trace, \(\sqrt{AT}\le2^{L/2}A\sqrt T\). Take the square root of the sum of the retained \(AT\)'s, use subadditivity, and then sum against \(\sqrt{\nu(w)}\). After removing the retention condition the sum is
\[
 2^{L/2}\sum_{w,\ell}\prod_{j=1}^k a_j\sqrt{\nu_j(w_j)K_j(w_j)}.
\]
At any fixed preceding history the sum of the next factor over its label and block output is at most \(d\), because the \(a_j\)'s sum to one before the block is seen. Backward induction gives the first bound. Zero-probability histories contribute zero and nonnegative summation covers countable menus. Markov's inequality for the nonnegative realized information gives the second bound. For any probability \(P\), Cauchy–Schwarz gives \(H(P,Q-Q_{\le L})\le\sqrt{B/L}\).

## An upper comparison on the full physical output

Use \(N\le1536k\) selectors, \(u=\lambda\rho^{2a}\le2^{-95}\) and \(\rho^2\le2\) from the ring comparison. At every Boolean word, its weight after integrating the ring is at most \(\rho^2 U_*u^V\), where \(V\) counts body violations. Clean active words alone contribute \(2^{N+k+1}U_*\) to the physical partition. Fix an output \(w\) throughout the upper sum. Rounding the selectors to their majority changes none of its bits. A minority set of size \(s\) costs at least \(s\) extra violations for every fixed choice of the other bits. Summing those sets costs at most \((1+u)^N\) for each homogeneous chart. [Pointwise bridge and selector comparison](sampler-counterexamples.md#transferring-the-uniform-code-to-the-physical-ring)

In the active chart each XOR packet has two possible output weights after summing its four gate bits. They are \((1+u)^3(1+u^2)\) for a correct copy and \((1+u)^3\,2u\) for an incorrect copy. The normalized active output law \(\nu\) draws independent fair path differences, then independently flips each copy with probability \(p=2u/(1+u)^2\). Every difference vector has two vertex preimages. The active partition is \(2^{N+k+1}(1+u)^{120k}\). The passive homogeneous partition is at most \(2^N\). Dividing the two upper sums by the clean lower partition gives a positive measure \(\eta\) such that, pointwise,
\[
 \pi_{\rm out}\le \beta\nu+\eta,\qquad
 \beta=2(1+u)^{1656k},\qquad
 \|\eta\|_1\le 2^{-k}(1+u)^{1536k}.                                 \tag{3}
\]
This comparison keeps the active copy errors at fixed positive strength.

For any allowed block kernel, its first three sites have squared affinity at most \(12/17\) with a fair repeated triple. Projecting from the entire block onto these three sites can only increase affinity. Under \(\nu\), conditional on no flip at these sites the triple is fair and repeated. The chance of a flip is at most \(3p\). Subadditivity of the square root and Cauchy–Schwarz therefore give \(d\le\sqrt{12/17}+\sqrt{3p}\le6/7\). Indeed the two terms are at most \(17/20\) and \(1/140\). The clean case has \(p=0\). [Binary three-site inequality after arbitrary pinning](binary-three-site-exchange-gap.md)

Apply (2) to the retained traces with \(L=k/8\). For the first summand of (3) the affinity contribution is at most \(\sqrt{2}(1+u)^{828k}2^{k/16}(6/7)^k\). The passive upper measure contributes at most \(2^{-k/2}(1+u)^{768k}\). The inequalities \((7/6)^5>2\) and \((1+u)^{128\cdot828}<2\) bound their sum by \(3\,2^{-k/8}\), using \(1/5-1/16-1/128>1/8\). In the clean case (2) alone gives the same estimate. Adding the discarded-trace contribution proves
\[
 H(P,Q)\le \sqrt{8B/k}+3\,2^{-k/8}.
\]
Projection only decreases the relative second moment. On the output space Hölder's inequality applied to \(P=(P^2/Q)^{1/3}(\sqrt{PQ})^{2/3}\) gives \(C(P,Q)\ge H(P,Q)^{-2}\), with an infinite moment if a target atom is missing. This proves (1). [Rényi divergence and order monotonicity](https://arxiv.org/abs/1206.2459)

## A rare choice attains the budget

For \(s=1/M\), choose a default label with probability \(1-s\). Otherwise draw \(w\) from \(P\) and choose a label that deterministically writes it, with no more random label choices. A twisted zero matrix realizes any point mass. The output law dominates \(sP\), so \(C(P,Q)\le M\). For the physical target complete the remaining variables from their exact conditional distribution, giving the same moment on the whole ring. The choice entropy is \(h_2(s)+sH(P)\), where \(H(P)\le24k\) physically and \(H(P)=k\) on the clean code. Since \(h_2(s)\le s\log_2(e/s)\), this is \(O(k/M)\) throughout the stated polynomial range. On the clean target, taking an off-code default gives exactly \(C=M\). This construction establishes an information bound. Computing the physical label probabilities and completing the remaining spins are separate operations.

Allowing a fresh law between individual copies changes the answer. With the three fixed laws that write a fair bit, a zero or a one, a deterministic controller emits the first bit of each clean block fairly and copies it at all later sites. It has \(C=1\) and \(B=0\). With prefix-dependent product biases taken from the exact physical one-bit conditionals, deterministic choices also attain \(C=1\) physically. The before-block condition in (1) prevents the controller from basing its selection on the bit it is about to repeat.

The finite check enumerates adaptive labelled traces, reconstructs the output-resolved XOR weights directly from the clause guards, and compares the noisy path law to an independent sum over vertex assignments. [Reproducer](../experiments/terminal_choice_entropy.py)

    python3 -B experiments/terminal_choice_entropy.py
