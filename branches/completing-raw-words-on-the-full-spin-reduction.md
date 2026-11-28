# What remains after fixing only the raw word on the full SAT reduction

Let \(X\) denote the original Boolean variables of the bounded-occurrence gap formula printed by the IS reduction, before adding its private gates, rewards, selectors and ternary spins. Two facts hold on the complete reduction image.

* At common sufficiently strong fixed compiler constants, given **any** raw word \(x\), one can sample the full physical conditional given \(X=x\) exactly in expected polynomial time and deterministically approximate its unnormalized marginal weight \(W(x)\) to any prescribed relative accuracy in time polynomial in input length and inverse accuracy.
* Already at the original separation constants, on **every YES** the physical marginal \(\pi_X\) assigns at most \(0.55^N\) to words with at least half the NO violation threshold. Here \(N\) counts selectors. Consequently a sampler can incur linear forward relative entropy to \(\pi_X\) and still return a verifiably passing raw word with constant probability.

The first statement removes physical completion and raw atom evaluation as additional computational requirements at these strengths. The remaining search over raw words has the following quantitative hardness guarantees. [IS reduction and constants](interior-selector-marginal.md) · [Previous selector heat bath](positive-selector-polymers.md)

For the original Margulis selector square, the weighted-neighborhood argument extends the first statement to every original fixed choice of strengths and every private-edge order. It also allows the attached XOR padding to be generated after fixing only the old word. [Uniform clamped-word bound](completing-the-padded-physical-ring-from-its-old-sat-word.md)

## Raw atom weights and exact conditionals

Fix \(x\) throughout both homogeneous charts. The two private choices per clause can be summed independently, as can each reward. Thus \(H_b(x)\) is exactly computable in polynomial bit time, for arbitrary clause overlap. Generate these private values with independent local seeds at reference selector \(b\), then generate isolated physical endpoint pairs at the actual selector and Boolean controls. The component graph needs only selector and bridge vertices. Fixing the raw word eliminates every shared raw seed. The input bit at each raw occurrence has become an ordinary constant. At fixed body repetition the host degree grows polynomially in selector coupling multiplicity. On an allowed component the augmented weight is bounded pointwise by \(q^{|S|}\kappa^{|T|}\), uniformly in \(x\). Both the counting and the pointwise large-component rejection proof apply with chart prefactors \(H_b(x)\). The mandatory majority test makes the conditional exact. Relative counting uses the exponentially small wrong-majority error, with exhaustive Boolean summation and ternary transfer for precisions exponentially small in \(N\). All common edge and bridge factors are known and can be reinstated in \(W(x)\). This construction fixes only \(X\), leaving every private gate and reward random. [Exact rejection](causal-polymer-rejection.md) · [Deterministic counting and precision cutoff](regeneration-blocks-for-physical-cycle-sampling.md#exact-samples-and-deterministic-probe-estimates) · [Mann and Waite, Theorem 1, external preprint](https://arxiv.org/html/2512.10134v1#S3)

In particular any source generator \(Q_X\) now has a constructive completion \(Q_X(x)\pi(a\mid x)\) for the remaining variables \(a\), with full relative second moment **exactly** \(C(\pi_X,Q_X)\). This follows by summing the squared likelihood ratio conditional on \(x\), with the usual infinity convention for missing support. Sampling the completion requires neither evaluating \(Q_X(x)\) nor knowing the total unrestricted partition \(\sum_x W(x)\).

## A low-loss word from a sampler on the complete image

Let \(m\) count original clauses, \(\gamma m\) be the NO lower bound, and let \(B\) consist of the raw words with at least \(\gamma m/2\) failures. On YES one satisfying word in the all-one selector sector gives partition at least \(b_-^M 2^N\) in the compiler's reduced units. The fixed-word minority comparison, summed over flip sets, inflates either corresponding homogeneous mass by at most \((1+\zeta)^N\), including when restricted to \(B\). The bridge factor in a homogeneous partition is at most \(b_+^M\), with \((b_+/b_-)^M\le1.01^N\). For the passive chart use the whole isolated mass bound \((1+\lambda)^{2N}\). In the active chart, on \(B\) every private completion incurs at least \(\gamma m/2\) body violations. There are at most \(2^{2N}\) nonselector completions including the raw word. Thus
\[
 \pi_X(B)\le
 \left[\frac{1.01(1+\zeta)(1+\lambda)^2}{2}\right]^N+
 \left[1.01(1+\zeta)\,2\lambda^{\gamma/32}\right]^N
 \le 0.52^N+0.26^N\le0.55^N .
\]
Indeed \(m\ge N/16\), \(4\lambda^{\gamma/16}\le1/16\), \(\lambda\le1/(200\Delta^2)\), \(\zeta\le1/(100\Delta^2)\), and the reduction ensures \(N\ge16\). The passive contribution is included even if the all-zero raw word fails many clauses. The low-loss event is checked by counting the raw input clauses on the sampled word.

Set \(c_*=-\log 0.55\) with natural logarithms. Binary data processing gives, for every distribution \(Q\) on raw words,
\[
 D(Q\|\pi_X)\ge Q(B)c_*N-\log 2.
\]
If a uniform polynomial-time sampler on every YES satisfies \(D(Q\|\pi_X)\le(c_*-\epsilon)N\) for any fixed \(\epsilon>0\), a draw beats half the NO threshold with probability at least \(\epsilon/c_*-\log(2)/(c_*N)\). Small inputs can be exhausted. Repetition and actual clause checks decide SAT with one-sided error. Classical generation gives \(\mathrm{NP}=\mathrm{RP}\). Uniform quantum generation gives SAT in BQP and hence \(\mathrm P=\mathrm{NP}\) **under the external premise** \(\mathrm P=\mathrm{BQP}\). A sampling implementation may spend any fixed total-variation error smaller than half the eventual success bound. NO needs no distributional guarantee because none of its words can pass. With the reverse importance moment instead, Cauchy–Schwarz gives \(Q(B^c)\ge(1-0.55^N)^2/C(\pi_X,Q)\). Thus even a sample-only quantum circuit with polynomial YES source moment suffices, without probability readout or coherent preparation of the ancillary physical law.

If \(D(Q\|\pi_X)=o(N)\) uniformly on YES, the expected raw loss is at most \(\gamma m/2+o(m)\). A deterministic constructor of the individual clause failure probabilities of such a genuine word law on YES can distinguish the cases by their sum, provided its outputs on NO are the marginals of some genuine law there as well. Uniform deterministic additive approximation to the *sum* within \(\gamma m/8\) suffices. The resulting deterministic SAT decision also yields an upstream satisfying assignment by self-reduction. Contextual local tables alone do not enforce the NO lower bound on that sum. [Explicit contextual counterexample](contextual-source-projection.md)

## A converse for the linear entropy tolerance

On this particular reduction, SAT in BQP is equivalent to a uniform polynomial-time quantum source sampler satisfying \(D(Q\|\pi_X)\le 0.57N\) on every YES, with the harmless convention of solving finitely many small inputs directly. The corresponding classical randomized equivalence is SAT in RP. Sufficiency follows since \(0.57<-\log 0.55\). For necessity, we bound the surprisal of a satisfying word, retaining all contributions to the physical mass.

At fixed raw \(x\), an active private gate and its trailing clause contribute at most \(1+\lambda\) after summing its two states. One state violates a gate row and the other has weight at most one. Each reward contributes two in the active phase. With the zero-majority bound above this gives, for the full partition \(Z\) and \(W_*=b_-^M 2^N\),
\[
 \frac{Z}{W_*}\le 0.52^N+
  [1.01(1+\zeta)2^{3/4}(1+\lambda)]^N\le 1.74^N.
\]
Indeed \(n\le3m\) raw variables and \(n+m\le N\) imply \(n\le3N/4\). The last inequality follows from the displayed compiler bounds and \(N\ge16\). Each perfect raw word has \(W(x)\ge W_*\), so its surprisal is at most \(N\log1.74\). Every raw word has \(W(x)\ge W_*\lambda^m\) because its correct active gate states incur at most one violation per original clause and the rewards remain free.

A SAT decision algorithm can find a perfect assignment of the printed satisfiable formula by self-reduction with amplified calls. Verify the resulting word and return zero on failure. With failure probability at most a sufficiently small constant \(\beta\), the resulting law has
\[
 D(Q\|\pi_X)\le\mathbb E_Q[-\log\pi_X(X)]
 \le N(\log1.74+\beta\log(1/\lambda))\le0.57N.
\]
This permits a distribution over many satisfying outputs. The verification and amplification apply to both the RP and BQP procedures. Using an NP decision oracle gives the stronger conclusion of simultaneous multiplicative accuracy at every full physical atom, including rare atoms. Calibrated affine hashing applies to the polynomial-bit expansion of the positive integerized weights. Simulating this oracle by a SAT algorithm proves the converse even for near-pointwise quantum generation. The construction of an oracle-free circuit remains open. [Isolation proof and primary references](isolating-weighted-physical-configurations.md)

## The coarse raw optimization problem

Write \(W_*=2^N b_-^M\) in the same reduced units as \(W\). The low-loss proof actually bounded the **unnormalized** bad mass by \(0.55^N W_*\) on every input. Only its final normalization used a YES witness. On YES some satisfying raw atom has weight at least \(W_*\). On NO all raw atoms together weigh at most \(0.55^N W_*\). This gives the following search and value gaps at the original separation constants.

* On YES, any word within \(cN\) of the optimum log weight beats half the NO loss threshold for fixed \(c<-\log 0.55\). A deterministic polynomial algorithm returning such a word on every YES implies \(\mathrm P=\mathrm{NP}\). Its atom-score oracle is already deterministically implementable to bounded additive error at the common counting constants.
* A deterministic estimate of the maximum log weight within \(cN\) on all inputs also implies \(\mathrm P=\mathrm{NP}\) for fixed \(c<-(\log 0.55)/2\). Use the midpoint of the YES lower and NO upper bounds on the log scale. The physical normalization common to all words is known. Both claims concern optimization of unnormalized raw atom weights.

**The leading optimization constant.** For every fixed \(0<\xi<\log(2)/2\), one can choose common, sufficiently strong, fixed compiler parameters so that word search within \((\log 2-\xi)N\) of the optimum is SAT-hard, while returning the all-zero source word attains \((\log 2+\xi)N\) on every sufficiently large input. Two-sided value estimation has corresponding hard and elementary tolerances \((\tfrac12\log 2-\xi)N\) and \((\tfrac12\log 2+\xi)N\).

To see the lower bounds, put \(u=\rho^{D_0}(1+\zeta)(1+\lambda)^2\), where \(M\le D_0N\). Increase the body repetition until \(\lambda\) and the selector-defect bound can be made sufficiently small, then increase \(J,K\) as needed. We can arrange \(u\le e^{\xi/4}\) and \(2\rho^{D_0}(1+\zeta)\lambda^{\gamma/32}<1/4\) along with all counting conditions. Choose \(K\) after the other constants because \(D_0\) depends on them. The two bad-mass terms divided by \(W_*\) now sum to at most \((u/2)^N+4^{-N}<e^{-(\log 2-\xi/2)N}\) for large \(N\). The same word test and midpoint decision give the asserted hardness, with finitely many small cases decidable directly.

For the matching upper bounds, fix any raw word. At any fixed homogeneous selector and source literals the correct private clause-gate bit has weight at most one and the incorrect bit violates a gate row, giving summed weight at most \(1+\lambda\) per clause. Hence \(H_1(x)\le 2^N(1+\lambda)^m\) and \(H_0(x)\le(1+\lambda)^{m+N}\). On every input the all-zero raw word has a fully satisfying all-passive private completion, so \(W(0)\ge b_-^M\). The same bridge and minority comparisons yield
\[
 b_-^M\ \le\ W(0)\ \le\ \max_x W(x)\ \le\ b_-^M u^N(2^N+1).
\]
Returning zero for word search and the midpoint of this computable interval on the log scale for value estimation proves the upper bounds. The constants describe the two sides of a tunable leading asymptotic coefficient. The maximum at one particular fixed choice of couplings can depend on the source.

These statements exhibit a global search cost after the model's individual raw weights and its conditional sampling problem have both become tractable. A uniform classical or quantum constructor attaining the sufficient YES guarantee on all reduced inputs remains open.

The independent rational checker exhausts 384 signed private-gate comparisons and 2,048 complete isolated Boolean configurations on each of a YES and a NO fixture at each of three penalties. It checks the exponent inequalities separately from the finite examples. At penalty two to the power minus 192, both four-selector log-weight ratios per selector round to 0.693147181. [Clamped-word control](../experiments/clamped_raw_word_gap.py)
