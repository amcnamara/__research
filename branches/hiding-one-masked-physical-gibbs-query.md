# Hiding one complete Gibbs query with a private answer bit

Suppose a uniform randomized reduction from SAT sends one complete printed formula to an energy-bit predictor, keeps one private bit and decodes by XOR. If its public distributions at each input length are all within \(\eta\) of a common law, and its honest decoding error on every input is at most \(\epsilon\), the reduction itself puts SAT in statistical zero knowledge whenever \(\epsilon+\eta<1/6\). At any fixed slack below \(1/6\), uniform quantum preparation of the positive square-root states of its labeled query distributions would give a BQP decision algorithm for SAT. At zero decoding error, merely intersecting the support of a known reference suffices for certificates for **both** answers.

These statements price a proposed transfer from an average predictor to the worst input. The earlier physical result permits a different input distribution around each clean formula and proves the decision margin at \(t=2^{-256}\) after \(2^{-28}N\) arbitrary microscopic row substitutions. The distribution here must hide even the choice of the clean formula. We construct that distribution and erase its sampling tapes on an explicit parity family for both original printers. The corresponding reduction for unrestricted SAT remains open. [Received formula and thermal decision](the-received-gibbs-mean-after-adversarial-microscopic-clause-edits.md) · [Equal one-row laws on opposite physical promises](entangled-row-processors-writing-the-numbered-physical-gap.md#identical-individual-laws-on-two-genuine-printed-promises)

## The bit and the public distribution

A public query \(W\) includes the full list of signed microscopic clauses, its encoding and the decision threshold \(\tau\) if the threshold is supplied. Write \(N\) for its row count. Define \(B(W)=1\) when some assignment has loss strictly below \(N\tau\). This is a total NP predicate on well-formed lists with polynomial-bit rational thresholds. On the registered low and high classes it agrees with thresholding the actual Gibbs mean, even with the established bounded edits. A numerical algorithm at the registered precision therefore supplies this bit on its accurate promised outputs. A claim using numerical scores must ensure this agreement on the measured distribution or also charge its probability of failure.

For each input \(x\) of length \(n\), a uniform classical polynomial-time algorithm on a uniform polynomial-length tape \(r\) computes \((W_x(r),h_x(r))\). Padding gives a common representation of polynomial length at fixed \(n\). Its specified honest decoder is \(B(W_x(r))\oplus h_x(r)\). Let \(L(x)\in\{0,1\}\) be the correct answer, let \(\mu_x\) denote the law of \(W_x\), and suppose
\[
  \Pr_r[B(W_x(r))\oplus h_x(r)\ne L(x)]=\epsilon_x\le\epsilon,\qquad
  d_{\rm TV}(\mu_x,\mu)\le\eta .
\]
The same \(\mu=\mu_n\) must work for all inputs of that length. Assume also that a reference input \(x_0(n)\) and its correct answer \(L_0\) are computable in polynomial time. A fixed encoding of padded SAT can provide such reference inputs at every relevant length.

A predictor correct with probability at least \(2/3\) on \(\mu\) is correct with probability at least \(2/3-\eta\) on \(\mu_x\). This includes randomized or quantum predictors with an ordinary classical input and one measured reply. A union bound gives success at least \(2/3-\eta-\epsilon\) after decoding. A fixed slack below \(1/6\) gives a uniform polynomial-time decision using independent repetitions if both reduction and predictor are efficient. Without a private mask, opposite inputs with honest error at most \(\epsilon\) have public distributions at distance at least \(1-2\epsilon\), by testing the event \(B(W)=1\). The known opposite parity mixtures agree on each individual row and have disjoint supports on complete formulas.

## Certificates from a single matching query

First assume \(\epsilon_x=0\) for every \(x\). Every finite random tape therefore decodes correctly. Given \(x\), a certificate is a pair \(r,r_0\) satisfying \(W_x(r)=W_{x_0}(r_0)\) and
\[
                     b=L_0\oplus h_{x_0}(r_0)\oplus h_x(r).
\]
The verifier writes and compares the two complete queries. Every equality certifies precisely \(b=L(x)\). The certificate exists as soon as the two supports intersect, even at just one atom of exponentially small mass. This condition on each input implies \(L\in{\rm NP}\cap{\rm coNP}\). For a reduction of SAT it would imply \({\rm NP}={\rm coNP}\). If a uniform algorithm can invert the reference at a random target query with inverse-polynomial success, testing the returned tape and repeating yields an expected-polynomial zero-error decider. The reduction need not evaluate the energy.

For a general binary decoder \(D_{x,r}(b)\), the same certificate works if the reference decoder on the supplied matching tape is invertible. Its two possible outputs reveal \(B(W)\) from \(L_0\), and the verifier applies the target decoder to that bit. The existence condition must include such a tape. With an arbitrary reference decoder and exactly common support, a single common atom and its true reply given as length-dependent advice still yield \(L\in{\rm NP/poly}\cap{\rm coNP/poly}\). This is the elementary one-query case of classical results on private oracle access. Fortnow and Szegedy give a stronger nonuniform containment even for two separately hidden Boolean queries in their exact model. [Fortnow and Szegedy, *On the Power of Two-Local Random Reductions*](https://lance.fortnow.com/papers/files/lrr.pdf)

Exact decoding on every tape matters. In the physical construction below, keep the reference unchanged and use \(d\) extra bits on a nonreference input. Flip its private reply mask only on the all-zero extra tape. Public query distributions stay identical. Every query now has matching tapes certifying both claimed labels, although the honest error is only \(2^{-d}\). This breaks the collision verifier above.

## Statistical distance from noisy classical tapes

Sample the reference labeled distribution \(R=(W_{x_0},L_0\oplus h_{x_0})\) and the candidate \(P_b=(W_x,b\oplus h_x)\), using fresh private tapes. Put \(D=d_{\rm TV}(\mu_x,\mu_{x_0})\le 2\eta\). Replacing a recorded label by the true bit changes a law by at most its disagreement probability. Lifting two public laws to the same graph \(w\mapsto (w,B(w))\) preserves their distance. For \(b=L(x)\) this gives
\[
       d_{\rm TV}(R,P_b)\le D+\epsilon_x+\epsilon_0.
\]
For \(b=1-L(x)\), testing membership in that graph gives
\[
       d_{\rm TV}(R,P_b)\ge 1-\epsilon_x-\epsilon_0 .
\]
Here \(\epsilon_0=\epsilon_{x_0}\). The statistical-distance calculation can use the mathematical set without computing its membership in either sampling circuit. For SAT, submit the two sampler circuits \(R,P_0\). On YES their distance exceeds \(2/3\), and on NO it is below \(1/3\), for \(\epsilon+\eta<1/6\). Completeness of Statistical Difference yields \({\rm SAT}\in{\rm SZK}\) from the reduction alone. [Sahai and Vadhan, *A Complete Problem for Statistical Zero Knowledge*, JACM 2003](https://people.seas.harvard.edu/~salil/research/complete-abs.html)

## When the hidden tape can be erased coherently

For any labeled law \(P\), write \(|P\rangle=\sum_z\sqrt{P(z)}\,|z\rangle\). Suppose a uniform quantum algorithm can prepare these positive states for \(R,P_0,P_1\) with all private working registers returned to a fixed state. This assumption has a direct BQP consequence throughout the same fixed-slack parameter range.

Let \(e(w),f(w)\) be the conditional error probabilities of the reference and correctly labeled target. Values at atoms of zero probability are immaterial. Set \(u(v)=\sqrt{1-v}-\sqrt v\). The difference of the two real nonnegative inner products is
\[
  \langle R|P_{L(x)}\rangle-\langle R|P_{1-L(x)}\rangle
       =\sum_w\sqrt{\mu_{x_0}(w)\mu_x(w)}\,u(e(w))u(f(w)).
\]
For \(a=(1-2e)(1-2f)\), the product \(u(e)u(f)\) equals \(a\) divided by a number in \([1,2]\). We have \(a\ge1-2(e+f)\) and \((-a)_+\le e+f\). For instance, if \(e\ge1/2\ge f\), then \(-a\le2e-1\le e\). Hence \(u(e)u(f)\ge a/2-(-a)_+/2\ge 1/2-3(e+f)/2\).

Sum this inequality on the common mass \(\min(\mu_{x_0},\mu_x)\) of size \(1-D\). The two error integrals there sum to at most \(\epsilon_0+\epsilon_x\). The leftover geometric-mean mass is at most \(D\) by Cauchy–Schwarz, with integrand at least \(-1\). Thus the difference of affinities is at least
\[
          \tfrac12-\tfrac32(D+\epsilon_0+\epsilon_x)
              \ \ge\ g=\tfrac12-3(\eta+\epsilon).
\]
Nonnegative overlaps whose difference is at least \(g>0\) have squared difference of values \(\langle R|P_{L(x)}\rangle^2-\langle R|P_{1-L(x)}\rangle^2\ge g^2\). The two SWAP-test acceptance probabilities differ by at least \(g^2/2\). Even trace distance at most \(g^2/32\) in each state perturbs each acceptance probability by at most \(g^2/16\). With independent preparations, \(O(g^{-4})\) comparisons yield constant bounded error by sampling. Uniform polynomial time suffices at fixed or inverse-polynomial slack when preparation has the stated cost and accuracy. Under the external premise \(P={\rm BQP}\), such a reduction and preparation for SAT would give \(P=NP\). [Buhrman, Cleve, Watrous and de Wolf, *Quantum Fingerprinting*](https://arxiv.org/abs/quant-ph/0102001)

An ordinary reversible simulation of a classical sampler retains a record of its random tape. Discarding an orthogonal tape register gives a diagonal mixture on its output. Below the exact SWAP acceptance gap for such mixtures is \(1/(2K)\) on \(K\) physical queries, compared to \(1/2\) after erasure. The computational task is to prepare the designated positive states or otherwise compare the distributions efficiently.

## A public-coin verifier with general answer decoding

Allow an arbitrary efficiently computed binary function \(D_{x,r}\) and honest error at most \(\epsilon\). Suppose a uniform calibration supplies \(\hat p\) within \(\kappa\) of \(p=\Pr_\mu[B(W)=1]\), with high constant confidence. Choose \(\xi>0\) with
\[
                      \epsilon+2(\kappa+\eta)+3\xi<1/2 .
\]
For either claimed answer \(b\), Arthur sends \(K\) independently sampled target tapes. Merlin supplies satisfying loss witnesses for a subset of the printed queries. Arthur verifies each microscopic assignment against its received threshold, treats unclaimed replies as zero, requires at least \((\hat p-\kappa-\eta-\xi)K\) certified ones, then requires a strict majority of the resulting decoded bits to equal \(b\).

With high probability the honest number of ones is within \(\xi K\) of its target mean and the honest error count is at most \((\epsilon+\xi)K\). An honest prover can report all the ones. Any prover passing the count threshold has withheld at most \(2(\kappa+\eta+\xi)K\) ones, since the target prevalence differs from \(p\) by at most \(\eta\). Withholding one reply can change at most one decoded value. The displayed inequality certifies completeness and soundness for both answers, so \(L\in{\rm AM}\cap{\rm coAM}\). Sampling takes \(O(\xi^{-2})\) trials for constant confidence, and the measurements and witnesses are polynomial length. If \(\mu\) is the reference law and its reference labels are invertible, sampling those labels estimates \(p\) to \(\epsilon_0\) plus arbitrarily small sampling slack. Without a uniform calibration, rounding the length-dependent \(p\) supplies constant advice at fixed accuracy. The proof uses the one-sided witnesses for the specific physical low predicate.

For SAT, the parent/child OR identity now gives uniform two-sided certificates with arbitrary binary decoders whenever adjacent restrictions have a pair of tapes giving the same complete list. Sampling matched pairs independently also suffices with matched endpoint error strictly below one fifth and sampling slack. The proof follows one path to a directly checked leaf or returns an answer determined by an earlier relation. [SAT restrictions with uncalibrated private decoders](sat-restrictions-with-uncalibrated-matching-energy-queries.md)

## A reversible mask on both original printers

Use two parity packets of \(B\ge2\) identical four-clause checks and the connected three-row header from the numbered construction. For the template choices \(a,b\in\{0,1\}\), the minimum old loss is zero when \(a=b\) and \(B\) on the \(8B+3\) rows otherwise. The latter exceeds \(3(8B+3)/32\). The signed multiplicities, numbered wire inventories and physical threshold agree for all four templates, so the actual low-energy bit is \({\bf1}\{a=b\}\).

Split an input into two halves of parities \(l,r\) and take the decision \(L=1\oplus l\oplus r\). With independent fair bits \(u,v\), emit \(a=l\oplus u,\ b=r\oplus v\) and keep \(h=u\oplus v\). Independently switch any subset of \(s\) specified private helper names. In each selected private block its own helper appears only as the third literal of offset four. Flipping its literal therefore permutes all assignments bijectively and preserves the entire partition function and all loss probabilities. The resulting \(K=4\cdot2^s\) complete lists occur uniformly on **every** input. They are distinct. Each packet has a publicly indexed crossing-group row on which the third literal sign identifies its inversion flag. Reading these two signs and the \(s\) private helper signs recovers \(u,v\) and all switches given the input. An ordinary reversible circuit can write the whole query and label, compute this inverse, and erase its initial tape. The known reference is the all-zero raw input. Inverting its query takes polynomial time. Taking \(B=\max(2,n)\) and \(s=n\) gives exponentially many complete queries of polynomial description and polynomial explicit output length.

After correct labeling, the target and reference positive states coincide, and the flipped-label state has disjoint support. Diagonal mixtures obtained by tracing out the uniform input tapes have Hilbert–Schmidt overlaps \(1/K\) and zero, respectively. This prices that direct comparison even on proper promised signed clauses. The two readable packet signs also show why an unrestricted classical comparator can decide this parity control efficiently. At \(B=64\), two fixed anchor-sign edits in the header give a common perturbation within the proved radius in both printers, preserving the readouts and the decision. A SAT masking reduction would have to handle a language beyond this control.

## Reproduction

The checker compares 10,000 exact rational pairs of noisy labeled laws, including 40 fixed-threshold cases with genuinely different target and reference marginals. It checks 16,384 inversions against signed microscopic rows, all 32 collisions at which a five-bit private perturbation gives a false certificate on each printer, 96 average-predictor transfers, and 2,240 verifications under withheld true replies. The small prints have 27,811,136 and 36,593,600 rows. Indexed comparisons check variable signs and addresses without expanding every row.

    python3.13 -B experiments/check_masked_gibbs_bits_on_a_common_query_distribution.py
    python3.13 -B experiments/check_coded_inputs_for_the_physical_gap.py
    python3.13 -B experiments/check_printed_row_substitutions_and_the_gibbs_mean.py
    python3.13 -B experiments/check_quantum_queries_for_writing_the_physical_gap.py
