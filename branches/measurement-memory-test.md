# A random reread tests whether the measurement device can predict a classical word

Consider a signed NAE instance with \(N\) triples, with three distinct Boolean sites per test. Write \(\pi_i=d_i/(3N)\) for the probability of choosing site \(i\) as a uniformly random port. A device starts in any fixed state on a system of dimension \(d\) and measures a fixed binary reflection at each requested site. Draw \(t\) sites independently from \(\pi\), with replacement, and record the classical outcomes. The device retains only its quantum system between requests. Use two independent experiments.

- For the **reread error** \(e\), finish all \(t\) probes, choose one of the \(t\) recorded positions uniformly, and measure its site again. Compare its sign with the sign at that recorded position.
- For the **test loss** \(\nu\), stop after a uniformly random number of probes from zero through \(t-1\), select a fresh uniform native test and measure its three sites in the specified order. Score the resulting literal signs.

If every classical word fails at least a fraction \(g\), then for commuting native triples
\[
                 g\ \le\ \nu+\tfrac32\big(\log_2(d)/t+h_2(e)\big).
\]
Here \(h_2\) is binary entropy in bits. For arbitrary Lüders measurements the same statement holds with coefficient 6. A bound below \(g\) thus certifies a genuine low-loss word from two experimentally accessible probabilities. It does not require constructing a permutation or conditioning experiments on a rare transcript.

## Information retained by the system

Write \(I^t,X^t\) for requested labels and observed signs, and \(Q\) for the final system. For each fixed list of labels the classical-quantum mutual information between the entire sign record and \(Q\) is at most \(\log_2 d\) by the entropy bound on a \(d\)-dimensional ensemble. For position \(j\), the specified reread decodes \(X_j\) using \(Q,I^t\) at unconditional error \(e_j\). Data processing and binary Fano give \(H(X_j\mid Q,I^t)\le h_2(e_j)\). Strong subadditivity and entropy concavity now give
\[
   H(X^t\mid I^t)\le \log_2 d+\sum_j h_2(e_j)
                     \le \log_2 d+t h_2(e).
\]
All original outcomes are retained by the evaluator, which uses just the selected outcome for the final comparison. The replay instrument has no access to the recorded signs. Any additional persistent device memory must be included in \(d\). The bound allows unequal and correlated output bits. [Nayak's random access encoding argument](https://arxiv.org/abs/quant-ph/9904093)

For a pre-probe history \(b\) let \(p_i(b)\) be the next probability of a positive outcome at \(i\), and let \(w_i(b)\) be its majority sign, with fixed ties. Put \(m_i(b)=\min(p_i(b),1-p_i(b))\). Future requests are independent of the history, so the entropy chain rule identifies \(H(X^t\mid I^t)/t\) with the average of \(\sum_i\pi_i h_2(p_i(b))\) over the stopped histories. Concavity on each side of \(1/2\) gives \(2m_i(b)\le h_2(p_i(b))\).

In a commuting native triple, the three measured marginals agree with the individual marginals at that history. Whenever the majority word fails the test, either the tested outcomes fail too or at least one outcome differs from its prescribed majority. Averaging the union bound gives
\[
   \mathbb E_b[V(w(b))/N]\le \nu+3\mathbb E_b\sum_i\pi_i m_i(b).
\]
For a noncommuting triple use the three projectors onto the respective predicted signs. Gao's quantum union bound gives probability at most four times the sum of the individual errors of deviating anywhere in their sequential measurement. This proves the coefficient 6 with no compatibility check, including on NO. [Gao, sequential projective measurement bounds](https://arxiv.org/abs/1410.5688)

## Resource and decision consequences

For a deterministic polynomial-time constructor of quantum circuits, or a uniform quantum procedure with a valid bounded-memory implementation on every run, polynomial \(t\) and inverse-polynomial slack on every YES suffice for SAT in BQP when both experiments are uniformly implementable. In the randomized-construction case require the score guarantee on each YES description with a known inverse-polynomial success probability, construct one description per trial and reuse it across the two estimates, and amplify all estimates before trying another. Use the coefficient 6 when compatibility is not guaranteed on all descriptions. The label and context draws, fresh preparations, and total implementation errors count in the runtime and precision. For error \(u\le1/2\) in the estimated reread probability, the change in binary entropy is at most \(h_2(u)\), so inverse-polynomial additive precision in the experimental probabilities suffices for inverse-polynomial decision slack. Under the external premise P = BQP this would imply P = NP. The missing hypothesis is the full-image YES construction. The two experiments decide from the score even when the conditional majority signs cannot be estimated efficiently.

For explicit polynomial-dimensional rational input, both probabilities are deterministically evaluable in polynomial bit time. Iterate the average ignored channel \(M=\sum_i\pi_i\Phi_i\) on the initial state. Averaging the sequential three-site loss on the first \(t\) states gives \(\nu\). For each sampled position and site insert the two signed projectors separately on the state just before that position, average all remaining probes with \(M\), and take the probability of the opposite sign on reread. Sum these terms with their positional and incidence probabilities. A common denominator at each step has polynomial bit length, and only polynomially many steps occur. A deterministic full-image constructor meeting the score in this representation would give P = NP without the external premise.

Normalized trace simplifies both calculations. Every ignored channel fixes that initial state, so the fresh-context loss is the original local loss regardless of the training length. With normalized Hilbert–Schmidt inner product the reread error is
\[
 e=\tfrac12-\frac1{2t}\sum_{s=0}^{t-1}\sum_i\pi_i
                 \langle A_i,M^s(A_i)\rangle_\tau .
\]
The exponent is the number of later ignored measurements. This quantity prices actual forgetting under a random sequence; the largest pairwise commutator need not be small. For example take an orthogonal direct sum with trace weight \(1-\epsilon\) on a classical satisfying representation and \(\epsilon\) on an arbitrary perfect contextual representation. Then \(\nu=0\) and \(e\le\epsilon\) for every \(t\). This illustration uses the satisfying word. Large \(t\) makes the memory term small but can increase the reread error.

For a control with two equally frequent qubit axes \(X,Z\), give each axis a native triple consisting of three copies with one literal negated. Its local failure is zero. The transfer has eigenvalue \(1/2\) on both axes, giving \(e=1/2-(1-2^{-t})/t\). Although the native instance has an immediate satisfying word, randomly switching axes eventually loses nearly half the record. [Exact replay and entropy checks](../experiments/measurement_memory_test.py)

## Reading the native word from a single record

There is a direct word algorithm when the record covers the site frequencies. After the last probe, choose one of the recorded outcomes at each site uniformly and use it as the word sign. Fill unobserved sites arbitrarily. Let \(\hat\pi\) be the record's empirical site frequencies, and let \(\nu_{\rm end}\) be the expected test loss on the final system in a fresh run. Given the record, let \(b_i\) be the probability that this chosen sign differs from an independent read of \(i\) on the conditional final state. Averaging over the uniformly chosen replay position gives \(e=\mathbb E\sum_i\hat\pi_i b_i\). Replacing \(\hat\pi\) by \(\pi\) in this sum costs at most their expected total variation distance. The context union bound now applies to the recorded word itself. In the compatible case it gives
\[
 \mathbb E[V(\text{recorded word})/N]\le \nu_{\rm end}
     +3(e+\mathbb E\|\hat\pi-\pi\|_{\rm TV}).
\]
The coefficient is 12 for arbitrary ordered Lüders triples. For independent draws the distance is at most \(\tfrac12\sqrt{(n-1)/t}\) by multinomial variances and Cauchy–Schwarz, where \(n\) counts measured sites. For a prescribed sweep through the \(3N\) native port occurrences, in **any fixed order**, the distance is exactly zero. With normalized trace the ignored measurements preserve the initial state, so \(\nu_{\rm end}\) is the original context loss in both schedules. For a general initial state it must be measured at the end. All randomized choices of representatives are classical. There is no dimension term or postselection. A mean at most \(g-\delta\) on YES gives at least \(\delta/g\) probability of a checked word strictly beating the NO budget. No additional guessing of variable signs is required.

This upper bound also describes a direct quantum target different from the entropy criterion. For the random-probe criterion \(t\) may be much smaller than the number of variables, and the decision need only estimate two error rates. A port sweep instead yields a word if its final state retains the recorded answers at the necessary accuracy.

## What an arbitrarily long tracial record remembers

The averaged channel \(M\) is a positive self-adjoint contraction in Hilbert–Schmidt space. Each constituent is an orthogonal projection. Since \(\langle B,(I-M)B\rangle=\sum_i\pi_i\|(I-\Phi_i)B\|_2^2\), its fixed space is the common commutant on the supported sites. The limit of its powers is the orthogonal projection onto that space. Restricted to the algebra generated by the measured reflections, this limit is the projection onto the center. Decompose the algebra into matrix factors and let \(p_\alpha\) be their tracial weights, including multiplicities. Write \(a_{i\alpha}\) for the normalized trace of \(A_i\) in factor \(\alpha\). Then
\[
 e_\infty=\tfrac12\sum_{\alpha,i}p_\alpha\pi_i(1-a_{i\alpha}^2).
\]
The age-averaged errors increase to this limit. The word of majority signs in a factor disagrees with a fresh site read with probability \((1-|a_{i\alpha}|)/2\le(1-a_{i\alpha}^2)/2\). Mixing the factor words thus gives mean loss at most \(\nu+3e_\infty\) in compatible contexts, or \(\nu+12e_\infty\) generally. At finite horizon the channel may retain additional correlations. For example if all eigenvalues away from its fixed space are at most \(1-\lambda\), the age average of each such eigenvalue's powers is at most \(1/(t\lambda)\). Thus \(0\le e_\infty-e\le1/(2t\lambda)\), permitting a quantitative use of the central-sector criterion in that case.

## Matched YES and NO formulas for the supplied square matrices

In the canonical four-dimensional square representation the old labels and references all have matrix \(+I\). The matrices and signs of every remaining port in a guarded block are determined by its three old literal polarities and its position in the fixed compiler. Two different source formulas can have identical measurement data of this kind at every port while having opposite gap answers. [Canonical assignment](contextual-plane-relaxation.md#one-explicit-matrix-on-all-inputs)

Start with any bounded-occurrence three-clause formula \(F\) of positive unsatisfied fraction. The first source consists of two disjoint copies of \(F\), preserving that fraction. For the second, keep the same two copies of each clause and variable. On each clause-variable incidence independently either keep the two sheet indices or swap them. Set variable \((v,b)\) to bit \(b\). Choose the three incidence permutations so that on sheet zero the three literals have truth pattern \((1,0,0)\). On sheet one their truth pattern is then \((0,1,1)\), giving a satisfying word. Both sources have exactly the same multiset of clause polarities and the same degree at each variable copy. They can use identical reference synchronization in the guarded output.

Under the supplied representation the two outputs have identical lists of unsigned port matrices and signed test-matrix triples in compiler order. For incidence-weighted independent probes, the average channel and the joint distribution of the matrix of any recorded position with its outcome and reread are the same on both inputs. The stopped loss is also the same. This holds at every length and for every common initial state. For a fixed sweep of all ports, the chosen permutation of port positions on one output can be applied to the other and gives identical reread and test loss. Thus even optimizing the initial state or such a sweep cannot make the preceding score fall strictly below the paired NO budget on this YES when the matrices are kept canonical. The measured records at ports have the same law, while the identification of these ports with shared Boolean variables differs. A constructor exploiting that identification through new measurements still has an open route. The comparison is on inputs to the guarded compiler, with no assumption that the YES cover arises from a particular upstream PCP map.
