# Sensitive blocks after adaptive oracle certificates

The published simulator that constructs positive certificates from changing blocks needs at most \(b_0\) batches of real table reads, where \(b_0\) is its largest block sensitivity at a zero. A simulator that tests references with arbitrary output labels can certify the whole output after at most \(2b-1\) batches for \(b\ge1\), where \(b\) bounds block sensitivity at every word. Both batch bounds are attained by legal choices of certificates. The finite argument applies to the full Boolean cube at each input, including when its dimension is exponential in the input length. [Lean declarations](../lean/AdaptiveOracleCertificates.lean)

## Repairs at one fixed completion

Let \(f:\{0,1\}^N\to Y\) be total. A block at \(z\) is sensitive if it is nonempty and flipping precisely its coordinates changes \(f(z)\). Write \(b(z)\) for the maximum number of pairwise disjoint sensitive blocks at \(z\). Coordinates in the initial pins and every later report take their values from one actual word \(a\). In round \(j\), the simulator picks a reference \(v_j\) agreeing with the previous pins and a set \(H_j\). Every completion of those pins that also agrees with \(v_j\) on \(H_j\) must have output \(f(v_j)\). It reads \(H_j\), or just the as-yet unobserved part. Both choices give the same new pins. The sets, references and their outputs can depend on all earlier observations.

**Theorem 1.** Fix a history of \(r\) rounds and any word \(z\) agreeing with the *final* pins. Write \(b_{\rm free}(z)\) for the maximum number of disjoint sensitive blocks at \(z\) supported off all final pins. Then
\[
  |\{j\le r:f(v_j)\ne f(z)\}|+b_{\rm free}(z)\le b(z).
\]
The sensitive block contributed by an opposing round is exactly \(H_j\cap\{i:z_i\ne (v_j)_i\}\).

**Proof.** Flipping the displayed set makes \(z\) match \(v_j\) on \(H_j\). On all earlier pins the reference and \(z\) already agreed with \(a\), so the new word still satisfies those pins. Relative certification gives its output \(f(v_j)\). If this differs from \(f(z)\), the flip set is nonempty. The set lies among the sites first observed in round \(j\). The repairs of all opposing rounds are therefore disjoint, and one may append any disjoint packing on the still-free sites. This constructs a single packing at \(z\). In particular each rejected positive certificate contributes one block at every compatible zero. [Explicit repair list and packing proof](../lean/AdaptiveOracleCertificates.lean)

The consistency of the reference matters even for a globally sound certificate. For \(f(x)=x_1\) and actual bit zero, presenting the assertion \(x_1=1\) twice would report the same disagreement twice. After the first report the second reference already violates a pin. A legal overlapping history arises for \(x_1\lor x_2\) at \(00\), the reference \(10\) can first test site one, then the reference \(01\) can test both sites. Its extra read of the previously observed zero contributes nothing to its repair.

## The last batch of real reads

In the positive-reference simulator of `44e97ec2`, a round with a nonempty cover starts in a subcube containing a one \(w\) and a zero \(z\). The one is the chosen reference and any changing block returned at it yields a zero. The difference between \(z\) and \(w\) is a sensitive block disjoint from all earlier pins. Thus before that round, Theorem 1 gives \(r+1\le b(z)\le b_0\) for the \(r\) earlier rejected references. A constant-zero subcube returns zero at the completion search. In a constant-one subcube the maximal disjoint changing family is empty and its successful test reads nothing. This counts a last nonempty batch even when it matches immediately or when its mismatch removes the last compatible zero. [Published procedure](../experiments/certificates_for_robust_total_oracle_machines.py)

For the original bound \(b=36q^2\), each cover in that procedure has at most \(b^2\) sites. The real read bound is therefore \(b_0b^2\le b^3\). A final pass through the outer loop may still perform base computations. For \(\mathrm{OR}_N\) on its all-zero word the legal change search can always return the first untested singleton. The executable then reads exactly \(N=b_0\) singleton batches. A separate two-site run takes a single batch with a mismatched two-site certificate, enters an all-one-output subcube, and terminates with an empty cover. For the short-certificate mask search the same accounting gives \(k^3\) real reads at certificate width \(k\). [Short-certificate simulator](universal-succinct-masks-for-short-oracle-certificates.md)

**Theorem 2.** If two words \(z,w\) compatible with the final pins have different outputs, then
\[
                          r+2\le b(z)+b(w).
\]
Each word has a fresh sensitive block given by its difference from the other. Each past reference has a different output from at least one of them. Adding the two instances of Theorem 1 proves the inequality. Consequently after \(\max(0,2b-1)\) rounds, every compatible completion has the same output. At \(b=0\) one base evaluation suffices from the start. More generally, \(d\ge2\) surviving distinct labels at representatives \(z_1,\ldots,z_d\) imply \((d-1)r+d\le\sum_i b(z_i)\), by the same sum.

For the many-label algorithm of `56d72071`, keep its match and frequency stops. If \(2b-1\) batches all fail, evaluate the reference having ones exactly at the reported positive sites and return its label. This completion is succinct and uses no new membership reads. Theorem 2 proves that the observed transcript certifies this label on the event that all reference computations used sound labels and covers. Budget the error for the last reference evaluation along with the prior base computations. With \(K=2592q^4\) and \(q\ge1\), the resulting rule reads at most \(2K(2b-1)\) actual bits. The polynomial base quantum computation or its deterministic promise simulation is the same operation used for every earlier reference. [Uniform base computation and cover construction](classical-table-reads-simulate-every-fully-robust-quantum-decision.md)

**Sharp mixed-label history.** For \(b\ge1\) take \(N=2b-1\) ordered bits. Give a word the parity of the zero-based index of its first zero. Give the all-one word the parity of \(N\). At the all-one word, the \(b\) even-indexed singleton flips change its label. Every sensitive block there contains an even-indexed coordinate. At a word with first zero \(i\), a sensitive block either contains \(i\), or contains an earlier index whose label differs from the label at \(i\). Indeed, if \(i\) stays zero, a new first zero must give the changed output. There are at most \(b-1\) earlier indices of opposite parity, so \(b(z)\le b\) everywhere and equality holds at the all-one word.

Run on that word. After the first \(i\) ones are observed, the canonical reference sets exactly those bits to one. Its assertion that bit \(i\) is zero certifies its output under the pins. The assertion fails on the actual word. After \(N-1=2b-2\) failures both outputs still occur. This also gives a witness for global certificates if each round includes the earlier ones. The sharpness concerns inference from a history of valid certificates. A batch may read many sites. For individual deterministic bit reads the function itself requires all \(N\) in the worst case. Its multilinear polynomial has a nonzero full monomial, since successive first-zero tests have the recursion \(F_i=c_i+x_i(F_{i+1}-c_i)\) and the final default differs from \(c_{N-1}\).

## Prior result and remaining premises

Beals, Buhrman, Cleve, Mosca and de Wolf, Lemma 5.3 of the 1998 FOCS paper, already use consistent global one-certificates to prove \(D(f)\le C^{(1)}(f)\,\mathrm{bs}(f)\), including the final compatible zero/one argument. The present verification applies the packing to the executed relative-certificate search, allows reused addresses and arbitrary initial pins, and proves the mixed-label residual bound and its attaining transcript. The kernel theorem takes the total table function, sound relative certificates and block budget as explicit inputs. The quantum hybrid supplying \(36q^2\), the locations and cost of the base NP searches, and existence of a robust separating machine on the ordinary base remain as specified in the parent argument. Establishing that machine would give \(\mathrm P\ne\mathrm{NP}\) under \(\mathrm P=\mathrm{BQP}\). [Beals et al., Lemmas 5.2–5.3, arXiv v3](https://arxiv.org/pdf/quant-ph/9802049) · [Uniform simulation and open separation criterion](a-robust-quantum-oracle-separation-would-decide-the-conditional-objective.md)

## Reproduction

    cd lean
    lean --trust=0 -DwarningAsError=true AdaptiveOracleCertificates.lean
    cd ..
    python3 -B experiments/check_adaptive_oracle_certificates.py
    python3 -B experiments/check_certificates_for_robust_total_oracle_machines.py
    python3 -B experiments/check_classical_reads_for_robust_quantum_decisions.py

With the pinned Lean 4.19.0 toolchain, `extracted_packing`, `residual_budget`, `positive_zero_blocks`, `positive_paid_round`, `mixed_live_rounds` and `final_completion` report only `propext` and `Quot.sound`. The independent enumeration covers every three-site Boolean function and every two-site three-label function, all initial pin sets and all distinct fresh rejected certificate choices. It checks 232,136 compatible completions, 303,596 choices of old-site overlap and 79,840 surviving opposite-label pairs. Separate checks cover all five odd decision lists through nine sites, the stale histories and fourteen sharp calls of the original positive-reference simulator. [Finite transcript checks](../experiments/check_adaptive_oracle_certificates.py)
