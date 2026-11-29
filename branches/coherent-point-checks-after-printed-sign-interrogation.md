# Coherent point checks and signed-cell queries on one hidden witness

In the connected common-code construction, the signed cells encode \(J\in\{0,1\}^k\). The \(M=|H|+1\) witnesses comprise a public common code \(H\) and the named outlier \(v_J\). Give a reporter at most \(b\) coherent indexed sign queries and \(s\) coherent queries to the reversible equality checker
\[
 |y,z\rangle\longmapsto |y,z\oplus{\bf1}_{y=J}\rangle .
\]
It then names one classical candidate for a final positive check. The two query types may interleave, including schedules chosen from measured outcomes. Each oracle has its own hard cap on every history. Independent guide draws are classical, with outlier weight \(e>0\) and uniform common words otherwise.

Put \(N=2^k\), \(D=\sum_{j\le b}\binom kj\), \(h=D/N\) and \(\theta=\arcsin\sqrt h\), with the sum over nonnegative \(j\). The best guaranteed probability of certifying \(v_J\) without the guide is
\[
            H(b,s)=\sin^2\!\left(\min\{\pi/2,(2s+1)\theta\}\right).
\]
It is attained on every hidden tag with Hadamard and reversible classical gates, measurements, and expected public work polynomial in \(k+s\). The query caps hold deterministically. For an exactly uniform witness the minimum worst-input expected guide cost is \((1/M-H(b,s))_+/e\). On a growing connected family a single coherent equality call and one classical certificate give zero guide cost where even eight classical checks after the same sign budget require \(2^{\Omega(k)}\) guide draws. The 2,755-sign print gives a cost above \(2^{508}\) for the latter class. [Signed native source](one-hidden-witness-on-identical-nonaffine-scopes.md) · [Classical eight-check optimum](eight-checked-tags-on-minimal-coordinate-separators.md)

The ingredients include van Dam's coherent string interrogation, Grover rotation and the optimality of ordinary quantum search at \(b=0\). General subcube-query research also treats reconstruction when a set of permitted partial assignments can be queried. The calculation here keeps the two separate hard budgets, gives the exact finite probability, and charges the actual witness verifier in the connected construction. [Van Dam](https://arxiv.org/abs/quant-ph/9805006) · [Zalka](https://arxiv.org/abs/quant-ph/9711070) · [Brassard, Høyer, Mosca and Tapp](https://arxiv.org/abs/quant-ph/0005055) · [Quantum search with generalized wildcards](https://doi.org/10.4230/LIPIcs.TQC.2026.3)

## An upper bound through arbitrary query order

Put the unknown \(J\) coherently in a uniform reference register and keep all classical measurement and random histories in orthogonal work registers. Its diagonal success probability equals the mean over \(J\). Compare the real circuit to the same circuit with every coherent equality oracle replaced by the identity. Between equality slots the two executions use the same isometries, including the actual indexed sign oracle controlled by \(J\).

In the identity experiment, a fixed work amplitude after \(d\) sign queries on a history has Walsh degree at most \(d\) in \(J\). In the answer character basis one sign call introduces at most a single input character, and all gates and fixed measurement operators between calls are input independent. If a sign has already been measured, its unnormalized history amplitude obeys the same bound. The scalar restriction
\[
      |f(y)|^2\le \frac{D}{N}\sum_J |f(J)|^2
\]
for any degree-at-most-\(b\) amplitude follows by Cauchy–Schwarz on its at most \(D\) normalized Walsh coefficients. Apply it separately at the query address on every work basis state and sum. The identity-experiment probability of addressing \(J\) at any given equality slot is at most \(h\). The same bound holds for guessing \(J\) at termination. This argument also handles a null final candidate.

For measured adaptive scheduling, synchronize the two purified circuits immediately before their first equality operation, then before their second, continuing through \(s\). Between slots, run each history until it requests its next equality or terminates. Histories that arrive early wait under identity gates. An ended history can idle through a padded slot with its answer in the \(+1\) eigenspace of bit flip. Retaining the classical scheduling records keeps amplitudes whose paths used different numbers of sign queries separate. Explicit counters enforce both caps, including on histories reached only with the identity checker. Truncate a possibly unbounded protocol at a fixed time, then take the limit of events certified by a finite time.

Use the ray angle \(\arccos|\langle u,v\rangle|\) on unit vectors. In the equality answer-character basis the true query is \(I-2\Gamma\) where \(\Gamma\) means a matching address and minus answer. Its squared norm on the identity-experiment state is at most \(h\). In the regime \((2s+1)\theta<\pi/2\) with \(s\ge1\), one such query moves that state by angle at most \(2\theta\), since its overlap with its queried image is \(1-2\|\Gamma u\|^2\). By the triangle inequality, applying the true oracle to the real state while omitting it in the comparison raises the angle between the two by at most \(2\theta\). Their final angle is at most \(2s\theta\). The identity state has angle at least \(\pi/2-\theta\) from the correct-report subspace. The real squared success is at most \(\sin^2((2s+1)\theta)\). The \(s=0\) bound is the scalar restriction above, and the saturated upper bound is one. This bounds the mean over tags, hence also the best guaranteed hit. If slot \(j\) is known to see at most \(d_j\) preceding signed reads, the same argument in the nontrivial angle range bounds the final success angle by \(\theta+2\sum_j\arcsin\sqrt{F_k(d_j)}\), where \(F_k\) is the fair binomial cumulative probability.

## A public reflection after the signed queries

Write \(P\) for the Walsh projection on the candidate register onto frequencies of weight at most \(b\). The \(b\)-sign interrogation prepares
\[
 |\ell_J\rangle=P|J\rangle/\sqrt h .
\]
Prepare a uniform frequency from the \(D\)-element degree ball, put each selected sign in the phase, and apply the Walsh transform. Reversible binomial ranking and rejection of binary ranks outside \(D\) prepare the initial frequency state exactly in expected polynomial gates, before the first signed query. In idle sign slots the answer uses the \(+1\) character. [Explicit mask preparation and printed oracle](certifying-one-hidden-witness-after-coherent-sign-reads.md#the-best-checked-tag-and-its-circuit)

For \(h<1\) put \(|u_J\rangle=(I-P)|J\rangle/\sqrt{1-h}\). The equality phase followed by \(2P-I\) rotates the plane spanned by \((|\ell_J\rangle,|u_J\rangle)\) by \(2\theta\). The latter reflection is public. Conjugate the Walsh-weight sign test by Hadamards, uncomputing the weight. After \(j\) rotations the components in this plane are \((\cos(2j\theta),\sin(2j\theta))\), and the amplitude at \(J\) is \(\sin((2j+1)\theta)\). Each rotation consumes one reversible point query and zero further sign queries. This attains the upper bound up to its first crossing of certainty.

All the probabilities used for witness correction are rational. Let \(A_j,B_j\) be the good and orthogonal-bad amplitudes divided by their initial amplitudes \(\sqrt h,\sqrt{1-h}\). Then \(A_0=B_0=1\) and
\[
 A_{j+1}=(1-2h)A_j+2(1-h)B_j,\qquad
 B_{j+1}=(1-2h)B_j-2hA_j .
\]
The hit is \(h A_j^2\) and the first \(B_j\le0\) marks the certainty crossing for \(h<1\). At \(h=1\) the initial word already equals \(J\).

## Exact certainty with finite gates and no further oracle queries

Assume \(0<h<1\) and let \(r\le s\) be the first index with \((2r+1)\theta\ge\pi/2\). Then \(2r\theta\in[\pi/2-\theta,\pi/2+\theta)\), so \(\sin^2(2r\theta)\ge1-h\). In the Fourier basis write every amplitude relative to the initial per-mask factor \((-1)^{S\cdot J}/\sqrt D\). After \(r\) rotations the low and high frequency coefficients are the rationals
\[
     L=hA_r+(1-h)B_r=\cos(2r\theta),\qquad
     K=h(A_r-B_r)=\sqrt{h/(1-h)}\sin(2r\theta).
\]
Use an ancillary branch to apply the \(r\) rotations at weight \(\lambda=h/K^2\le1\), leaving the other branch idle. A controlled equality phase needs one allowed bit query. Route the query answer through the minus character on the active branch and the plus character on the idle branch, then erase the choice of answer basis.

Write \(\lambda=m/n\). Represent \(m\) and \(n-m\) as sums of integer squares using binary expansion. Each even bit exponent contributes one square and each odd exponent two equal squares. Use the resulting amplitudes \(a_i\) on disjoint active and idle labels and pad the label dimension \(d\) to a power of two. There are \(O(1+\log n)\) labels, \(\sum_i a_i^2=n\) and \(\log n=O((r+1)(k+1))\) by the rational recurrence. To prepare the normalized seed, start with a uniform label \(i\) and an independent uniform binary rank below \(R\), the least power of two at least \(\max a_i\). Mark ranks below \(a_i\), Hadamard the rank, and accept the mark and rank zero. The label amplitudes are proportional to \(a_i\), and the success probability \(n/(dR^2)\) is at least \(1/(4d)\). Prepare this seed before the sign queries.

After the controlled rotations, a low-frequency label vector has entries \(u_i=a_i\) on idle labels and \(u_i=L a_i\) on active ones. A high-frequency label vector has \(v_i=0\) on the idle labels and \(v_i=K a_i\) on the active ones. Their squared norms are both \(nh\), since \(\lambda\sin^2(2r\theta)=1-h\). They retain the same external Walsh phase. Leave \(u\) fixed at low frequencies. At high frequencies map \(v\) to \(u\) by the rational Householder matrix \(I-2(v-u)(v-u)^\top/\|v-u\|^2\), or the identity if they coincide. Every frequency now carries identical ancillary data and the phase \((-1)^{S\cdot J}\). One Walsh transform therefore produces \(J\) with certainty.

Here is an exact finite-gate implementation of the conditional rational matrix, including recovery on measurement failure. Compute the high-frequency bit reversibly and include it in a \(D'=2d\) dimensional label register. Its desired public real orthogonal operation is \(U=A/L_0\) with \(A\) integral and \(L_0>0\) integral. The Householder numerator can use \(L_0=\sum_i t_i^2\), with \(t\) an integer scaling of \(v-u\). Both the entries and the common denominator have polynomial bit length. Let \(R_0\) be the least power of two at least \(L_0\).

Build a reversible circuit \(W\) accepting old label \(j\), a zero new label \(i\), zero rank and zero flag. Put \(i\) and the rank into uniform superposition. Toggle the flag when the rank is below \(|A_{ij}|\), applying the sign of \(A_{ij}\) to those paths. Apply Hadamards to \(j\) and the rank. Measuring only the joint condition \(Q\) of flag one, old label zero and rank zero gives the block \(cU\), with \(c=L_0/(D'R_0)\). Thus \(1/(4D'^2)\le c^2\le1/D'^2\). Every step uses finite Hadamard and reversible classical operations. Measuring the single condition preserves the amplitudes within the passing and failing subspaces.

Let \(P_0\) mean the input workspace is clean. For every initial vector \(\psi\), including one entangled with an external register, write \(W\psi=c\,g+\sqrt{1-c^2}\,d_0\) with \(g\) the intended cleanly heralded output \(U\psi\) and \(d_0\in Q^\perp\). Since \(QW P_0\) is precisely a scalar isometry with image all of the output block, the span of \(g,d_0\) is invariant under \(Q\) and \(WP_0W^\dagger\). Within this plane the latter projects onto \(W\psi\). For example \(P_0W^\dagger g=c\psi\), which proves the asserted action on \(g\), and the decomposition gives it on \(d_0\).

After a failed \(Q\) measurement, measure \(WP_0W^\dagger\) by \(W^\dagger\), the clean-workspace test and \(W\). Then measure \(Q\) again. Conditional on the intermediate outcome the success probability is \(c^2\) or \(1-c^2\), and every success gives the same \(g\) up to a global sign. Repeating gives success almost surely with at most \(1/c^2\) expected rounds. These gates use only the explicitly computed public matrix. Uncompute the high-frequency bit after alignment. The small label dimension makes the total expected work polynomial even on data entangled with the secretly phased frequencies. [Related in-place measurement amplification](https://doi.org/10.1007/s00037-005-0194-x) · [Exact controlled matrix and recovery traces](../experiments/check_coherent_point_checks_after_sign_interrogation.py)

## Exact uniform witnesses and full retained outputs

Use \(p=1/M\). Under the real guide couple the execution up to its first outlier arrival to an execution returning independent common words on every guide request. The latter is an admissible quantum algorithm with input-independent randomness and has mean check hit at most \(H(b,s)\). The expected number of guide arrivals through a stopped sequence of calls is \(e\,{\mathbb E}_J T\), by summing conditional one-call probabilities. As reporting \(v_J\) requires a positive final check or a genuine guide arrival, \(e\max_J{\mathbb E}_J T\ge(p-H)_+\).

For attainment at \(p\le1/2\), the ordinary rotations also suffice at every budget. If \(h<p\), the first discrete angle \((2j+1)\theta\) reaching \(\phi=\arcsin\sqrt p\le\pi/4\) is less than \(\phi+2\theta\le\pi-\phi\), since \(\theta<\phi\). Its hit is at least \(p\). Use this first \(j\) if available, otherwise use \(s\). For \(h\ge p\) use zero rotations. If the resulting hit \(h'\ge p\), run the circuit with probability \(p/h'\). Fill every remaining outcome with a uniform common word. If \(h'<p\), run the circuit and on a miss wait for a guide arrival with probability \((p-h')/(1-h')\), otherwise selecting a fresh common word. This gives each valid word exactly \(p\), with the stated optimal guide cost on every \(J\). The first admissible point budget at fixed \(b\) is
\[
 s_{\min}=\max\left(0,\left\lceil\tfrac12\big(\arcsin\sqrt p/\theta-1\big)\right\rceil\right).
\]
The rational recurrence suffices to test the threshold. Once \(p/h\to\infty\) and \(p\to0\), this budget is asymptotic to \(\tfrac12\sqrt{p/h}\).

The private coherent checker computes the structured word \(v_y\), its failure bits on the actual ternary rows, XORs their common zero predicate into the answer and reverses the scratch. It needs two evaluations per printed row per point call, plus polynomial reversible logic. The final measured check needs at most one scan. A checker specialized to the source can compare the \(k\) private sign-dependent literals with \(y\). Its output register contains only the requested equality bit or phase. The theorem charges the reporter for access through these two oracles. A full public signed print also allows direct reading of all \(k\) signs.

Each uniform witness call feeds the established complete physical sampler at every fixed retained degree. That sampler has a constant expected number of witness calls, with hard query caps per call. For a lower bound on one complete report, impose the cap once, retain the reported original, and require a true certificate or arrival for \(v_J\). Its calibrated physical mass is at least \(p/(\exp(\eta)+\zeta)\) with \(\eta=o(1)\) and \(\zeta\le e^{-16m_{\rm prog}}\). The same guide argument substitutes this mass for \(p\). [Complete sampler](completing-uniform-witnesses-on-the-balanced-physical-template.md) · [Retained rare-word price](certifying-one-hidden-witness-after-coherent-sign-reads.md#robustness-in-the-complete-physical-target)

### One coherent equality phase beats eight classical checks

Take \(k=4t-1,\ b=t\). Eight subsequent classical checks have optimum \(f=F_{4t-4}(t)\), exactly the rounded tail of the established bounded-gap construction. It supplies \(a=\lfloor-\log_2 f\rfloor\) and a bounded-gap sequence of \(t\) with \(2^{1/128}\le p/f\le2^{1/16}\), \(p=1/(2^a+1)\) and \(a/t\to\log_2(27/16)\). Use its connected \((a-1)\)-cell XOR path as the common base. For a uniform mask of weight at most \(t\) on the \(k\) signs, \(f/h\) is eight times the probability that it misses three specified positions. The weight divided by \(k\) tends to \(1/4\), since the ratio of successive binomial sizes going down from \(t\) stays bounded below one. Conditional on weight \(w\), the miss probability is \(\binom{k-w}{3}/\binom k3\). Hence \(f/h\to27/8\). The one-phase hit \(h(3-4h)^2\) divided by \(f\) tends to \(8/3\), above the entire rounding window. One coherent point query and one final classical check achieve zero guides on every signing. Eight classical point queries alone cost at least \((1-2^{-1/128})/[(a+1)p]=2^{\Omega(k)}\) on some signing, with the original \(e=(a+1)p^2\). This also separates the two protocols when both are capped at two point calls. [Eight-check upper bound](eight-checked-tags-on-minimal-coordinate-separators.md) · [Rounding and the connected integer-dimension code](sixteen-tag-stars-beyond-coordinate-completions.md#a-bounded-gap-sequence-of-growing-prints)

| Signs | Sign reads | Common dimension | Original rows | Eight-classical-check guide log floor, raw and retained |
| ---: | ---: | ---: | ---: | ---: |
| 699 | 175 | 134 | 16,177 | 121 |
| 931 | 233 | 178 | 21,545 | 164 |
| 2,755 | 689 | 523 | 63,743 | 508 |

The finite retained column uses the actual \(\eta,\zeta\le2^{-16}\) and the resulting factor \(1-2^{-15}\) in the rare mass. A small actual print already crosses a threshold. With eight signs, one signed query and a two-dimensional common code, classical eight-check success is \(6/32<1/5\). One coherent point call yields \(301401/1048576>1/5\). For the original six common bases the first zero-guide sign budgets are as follows.

| Signs | Common dimension | No phase calls | One phase call | Two | Three | Seven |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 84 | 12 | 26 | 24 | 23 | 22 | 21 |
| 41 | 8 | 12 | 10 | 9 | 9 | 8 |
| 83 | 14 | 24 | 22 | 21 | 21 | 19 |
| 167 | 26 | 48 | 46 | 45 | 44 | 43 |
| 335 | 50 | 96 | 94 | 92 | 92 | 90 |
| 671 | 98 | 191 | 188 | 187 | 187 | 185 |

The checker reproduces 261,888 native amplitudes, 13,423,872 forward and reversed literal row evaluations, 2,232 corrected witnesses, and 960 adaptively measured history branches. The finite certainty circuit checks 5,012 exact rational Gram entries, 57,120 decoded frequency-label amplitudes, 48 full tag identifications and 126 explicit paths after failed public-gate measurements. The project implication remains open. [Circuit, exact recurrence and certainty construction](../experiments/coherent_point_checks_after_sign_interrogation.py) · [Native checks and physical guide costs](../experiments/check_coherent_point_checks_after_sign_interrogation.py)
