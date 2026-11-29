# Four candidate checks after coherent sign interrogation

On the connected common-code source let \(J\in\{0,1\}^k\) be the hidden tag. The \(M=|H|+1\) valid words comprise the public code \(H\) and one named word \(v_J\). An independent guide returns \(v_J\) with probability \(e>0\) and otherwise a uniform common word. Grant \(b\) coherent indexed sign reads, followed by at most four classical equality checks, with no further sign queries. A report of \(v_J\) requires either a positive check or an actual guide arrival. On every printed tag the largest attainable worst-case probability of a positive check without the guide is
\[
 h_4(k,b)=2^{-(k-2)}\sum_{j=0}^{\min(b,k-2)}\binom{k-2}{j}.
\]
For an exactly uniform witness on every input the minimax expected number of guide calls is \((1/M-h_4(k,b))_+/e\). These are exact finite results for the sign and equality interfaces of the printed source. On its 671-sign, dimension-98 instance, four checks and 190 coherent reads require zero guide calls. One check at 190 reads still costs more than \(2^{88}\) expected guide calls. [Source and point-query accounting](one-hidden-witness-on-identical-nonaffine-scopes.md) · [One-check and no-check controls](certifying-one-hidden-witness-after-coherent-sign-reads.md)

## The four-point projection bound

Write \(P_{k,b}\) for the orthogonal Walsh projection onto characters of weight at most \(b\), using counting norm and normalized Walsh characters. For any four-element \(T\), let \(\lambda(T)\) be the largest eigenvalue of the compression \({\bf1}_T P_{k,b}{\bf1}_T\). It bounds the fraction \(\|{\bf1}_Tf\|^2/\|f\|^2\) for any amplitude \(f\) of degree at most \(b\). It is also the maximum of \(\|P_{k,b}g\|^2/\|g\|^2\) over \(g\) supported on \(T\), by taking adjoints.

For \(k\ge3\) choose three coordinates \(I\) that separate the four tags. Start with one cell containing all four, then choose a coordinate distinguishing a pair still in the same cell. Every choice increases the number of cells. Three choices suffice, and unused coordinates can pad a shorter separating set. Put \(m=k-3\). For each frequency \(R\) on the other \(m\) coordinates define a function on the three-cube by
\[
 g_R(y)=g(x)(-1)^{R\cdot x_{I^c}}\quad\text{if }x\in T,\ x_I=y,
\]
and zero at unused \(y\). There is at most one such \(x\), so \(\|g_R\|=\|g\|\) and every \(g_R\) is supported on the same four positions \(Y\). Partial Walsh transformation gives
\[
 \|P_{k,b}g\|^2=2^{-m}\sum_R\|P_{3,b-|R|}g_R\|^2.
\]
A negative cutoff contributes zero. At cutoff zero Cauchy–Schwarz gives a fraction at most \(4/8=1/2\). At positive cutoffs the fraction is at most one. Summing and using Pascal's identity gives
\[
 \lambda(T)\le 2^{-m}\left(\sum_{j=0}^{b-1}\binom mj+\tfrac12\binom mb\right)=h_4(k,b),
\]
where out-of-range binomial coefficients are zero. On a two-coordinate face, the normalized constant vector on its four points has Fourier support on the other \(k-2\) coordinates with constant coefficient magnitude there. It attains the bound. At \(k=2\) all four tags can be checked directly.

To apply the projection bound to adaptive checks, run the reporting instrument with every equality answer forced negative and every guide request replaced with a fresh common word. Its terminal transcripts specify lists of at most four proposed tags. A shorter list can be padded for an upper bound. If the instrument keeps quantum memory after a negative answer, refine the later measurements into scalar terminal amplitudes on this same experiment. Every amplitude is still of Walsh degree at most \(b\). In the answer-register character basis an indexed query introduces at most one sign character, and all other operations are input independent. For an unbounded stopping time truncate the experiment, then take the increasing limit for success by a finite time.

Until the first true positive or guide arrival the real experiment agrees with the forced one under this coupling. In the absence of guide arrivals, the chance of a positive check equals the chance that a forced transcript's list contains \(J\). Subsequent forced continuations of the first matching prefix have total probability one. Sum the four-point bound for each refined transcript over uniform \(J\). The unconditioned squared norms sum to \(2^k\), so the mean pre-arrival check success is at most \(h_4\). This also gives the worst-input upper bound on guaranteed success. [Polynomial amplitudes on the actual signed cells](certifying-one-hidden-witness-after-coherent-sign-reads.md#the-best-checked-tag-and-its-circuit)

## Equality and two attaining circuits

A rectangle varies two disjoint, nonempty blocks of coordinates, each coherently switched by one bit. Its four words form the independent product of the two switches. Up to cube translations and coordinate permutations, all maximizing four-tag lists are as follows.

| Read budget | Maximizing lists |
| --- | --- |
| \(b=0\) or \(b\ge k-1\) | Every four-tag list |
| \(1\le b\le k-3\) | Rectangles of block sizes \((1,1)\) or \((1,k-1)\) |
| \(b=k-2\), \(k\ge3\) | Every rectangle with two disjoint nonempty blocks |

For an interior budget, take a maximizing real \(g\) in the preceding proof. For every outside \(R\) of size \(b\), equality in Cauchy–Schwarz forces \(g_R\) to be a nonzero constant on \(Y\). Given any outside coordinate \(j\), choose such an \(R\) containing \(j\). The contribution of \(R\setminus\{j\}\) has cutoff one, and equality requires
\[
             {\bf1}_Y(y)(-1)^{x_j(y)}
\]
to have degree at most one. A real affine function of three signs vanishing on exactly four inputs has at most two nonzero sign coefficients. If all three are nonzero, switch signs to make them positive. Its zero level is then an antichain among subsets of a three-set and contains at most three points. With one nonzero coefficient its support is a coordinate face and its nonzero values are constant. With two coefficients, four zeros require equal coefficient magnitudes and zero intercept. Its support is \(s_i=\pm s_j\), and the sign on that support is \(s_i\) up to an overall flip. For a fixed \(Y\) these functions therefore span only one line. In the first case all outside coordinates are constant. In the second, all of them follow the same repeated bit up to independent fixed switches, while the third separating coordinate varies freely. This gives the two listed block sizes.

At \(b=k-2\), attaining one is equivalent to a nonzero vector on the four tags with all Fourier coefficients of weights \(k,k-1\) zero. Multiply by the full parity character. The resulting four coefficients sum to zero and have zero sum against each individual coordinate. They are all nonzero, since three distinct cube vertices are affinely independent over the reals. No varying coordinate can isolate a singleton. It must split the four coefficients into two cancelling pairs. Two distinct pair partitions are necessary to separate four tags. Their equations make the coefficients \((a,-a,-a,a)\) in a suitable order. The third pair partition cannot cancel. Thus the varying coordinates form exactly two disjoint blocks. Conversely this coefficient vector annihilates constants and individual coordinates on every such rectangle, giving equality. At \(b=k-1\) at most one forbidden character remains, and at zero the rank-one compression depends only on the list size.

For the ordinary face, apply the exact interrogation circuit to the first \(k-2\) signs with \(q=\min(b,k-2)\). Prepare a uniform superposition on all masks of size at most \(q\), address each selected sign once, and output a measured Walsh transform. Reversible binomial ranking and a Hadamard-uniform binary rank conditioned to lie below the mask count prepare this state exactly in expected polynomial gate time. The conditioning occurs before any oracle call. Its success probability is above one half unless the rank preparation is already exact without conditioning. The correct prefix is measured with probability \(h_4\) on each \(J\). Test the four possible suffixes. A uniformly cycled test order gives \(4-3h_4/2\) mean equality calls when this routine is run, with hard cap four. [Van Dam's interrogation circuit](https://arxiv.org/abs/quant-ph/9805006) · [Character-theoretic coset identification](https://quantum-journal.org/papers/q-2021-03-07-403/)

For the rectangle of sizes \((1,k-1)\), let \(\ell\) be the first suffix coordinate. In every idle query slot address \(\ell\) instead. On mask \(S\) the total phase is
\[
 (-1)^{qJ_\ell}\,(-1)^{\sum_{i\in S}(J_i\oplus J_\ell)}.
\]
The first factor is global. The circuit now measures a guess for the \(k-2\) pivot-relative bits with the same probability. Testing both values of the pivot and both values of the remaining singleton yields the four vertices of this second rectangle. For an arbitrary fixed list \(T\), the abstract query model can also attain its own \(\lambda(T)\). Prepare the Walsh coefficients of a maximizing degree-\(b\) amplitude, apply the indexed phases and the Walsh transform, then test the translate of \(T\) by the measurement. The outcome distribution is the squared translated amplitude. The two displayed circuits use explicit uniform frequency preparations.

A literal implementation that scans the printed formula for each check uses at most \(4(s_0+22k+n)\) ternary row evaluations on a base with \(n\) sites and \(s_0\) rows. The registered candidate already has all pads, active bits and base bits fixed. A private checker can compare only the \(k\) tag-dependent literals, caching them across the four comparisons for at most \(k\) distinct literal reads. The reporting circuit receives the Boolean response to each check. If the raw reporter itself gets these signs, that access has to be counted in its sign-read model.

## Guide calls and finite thresholds

Let \(p=1/M\). The expected number of actual guide arrivals through a stopping time is \(e\,\mathbb E T\), by summing the one-step conditional expectations. An exactly uniform reporter must give \(v_J\) probability \(p\) on each \(J\). Averaging over tags gives \(e\max_J\mathbb E_J T\ge(p-h_4)_+\). For equality, if \(h_4\ge p\) run the circuit and checks with probability \(p/h_4\), output its certified word on success and draw a fresh common word on every other outcome. If \(h_4<p\), run the circuit on every attempt. On a miss wait for a guide arrival with probability \((p-h_4)/(1-h_4)\) and otherwise use a fresh common word. Each common word then gets exactly \((1-p)/|H|=p\), and the expected cost is the asserted value on every hidden tag. A single check uses the same formula with the binomial CDF on \(k\) bits. With zero checks, the positive-check-or-arrival rule costs \(p/e\). Classical \(b\)-bit inspection followed by four required-positive checks has hit probability \(\min(1,4\,2^{b-k})\).

For \(p\le1/2\), adding the three extra checks saves **at most one coherent read** in the first zero-guide budget. Write \(F_n(r)=\Pr(\mathrm{Bin}(n,1/2)\le r)\) and \(a_n(r)=F_n(r)-F_n(r-1)\). Taking \(n=k-2\), one has \(F_{n+2}(r)\le F_n(r)\) and
\[
 F_{n+2}(r+1)-F_n(r)=[a_n(r+1)-a_n(r)]/4.
\]
At the first \(r\) with \(F_n(r)\ge p\), this difference is nonnegative below the central mode. If \(n\) is even and \(r=n/2\), symmetry gives \(F_{n+2}(r+1)\ge1/2\). The two first budgets therefore differ by zero or one. When \(d/k\to\gamma\in(0,1)\), the limiting first query fraction is \(H_2^{-1}(1-\gamma)\) on the increasing binary-entropy branch.

| Printed signs \(k\) | Common dimension \(d\) | First budget, one check | First budget, four checks | \(\lfloor\log_2\mathbb E T_{\text{one}}\rfloor\) at the four-check budget |
| ---: | ---: | ---: | ---: | ---: |
| 84 | 12 | 26 | 25 | 7 |
| 41 | 8 | 12 | 11 | 3 |
| 83 | 14 | 24 | 23 | 9 |
| 167 | 26 | 48 | 47 | 20 |
| 335 | 50 | 96 | 95 | 42 |
| 671 | 98 | 191 | 190 | 88 |

The table uses the actual retained code basis, \(M=2^d+1\), and original guide weight \(e=(d+1)/M^2\). Every independent exact witness draw feeds the registered balanced complete sampler, whose expected number of witness calls is constant at fixed retained degree. The hard sign and equality caps apply separately to each witness call. The general conditional complexity objective remains open. [Microscopic completion](completing-uniform-witnesses-on-the-balanced-physical-template.md)

## Exhaustive four-tag spectra

Translate one of four ordered tags to zero. Each coordinate then has one of eight binary column types. Enumerate the multiplicities of these types, identify them under all 24 row permutations followed by retranslating the first tag, and omit repeated tags. Coordinate multiplicities quotient the coordinate permutations exactly. Orbit sizes, multiplied by the multinomial coefficient and \(2^k/24\), recover all \(\binom{2^k}{4}\) unordered lists. For each representative the four-by-four integer matrix has entries \(\sum_{|S|\le b}(-1)^{S\cdot(x\oplus y)}\) and denominator \(2^k\). The checker forms its exact characteristic polynomial and encloses all four real eigenvalues by rational bisection. At a candidate cutoff, the sign variations of the shifted real-rooted polynomial count its strictly positive roots. Positive semidefiniteness at the claimed bound and equality of the leading eigenvalue are independently checked by the 15 nonempty principal minors.

| \(k\) | List orbits | \(h_4(k,1)\) | \(h_4(k,2)\) | \(h_4(k,3)\) | Maximizing orbits at \(b=1,2,3\) |
| ---: | ---: | ---: | ---: | ---: | --- |
| 5 | 47 | \(1/2\) | \(7/8\) | \(1\) | 2, 2, 6 |
| 6 | 103 | \(5/16\) | \(11/16\) | \(15/16\) | 2, 2, 2 |
| 7 | 203 | \(3/16\) | \(1/2\) | \(13/16\) | 2, 2, 2 |
| 8 | 373 | \(7/64\) | \(11/32\) | \(21/32\) | 2, 2, 2 |

Across the 726 orbits the finite certificate represents 186,131,976 four-subsets, encloses 8,712 eigenvalues at the three requested budgets and checks the equality classification at every budget. The two actual printed circuits reproduce 130,560 amplitudes, 22,784 forced measurement and equality transcripts, 13,327,458 original row evaluations, and 2,880 corrected named witness draws. [Interrogation and orbit computations](../experiments/four_classical_checks_after_sign_interrogation.py) · [Full finite replay](../experiments/check_four_classical_checks_after_sign_interrogation.py)
