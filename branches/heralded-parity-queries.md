# Quantum queries to a proposed marked word

A read-only quantum filter starts with a uniformly drawn classical word from the native affine parity space with its guard pinned to the requested value. The machine queries the bits of this candidate in superposition, performs instance-dependent operations, and announces a measurement event. On that event the output is the original candidate. The event may have arbitrarily small positive probability. Two bounds distinguish which bits the machine queries. [Native parity space, private disks and deterministic density algorithm](native-defect-sketches.md)

## Filtering independent coordinates

Fix any affine parametrization of the nonempty pinned space by independent uniform signs \(z\). Suppose that on each marked YES there exists a \(t\)-query filter of the independent coordinate bits whose candidate is valid with conditional probability at least \(\epsilon\) after the event. The parametrization, all quantum operations and the event may be nonuniform. The fraction \(\alpha\) of all words in the pinned space that are valid satisfies

\[
                       \alpha\ \ge\ \epsilon^2 9^{-t}.
\]

In particular \(t=O(\log n)\) and inverse-polynomial \(\epsilon\) on every marked YES imply **P=NP unconditionally**. The deterministic counting algorithm on the native affine space needs only the implied density lower bound. The algorithm constructs its own Gaussian basis, since uniform density is independent of parametrization. A family of affine coordinates admitting a short successful query filter need never be found.

For fixed input signs, the heralding likelihood is \(W(z)=\sum_j|f_j(z)|^2\), where the complex multilinear Fourier degree of each amplitude \(f_j\) is at most \(t\). Input-independent maps linearly combine amplitudes. An indexed bit query uses matrix entries affine in a single sign and raises degree by at most one. Products reduce by \(z_i^2=1\). The unnormalized amplitudes of measurement branches obey the same rule and their squared norms add. This covers ordinary intermediate measurements and conditioning on their outcomes. Each oracle use on an accepted transcript counts against the query budget. The candidate is read without replacement or an input-dependent operation on its probability outside this query model. [Beals, Buhrman, Cleve, Mosca and de Wolf, quantum polynomial method](https://arxiv.org/abs/quant-ph/9802049)

For completeness the degree-\(t\) fourth-moment inequality gives \(\||f|^2\|_2\le3^t\|f\|_2^2\) under the uniform signs. Write \(f=g+z_i h\) and average its fourth power over \(z_i\). The result is bounded by \(|g|^4+6|g|^2|h|^2+|h|^4\), also for complex coefficients. Induction on the number of signs at degrees \(t,t-1\) and Cauchy–Schwarz bound the expectation by \(9^t(a^2+2ab+b^2/9)\le9^t(a+b)^2\), where \(a=\mathbb E|g|^2\) and \(b=\mathbb E|h|^2\). Constant functions give the base case. Summing the resulting norm inequality over herald amplitudes gives \(\|W\|_2\le3^t\mathbb E W\), including when the overall herald probability is very small. Its posterior success is \(\mathbb E[W1_{\rm valid}]/\mathbb EW\le3^t\sqrt\alpha\). [Bonami's inequality, O'Donnell, Chapter 9](https://arxiv.org/abs/2105.10386)

## Filtering native sites with unrestricted exterior repairs

For a printed marked instance with \(L\) disjoint private XNOR disks, the filter can instead query arbitrary *physical clause sites*. Write \(V(L,s)=\sum_{j=0}^{\min(s,L)}\binom Lj\). After the herald allow arbitrary computation and edits to the exterior, and edits to at most \(r\) of the \(3L\) named private representative bits. The conditional probability of producing any valid marked word is at most

\[
                 \min\{1,\,2^{-L}V(L,t)V(L,r)\}.
\]

One representative is taken from the original site or its occurrence copies for each of \(p,q,r'\) in each disk. All other sites may be rewritten in the repair. In the filtering phase, arbitrary data constant on each of the private-switch orbits below can also be supplied freely. The prior may have arbitrary weights on these orbits provided it is uniform within each one.

Indeed flipping all three private sites of a disk preserves each row parity. With occurrence splitting, flip every copy of each switched site and its private intermediate complement bits. Each equality row changes at zero or two sites. These independent translations partition the entire pinned space into cubes \(\{0,1\}^L\). Each physical bit on a cube is constant or depends on just one switch, with an optional known inversion. In a genuine word the three named private representatives have weight at most one, since every pair occurs together in one exact-one row after identifying equal copies. In *any* orbit, the two orientations of a disk complement all three representatives, and exactly one has weight at most one. Thus each orbit has a unique switch vector \(s_0\) satisfying all these necessary weight tests. It need not admit a valid exterior. At any point of switch distance \(d\) from \(s_0\), a repair must alter at least one representative in each of \(d\) disjoint disks, even if every other site can be rewritten. Therefore all successful candidates lie in a ball of at most \(V(L,r)\) switch vectors.

On each such cube any accepted amplitude again has complex Fourier degree at most \(t\), now for *native site queries*. For an amplitude \(f\) and any fixed switch word \(s\), evaluation in the character basis and Parseval give
\[
      |f(s)|^2\le V(L,t)\sum_T|\widehat f(T)|^2
              =2^{-L}V(L,t)\sum_u |f(u)|^2.
\]
Sum this bound over the ball and all accepted amplitudes. Averaging the resulting inequality across all orbits with their actual prior weights proves the posterior bound after arbitrary repairs as specified. No assumption about identifying the correct exterior or the SAT input class is needed. For \(r=0\), the factor is the lower tail at \(t\) of a fair binomial variable of length \(L\). An inverse-polynomial success probability thus requires \(t\ge L/2-O(\sqrt{L\log n})\).

For zero private edits the bound is attained on any one orbit with a genuine known exterior and known preferred private fillings. Prepare a uniform superposition over subsets \(T\subseteq[L]\) of size at most \(t\). With \(t\) padded phase queries to one representative per specified disk, apply its character to the switches and compensate for the known offsets and target \(s_0\). Shorter branches can use the bit-oracle response in its invariant plus state for unused queries. Project back onto the initial superposition. The resulting amplitude is \(V(L,t)^{-1}\sum_{|T|\le t}(-1)^{T\cdot(s+s_0)}\). Orthogonality gives posterior probability exactly \(2^{-L}V(L,t)\) at \(s_0\). This is the Fourier construction underlying quantum oracle interrogation applied inside a known private filling. [Van Dam, quantum oracle interrogation](https://arxiv.org/abs/quant-ph/9805006)

The circuit may instead discard the private proposal entirely and reconstruct its bits from the exterior by the explicit quadratic disk formulas. That uses unrestricted private writes. It leaves the original constructive question on the coupled exterior. These bounds apply to a filter of a presampled word, including conditioning and the specified repairs. A quantum algorithm that directly prepares a different correlated word has a different output law.

The control enumerates the private edit distance on all 32 odd-parity words of a native swap across its four incoming boundaries. It checks Fourier degrees, fourth moments and 756 repaired posterior bounds for 42 explicit query circuits, and the sharp point mass in 44 Hamming-ball Fourier preparations. [Executable checks](../experiments/heralded_parity_queries.py)
