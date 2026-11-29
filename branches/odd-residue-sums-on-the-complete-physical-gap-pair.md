# Odd residue sums on the complete physical gap pair

**Theorem 1.** Consider the public connected four-corner family and the original unconditioned Gibbs-mean gap at precision \(2^{-26}\). A measurement may choose an arbitrary weighted sum of **all** signed-address bits of the numbered microscopic input and return that sum modulo three. Against the planted-YES and fair-conditioned-far-NO distributions, any adaptive sequence of at most \(cN\) such measurements has transcript total variation at most \(\exp(-c'N)\) for some fixed \(c,c'>0\). This includes random choice of measurements, arbitrary classical computation on previous replies and unrestricted decoding of the final transcript. Here \(N\) counts microscopic clauses. The same conclusion holds at every fixed odd modulus, with modulus-dependent constants. Reading the designated charge signs separately gives an \(O(N)\) upper bound for the binary promise. [Physical family, sign locations, thermal margins and binary parity control](bounded-independence-for-deciding-the-actual-physical-energy.md)

**Theorem 2.** For a single measurement modulo a growing odd prime \(p\), the scale for a nonvanishing distinguishing advantage is \(\sqrt N\). If \(p=o(\sqrt N)\), every weighted sum has vanishing total variation. If \(p\ge c\sqrt N\) for any fixed \(c>0\), one specified sum has positive advantage bounded below in terms of \(c\). At that scale a constant number of randomized, nonadaptive sums suffices to decide the promise with bounded error on **every** input in this public family. These upper controls decide the two promised ranges of the thermal mean.

## From actual addresses to independent seeds

There are \(M=128h\) proper XOR equations on three shores of size \(h\). A zero matching header covers every site. The remaining \(n=127h\) charges are \(b_e\). All four wrong corners of each equation are printed as ordinary clauses and then compiled by the original compact side-thirteen compiler. Both microscopic printers have \(N=\Theta(n)\) signed clauses. The bare and decorated numerical thresholds are those of the previous thermal theorem.

The complete physical row at each numbered address is constant or has two possible triples indexed by a single \(b_e\). Thus any weighted sum of literal sign or magnitude bits is exactly \(a_0+\sum_e a_e b_e\) modulo the chosen integer. The coefficients are obtained by subtracting the two actual bit values in the all-zero and all-one templates. The argument also allows an arbitrary contribution from one complete row before summing. Conversely, positivity in a specified field of one microscopic row returns \(b_e\), so every such charge sum is implementable up to a public offset. [Literal coefficient conversion](../experiments/odd_residue_sums_on_physical_xor_prints.py)

In the planted law write the two independent matching seeds at position \(i\) as \(x_i,y_i\). A body row on \((A_i,B_j,C_k)\) has charge \(x_i\oplus y_j\oplus x_k\oplus y_k\). After cancelling equal names, let \(S_e\) be its subset of at most four seed bits. Every seed appears in at most \(2(128-1)\) body supports. The certified independence order \(r=\Omega(n)\) ensures that all \(S_e\) are nonempty and distinct. Every \(r\) charges are jointly fair. Under the comparison law all body charges are independent fair bits. Its probability of missing the true far promise is less than \(\exp(-1.7h)\), so conditioning on that promise changes any measurement law by at most this quantity.

## A uniform complex bias bound for dense coefficients

Fix an odd modulus \(m\), and evaluate the phase \(\exp(2\pi i\sum_e a_eb_e/m)\). Let \(s\) count its nonzero coefficients modulo \(m\). If \(s\le r\), the planted and fair expectations coincide exactly. For \(s>r\), order the active supports by inclusion. Each maximal support contains at most 15 distinct nonempty subsets, so there are at least \(s/15\) maximal supports. Form the graph joining intersecting active supports. Its maximum degree is at most \(\Delta=8\cdot128\). Greedily choose maximal supports at distance at least three in that graph. Each choice discards at most \(1+\Delta^2\) candidates, giving at least \(s/K\) selected blocks, where \(K=15(1+\Delta^2)\). Every active term meets at most one selected block. [Executable packing](../experiments/odd_residue_sums_on_physical_xor_prints.py)

Condition on all seeds outside the selected blocks. The remaining seeds are still independent and fair. The phase factors over the blocks. For a selected support \(S\) of size \(j\), its own parity as an integer-valued multilinear polynomial has full coefficient \((-2)^{j-1}\). Each other term omits some member of \(S\) by maximality and distinctness. Hence the coefficient on the whole block is exactly \(a_e(-2)^{j-1}\bmod m\), for every exterior. It is nonzero because \(m\) is odd. The local phase is consequently nonconstant on \(u=2^j\le16\) equiprobable inputs. At least \(u-1\) unordered pairs of inputs have different residues. Squaring the magnitude of its average gives the uniform bound
\[
 \left|\mathbb E e^{2\pi i f/m}\right|^2
 \le 1-\frac{2(u-1)}{u^2}(1-\cos(2\pi/m))
 \le \gamma_m^2,\qquad
 \gamma_m^2=1-\frac{30}{256}(1-\cos(2\pi/m)).
\]
For \(m=3\) this is \(211/256\). Taking products and then averaging the exterior bounds the planted magnitude by \(\gamma_m^{s/K}\). On fair charges it is at most \(\cos(\pi/m)^s\) by direct factorization. Thus the two characteristic functions differ by at most
\[
              \epsilon_m=\gamma_m^{r/K}+\cos(\pi/m)^r
\]
for **every** scalar coefficient vector. This estimate handles frequency multiples that annul some coefficients at a composite odd modulus. The sparse case already has discrepancy zero.

For a fixed batch of \(t\) residues, each joint character is a single sum of that form. Fourier inversion and Cauchy–Schwarz on \((\mathbb Z/m)^t\) bound the joint total variation by \(m^{t/2}\epsilon_m/2\). In the adaptive case fix the random coins. For a specified reply string, the measurements on its path are fixed. Fourier inversion gives a point-probability discrepancy at most \(\epsilon_m\). The sum over the \(m^t\) strings gives \(m^t\epsilon_m/2\). Adding the exceptional far mass proves Theorem 1. A deterministic or randomized function of the transcript cannot increase its total variation.

## One odd prime through the square-root scale

The preceding pointwise bound loses a factor depending on \(p\) if applied separately to each Fourier frequency. To sum the frequencies, write \(\|v\|\) for distance to the nearest integer. If the local full coefficient is \(A\bmod p\), its alternating sum is unchanged when one subtracts the value at any fixed input \(v\) from all the values. By the triangle inequality and Cauchy–Schwarz,
\[
 \|A/p\|^2\le (u-1)\sum_{w\ne v}\|(f(w)-f(v))/p\|^2 .
\]
Sum over \(v\), use \(1-\cos(2\pi z)\ge8\|z\|^2\) in the pair formula, then take a square root. The local average magnitude is at most
\[
       \exp\!\left(-\frac{4}{u(u-1)}\|A/p\|^2\right)
       \le \exp\!\left(-\frac1{60}\|A/p\|^2\right).
\]
At a prime all nonzero frequencies preserve the same active supports. Choose \(L\ge s/K\) separated blocks once and put \(\beta_i=a_i(-2)^{|S_i|-1}\bmod p\) on them. At frequency \(k\ne0\), the planted magnitude is bounded by the product of \(\exp(-\|k\beta_i/p\|^2/60)\). Each nonzero \(\beta_i\) permutes the nonzero frequencies. Hölder with exponent \(L\) bounds the **sum** of these products by
\[
       \sum_{k=1}^{p-1}\exp(-L\|k/p\|^2/60).
\]
For the fair law the same argument applies to the \(s\) nonzero coefficients using \(|\cos(\pi z)|\le\exp(-2\|z\|^2)\). For a dense sum the two frequency totals therefore give a total variation bound at most \(2\sum_{j\ge1}\exp(-c_0n j^2/p^2)\) for a fixed \(c_0>0\). This tends to zero whenever \(p=o(\sqrt n)\). Sparse sums have identical laws. This proves the upper bound for *every* choice of a single weighted sum, also after the far conditioning.

Choose a minimum-support nonzero binary dependence among the body functionals after eliminating the zero header. One exists since \(n>2h\). Its support \(T\) has \(r<\ell=|T|\le n\). No other nonzero dual vector is supported inside \(T\), so the projected planted law is exactly fair bits conditioned on even parity. This choice may be supplied as nonuniform geometric advice. Computing a minimum dependence on an arbitrary template is unnecessary for the lower bound on distinguishability. For the sum of the designated signs on \(T\), read as positive-charge indicators with the known offset, the planted-minus-fair Fourier coefficient at frequency \(k\) is
\[
             \mathbb E_{\rm fair}(-1)^{\sum b_e}\exp(2\pi i k\sum b_e/p)
                    =\left(\frac{1-e^{2\pi i k/p}}2\right)^\ell .
\]
At \(k=(p-1)/2\) this has magnitude \(\cos(\pi/(2p))^\ell\). Half of that magnitude lower bounds total variation. For \(p\ge c\sqrt n\) it stays bounded below. This proves the single-measurement lower bound in Theorem 2.

There is also a worst-case randomized decision at that scale, given the public matrix. Compute a basis of the binary dual by elimination. Two independent uniform dual vectors reject any inconsistent word with probability \(3/4\) if their binary parities are read exactly. For any selected support \(T\), obtain its binary parity \(\pi\) by independently masking its \(\ell\) bits with fair \(z\) and reading \(V=\sum_{e\in T}(b_e\oplus z_e)\bmod p\). This is one signed linear residue sum with a known offset. Put \(\omega=e^{2\pi i/p}\), \(k=(p-1)/2\), and let \(v\) be the unit phase of \(((1-\omega^k)/2)^\ell\). For **each** fixed input,
\[
 \mathbb E_z\left[(-1)^{|z|}\,\Re(\overline v\,\omega^{kV})\right]
       =(-1)^\pi\cos(\pi/(2p))^\ell .
\]
Here \(|z|\) counts mask ones only on \(T\). The statistic lies in \([-1,1]\). For \(p\ge c\sqrt n\), a constant number of repetitions depending on \(c\) estimates its sign with error below \(1/48\). Union bounding the two simulated parities leaves worst-case failure below \(1/3\). All masks and measurement rows can be selected before seeing any replies. For \(p\ge8\sqrt n\), simply unwrap \(V\) to the integer nearest \(\ell/2\) in its residue class. Chebyshev gives error at most \(\ell/p^2\) per parity, so two residues already suffice. This construction uses a computed binary nullspace and works for any word in the numbered promise. It needs no minimum-support certificate.

## Finite checks and scope

For the mod-three control, exhaustive top-coefficient tables on one, two and three seed bits give maximal squared bias \(1/4,7/16,43/64\). Four-bit residue multisets give \(211/256\). On an eight-position header the two packed four-bit blocks share exterior interactions. All 65,536 seed words give exact conditional factorization on the 256 exteriors. The literal checker compares 19,392 terms and masked sums on the original bare and decorated signed-address fields.

On header cycles, all 3,267 tested characters agree with the exact even-sector formula. Repeating four scopes in pairs makes the planted weighted sum identically zero, while only 86 of the 256 fair words give residue zero. This exhibits the role of distinct conditioned supports and dual distance. At even-sector length 1,024 the exact single-sum total variations for primes 3, 17, 37 and 67 are respectively about \(7.17\cdot10^{-65},0.00800,0.25295,0.46377\). Exact Fourier inversion checks 1,458 characters across every leaf of fixed and adaptive three-residue transcripts. Another 2,336 small fixed-input tests verify the signed masking identity for every residue and the uniform unwrapping error bound. [Exact checks and reproducer](../experiments/check_odd_residue_sums_on_physical_xor_prints.py)

The lower bound concerns a decoder receiving the measured residues and public geometry. Allowing a binary parity measurement immediately distinguishes a true dual constraint. Circuits that first compute unrestricted functions of the full print before taking residues, and a solver for the full physical problem, require further arguments. Neither implication from \(P=\mathrm{BQP}\) follows.

    python3.13 -B experiments/check_odd_residue_sums_on_physical_xor_prints.py
