# Reading a measured Gibbs number with a coherent mask

The numerical output itself can be measured before the receiver starts. At independent category error \(1/4\), a classical number and \(k\) remaining coherent mask bits still recover the isolated old word with \(O(n+1)\) supplied records and bounded-error polynomial work when \(2^k\ge8(n+4)\). Include the known affine bit among the coherent coordinates. The other \(k-1\) coordinates are old mask bits. If complementary affine queries share one error, retaining a single classical number and the three coherent mask bits on a four-address, one-error source already suffices. Both results apply to the two registered numerical Gibbs printers. The fresh records and the stated correlations are input hypotheses. [Coherent-slice receiver, density and physical interface](passive-physical-gibbs-reports-coherent-on-one-affine-slice.md)

## Which mask information can remain in a work register?

Use the parent's \(m=2^k,\ c=1-2p,\ a=\mathbb E(1-2W/m)^2\), with \(0<c\le1\). First consider a separate register in a pure state \(|g_z\rangle\) depending on the address inside the slice. Trace it before decoding. Its Gram matrix in the reduced density is \(G_{zz'}=\langle g_{z'}|g_z\rangle\), with unit diagonal. This register is independent of the random flip table. The calculation is conditional on the public coset. For an exact simulation from classical noisy examples, \(G\) must be available independently of the unknown quotient bit. Put \(m\ge2\) and \(\gamma=(ma-1)/(m-1)\), the common off-diagonal expectation of the product of two noise signs.

After removing the correct slice slope, the label-\(+,-\) blocks of the full density at quotient bit \(B\) are
\[
 \frac1{2m}
 \begin{pmatrix}
 G & (-1)^B cG\\
 (-1)^BcG & \gamma G+(1-\gamma)I
 \end{pmatrix}.
\]
Each entry follows by averaging the literal noisy label amplitudes at two addresses. Diagonalize \(G\). An eigenvalue \(\lambda>0\) contributes upper diagonal \(\lambda/(2m)\) and lower diagonal \(\lambda A_\lambda/(2m)\) with
\[
 A_\lambda=\gamma+(1-\gamma)/\lambda.
\]
A zero eigenvalue contributes an orientation-independent block. The largest eigenvalue \(L\ge1\) minimizes \(A_\lambda\), and \(c^2\le A_L\le1\). Thus the smallest attainable posterior error on one conclusive orientation, for equal priors, is
\[
          \eta_L=\frac{1-c/\sqrt{A_L}}2 .
\]
Indeed replace \(c\) in every block by \(\sqrt{A_L}\). The determinant stays nonnegative since \(A_L\le A_\lambda\). The resulting matrices have trace one and a single measured \(\operatorname{BSC}(\eta_L)\) label with the true orientation generates the exact entire density. Conversely accept in a top eigenspace and attenuate the label-plus amplitude by \(\sqrt{A_L}\). Measuring the label in its computational basis realizes this error. With \(g\) the multiplicity of \(L\), the yield is \(gLA_L/m\). For \(\gamma<1\) only the top eigenmodes can attain that confidence and the two-dimensional conclusive bound on each gives this maximum total yield. For \(\gamma=1\) every positive mode attains the original \(p\) at total yield one. Arbitrary Gram data require a way to implement their eigenbasis. Known classical partition records and the symmetric examples below give explicit modes.

For independent flips \(\gamma=c^2\), so \(L\) replaces \(m\) in the ideal error formula. Orthogonal copies of every mask give \(L=1\) and error \(p\). Copying a public function of the mask gives all-ones blocks on its fibers, with \(L\) equal to the largest fiber size. Leaking \(r\) independent linear coordinates gives \(L=2^{k-r}\). A uniform partial dephasing that keeps the original record with probability \(\xi\) and otherwise traces a full address copy has \(G=\xi{\bf1}{\bf1}^\top+(1-\xi)I\) and \(L=1+\xi(m-1)\).

A clean copy of the *two nested predicate truth values* in the registered writer is an instructive finite control. At fixed gauge their pair distinguishes the two possible numerical categories. Equality of the copied states for two addresses is therefore equality of \(z\cdot v\), regardless of \(B\). For nonzero slope \(v\), each fiber has \(m/2\) addresses. With \(m=4\) and exactly one erroneous numerical reply, the optimum retained error rises from zero to \((1-1/\sqrt2)/2\). The full input-dependent work of an actual mean-estimation procedure can carry additional information. This calculation treats just the specified copy. [Literal endpoint and category writer](when-only-endpoint-names-vary-in-the-complete-physical-gibbs-reduction.md)

## Measuring the reported number

Keep the observed number as a classical register, and keep its conditional quantum mask. Ignore any additional work. Measuring the number is dephasing its binary label in the computational basis. After the receiver removes the candidate slope \(v\), the correct-slope density equals the average of the parent's density and its conjugate by \(D_v\otimes Z\), where \(D_v|z\rangle=(-1)^{z\cdot v}|z\rangle\). Indeed the slope-removing controlled XOR takes the former label \(Z\) to this product. A measured classical bit can be embedded back into a qubit before this operation.

Put \(\nu=(1-a)/(m-1)\). For \(v\ne0\) the only informative Fourier modes are \(0,v\). Their label blocks, up to interchanging the two label-basis vectors in the second, are both
\[
 \frac14\begin{pmatrix}1+\nu&(-1)^B c\\(-1)^Bc&a\end{pmatrix}.
\]
Every other mode has diagonal block \(\nu I/4\). The sharp retained error and its optimum yield are
\[
       \eta_{\mathrm{meas}}=\frac12\left(1-\frac{c}{\sqrt{a(1+\nu)}}\right),
       \qquad y=a .
\]
In either informative mode attenuate its first amplitude by \(\sqrt{a/(1+\nu)}\) and read the orientation. The reverse simulation replaces \(c\) by \(\sqrt{a(1+\nu)}\) in both modes. Their rank-one inverses and the uninformed remainder prepare the entire measured-number state from one classical label at this error. Positivity and the parent's two-effect bound prove optimality. For \(v=0\) the signal and conjugate occupy the same mode. Its block has diagonals \((1+a)/4\) and off-diagonal \((-1)^B c/2\). Hence the sharp error is \((1-2c/(1+a))/2\) at yield \((1+a)/2\). These statements assume \(c>0\). Zero-probability modes can be discarded.

In the writer the affine coordinate of the direction evaluates against a *known one*. Make it one of the \(k\) coherent mask bits, so \(v\ne0\) for every old word. Affine complement queries are genuine public row choices and use the same trit gauge within a slice. The mask marginal is unaffected by measuring the number. A Walsh measurement of the mask alone returns the correct \(v\) with probability at least \(a/2\), by the parent's phase calculation before measuring the label. At the correct slope use fresh records for the two-mode filter. For independent error \(1/4\), write \(e=3/(4m)\). Then \(a=1/4+e,\ \nu=e\). The inequality \(1-1/\sqrt{1+x}\le x/2\) gives
\[
       \eta_{\mathrm{meas}}\le(5/4)e+e^2\le3/(2m).
\]
The quotient dimension is now \(h=n-k+1\). At \(m\ge8(n+4)\) the chance of any wrong bit among \(h+4\) retained equations is at most \(3/16\). The same capped elimination, independent attempts and literal verification as in the parent prove the stated recovery bound. The uniform affine choice makes the underlying measured mask marginal the original uniform parity example. Neither choice of coset nor reuse of a measured numeric query is required.

## Restoring the binary label from the affine coordinate

There is also an exact transformation when the two queries with opposite affine constants have the same erroneous bit \(e_z\). Start with the coherent mask \((z,j)\) and measure its numeric answer \(d\), decoded as a public bit. The premeasurement state in that bit coding is
\[
 (2m)^{-1/2}\sum_{z,j}|z,j\rangle|j\oplus f(z)\oplus e_z\rangle,
 \qquad f(z)=B\oplus z\cdot v .
\]
For every table the observed \(d\) is fair. Conditioned on \(d\), the remaining mask is \(m^{-1/2}\sum_z|z,d\oplus f(z)\oplus e_z\rangle\). Adding the observed bit into the affine mask bit restores exactly the parent's binary-label state. This uses only the measured number and its conditional quantum mask. In particular one uniformly located flip among four base addresses, repeated on its affine complement, allows perfect retained equations of yield \(1/4\) after the slope guess. The two old mask coordinates and one affine coordinate stay coherent until the number is read. With completely measured old and affine masks all these models have the same ordinary noisy single-reading law.

The checker reconstructed 13,440 entries after tracing five different mask registers, including unequal fibers and phase changes. It separately summed 8,448 measured-number density entries and 13,296 literal filtering cases. It matched 8,488 restored affine amplitudes. The bare and decorated printers each supplied eight original uniquely satisfying words. The nested-predicate copies gave 6,144 exact mask-overlap tests and complementary numerical outcomes gave 6,144 restored endpoint tests. Across both printers 846 simulated measured-number records yielded all sixteen verified words. The runs used indexed endpoint access on the same 2,578,216,704 and 3,392,390,400 native row fixtures as the parent. [Independent checks of discarded registers and measured native numerals](../experiments/check_reading_a_measured_gibbs_number_with_a_coherent_mask.py)

~~~sh
python3.13 -B experiments/check_reading_a_measured_gibbs_number_with_a_coherent_mask.py
~~~

