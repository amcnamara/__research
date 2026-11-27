# Reading all Fourier labels of the guarded verifier

Let the signed NAE verifier have \(N\) triples on \(n\) sites. The binary linear map \(A=B^\mathsf T\) sends a word to the two relative bits on each triple. Write \(C=\mathrm{im}\,A\), with rank \(\rho\). In each four-entry unit vector \(f_e\), the three allowed inputs have modulus \(1/\sqrt{3+\lambda^2}\) and the forbidden input has modulus \(\lambda/\sqrt{3+\lambda^2}\), for \(0\le\lambda\le1\). The phases may depend on the signed input. Prepare their product in the Walsh basis, compute the syndrome \(Bu\) of the labels \(u\), and measure the labels in the Walsh basis. Keep the full record \(z\). Apply Hadamards on the syndrome to enter the site-word basis. This operation sums *all* labels in each syndrome with a record-dependent character. [Native Fourier construction](native-fourier-decoding.md) · [Jordan et al., decoded quantum interferometry](https://doi.org/10.1038/s41586-025-09527-5)

## Exact measured law and the price of restoring the signing

The unnormalized word amplitude at record \(z\) is
\[
 g_z(x)=2^{-n/2}\prod_e f_e(z_e+(Ax)_e).
\]
Indeed the two sets of Walsh signs give the character \((-1)^{u\cdot(z+Ax)}\) in the sum over \(u\), inverting each local Walsh transform. The joint probability is \(|g_z(x)|^2\). One can generate it classically by drawing \(X\) uniformly, drawing independent four-valued \(E_e\) with probabilities \(|f_e|^2\), and returning \((Z,X)=(AX+E,X)\). Any efficient classical correction of both measured records therefore already has a classical sampler. Inverse-polynomial probability of crossing the strict native NO threshold on every YES would give NP = RP by checking the word. This consequence permits nonlinear processing of every bit of both records and needs no constant slack.

If \(z=Av\), translating the word by \(v\) restores the intended amplitudes, including their phases. At \(\lambda=0\), let \(s\) count native satisfying words. The exact probability of such an outcome is \(s/(2^{n-\rho}3^N)\), since \(E\) is uniform on the \(3^N\) allowed local strings and exactly \(s/2^{n-\rho}\) are codewords. More generally a record within block Hamming distance \(b\) of \(C\) has a translation after which every hard-filter sample fails at most \(b\) tests. Computing a nearest codeword is unnecessary for the following upper bound. Since \(d(Z,C)=d(E,C)\), for \(0\le\eta\le1/2\),
\[
 \Pr[d(Z,C)\le\eta N]\le
 \frac{2^\rho\sum_{j\le\eta N}\binom Nj3^j}{(3+\lambda^2)^N}
 \le 2^{-N[\log_2(3+\lambda^2)-\rho/N-h_2(\eta)-\eta\log_2 3]}.
\]
The guarded compiler has \(\rho\le N\). Taking \(\eta=1/16\) already gives a positive exponent, over 0.148 bits per triple even at zero temperature. Its soundness fraction is smaller still. This is a bound on a sufficient certificate of a good correction. A distant record can still yield a good word after processing. [Native site count](native-fourier-decoding.md#how-much-information-the-labels-contain) · [Original budget](contextual-plane-relaxation.md)

## What an affine correction must do to the old bits

Consider any affine translation of the observed word, \(W=X+LZ+d\). Conditioned on \(E\), its old coordinates are uniform on a translate of the image of the old rows of \(I+LA\). Let \(d_0\) be the codimension of that image in the \(n_0\) old coordinates. Suppose the input has \(m\) old signed three-literal clauses on distinct sites, of maximum occurrence \(D\), and the strict rejection budget is \(\gamma m\) with \(\gamma<1/8\). A uniform old word fails \(m/8\) clauses on average. Since \(\sum_i d_i^2\le3Dm\) for the occurrence counts, bounded differences bounds its probability of beating the old budget by \(e^{-cm}\), where \(c=2(1/8-\gamma)^2/(3D)\). Conditioning a fair old word on any affine slice of codimension \(d_0\) increases that bound by at most \(2^{d_0}\).

Even with arbitrary changes to **all private bits and references** after the old coordinates are set, a word that beats the original raw native budget decodes to one of those old bits or their global complement beating the old budget. This follows by reference majority repair and the pointwise lower bound of each guarded old clause. Thus success is at most \(2^{1+d_0}e^{-cm}\). A record-dependent choice from a menu of \(M\) such affine rules, each of codimension at most \(d_0\), costs at most a further factor \(M\) by a union bound. The menu may be built from the whole formula. On this image a polynomial menu needs to remove a linear number of independent uniform old directions to have inverse-polynomial success. A hard-coded old witness can of course remove all of them. [Guarded decoding](contextual-plane-relaxation.md) · [Bounded differences on the source](forest-gap-derandomization.md)

There is also constructive extraction for a supplied single affine correction with affine output on every scored site. Conditional on any prefix of the independent seeds \(X,E\), output parities have computable expectations: a parity is a product of characters on independent blocks, some fixed by the prefix. Walsh inversion gives every logarithmic-order joint marginal to polynomial precision. If inverse-polynomial seed mass on this input attains constant slack below its NO threshold, use the all-pass expander-walk statistic and fix the *generator seeds* in succession, retaining its conditional expectation. This directly produces a word below threshold on that instance. There are at most four options per seed; at each step restrict to positive-probability children. Inverse-polynomial additive error smaller than the initial walk margin divided by four times the seed count suffices. The constructive statement uses the specified affine lift to evaluate the walk. [Walk margin and extraction](verifier-walk-marginals.md#recovering-a-word-on-the-same-native-instance)

## Keeping the conditional word coherent

The previous measured law also permits an inference test for quantum corrections made *before* measuring the word. Suppose that for each output parity queried, conjugating its diagonal sign operator by the correction at record \(z\) yields a signed permutation
\[
 O_z|x\rangle=c_z(x)|\pi_z(x)\rangle .
\]
Require a uniformly computable involution \(\pi_z\) and unit phases with \(c_z(\pi_z(x))=\overline{c_z(x)}\). Every record-dependent Clifford correction satisfies this for every parity, even with a nonlinear classical rule choosing its circuit. There is a bounded classical estimator for the resulting quantum parity moment. Draw \((z,x)\) from the exact measured law above, put \(x'=\pi_z(x)\), and return
\[
 T=\frac{2\,\Re[c_z(x) g_z(x)\overline{g_z(x')}]}{|g_z(x)|^2+|g_z(x')|^2}.
\]
The sampled denominator is positive, and \(|T|\le1\). Pairing \(x\) with \(x'\) shows \(\mathbb E T=\sum_z\langle g_z|O_z|g_z\rangle\), including at fixed points. Each ratio uses only local amplitudes. Computational statements here assume efficiently samplable local tables and products evaluable to the required relative precision on their nonzero entries, as for fixed rational amplitudes up to normalization and fourth-root phases. Rare record probabilities never enter a denominator on their own. [Van den Nest, classical estimation of sparse observables](https://arxiv.org/abs/0911.1624)

On logarithmically many output bits, each marginal atom is the average of polynomially many signed parity moments. Estimating them at inverse-polynomial precision determines the walk gap with bounded error. Consequently a uniform family of these coherent corrections with inverse-polynomial probability of constant native slack on every YES already puts SAT in BPP. SAT self-reduction with amplified calls followed by verifying the assignment then gives **NP = RP**. Inverse-polynomial *mean* slack also suffices using just the constant-order test means. This calculation does not provide a classical sampler for the full corrected quantum output.

A deterministic calculation covers a different feedback condition. For each queried output parity suppose a polynomial-size list partitions records into affine cells, with a specified Pauli on each cell. The list and Paulis must be uniformly computable for queries on logarithmically many sites. Cells may have linear codimension. For a record character indexed by \(u\) and a fixed Pauli \(\omega X^a Z^b\), the joint moment is
\[
 \sum_{z,x}(-1)^{u\cdot z+b\cdot x}\,\omega g_z(x)\overline{g_z(x+a)}
 =\omega\,\mathbf1_{A^\mathsf T u=b}
 \prod_e\sum_{y\in\mathbb F_2^2}(-1)^{u_e\cdot y} f_e(y)\overline{f_e(y+(Aa)_e)}.
\]
Substitute \(y=z+Ax\) and sum over the fair \(x\). For a cell of codimension \(k\), its indicator expands into \(2^k\) record characters with coefficients of modulus \(2^{-k}\).

For every such cell \(H\), \(\Pr[Z\in H]\le(2/3)^k\). Conditional on \(X\), these are affine equations on independent pairs \(E_e\). Row-echelon reduction with columns grouped by pair gives zero, one or two pivots in each pair, for a total of \(k\). Given all later pairs, a single pivot restricts the current pair to a line, of mass at most \(2/(3+\lambda^2)\le2/3\); two pivots specify a point, of mass at most \(1/(3+\lambda^2)\le(2/3)^2\). Integrate from the earliest pivot block, using this bound uniformly over later values. For a list of \(M\) cells, omitting those with \(k>K\) changes the moment by at most \(M(2/3)^K\) since each conditional Pauli has norm one. Choosing \(K=O(\log(M/\epsilon))\) gives deterministic additive error \(\epsilon\) in polynomial time. Thus a successful affine-cell feedback construction under the same robust-tail guarantee gives **P = NP**. Arbitrary per-record Clifford feedback has the preceding randomized bound. A quantum operation outside both inference tests could still use the remaining amplitudes.

The checker compares integer Fourier amplitudes to the factorized law, measures exact gauge events and tests the affine slices. It independently contracts the record-dependent observables as dense finite matrices and through the character product. [Exact controls](../experiments/native_fourier_erasure.py)
