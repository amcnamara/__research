# Fourier growth of coherent queries to a planted forbidden corner

Choose a uniform hidden word \(w\) of \(q\) bits. An address specifies three distinct sites and a public ordering of four possible forbidden corners on them. The answer is the first corner different from the restriction of \(w\). The scopes, orderings and any other side information given to the algorithm are independent of \(w\). Allow a coherent query to XOR the complete answer into its response register, superpositions of addresses, arbitrary workspace, and adaptive computation.

For \(0\le\delta<1/2\) and any fixed

\[
        \alpha < \frac{1/2-\sqrt{\delta(1-\delta)}}{\sqrt{3}},
\]

an algorithm using at most \(\alpha q\) calls outputs a word within \(\delta q\) of \(w\) with probability at most \(\exp[-\Omega_{\alpha,\delta}(q)]\). The bound is uniform in all fixed scopes and orderings. In particular it applies at \(q/144\) calls and radius \(25q/64\). If passage of a verifier requires distance at most \(3q/8\), a list of polynomially many outputs followed by \(q/64\) fully informed edits per output still has exponentially small passage probability, up to the probability of any exceptional instances of that geometric premise.

## Exact amplification by one call

Purify the uniform prior using a register indexed by \(w\). Measure the Fourier weight of this register by the number operator \(N\), which has eigenvalue \(|S|\) on character \(S\). Initially its degree is zero, and any operation on the algorithm's registers alone commutes with \(N\). All prior measurements can be deferred to coherent workspace.

Fix an address and denote its first two corners by \(a,b\). Up to a known XOR of \(a\), the answer performs an XOR of \(a\oplus b\) precisely when \(w\) matches \(a\) on the three sites. Use the Fourier basis of the answer register. Each answer character produces either the identity or a reflection \(I-2vv^*\) on the designated secret bits, up to an overall sign. The vector \(v\) is the Fourier transform of the computational basis word \(a\), so each entry has modulus \(2^{-3/2}\).

For \(u>0\), conjugate the reflection by \(e^{uN}\). Its local block is \(M=I-2xy^*\), with \(x=e^{uN}v\), \(y=e^{-uN}v\) and \(y^*x=1\). If \(\kappa=\|x\|\|y\|\), the two singular values on their span are \(\kappa\pm\sqrt{\kappa^2-1}\). Indeed the squared singular values have product one by the determinant and sum \(4\kappa^2-2\) by the trace of \(M^*M\) on this span. All other singular values are one. The product measure on the three Fourier bits gives \(\kappa=(\cosh u)^3\). Thus the logarithm of the norm of a nonconstant tilted block is exactly

\[
                          L(u)=\operatorname{arcosh}((\cosh u)^3).
\]

Spectator secret bits cancel from the conjugation. Taking the direct sum over addresses and answer characters preserves the bound, including when the query is controlled. For \(T\) calls the normalized final state \(\Psi\) therefore satisfies

\[
 \|e^{uN}\Psi\|\le e^{T L(u)},\qquad
 \|\mathbf1_{\{N>D\}}\Psi\|\le e^{T L(u)-u(D+1)}
\]

for integer \(D\). Since \((\cosh u)^3=1+3u^2/2+O(u^4)\), \(L(u)/u\to\sqrt3\) as \(u\downarrow0\). The speed \(\sqrt3\) is a bound on Fourier growth; achievability for recovering the hidden word would require an additional algorithm.

## Low Fourier degrees and a Hamming ball

Fix an output label \(z\). Let \(M_z\) count how many hidden bits agree with \(z\), and let \(P_r=\mathbf1_{\{N\le r\}}\). In the secret Fourier basis \(M_z\) is \(qI/2\) plus half the sum of the \(q\) single-bit flips with signs \((-1)^{z_i}\). For a unit vector supported at degrees at most \(r\), let \(p_i\) be the probability of Fourier bit one at \(i\). The expectation of the flip has absolute value at most \(2\sqrt{p_i(1-p_i)}\) by Cauchy–Schwarz, also for a vector with workspace. Concavity and \(\sum p_i\le r\), for \(r\le q/2\), yield

\[
      \|P_rM_zP_r\|\le q\left(\tfrac12+\sqrt{(r/q)(1-r/q)}\right).
\]

Here the compressed operator is positive. One multiplication raises Fourier degree by at most one. Thus \(M_z^\ell P_D=(P_{D+\ell}M_zP_{D+\ell})^\ell P_D\). On the Hamming ball in question \(M_z^\ell\) is at least \([(1-\delta)q]^\ell\). For \(D+\ell\le\eta q\), \(\eta<1/2\), the norm of projection from degree at most \(D\) into that ball is at most

\[
                \left[\frac{1/2+\sqrt{\eta(1-\eta)}}{1-\delta}\right]^\ell .
\]

Choose \(\sqrt3\,\alpha<D/q<(D+\ell)/q<1/2-\sqrt{\delta(1-\delta)}\) with fixed positive gaps (up to integer rounding). For sufficiently small fixed \(u\), the weight-\(>D\) amplitude is exponentially small. With \(\ell=\Theta(q)\) the low-degree ball bound is exponentially small as well. Make the bound conditional on the **output label** by using a controlled ball projector on the separate final answer register. It is a direct sum of the same uniform norm bounds; no conditioning on a rare measurement outcome is necessary. Add the two amplitude bounds and square to obtain the probability. A list of \(J\) outputs costs a factor at most \(J\) by the union bound.

There is an explicit finite-size bound at \(T\le q/144\) and \(\delta=25/64\). Set \(z=26/25\), \(a=793/800\), and let \(H\) be the orthonormal two-by-two Walsh transform. Put \(D(c)=\operatorname{diag}(1,c)\), \(W=\|D(a)H D(1/z)\|^2\), and \(R=\exp[2L(\log z)]\). The Hamming-ball projector at radius \(r\) is bounded in squared norm by weighting each computational basis amplitude by \(a^{\mathrm{distance}-r}\), since this weight is at least one on the ball. Insert \(z^{-N}z^N\) before transforming back to the secret computational basis. The product of the \(q\) one-bit norm bounds and the \(T\) query bounds gives \(P_{\rm success}\le a^{-2r} W^q R^T\). Changing the output label only permutes rows of the single-bit transforms and changes column signs, which preserve the needed norm.

The number \(W\) is the larger root with trace \((1+a^2)(1+z^{-2})/2\) and determinant \(a^2z^{-2}\). The larger root for \(R\) has trace \(4[(z+z^{-1})/2]^6-2\) and determinant one. Rational upper enclosures of these two quadratic roots give \(W^{288}R^2<(999/1000)a^{225}\). Thus the single-output bound in this range is at most \((999/1000)^{q/288}\), including at finite \(q\).

## What an informed edit can change

If some output can be edited at at most \(q/64\) sites into a passing word, and all passing words lie within \(3q/8\) of the hidden plant, that original output must lie within \(25q/64\) of the plant. The conclusion applies to the actual distribution of public data conditional on any plant-independent public seed. A separate estimate of the probability of failing the geometric premise can be added by a union bound, without making the conditioned prior uniform. For fresh calls across trials the query hypothesis concerns each candidate's marginal experiment or the total calls used to generate its list. The Fourier calculation alone uses no claim about which printed verifier has this geometry.

[Exact reflection, full-corner query and circuit checks](../experiments/check_fourier_growth_of_corner_queries.py)
