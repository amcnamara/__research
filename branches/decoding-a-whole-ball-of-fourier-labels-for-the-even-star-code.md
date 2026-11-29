# Decoding Fourier labels for the attainable even star code

On every successful nonfallback regular SAT print from the signed four-residue construction, **every Fourier state supported on a whole uniquely decodable error radius has exponentially small probability of even 50.1% target agreement**. This covers arbitrary input-dependent amplitudes, coherent work registers, and subsequent optimization over all the new component marks. It holds even on YES, where some attainable word agrees almost everywhere. A different input-only construction on the connected mixed-component control uses a decodable set of basis labels and produces exponentially many distinct passing profiles. [Even-output code and the mixed control](which-even-outputs-are-attainable-on-the-signed-four-residue-sat-lift.md) · [51% native readout threshold](rounding-four-residue-signed-star-profiles-on-the-complete-folded-sat-test.md)

The circuit being tested prepares a superposition of binary row labels \(e\), computes their transpose syndrome, cleans the labels by a decoder and then Fourier samples the syndrome. Jordan et al. use this construction for binary maximum linear satisfaction among other optimization problems. A separate study treats typical transposed Gallager instances and a specified decoding threshold. Here the matrix is the received SAT-derived one, the radius guarantee is worst-case, and the event concerns the measured word. [Jordan et al., *Nature* (2025)](https://doi.org/10.1038/s41586-025-09527-5) · [Anschuetz, Gamarnik and Lu, arXiv:2509.14509v1 (2025)](https://arxiv.org/html/2509.14509v1)

## A probability bound up to the decoder's last shell

Let \(A=[B\mid\Gamma]\) generate the \(P\)-coordinate binary even-output code by \(A\theta\), where \(\theta\) comprises the high site bits and the component marks. Its rank is \(r=N=60P/D\) on the complete signed lift, \(D=3{,}571{,}320\). The syndrome of a row label is \(A^\top e\). A decoder correct on **every** label \(|e|\le l\) makes this map injective on that ball, so \(d=\min_{e\ne0:A^\top e=0}|e|\ge2l+1\). After the inverse Walsh transform any such normalized state has density, relative to uniform \(\theta\),
\[
    \|f(\theta)\|^2,\qquad f(\theta)=\sum_{|e|\le l}a_e(-1)^{e\cdot A\theta},
       \qquad \sum_e\|a_e\|^2=1.
\]
The vectors \(a_e\) can be arbitrary complex work-register states. Cleaning on an input-dependent subset of the ball fits this formula whenever the full ball is uniquely decodable, even if the implementation uses a different uncomputation. Every mixture obeys the same bound.

For signed objective \(S(\theta)=\sum_{p=1}^P \varepsilon_p(-1)^{(A\theta)_p}\), choose \(\varepsilon_p\in\{-1,1\}\). For the constant target one all signs are negative, and the agreement fraction is \((1+S/P)/2\). Shifting by any component word just changes these signs. If the Fourier labels were formal independent cube coordinates, multiplying by \(S\) on their coefficients would be the signed cube adjacency \(T\), which adds or removes one index. Its upward operator from level \(j\) has norm at most \(\sqrt{(P-j)(j+1)}\). Cauchy–Schwarz at each output subset gives the bound by counting its \(j+1\) predecessors and the \(P-j\) successors of every input. Its downward operator is the adjoint. Different incoming levels have orthogonal outputs within either direction. Hence with \(R=l+k\le P/2\),
\[
       \|T^k a\|^2\le [4R(P-R+1)]^k\|a\|^2.
\]
For the actual matrix, push these coefficients onto \(A^\top e\) after all \(k\) steps. Equal syndromes add. With \(M_R\) the maximum number of labels of weight at most \(R\) in one syndrome fiber, Cauchy–Schwarz and Parseval give
\[
 \mathbb E_{\rm unif}\|f\|^2 S^{2k}\le M_R[4R(P-R+1)]^k,\qquad
 \Pr_f[S\ge2\epsilon P]\le
 M_R\left[\frac{R(P-R+1)}{\epsilon^2 P^2}\right]^k.                 \tag{1}
\]
In particular the probability estimate can use moments extending beyond the exact decoding radius. It accounts for interference of all labels that first acquire a common syndrome there.

To bound \(M_R\), place \(M\) words from one fiber inside the ball. Their pairwise distances are at least \(d\). If coordinate \(j\) has \(n_j\) ones, the total over unordered pairs is \(\sum_j n_j(M-n_j)\le M^2R(1-R/P)\) by concavity and \(\sum_j n_j\le MR\). Thus
\[
            M_R\le \frac{d}{d-2R(1-R/P)}
\]
when the denominator is positive. In particular \(k=\lfloor l^2/(2P)\rfloor\) gives \(d-2R(1-R/P)\ge1+l^2/P\). The kernel is nontrivial here, so \(d\le P\) and \(M_R\le P\). This is the binary Johnson argument at the additional radius used by (1). [Johnson, *IEEE Transactions on Information Theory* (1962)](https://doi.org/10.1109/TIT.1962.1057714)

For the measured 50.1% threshold take \(\epsilon=10^{-3}\). The injective ball has at most \(2^r\) elements. For all sufficiently large \(P\) this forces \(l<9\cdot10^{-7}P\). Otherwise take \(j=\lceil9\cdot10^{-7}P\rceil\le l\). Then \(\binom Pj\ge(P/j)^j\ge2^{19j}\), whereas \(19(9\cdot10^{-7})>60/D\). For \(l\ge10^{-15}P\), the stated \(k\) grows linearly with \(P\), and the bracket in (1) is below \(0.91\) for sufficiently large \(P\). This proves exponential suppression in this range.

For \(l<10^{-15}P\), at every \(\theta\) the density is at most \(\sum_{j\le l}\binom Pj\le\exp[P h(10^{-15})]\), where \(h\) uses natural logarithms. Under uniform \(\theta\), condition on the marks. The remaining fair high site bits make each signed target indicator fair, and each high bit enters at most \(D\) such indicators. The read-\(D\) bound makes the uniform target event at most \(\exp[-2\epsilon^2P/D]\). The binary relative entropy bound here follows also by integrating its second derivative \(1/[q(1-q)]\ge4\) from \(q=1/2\). Since \(h(10^{-15})\le10^{-15}(1+15\log10) <\epsilon^2/D\), this also leaves exponential suppression. All constants are independent of the signing and of the decoder. There are at most \(2^{60P^{1/5}}\) postmeasurement shifts by the extra marks. A union bound retains \(\exp[-\Omega(P)]\) for their fully informed optimum. The conclusion concerns reaching the specified modular agreement. The original Boolean verifier can accept other words. [Read-\(D\) tail and signed layout](which-even-outputs-are-attainable-on-the-signed-four-residue-sat-lift.md)

More generally, take a sequence with rank ratio at most \(\rho<1\), and for every fixed displacement assume exponentially small uniform probability of exceeding half by any fixed positive amount. Write \(\alpha=h_2^{-1}(\rho)\) on \([0,1/2]\), using bit entropy. The same proof gives exponential suppression for every fixed agreement threshold above \(1/2+\sqrt{\alpha(1-\alpha)}\). Indeed ball packing gives \(l/P\le\alpha+o(1)\) by the binomial mode bound. In (1) take \(k=\lfloor\mu l^2/P\rfloor\) for a sufficiently small fixed \(0<\mu\le1/2\), keeping \(R/P<1/2\) and the bracket strictly below one. For sufficiently small fixed \(l/P\) use the density bound and the assumed uniform exponential tail. This is an upper bound for a class of Fourier states, without an assumption about the time required to perform syndrome decoding.

## A decodable set that can emit a passing character

A row basis \(I\) gives a binary transversal consisting of all labels supported on \(I\). Its syndrome map is invertible by elimination on its image. The uniform state on this transversal, phased by \((-1)^{|e|}\), emits exactly the unique codeword whose entries at \(I\) all equal one. For any supplied attainable word \(y\), choose a basis of the rows where \(y=1\), then extend to a row basis of \(A\). Every solution with ones on the extended basis preserves **every** previous one, since those row dependencies already held in \(y\). In particular some row basis emits a maximum-weight codeword on every instance. A polynomial input-only rule finding a basis with at least 51% agreement would perform the required acquisition on the regular YES images. A trial basis is efficiently scored.

On the noisy connected control the modal equations are consistent and the basis can be extended in this way. More generally the exact target fails on each genuine core, so elimination returns an odd word \(k_0\in\ker A^\top\), an inconsistent dependency. Take any linear section \(R\) of the syndrome map on its image \(T\). For any efficiently computable Boolean phase \(F:T\to\mathbb F_2\), set
\[
       Q(s)=R(s)+\big(F(s)+|R(s)|\bmod2\big)k_0 .
\]
Then \(A^\top Q(s)=s\) and \(|Q(s)|\bmod2=F(s)\). This is the single-kernel-direction phase programming of the earlier syndrome construction applied to the attained even code. [Original derivation](word-extraction-from-syndrome-phases.md)

This transversal and its inverse on the support are polynomial-time reversible. Preparing uniform \(s\), phasing its label by the same ordinary target-one sign and cleaning it implements the Walsh spectrum of \(F\) exactly. Thus a proof covering all efficiently decodable, input-dependent supports must account for the phases they encode. If one *classically evaluable* phase has inverse-polynomial correlation with a single passing character, the Goldreich–Levin algorithm also recovers a polynomial list containing it using a linear basis of \(T\), and the verifier identifies a passing member. A guarantee on total spectral mass over passing characters need not supply such a heavy character. [Goldreich and Levin, STOC (1989)](https://doi.org/10.1145/73007.73010)

For example, let \(\theta_*\) encode the computed modal word in the chain of \(j\) cells. Choose \(2j\) high-bit directions \(d_i\) at even sites with \(Ad_i\) independent. These exist since each \(V\) component already has binary rank 61 on its internal rows. Independent columns can be selected from the actual even sites by elimination. On \(T\) take the phase
\[
 F(s)=s\cdot\theta_*+
       \sum_{i=1}^j (s\cdot d_{2i-1})(s\cdot d_{2i})\pmod2 .
\]
Each two-bit quadratic term has four Fourier coefficients of magnitude \(1/2\). The displayed coordinates are independent on \(T\), so the distribution is exactly uniform on the \(4^j\) distinct profiles \(A\theta_*+\sum_i b_iAd_i\). Changing high bits of the even sites affects only stars incident to the \(V\) components. There are at most \(128j\) such stars among \(862j-2\), and the initial profile has only \(2j\) errors. Every emitted profile thus exceeds 51% agreement, and the compatible bit fill at the even sites can be kept fixed. Every preimage preserves the odd component constants up to complement, so every resulting word still passes on this connected family. The input-only classical construction here also samples these outputs by drawing the \(b_i\) independently. On the genuine SAT lift a phase or basis producing comparable passing mass is open.

Finite Walsh enumeration checked both the unfolded moments and their exact sums after syndrome collisions, including kernels of distances 3, 5 and 8. The Johnson denominator bound passed 16,298 integer cases. All 263 distinct small supplied profiles kept every target-one coordinate after extending to a full row basis. A seven-row inconsistent system gave a programmable point mass and a 16-character distribution with identical nonzero probabilities. The two-cell signed construction gave 16 passing profiles. On the separately hidden 490,200- and 645,000-row native prints, all four one-cell outcomes passed with original loss 354 and 368 respectively. The radius estimates and the asymptotic probability result are analytic. [Exact signed Walsh and physical-word checks](../experiments/check_decodable_fourier_labels_for_the_even_signed_star_code.py)
