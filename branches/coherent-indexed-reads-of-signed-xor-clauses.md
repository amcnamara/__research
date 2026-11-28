# Coherent indexed reads of signed XOR clauses

On the connected full-row-rank ternary XOR clause family with \(g\) hidden signs, the hard quantum query threshold for passing the original verifier is
\[
                   q/g=\tfrac12-\tfrac{\sqrt3}{4}=0.0669872981\ldots .
\]
A fixed fraction below this value gives exponentially small success on some signing. A fixed fraction above gives success \(1-\exp(-\Omega(g))\) on every signing. At the threshold itself, with the query count rounded down and the verifier's strict loss cutoff, a uniform protocol passes with probability \(\Omega(1/g)\). The corresponding classical threshold is \(1/2\), even allowing adaptive classical queries to arbitrary parities of the signs. The full physical law concentrates inside a smaller loss ball. For it, every fixed query fraction below \(0.4779083085\ldots\) incurs exponential reverse second moment on some signing. [Printed family, classical optimum and physical concentration](signed-pair-summaries-on-affine-sat.md)

## What is read and what is returned

The unsigned ternary scopes have incidence matrix \(D\) of row rank \(g\). On scope \(i\) print four clauses, one for each forbidden corner of parity \(1-b_i\). The one- and two-position sign histograms of each packet are independent of \(b\). The loss on the \(4g\) original clauses is \(V_b(x)=|Dx\oplus b|\). Examples include the connected degree-12 invertible cycles at \(3\nmid g\) and the grids with a private variable on each edge. Every predicted charge word \(y\) can be lifted to \(Dx=y\) by binary elimination.

Before it fixes \(x\), the sampler has the scopes and histograms and can use the individual-index bit oracle \(\lvert i,z\rangle\mapsto\lvert i,z\oplus b_i\rangle\) at most \(q\) times on every run. All workspace, interleaved unitaries, measurements and private randomness are allowed. After that choice, an encoder and microscopic completion may read the entire signing while retaining \(x\). The perfect-word control reads all printed charges and solves \(Dx=b\). A coherent oracle for arbitrary masks implements the character \((-1)^{a\cdot b}\) in a single call and a Walsh transform then recovers the whole signing. The indexed oracle charges each individual sign involved in a character.

## Exact finite minimax probability

Let \(H_g=H^{\otimes g}\) be the normalized Walsh transform and \(P_k\) the diagonal projector onto words of weight at most \(k\). For integer \(0\le d,q\le g\),
\[
  \mathcal P_g(q,d)=\sup_{\text{indexed-query algorithms}}\min_b\Pr[V_b(x)\le d]
                    =\|P_d H_g P_q\|^2 .                                      \tag{1}
\]
To prove the upper bound, purify the calculation and retain the amplitudes \(\psi_y(b)\) for each measured prediction \(y\), including its residual workspace. Each component of \(\psi_y\) is a Walsh polynomial on \(b\) of degree at most \(q\). In the target's plus/minus basis, one bit query either preserves a component or multiplies it by the character of the selected index. All sign-independent operations preserve the resulting degree bound. Multiplication in the Fourier basis by the signs \((-1)^{S\cdot y}\) translates a ball about zero to the ball about \(y\) without changing the degree. Thus the squared norm of \(\psi_y\) on its successful signings is at most the right side of (1) times its full squared norm. Summing over outcomes and averaging uniformly over \(b\) proves the worst-signing bound.

Conversely prepare a normalized right singular vector \(u\) supported on \(|S|\le q\) attaining the norm in (1). Enumerate the elements of \(S\) coherently, phase-query each of them, and put the target in its invariant plus state on unused calls. Uncomputing these index lists leaves \(u_S(-1)^{S\cdot b}\). Apply \(H_g\), measure \(y\), and lift it to an old word. The error distribution is \(|(H_g u)_{y\oplus b}|^2\) on **every** signing. At \(d=0\) the exact probability of recovering the full signing is \(2^{-g}\sum_{j\le q}\binom gj\), attained by uniform amplitudes on the frequency ball. [Van Dam, oracle interrogation](https://arxiv.org/abs/quant-ph/9805006) · [Earlier private-site character control](heralded-parity-queries.md)

The norm has a polynomial-size calculation. In spin sector \(j\) the two cutoff weights decrease by \(j\), and \(n=g-2j\) symmetric bits remain. This follows by decomposing the tensor power of a two-dimensional space into a symmetric power times \(j\) exterior pairs. Each pair has occupation one in either basis, and transforms by the determinant of \(H\). On the symmetric power the normalized matrix from input weight \(\ell\) to output weight \(k\) is
\[
  2^{-n/2}\sqrt{\binom nk/\binom n\ell}\,K_\ell(k),
 \qquad K_\ell(k)=\sum_i(-1)^i\binom ki\binom{n-k}{\ell-i}.
\]
Take the largest squared norm over all nonempty sectors, including the nonsymmetric ones. Equivalently use the integer Gram with entries \(\sum_{k\le d-j}\binom nk K_\ell(k)K_m(k)\) and diagonal metric \(2^n\binom n\ell\), for \(\ell,m\le q-j\). All sums also respect \(0\le k,\ell,m\le n\). Strict positive definiteness of a rational multiple of this metric minus the Gram gives a certified eigenvalue enclosure by bisection. Transposing the original Walsh submatrix interchanges \(q,d\). These operations have polynomial bit cost in \(g\) and accuracy bits. One can realize a maximizing sector by using \(j\) singlets on disjoint pairs and a superposition of symmetric weight states on the other sites. [Spin decomposition and state preparation for native readout](interference-under-a-left-syndrome-budget.md#maximum-threshold-probability-with-a-hard-cutoff)

## The probability on both sides of the threshold

Let \(0<\delta<1/2\), \(d=\lceil\delta g\rceil-1\), and write \(\alpha_*(\delta)=1/2-\sqrt{\delta(1-\delta)}\). For \(a,b\in(0,1]\), write \(D(a)=\operatorname{diag}(1,a)\), \(M=D(a)HD(b)\) and \(\nu=\|M\|^2\). Inserting the two diagonal factors into (1) gives
\[
 \mathcal P_g(q,d)\le a^{-2d}b^{-2q}\nu^g,\qquad
 \nu=\frac{S+\sqrt{S^2-4a^2b^2}}{2},\qquad S=\frac{(1+a^2)(1+b^2)}2.          \tag{2}
\]
Put \(a=e^{-s}, b=e^{-t}\). Near zero,
\[
 \log\|M\|=-\tfrac12(s+t-\sqrt{s^2+t^2})+O((s+t)^2).
\]
Indeed the first-order contraction is the least eigenvalue of \(sH\operatorname{diag}(0,1)H+t\operatorname{diag}(0,1)\). For \(q\le\alpha g\) with \(\alpha<\alpha_*(\delta)\), the vector \((1-2\delta,1-2\alpha)\) has length greater than one. Choosing small \((s,t)\) in that direction gives exponential decay. This is the two-ball instance of the sharp cube uncertainty threshold. Formula (2) also gives finite constants. With \(\delta=1/4,\ \alpha=1/16\), the choices \(a=222/256,\ b=199/256\) give \(\mathcal P_g\le(999/1000)^g\). [Polyanskiy and Samorodnitsky, Theorem 9](https://people.lids.mit.edu/yp/homepage/data/uncertain.pdf)

If \(\alpha>\alpha_*(\delta)\), choose \(p\) strictly between \(\alpha_*(\delta)\) and \(\min(\alpha,1/2)\). The product vector \((\sqrt{1-p},\sqrt p)^{\otimes g}\) has binomial frequency weight of mean \(gp\). Its unqueried Walsh transform has independent output errors of probability \(1/2-\sqrt{p(1-p)}<\delta\). Projection onto frequencies of weight at most \(\lfloor\alpha g\rfloor\) discards exponentially small squared norm. The triangle inequality and the binomial tails give the claimed high passing probability after the phase queries. A failed initial projection can produce any fixed word. This is a uniform polynomial-size procedure.

At the rounded boundary use \(p=\alpha_*(\delta)\). Reserve \(L=\lceil 3/\min(p,\delta)\rceil\) charges and guess them fairly, keeping all \(q=\lfloor pg\rfloor\) queries and the full error allowance for the remaining \(n=g-L\) charges. For sufficiently large \(g\), both \(q\) and \(d\) are at least one above the ceiling of their respective binomial means \(np,n\delta\). A binomial median lies between the floor and ceiling of its mean. Stirling's formula gives mass \(\Omega(n^{-1/2})\) to the next integer at either fixed bias. For the remaining product vector \(v\), both \(\|P_q v\|^2\) and \(\|P_d H_n v\|^2\) are therefore at least \(1/2+c/\sqrt n\). Consequently
\[
      \|P_d H_n P_qv\|\ge\|P_dH_nv\|-\|(I-P_q)v\|=\Omega(n^{-1/2})
\]
where the lower bound uses the difference on the right. The initial frequency projection with fallback already realizes the squared unnormalized success. All reserved guesses are right with probability \(2^{-L}\) for every signing. This proves \(\Omega(1/g)\) even with the strict native cutoff. Increasing \(L\) by a fixed amount also handles a fixed additive deficit in queries. The constant-charge rounding argument was supplied in the independent supervisor check. [Kaas and Buhrman, binomial medians](https://ir.cwi.nl/pub/8056/)

## Exact exponential rate below the threshold

For fixed \(0<\alpha<\alpha_*(\delta)\) and \(q=\lfloor\alpha g\rfloor\), a matching lower bound prices the rare passing event. Define
\[
  f(s,t)=\log\|D(e^{-s})HD(e^{-t})\|+s\delta+t\alpha,\qquad
  \log\mathcal P_g(q,d)=2g\min_{s,t\ge0} f(s,t)+O_{\alpha,\delta}(\sqrt g).    \tag{3}
\]
The minimum is negative by (2). Its value on either axis is nonnegative. The matrix norm is at least the upper-left entry \(1/\sqrt2\), so the minimum is attained at finite positive \(s,t\). There the top singular value \(\sigma\) is simple because the off-diagonal entries of \(M^*M\) are positive. For normalized left and right top singular vectors \(u,v\) with \(Mv=\sigma u\), differentiating \(\log\sigma\) gives \(-|u_1|^2,-|v_1|^2\). At a minimizing pair their one-probabilities are exactly \(\delta,\alpha\).

On \(n\) bits take the weight intervals of half-width \(w=2\sqrt n\) around \(n\delta,n\alpha\), with projectors \(R,S'\). The product singular vectors have squared norm at most \(1/16\) outside their respective intervals by the variance bound \(n/4\). Removing both tails from their matrix element therefore leaves
\[
       |\langle u^{\otimes n},R M^{\otimes n} S'v^{\otimes n}\rangle|
                       \ge \sigma^n/2 .
\]
On these intervals the two diagonal tilts have norms at most \(e^{-s(n\delta-w)}\) and \(e^{-t(n\alpha-w)}\). Thus the unweighted Walsh norm between the intervals is at least \(\exp(n f(s,t)-(s+t)w)/2\). One input attaining this lower bound is the normalized restriction of \(D(e^{-t})^{\otimes n}v^{\otimes n}\) to the input interval. Its amplitudes depend only on weight and can be prepared by binomial suffix sums and controlled rotations. To put both intervals inside the strict caps on \(g\) bits, reserve and fairly guess \(\lceil 4\sqrt g/\min(\delta,\alpha)\rceil\) signs. This costs \(\exp(-O(\sqrt g))\) success and gives \(n=g-O(\sqrt g)\). Squaring the restricted norm proves the lower bound in (3). Formula (2) gives the other direction with only integer-rounding error. This calculation uses product singular vectors even though the optimal finite hard-budget input can be entangled.

## Price for the physical distribution

The \(28g\)-edge evidence path implements these same \(4g\) clauses. At every original fixed strength and every legal private order its full conditional \(\pi_b\) gives probability greater than \(1-2^{-g/40}\) to \(V_b(x)<g/2048\). This follows from the homogeneous error odds and the uniform physical comparison. Apply (1) to \(d=\lceil g/2048\rceil-1\). Some signing has proposal probability at most \(\mathcal P_g(q,d)\) on that event, including the requirement that the emitted physical word is compatible. Every microscopic completion retaining \(x\) therefore satisfies on that signing
\[
       C(\pi_b,Q_b)\ \ge\ \frac{(1-2^{-g/40})^2}{\mathcal P_g(q,d)} .
\]
The resulting exponential obstruction extends to every fixed \(q/g<1/2-\sqrt{2047}/2048\). For \(q\le15g/32\), \(a=107/256,\ b=245/256\) in (2) give the explicit lower bound \((1-2^{-g/40})^2(2000/1999)^g\). Passing the native \(g/4\) test alone permits much larger losses. [Physical thermal-loss estimate](signed-pair-summaries-on-affine-sat.md#concentration-in-the-physical-distribution)

There is a full-moment control in the query model at half the signs. Run the exact-string interrogation protocol, obtaining a guess equal to the real signing with probability \(p_{\rm hit}=2^{-g}\sum_{j\le q}\binom gj\). Before fixing the old word, run a full-information old-word sampler on the **guessed** signing. After fixing \(x\), use the real signing to complete the path at its specified syndrome. If the full-information sampler has old marginal \(L_b\), the proposal old marginal dominates \(p_{\rm hit}L_b\) pointwise, so its full moment is at most \(C(\pi_b^x,L_b)/p_{\rm hit}\). Enumeration gives the exact \(\pi_b^x\) with unrestricted computation. With \(q=\lfloor g/2\rfloor\) this gives full moment at most two in the query model. A polynomial-time implementation of this last bound needs a suitable full-information old-word sampler. The fixed-syndrome microscopic completion is already executable. [Physical completion](observing-the-parity-of-the-physical-xor-outputs.md)

## Finite controls

At \(g=128\), the exact optimum for the strict native test lies in \([0.03489223,0.03489224]\) at eight queries and \([0.96980082,0.96980084]\) at sixteen, to the displayed outward precision. Zero queries give \(2.077997713\cdot10^{-9}\). The checker compares 139 budgets and radii with full-cube Gram tests, checks 7,424 literal old-word readouts after indexed phase queries and bounds 36 interleaved query circuits with 16,896 Fourier coefficients. It also checks the two exponential benchmarks by rational powers, 80 full-moment composition controls, four rounded boundary cases and five tensor singular-vector restrictions, including literal Walsh transforms on 8 and 12 bits. At \(g=4096,d=1,q=1957\), the optimal passing probability lies between \(0.02531661\) and \(0.02531662\). [Exact spin-sector and literal checker](../experiments/coherent_index_queries_on_affine_sat.py)

    python3 -B experiments/coherent_index_queries_on_affine_sat.py
