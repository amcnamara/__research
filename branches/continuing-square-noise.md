# Continuing a noisy physical edge away from one half

In the balanced-strand square model, a named physical exterior edge can have the same derivatives as the constant \(1/2\) through any prescribed order polynomial in the original SAT input size at \(p=1/2\), yet retain the SAT decision gap at \(p=1/3\). A separate unary example has a genuine pole approaching the expansion point. Both effects occur on the simple cubic polyhedra with the given star and square parity observations and a supplied minimum-weight compatible physical word. There is also an exact continuation algorithm if one near-uniform marginal can be read to sufficiently many bits. [Physical compiler and guarded source](decoding-conditioned-square-noise.md)

## Transmission through repeated equalities

Write \(\rho=p/(1-p)\) and \(K=(1+\rho^4)/(2\rho^2)\). The square compiler realizes any list of unit rewards for specified pairs of binary strand values, with posterior weight proportional to \(K^{\#\mathrm{rewards}}\). Use its balanced exterior offsets so every strand has the same total exterior likelihood in its two states. Let \(b_0=t\) be the retained SAT guard and attach \(L\ge1\) new logical bits \(b_1,\ldots,b_L\). For each adjacent pair insert \(R\) copies of the two rewards \([00]\) and \([11]\). Exactly \(R\) rewards are earned on an equal bond, zero on a different bond. Give the observed reporter link on \(b_L\) offset zero, and recompile the entire reward list together. Thus the observable is the posterior of one **physical edge**. The supplied dummy extends along the all-zero chain. The old score is maximal there, as is every new bond score, so choosing the lighter compatible rims gives an explicit minimum-weight word on the new graph.

The transfer matrix on a bond in the order \(0,1\) is
\[
 T_R=\begin{pmatrix}K^R&1\\1&K^R\end{pmatrix}.
\]
Summing out all the new bits yields \((K^R+1)^L\), independently of \(t\). For the signed mean \(m(b)=2\Pr(b=1)-1\) the constant and difference eigenvectors give the exact identity
\[
 m(b_L)=A_R^L m(t),\qquad A_R=\frac{K^R-1}{K^R+1}.
\]
At \(p=1/3\) one has \(K=17/8>2\). The conditional endpoint flip probability is \((1-A_R^L)/2\le L/(K^R+1)\). Choose \(R=q+\lceil\log_2 L\rceil+4\). With the original source strength from the companion proof, the edge occupation then satisfies
\[
  \Pr(b_L=1\mid\mathrm{NO})\le 2^{-q-3},\qquad
  \Pr(b_L=1\mid\mathrm{YES})\ge 1-2^{-q}-2^{-q-3}.
\]
The number of passes and the number of physical edges remain polynomial for polynomial \(q,L\). The source strengthening can still use the number of bits in the *old* reward system because the new transfer normalization cancels for every old assignment.

Put \(\delta=p-1/2\). All balanced projected marginals are rational functions of \(K\) that are regular at \(K=1\). At that point the unconstrained strands are fair, so \(m(t)=O(\delta^2)\), since \(\log K=32\delta^2+O(\delta^4)\). Moreover \(A_R=16R\delta^2+O_R(\delta^4)\). Therefore the endpoint occupation equals \(1/2+O(\delta^{2L+2})\) on **both** decision classes. Its Taylor coefficients through degree \(2L+1\) coincide exactly. This statement concerns the directly queried edge. The other syndromes, circuit description and internal observables remain accessible.

## A genuine complex pole on a unary instance

Replace the source by one bit with \(R\) rewards for value one, implemented using an idle spare strand with one reward for each spare value; retain the same \(L\) bonds. Here the signed edge mean is exactly \(A_R^{L+1}\). Reversing the unary preference negates the mean, and the first distinct coefficient of the two physical probabilities occurs at degree \(2L+2\). For integers \(R\ge2\), take
\[
  u_R=\operatorname{arcosh}(e^{i\pi/R}),\qquad
  p_R=(1+e^{-u_R/2})^{-1}
\]
on the branch tending to zero for \(u_R\) with positive real part. Then \(2\log\rho=u_R\) locally, so \(K(p_R)=e^{i\pi/R}\). Consequently \(K^R+1=0\) while \(K^R-1=-2\). The conformal changes of variable and \(\sinh u_R\ne0\) make this a simple denominator root and an actual pole of order \(L+1\) in the physical marginal. Its location obeys
\[
 p_R=\tfrac12+\sqrt{\frac{i\pi}{32R}}\,(1+O(R^{-1})) .
\]
The Taylor radius is thus at most \(O(R^{-1/2})\), smaller than the distance to \(1/3\) at sufficiently large \(R\). All real physical probabilities in \(0<p<1\) remain regular.

Multiplying the two eigenvalues or exponentiating the displayed rational factor resums the entire chain exactly at rational \(p\) with polynomial bit complexity in the printed instance. It also solves the unary example. On the guarded instances the same operation leaves the old marginal \(m(t)\) as its input. When \(A_R^L\) is tiny, recovering the guard by division amplifies an additive readout error by \(A_R^{-L}\). Neither a pole of this artificial unary chain nor a long identical jet excludes general algorithms that exploit the printed source.

## A single near-uniform value with enough precision

For any consistent binary linear syndrome on \(N\ge1\) independent edges, let \(B(y)=\sum_{w}\,y^{|w|}\) sum over compatible words and let \(A(y)\) restrict that sum to words with reporter bit one. The physical marginal is \(f(x)=A(1+x)/B(1+x)\), where \(x=\rho-1\). Both polynomials have degree at most \(N\); Gaussian elimination supplies the exact normalizer \(D=B(1)=2^{\dim\ker H}\) from the printed check matrix \(H\).

Set \(b=16(N+1)^2\), \(x=-2^{-b}\), and \(p=(1+x)/(2+x)\). A **single** estimate of \(f(x)\) with absolute error at most \(2^{-(2N+1)b}\) suffices to reconstruct the entire rational curve in deterministic polynomial bit time. To see this write \(f(x)=\sum_{j\ge0}c_j x^j\). The integer coefficient recurrence from \(B(1+x)f(x)=A(1+x)\) places \(c_j\) in \(D^{-(j+1)}\mathbb Z\). On \(|x|\le 1/(4N)\) the relative change in \(B\) is at most \((1+|x|)^N-1<1/3\) and \(|A(1+x)|\le D(1+|x|)^N\), so \(|f|\le2\). The Cauchy bound yields \(|c_j|\le2(4N)^j\).

After finding the coefficients below degree \(j\le2N\), subtract their known contribution from the observation and divide by \(x^j\). The remaining tail beyond \(c_j\) has magnitude at most \(4(4N)^{j+1}|x|\); the measurement contributes at most \(2^{-b}\). Their sum is less than \(1/(2D^{j+1})\) with the specified \(b\). Rounding to this rational lattice recovers \(c_j\) exactly. The operations involve only polynomially many bits, since \(D\le2^N\) and the exponents used are \(O(N^3)\).

From \(c_0,\ldots,c_{2N}\) solve for polynomials \(P,Q\) of degrees at most \(N\), with \(Q(0)=1\), such that \(Q\sum_{j=0}^{2N}c_jx^j-P\) vanishes through degree \(2N\). A solution exists by the true denominator. Any solution represents the same rational function: cross multiplication with the true numerator and denominator gives a polynomial of degree at most \(2N\) with a zero of order at least \(2N+1\). Reduce common factors to evaluate removable singularities or take endpoint limits. This is exact rational linear algebra of polynomial bit size.

On the guarded chain the limit as \(p\downarrow0\) has \(K\to\infty\), so the chain copies \(t\) and only zero-energy old computations remain. The limit is exactly \(u=2^q\#\mathrm{SAT}(F)/(1+2^q\#\mathrm{SAT}(F))\). Hence \(u/[2^q(1-u)]\) recovers the count. This proves #P-hardness of that single high-precision near-uniform readout under a polynomial-time oracle reduction. It is compatible with the expected-polynomial **exact sampling** result near \(1/2\): a sampler returns a random word, whereas the reconstruction uses \(O(N^3)\) significant *binary places of absolute accuracy* in the marginal. No corresponding precision bound follows from polynomially many samples.

[Exact chain, physical enumeration and continuation controls](../experiments/continuing_square_noise.py)
