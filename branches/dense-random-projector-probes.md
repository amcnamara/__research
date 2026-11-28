# Dense random projector probes on the two-port NAE ring

On the connected satisfiable source with \(b\) eight-site blocks, take \(t\) independent isotropic Gaussian seeds on the entire old-plus-private register. A decoder sees the full signed input and all the probes. It may choose any real combination, add any correction supported on at most \(k\) seed coordinates, project, and fit a separate scalar threshold in each block. If \(t,k=o(b)\), its probability of obtaining original loss fraction at most any fixed \(g<1/64\) is \(\exp[-\Omega_g(b)]\). The same bound holds for one full-register independent fair-sign seed with sparse correction. The perfect words and their local recovery are given by the [two-port ring construction](sparse-projector-seeds-on-a-native-ring.md). The new restriction concerns the distribution of the proposed dense subspace. A clause-derived dense subspace or nonlinear processing of original sites can use other information.

## Two sign tests with disjoint block support

Write \(C\) for the original signed row matrix in the ring's unswitched coordinates, \(M=I+C^\top C\), and \(P=\operatorname{proj}\ker[C\mid I]\). The old part \(u\) of the projected seed \((a,h)\) solves \(Mu=a-C^\top h\). Apply the ring's site switch \(g_{\rm site}=(-1,-1,+1,+1,-1,-1,+1,-1)\) when presenting the actual instance. Undoing that switch on the old coordinates preserves both independent Gaussian and independent fair-sign inputs. After the threshold is fitted, the recovered original signs in a block are the signs of \(u-cg_{\rm site}\) for its chosen scalar \(c\). The only perfect words on its original sixteen clauses are the two constant words.

In the eight-site order of the ring proof use the rows
\[
   Q=(114,0,43,64,0,0,7,0),\qquad
   R=(126,0,13,0,64,0,177,0).
\]
Both are nonnegative and both annihilate \(g_{\rm site}\). With \(M_0=I+C_0^\top C_0\) for the single block, define
\[
   f=(32,0,22,24,7,0,4,15),\qquad
   h_0=(32,0,26,8,17,0,28,9).
\]
Exact multiplication gives \(M_0 f=Q^\top\) and \(M_0h_0=R^\top\). All four vectors vanish at the shared ports 2 and 6. Extending the right-hand vectors by zero to the full ring gives the same identities for \(M\): no row outside this block meets a nonzero coordinate. Consequently the two tests \(Qu,Ru\) before rounding equal the raw seed's inner products with
\[
                     (f,-Cf),\qquad(h_0,-Ch_0).
\]
They read only six old interior coordinates and sixteen private coordinates belonging to this block. Those supports are disjoint between blocks. This also follows for Gaussian probes from their old precision matrix \(M\): given all ports the block innovations are independent, and each test annihilates the harmonic mean from the ports. The integer adjoints establish the stronger disjointness in the actual input to the projector.

If the two tests have strictly opposite signs, no scalar threshold and no choice at individual threshold ties can produce either perfect block word. Nonnegative row functionals applied to an all-nonnegative vector have the same weak sign and likewise on the all-nonpositive orthant. The fitted direction \(g_{\rm site}\) drops out of each functional. A post hoc seed correction at a single old or private position can affect tests in at most one block. Even arbitrary forcing on all the shared ports has no effect on these tests.

## A dense probe and an optimized random subspace

For one full-register standard Gaussian seed, every block's test pair is centered normal with covariance
\[
                  \begin{pmatrix}6158&5474\\5474&10414\end{pmatrix}.
\]
Block pairs are independent. Their common probability of strict sign disagreement is
\[
       p=\frac1\pi\arccos\frac{5474}{\sqrt{6158\cdot10414}}>1/4.
\]
This follows by rotational symmetry in the plane of the two adjoints; the bound uses \(2(5474)^2<6158\cdot10414\). It is the usual angle calculation for random hyperplane rounding. [Goemans and Williamson](https://math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf)

For one independent fair-sign seed, convolving the twenty-two two-point distributions instead gives \(p=1057292/4194304>1/4\). Strict signs in this count omit ties. In either case the number \(X\) of opposing pairs is \(\operatorname{Bin}(b,p)\), and at least \(X-k\) original rows fail for any \(k\)-coordinate correction, even one chosen after examining the probe and the entire formula. This yields the claimed one-probe bound by elementary binomial concentration.

For \(1\le t\le b\) independent Gaussian probes, let \(X_j,Y_j\in\mathbb R^t\) be the two rows of test outcomes in block \(j\). For any fixed nonzero coefficient vector \(d\), the probability that \((X_jd)(Y_jd)<0\) is still \(p\). To allow \(d\) chosen *after* observing the probes, use the faces of the central hyperplane arrangement of the \(2b\) rows. With probability one the rows are in general position: their joint Gaussian law has a density because each two-test covariance is positive definite and the draws and blocks are independent. Each face closure is a pointed cone. On passing from a face to an extreme ray in its closure, a strict opposition can disappear at a zero, and no new opposition can appear. The line of that ray is determined by \(t-1\) independent defining rows. In dimension one use the whole line. Oppositions have the same status on either ray of a line.

Condition on all test pairs in the blocks contributing to a specified set of \(t-1\) defining rows. The line is fixed under this conditioning. At least \(b-t+1\) untouched block pairs remain independent, each opposing with probability \(p\). A union bound gives, with \(V\) the number of failed original rows after thresholding and sparse correction,
\[
 \Pr[\exists\, d\ne0,\ \exists\,k\text{-sparse correction with }V\le 16bg]
 \ \le\ \binom{2b}{t-1}\Pr[\operatorname{Bin}(b-t+1,p)\le\lfloor16bg\rfloor+k].
\]
Here all ties for a nonzero \(d\) were allowed: each certified bad block contains strictly opposing tests. For \(d=0\) the earlier sparse-seed theorem applies with one common tie sign on an entirely zero, unthresholded block. Allowing an arbitrary clause-solving fill on such a block would allow the full word search inside the tie rule. For \(t,k=o(b)\) the binomial coefficient has logarithm \(o(b)\), and a fixed \(16g<1/4\) gives an exponentially small lower tail. Polynomially many candidate random subspaces retain an exponentially small total success probability. Normalizing each Gaussian probe leaves the available subspace unchanged.

For a finite-density example take \(1\le t\le b/1000\), \(k\le b/100\), and \(g=1/128\). The expected remaining opposition count is at least \(999b/4000\), while the tolerated count is at most \(b/8+b/100\). The lower-tail Hoeffding exponent is at least \(2(459/4000)^2b\). The number of candidate lines has logarithm at most \(b\log(2000e)/1000<9b/1000\), by the standard binomial bound and monotonicity in \(t-1\). The resulting success probability is at most \(e^{-b/64}\).

## Transfer to the regular comparison kernel

The regular construction has projector \(P_U\otimes P\) and \(4q\) layers. The restriction of a full independent Gaussian probe after projection to any single layer \(\ell\) has the law of an independent Gaussian base probe after projection, multiplied by \(\sqrt{(P_U)_{\ell\ell}}>0\). This follows from the covariance of an orthogonal projection. Independence across the \(t\) probe draws holds in each layer. A full \(k\)-coordinate correction restricts in each layer to a combination of at most \(k\) base projector columns, with coefficients weighted by the entries of \(P_U\). Apply the bound separately in each layer and take a union bound; no independence across layers is needed. With \(q\) fixed (or polynomial in \(b\)), the exceptional probability is exponentially small. Each original failure in a layer costs at least one failed internal face whatever private completion is used. There are \(4qK(7b+16b)=4qK\,23b\) regular rows. Thus the regular loss exceeds any fixed \(16g/(23K)\) with the same high probability for \(g<1/64\). The independent fair-sign calculation above applies directly to the base register.

A useful next selector would have to explain how the clauses align both tests over many regions, or choose a correlated input-dependent subspace whose test pairs avoid the opposing outcomes. The ring supplies such signs by exact local rigidity. On an arbitrary native input the construction of compatible signs remains the original SAT task. [Regularization and readout](regular-native-minority-kernel.md) · [Exact checks](../experiments/dense_random_projector_probes.py)
