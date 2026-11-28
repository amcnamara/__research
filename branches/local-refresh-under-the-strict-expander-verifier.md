# Polynomial mixing under the strict residual-character verifier

On the printed residual-character expander, choose a uniformly random vertex and resample its two bits uniformly among the values that pass the original verifier with the other vertices fixed. Starting at the all-zero word, this walk approximates the **uniform verified word pointwise** in polynomial time. The result holds on every simple graph of maximum degree eight with these same clauses. In particular, a sampler with the whole word in memory can overcome the previously proved obstruction to a sequential writer. [Printed construction](when-remote-literals-survive-native-loss-summation.md#an-expander-in-the-actual-residual-characters) · [Sequential memory lower bound](memory-for-the-uniform-native-verifier-law.md)

Write \(G=(V,E)\), \(n=|V|\), \(A=\{i:a_i=1\}\), and \(e(A)=|E(G[A])|\). The third bit at each vertex is \(a_i\oplus b_i\). There are \(m=7n+2|E|\) printed rows. On the extracted words their number of failures and the largest passing integer are
\[
   V(a,b)= |A|+e(A)+\sum_{i\notin A}b_i,\qquad B=\lfloor(m-1)/16\rfloor<15n/16 .
\]
Let \(\pi\) be uniform on \(V(a,b)\le B\). The letter \(V\) in a loss expression denotes the displayed integer. Each allowed four-state refresh is the actual one-site conditional of \(\pi\). Its transition matrix is a mean of orthogonal conditional-expectation projections, hence reversible and positive semidefinite.

**Theorem.** There are absolute constants \(c,C>0\) such that the spectral gap is at least \(c n^{-C}\). For any \(0<\varepsilon<1\), \(O(n^C(n+\log(1/\varepsilon)))\) refreshes from zero give a law \(Q\) with
\[
        (1-\varepsilon)\pi(x)\le Q(x)\le(1+\varepsilon)\pi(x)
\]
at every verified word. The reverse relative second moment is at most \(1/(1-\varepsilon)\). In the other direction exactly \(B\) steps are necessary and sufficient for full support from zero. For \(t<B\) a word with \(B\) nonzero tail bits and no heads is unreachable. Every target has at most \(B\) active sites and can be built one site at a time through restrictions of that same word, followed by holds. Its sequence of actual character bits determines its old word and inherits the same bounds.

## A two-spin comparison for every set of head pins

Fix an arbitrary feasible partial assignment of the heads. If \(H\) is its set of pinned ones, write \(L=B-|H|-e(H)\) for the remaining budget. Put weight \(z^{V(a,b)}\) on all words compatible with the pins, with \(0<z\le1\). Summing the tails gives a law \(\mu_z\) on heads proportional to
\[
      2^{|A|} z^{|A|+e(A)}(1+z)^{n-|A|}.
\]
Its unpinned two-spin interaction charges a factor \(z\) per occupied edge, and its vertex activity is \(\lambda=2z/(1+z)\). At fixed \(A\), the tails on the heads are fair. The others contribute a \({\rm Bin}(R,q)\) variable, where \(R=n-|A|\) and \(q=z/(1+z)\).

There is an absolute \(C_0\) such that for every such tilt, every set of pins, and every function of the heads,
\[
    {\rm Var}_{\mu_z} f\ \le\ C_0\sum_{i\ {\rm free}}{\mathbb E}_{\mu_z}{\rm Var}_i f . \tag{1}
\]
Here \({\rm Var}_i\) conditions on all sites except \(i\). To check the two-spin theorem's hypothesis, for \(d=1,\ldots,7\) the tree update is \(F_{z,d}(r)=\lambda((1+zr)/(1+r))^d\). Its unique fixed point lies in \([0,1]\) and increases with \(z\), since the decreasing update increases pointwise with \(z\). At that point the absolute derivative is \(d(1-z)r/((1+r)(1+zr))\). This expression increases in \(r\in[0,1]\) and decreases in \(z\). Split \([0,1]\) into 32 equal intervals. At each right endpoint bisect \([0,1]\) sixteen times on the sign of \(F_{z,d}(r)-r\). Substitute the upper bracket and the left temperature endpoint into the derivative expression. The largest of the 224 rational bounds is \(139540889600/174548316697<4/5\). The checker below includes every rational comparison.

Thus the head interaction satisfies up-to-degree-eight uniqueness with gap \(1/5\). Apply Chen, Feng, Yin and Zhang's spectral-gap theorem, including its pinned form. For clarity, Lemma 8.4 supplies complete spectral independence in their chosen field direction and a lower bound on the worst pinned magnetized gap. Complete spectral independence passes to each pinning by Definition 1.5, and the worst-pinning bound continues to hold after restricting the minimization to further pins. Their Theorem 1.9 applied there gives the same constant-order inverse-linear gap. One can realize \(k\) free heads on a graph of at most \(9k+4\) sites by replacing each incident pinned one by its own pinned leaf, dropping the pinned zeros and adding a disjoint pinned three-star when needed. The remaining head law is unchanged. Translating the random-site Dirichlet form yields (1). At \(z=1\) the free heads are independent. [Chen, Feng, Yin and Zhang, Theorem 1.9 and Lemma 8.4](https://arxiv.org/pdf/2105.15005)

Write
\[
     F(A)=|A|+e(A)+Rq,\qquad \bar v={\mathbb E}_{\mu_z}F(A).
\]
The conditional odds of a free head equal \(\lambda z^j\) with \(j\) occupied neighbors. Its probability is at most \(\min(1/2,2z)\), including after partial pins by averaging. Changing one head changes \(F\) by at most nine. Equation (1) gives \({\rm Var}_{\mu_z} F\le162 C_0 nz\). It also gives, for every linear form \(f=\sum_i h_i a_i\),
\[
      {\rm Var}_{\mu_z}f\le C_0\sum_i h_i^2{\rm Var}_{\mu_z}a_i . \tag{2}
\]

## Transferring the variance bound through the hard cutoff

If the mean full loss at \(z=1\) is at most \(B\), choose \(z=1\). Otherwise choose \(z\) with \(\bar v=B\). Such a tilt exists for \(L>0\) by continuity from the minimum-energy limit. The derivative of the mean with respect to \(\log z\) is the full loss variance. This choice is only used in the proof. The implemented walk uses the integer cutoff alone. When \(\bar v=B\),
\[
   L\le 9{\mathbb E}|A\setminus H|+nq\le19nz.
\]
For the hot choice \(z=1\), \(L\le n=nz\). We first handle \(L>L_0\), where \(L_0\) is a sufficiently large absolute constant. This makes \(nz\) larger than any fixed constant needed below.

Put \(s=B-|A|-e(A)\), and, for \(Y\sim{\rm Bin}(R,q)\), set
\[
   g(A)={\mathbb E}\,[{\bf1}_{Y\le s}z^{s-Y}],\qquad
   M=\min\{1,\,1/((1-z)\sqrt{nz})\},
\]
taking \(M=1\) at \(z=1\). Before averaging over tails, the factor \({\bf1}_{V\le B}z^{B-V}\) gives every passing full word the common unnormalized weight \(z^B\). Its conditional mean at fixed heads is \(g(A)\). Consequently the head law \(\nu\) under the strict verifier obeys \(d\nu/d\mu_z=g/{\mathbb E}g\).

We prove that \(g\le C_1 M\) everywhere and that \({\mathbb E}g\ge c_1 M\), both before and after conditioning \(\mu_z\) on either value of any one free head. All constants are absolute. If \(g>0\), then \(|A|\le B\) and \(R\ge n/16\). The maximum binomial point mass is at most \(C/\sqrt{Rq(1-q)}\). Summing the geometric weights and using \(g\le1\) proves the upper bound.

For the lower bound, first consider the base soft law. Since \(n-|H|\ge n/16\) and each further head has conditional probability at most \(1/2\), \(R\) stochastically dominates a binomial with \(n-|H|\) trials and probability \(1/2\). Pinned zero sites only increase \(R\). Under one further head pin the same argument gives at least \(n-|H|-1\) trials. In either case \(R\ge n/64\) with probability at least \(7/8\) for \(n\) sufficiently large.

The exterior of any one free head \(i\), given its value is one, has density proportional to \(z^j\) against its exterior given zero, where \(j\) counts its *free* occupied neighbors. Fixed neighbor factors cancel. Under the latter law all these at most eight free neighbors vanish with probability at least \(2^{-8}\). Accordingly the conditional exterior density for one is at most \(2^8\) times the density for zero. The latter is at most twice the unconditioned exterior density. At fixed exterior the two values of \(F\) differ by at most nine. The bound on \({\rm Var}_{\mu_z}F\) and Chebyshev's inequality now give an absolute \(D\) such that
\[
  R\ge n/64,\qquad |F(A)-\bar v|\le D\sqrt{nz}
  \tag{3}
\]
hold together with probability at least \(1/2\), both in the base law and under either further pin. For example, the exceptional exterior probability for the second inequality is at most \(512\,{\rm Var}_{\mu_z}F/(D\sqrt{nz}-9)^2\). These comparisons use the original \(\bar v\) after both pins.

Suppose first \(z<1\). On (3) the integer \(s\) is within \(D\sqrt{nz}\) of \(Rq\). Also \(Rq(1-q)\) is between \(nz/256\) and \(nz\). Every integer within \((D+2)\sqrt{nz}\) of \(Rq\) has binomial probability at least \(c_D/\sqrt{nz}\), once \(L_0\) is sufficiently large. To see this directly, Stirling's bounds at the mode give a lower bound of order \(1/\sqrt{Rq(1-q)}\). The ratio of successive masses is \((R-t)q/((t+1)(1-q))\). Over a fixed number of standard deviations the sum of the absolute log ratios is bounded by a constant depending only on that number, since each log ratio is \(O((|t-Rq|+1)/(Rq(1-q)))\). Increasing \(L_0\) keeps this whole interval in the support, including for small \(q\).

Sum the terms with \(s-Y=0,\ldots,J-1\), where \(J=\max(1,\lfloor\min(\sqrt{nz},1/(1-z))\rfloor)\). For \(z<1/2\) only \(J=1\) occurs. For \(z\ge1/2\) each weight is at least \(1/4\), by \(\log z/(1-z)\ge-2\log 2\). This gives \(g\ge cM\) on (3). If \(z=1\), then \(s\ge Rq-D\sqrt n\), including when \(\bar v<B\). Summing order \(\sqrt n\) consecutive binomial terms just below \(Rq-D\sqrt n\) gives \(g\ge c\). The expectation bounds follow.

It follows that \(\nu\le C_2\mu_z\) pointwise and \(\nu(a_i=x)\ge c_2\mu_z(a_i=x)\) for both values of each free head. Bounding the hard variance around the soft mean in (2) now gives an absolute \(C_3\ge2\) such that
\[
     {\rm Var}_\nu\!\left(\sum_i h_i a_i\right)
      \le C_3\sum_i h_i^2{\rm Var}_\nu a_i . \tag{4}
\]
Crucially the same constants work for all feasible initial head pins with \(L>L_0\). Some such pins are very unlikely under the original unpinned law.

## From head covariances to the actual four-state refresh

We detail the induction since a chain that samples the tilted law would use different transitions. For a binary law with \(k\) unpinned coordinates, let \(T f\) be the vector of inner products of a centered function \(f\) with the centered, variance-one single coordinates. Give a deterministic coordinate the zero vector. Inequality (4) says \(\|T T^*\|\le C_3\), and hence
\[
   \sum_i {\rm Var}({\mathbb E}[f\mid a_i])
      = \|Tf\|^2\le C_3{\rm Var}(f).
\]
Suppose all one-head conditionings satisfy \({\rm Var} f\le D_{k-1}\sum_j{\mathbb E}{\rm Var}_j f\). By total variance, summing these conditional bounds over the \(k\) choices gives
\[
      (k-C_3){\rm Var}(f)
        \le (k-1)D_{k-1}\sum_j{\mathbb E}{\rm Var}_j f . \tag{5}
\]
Each \(j\) occurs in precisely \(k-1\) of the conditional Dirichlet sums.

There are two base cases, \(k\le 2C_3+2\) or \(L\le L_0\). In both, at most \(J_0=\lceil\max(2C_3+2,L_0,1)\rceil\) free heads are occupied in any hard state. Erasing a head while retaining every tail never increases the loss. After summing over tails, the conditional heat bath thus sets its chosen head to zero with probability at least \(1/2\). By successively erasing occupied free sites and padding with holds at zero, from every state the \(J_0\)-step head kernel puts at least \((2k)^{-J_0}\) on the free-zero state. For \(k=0\) there is no variance. Otherwise this minorization contracts oscillations by \(1-(2k)^{-J_0}\), giving a one-step spectral gap at least \((2k)^{-J_0}/J_0\). Thus the base variance factor is bounded by \(n^{O(1)}\), uniformly over the pins. Use (5) elsewhere. The product of \((k-1)/(k-C_3)\) over \(k>2C_3+2\) is \(n^{O(C_3)}\) by summing its logarithms. The head heat bath with the true hard marginal has inverse-polynomial gap.

Now fix every head. The hard tail fiber is a cube on \(A\) times the uniform Hamming ball of radius \(s\) on \(R\) other bits. This fiber has an inverse-polynomial gap for its own one-site heat bath, uniformly over the radius and the dimension. Here is an elementary bound. Every feasible pinning leaves the same product form. In a Hamming ball the off-diagonal pair correlations are equal and nonpositive. Indeed the remaining ball given a one has one lower radius than the ball given a zero, and the expected weight increases with radius by adding just its new outer layer. By symmetry this orders every other coordinate's mean. For \(r\ge2\) random ball coordinates the common normalized correlation \(\rho\) is at least \(-1/(r-1)\) by positive semidefiniteness. The normalized covariance eigenvalues are \(1+(r-1)\rho\) and \(1-\rho\), bounded by two. Independent cube coordinates contribute eigenvalue one and deterministic coordinates contribute zero. Apply (5) with constant two, stopping at \(k\le4\) by the same erasing minorization. The factors \((k-1)/(k-2)\) telescope, giving an \(O(n)\) variance factor or an \(\Omega(n^{-2})\) random-site gap. The restriction of the actual four-state kernel to this fiber retains each available tail flip with probability at least \(1/(4n)\). This is at least half the corresponding binary heat-bath probability. Rejected exits become holding probability in the restriction.

It remains to compare transitions between fibers. Let \(\bar P(A,A')\) denote the stationary mean, given \(A\), of the actual transition probability into \(A'\). This projection is reversible with stationary law \(\nu\). For \(A'=A\cup\{i\}\), a refresh from **every** state in \(A'\) chooses site \(i\) and gives it value \((0,0)\) with probability at least \(1/(4n)\). Its stationary edge flow is therefore at least \(\nu(A')/(4n)\). The marginal head heat-bath flow is \(\nu(A')\nu(A)/(n(\nu(A')+\nu(A)))\). Thus \(\bar P\) dominates one quarter of the marginal head Dirichlet form and has inverse-polynomial gap.

For a full observable let \(f_A={\mathbb E}[f\mid A]\), \(W={\mathbb E}{\rm Var}(f\mid A)\), and let \(\mathcal E\) be the actual Dirichlet form. The fiber bound gives \(W\le \mathcal E(f)/\gamma_{\rm in}\). In stationarity, along every transition \(x\to y\), expand \(f_{A(x)}-f_{A(y)}\) through \(f(x)\) and \(f(y)\). Squaring and averaging the three terms gives \(\overline{\mathcal E}(f_A)\le3\mathcal E(f)+3W\). It follows that
\[
    {\rm Var}_\pi f
      \le W + (3\mathcal E(f)+3W)/\gamma_{\rm proj},
\]
which proves the asserted gap for the specified chain. Since all its eigenvalues are nonnegative and \(\pi\) is uniform on at most \(4^n\) words, spectral expansion gives \(|P^t(x,y)/\pi(y)-1|\le4^n e^{-\gamma t}\) for any starting state, including zero. Dividing the target squared weights by the resulting lower bound gives the reverse moment.

The reserve of tail sites also proves the same polynomial bound for any integer budget \(0\le B\le(1-\eta)n\) on this degree-eight graph model, at each fixed \(\eta>0\). Replace \(n/16\) by \(\eta n\) in the reservoir argument. On the original native clauses the strict threshold already gives the required constant. A general verified SAT assignment lacks the decomposition into the two-spin head cost and an extensive independent binomial contribution used here.

## Reproduction

Run `python3 -B experiments/check_verified_pair_refresh.py`. The exact controls bisect 224 tree recursion boxes and compare 3,836 site conditionals on 673 verified words to literal row enumeration. On all four small graphs they check stationary flows, the sharp full-support time and every cold-start point probability at \(25n\) updates. They also check the head tilt identity under 13,408 one-site pinnings at four rational temperatures. On the 16-site printed graph they sum all 65,536 head masks under six pin sets. Five tilts bracket the verifier mean on a mesh of width \(1/4096\) and one uses the hot endpoint. The maximum hard-to-soft head density ratio is below 1.691, and the minimum ratio among 132 one-head probabilities exceeds 0.736. Fifteen actual runs on three expander sizes emit 7,120 character bits and reproduce their printed clause losses. [Refresh implementation](../experiments/refreshing_verified_expander_pairs.py) · [Exact comparisons and printed runs](../experiments/check_verified_pair_refresh.py)
