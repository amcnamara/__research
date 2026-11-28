# A barrier for local sampling of the raw physical word

The physical compiler permits evaluation of the unnormalized weight of an arbitrary raw word, and exact conditional sampling of its private variables at sufficiently strong fixed parameters. Can a chain use these operations one small move at a time, starting from the known all-passive word? The following bound applies directly to the raw marginal after summing *all* other variables. It allows nonreversible updates and exact evaluation of every weight. [Raw-word theorem](completing-raw-words-on-the-full-spin-reduction.md) · [Compiler and constants](interior-selector-marginal.md)

## Two bounds after fixing a raw word

Use the compiler's reduced units. Let \(n,m,N,M\) count raw variables, source clauses, selectors and private edges, respectively. Let \(k=|x|\) and let \(f(x)\) count failed source clauses. Write \(W(x)\) for the unnormalized physical weight and \(\pi_X\) for its normalization. If \(\lambda\) is the penalty for a failed body clause, put \(v=1.01(1+\zeta)\), where \(\zeta\) is the single-site minority bound. The compiler gives \((b_+/b_-)^M\le1.01^N\). Its minority comparison is pointwise in the nonselector word, including the raw bits, so it also bounds each clamped chart after summing the other bits. Consequently

\[
 b_-^M\lambda^k\le W(x)\le b_-^M v^N\left[
 \lambda^k(1+\lambda)^{m+N}
 +2^N(1+\lambda)^m
       \left(\frac{2\lambda}{1+\lambda}\right)^{f(x)}
 \right].
\tag{1}
\]

For the lower bound set all selectors, private gates and rewards to zero. Only pins on the \(k\) nonzero raw bits fail. For the upper bound the passive homogeneous sector charges these pins and has at most a factor \(1+\lambda\) per gate and per reward. In the active sector the rewards give \(2^N\). For a false source clause the correct private gate fails the trailing clause and the incorrect gate fails its gate row. Their joint factor is exactly \(2\lambda\). For every other clause, its two gate choices have total weight at most \(1+\lambda\). The homogeneous sector bounds now give (1).

## A complete family with an exponentially small Hamming shell

Start with the bounded-occurrence gap formula from the SAT reduction, remove tautologies and unused variables, and absorb finitely many small inputs by exhaustive decision. Removing tautologies preserves perfect completeness and can only increase the fraction of failed clauses on NO. An empty residual is satisfiable. Every remaining clause has one to three distinct variables before padding. Take the known NO gap \(\gamma\) smaller if needed so \(0<\gamma\le1/8\), and let \(D\ge1\) bound the number of clauses incident to each raw variable. The following change of signs is computable from the formula and preserves every assignment's violation count under relabeling.

Independent fair bits fail each nontautological clause with probability at least \(1/8\). Fix each bit to a value that does not decrease the conditional expected number of failures. This gives a word \(b\) with at least \(m/8\) failures in polynomial time. Replace each raw variable by its XOR with \(b_i\) in all its literals **before** adding the physical compiler's pins. Zero now fails at least \(m/8\) original clauses. Changing \(k\) bits repairs at most \(Dk\) of them. Put

\[
r=\left\lfloor\frac m{64D}\right\rfloor,\qquad
E=\{x:r\le |x|\le 2r\}.
\]

For all \(|x|\le2r\), \(f(x)\ge3m/32>\gamma m/2\). A passing word must lie beyond this shell. Fix the body repetition sufficiently high to give \(\lambda\le2^{-5000D}\) as well as all original separation requirements. Choose the selector and bridge parameters satisfying the original comparisons and, when desired, the clamped-word counting requirements. These are constants independent of input length. For \(m\ge128D\), we have \(r\ge m/(128D)\), \(n\le3m\) and \(N\le16m\). Summing (1) over the shell and bounding \(v\) and \(1+\lambda\) by two gives

\[
 \frac{W(E)}{b_-^M}
 \le 2^{36m}\big[\lambda^{m/(128D)}
                         +(2\lambda)^{3m/32}\big]
 \le 2^{1-2m}.
\tag{2}
\]

Indeed the passive prefactors have at most \(n+2N+m\le36m\) binary exponents, as do the active ones. Both exponent savings exceed \(38m\) at the chosen penalty.

Let \(K_1,K_2,\ldots\) be any sequence of transition kernels each preserving this same physical raw law. Starting at zero, any prefix product satisfies
\(\Pr_0(X_t\in E)\le\pi_X(E)/\pi_X(0)\le W(E)/b_-^M\), by the contribution of the zero start to stationarity. If every move changes at most \(r\) sites, a trajectory reaching a passing word must visit \(E\). A union bound and (2) show that the probability of reaching a passing word by time \(T\) is at most \(T2^{1-2m}\). Since \(r\) is a positive constant fraction of \(m\) and \(n\le3m\), this excludes every uniformly sublinear move budget from this initialization on the complete reoriented family. It also excludes some fixed positive linear budgets. The result holds even if the kernels know the formula and have unbounded per-step computation. It uses invariance of the raw marginal at each step. A method that constructs a suitable nonlocal proposal, changes the target along the evolution or starts in the active region is outside this argument.

### Independent passive initialization and occasional long moves

Draw the initial raw bits independently with odds \(\lambda\), giving law \(q(x)=\lambda^{|x|}/(1+\lambda)^n\). Equation (1) implies \(q\le Z\pi_X/[b_-^M(1+\lambda)^n]\) pointwise, where \(Z=\sum_x W(x)\). Any sequence of prescribed kernels sharing invariant law \(\pi_X\) preserves this domination. In particular \(q_t(E)\le 2^{1-2m}\) at every time by (2). Already at initialization \(\Pr(|X_0|\ge r)\le 2^n\lambda^r\le 2^{-36m}\) for the same \(m\ge128D\). For a fixed start at zero the initial tail is zero.

If at each step the conditional probability of changing more than \(r\) raw sites is at most \(p\) before the first shell visit while in the inner ball, the success probability through time \(T\) is at most
\[
  2^{-36m}+(T+1)2^{1-2m}+Tp .
\]
A path starting below \(r\) must hit the shell or take such a long step before it can pass the clause test. This allows time-dependent stationary kernels. History-adaptive selection requires its own invariance or domination argument.

On a reoriented YES, let \(G\) be the set passing the clause test. Since \(\pi_X(G)\ge1-0.55^N\), Cauchy–Schwarz gives \(C(\pi_X,Q_T)\ge(1-0.55^N)^2/Q_T(G)\) for the law of the returned word. At polynomial time with exponentially rare long jumps this is exponential. Binary data processing also gives \(D(Q_T\Vert\pi_X)\ge(1-Q_T(G))N\log(1/0.55)-\log2\), which exceeds the sufficient \(0.57N\) tolerance at large size. These conclusions extend to a word selected from the trajectory under the same hitting bound. A pure satisfying basis word would meet the forward entropy criterion on these YES instances. Constructing that word is the remaining search problem.

### Carrying private variables through the updates

The same estimate holds for full-joint transition kernels preserving the physical law \(\pi(x,a)\), even when the observed raw trajectory has memory. Initialize at \(q(x)\pi(a\mid x)\), where \(q\) is either passive initialization above, and replace the shell by its full inverse image \(\{(x,a):x\in E\}\). The ratio of the initial law to \(\pi\) is exactly \(q(x)/\pi_X(x)\). Domination is preserved by every joint kernel and the crossing argument counts only changed raw sites. A law bounded pointwise by \(L\) times this initializer incurs at most a factor \(L\) in its event probabilities. At sufficiently strong fixed couplings the conditional initializer is executable by the [clamped-word sampler](completing-raw-words-on-the-full-spin-reduction.md).

Initializing *all* microscopic sites at zero gives a different conditional law. For a raw bit whose controlled physical pairs all have right ternary site zero, \(T_c(u,0)=341+\mathbf1[u=0]\) is independent of its Boolean clause control. The raw sites have uniform unary weights. At the all-zero microscopic state the first single-site heat-bath update of a raw bit is consequently fair. A prescribed initial sweep over raw sites alone produces independent fair bits. Whether transient private coordinates permit a random scan to cross the shell is a distinct test.

## A connected example at the original separation constants

For \(n\ge16\), take the \(n\) clauses \((x_i\lor x_{i+1}\lor x_{i+2})\) on a cycle (indices modulo \(n\)). Each clause has three distinct variables, each bit occurs three times, the incidence graph is connected and all ones satisfies the formula. The standard selector construction gives \(N=\lceil\sqrt{2n}\rceil^2\le3n\). Any \(k\)-set of ones satisfies at most \(3k\) clauses. Thus \(|x|\le n/4\) gives \(f(x)\ge n/4\). With any gap \(\gamma\le1/2\), passing the strict test \(f(x)<\gamma m/2\) requires leaving this ball.

At the original degree-eight constants, \(\zeta\le1/6400\), and \(4\lambda^{\gamma/16}\le1/16\) gives \(\lambda\le2^{-96}\) even using only \(\gamma\le1\). For \(E'=\{n/8\le|x|\le n/4\}\), the two chart contributions to \(W(E')/b_-^M\) in (1) are at most

\[
 \left[2v^3(1+\lambda)^4\lambda^{1/8}\right]^n,\qquad
 \left[16v^3(1+\lambda)(2\lambda)^{1/4}\right]^n .
\]

Both bracketed factors are smaller than \(1/1000\). Any raw-law-invariant chain started at zero with moves of at most \(\lfloor n/8\rfloor\) sites therefore reaches a passing word by time \(T\) with probability at most \(2T(1/1000)^n\). This explicit connected input to the spin compiler is already easy to solve directly. Its role is to isolate a failure of the proposed dynamics at the existing strengths.

The small checker verifies the chart inequalities by private-gate enumeration, checks the deterministic reorientation on every nonempty subset of the eight signed three-site clauses, enumerates the shell of the 16-site cyclic example, and tests the stationary-start inequality on a directed four-cycle. It uses exact rational comparisons for the two numerical bases. [Checker](../experiments/passive_start_raw_word_chains.py)

On a balanced signed bipartite expander, the same clamped inequality certifies radius $7n/16$ at the original strengths, and a clamped heat bath on a two-word orbit gives an explicit $n/2$ search update. [Signed-expander result](passive-escape-on-a-signed-expander.md)

## What the shell implies for a quantum ground-state readout

On a YES of the complete reoriented family, let \(A=\{x:|x|\le\lfloor 3r/2\rfloor\}\). Every word in \(A\) fails the passing test, so \(\pi_X(A)\le0.55^N\). Suppose a Hermitian Hamiltonian \(H\) has a normalized ground state \(\Psi\) of energy \(E_0\), whose measurement on the designated raw register has law \(Q\). Arbitrary phases and additional quantum registers are allowed. Suppose every nonzero matrix element of \(H\) connects raw words at Hamming distance at most \(\lfloor r/2\rfloor\), irrespective of the other registers. For instance a sum of terms each acting on at most this many raw sites satisfies the condition. The following argument is a ground-state isoperimetric bound applied to the compiler shell. [Crosson and Bowen](https://arxiv.org/abs/1703.10133)

Let \(P\) project onto the raw event \(A\) with the identity on the other registers. The vector \((P-Q(A))\Psi\) is orthogonal to \(\Psi\) with squared norm \(Q(A)Q(A^c)\). Using the ground-state equation, its energy numerator for \(H-E_0I\) is

\[
 \langle P\Psi,(H-E_0I)P\Psi\rangle
   =-\langle P\Psi,H(I-P)\Psi\rangle .
\]

Both ends of every crossing matrix element lie in the shell \(E\). Indeed an exit starts at weight at least \(\lfloor3r/2\rfloor+1-\lfloor r/2\rfloor\ge r\) and ends at weight at most \(\lfloor3r/2\rfloor+\lfloor r/2\rfloor\le2r\). Cauchy–Schwarz bounds the numerator by \(\|H\|\sqrt{Q(E\cap A)Q(E\cap A^c)}\le\|H\|Q(E)/2\). For \(0<Q(A)<1\), Rayleigh's principle gives

\[
 E_1-E_0\le\frac{\|H\| Q(E)}{2Q(A)Q(A^c)} .
\]

For exact readout \(Q=\pi_X\), equation (2) and \(W(A)\ge W(0)\ge b_-^M\) give \(E_1-E_0\le \|H\|\,2^{-2m}/(1-0.55^N)\). The conclusion tolerates a polynomial pointwise distortion: if \(\pi_X(x)/B\le Q(x)\le B\pi_X(x)\) for all \(x\), then for \(B0.55^N<1\) the same upper bound is \(\|H\|B^2 2^{-2m}/(1-B0.55^N)\). Thus a polynomial-norm Hamiltonian with local raw transitions and this readout cannot have a unique ground state separated by an inverse-polynomial gap on the reoriented YES outputs. Here \(E_1\) counts multiplicity. The argument leaves the gap *above a degenerate ground space* open. Total-variation accuracy alone permits a generator to discard the exponentially rare set \(A\). A circuit aiming only for a passing raw word need not prepare the physical probabilities in that set.

A four-state matrix test has ground amplitudes proportional to \((a,1,1,a)\) on a path with an arbitrarily small middle-shell mass. After independent sign changes on the amplitudes it has the same spectrum. The centered cut vector has Rayleigh quotient \(1/(1+a^2)\); the true first gap lies strictly between half that value and the value itself. [Exact matrix check](../experiments/raw_shell_ground_state_gap.py)
