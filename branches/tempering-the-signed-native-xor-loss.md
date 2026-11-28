# A Hamming barrier at every native clause temperature

There are connected proper signed XOR packet formulas with \(n=3s\) old bits, \(r=24s=8n\) ternary XOR rows and \(m=4r\) printed clauses, on which warm-initialized simulated tempering needs exponentially many steps to reach native loss \(V<r/4\). This holds even when the moves can read every signed clause and alter \(2n/5\) old bits at once. The stationary temperature distribution can use every scalar penalty \(0\le\eta\le1\), with exact weights and normalizers. The uniform starting level must have inverse-polynomial stationary mass. On these same scopes any product replica ladder containing the cold level has an exponentially small stationary flow across a balanced cut, even with arbitrary replica permutations. A local Hamiltonian tracking the scalar Gibbs probabilities also faces an exponential transport bound.

Each statement concerns the old-word marginal \(\pi_\eta(x)=\eta^{V(x)}/Z(\eta)\). On a consistent signing, a word outside the planted region must cross the same rare set at every temperature before it can pass. An arbitrary microscopic completion of polynomially many such warm tempering candidates has exponential reverse importance moment on the direct neutral path. The complete signed equations give a polynomial-time native witness by elimination. Temperature-schedule obstructions have precedents in the mean-field Potts model and in the project's routed physical reporter. Here the stationary laws are the actual clause-temperature family on bounded-occurrence signed inputs. [Mean-field tempering](https://arxiv.org/abs/1508.04521) · [Routed physical reporter](tempering-routed-clauses.md) · [Native XOR clauses and neutral readout](uniform-packet-failures-on-redundant-xor-clauses.md)

## One rare set over the entire temperature interval

Use three disjoint variable classes of size \(s\). In each independently give every variable 24 uniformly assigned row labels from the same \(r\) labels. Each row receives one variable per class. Print the four forbidden parity patterns as proper ternary clauses. Exactly one clause fails at a violated row. The scopes are distinct and connected with probability tending to one. The same ensemble has linear dual distance with this confidence. For any planted \(h\) use row signs \(Dh\), where \(D\) is the binary incidence matrix. Translation reduces the native scores to \(V(x)=|Dx|\). Let \(G\) be the four words flipping an even number of whole color classes. Every element is in the kernel. Set
\[
  d(x)=\min_{g\in G}|x+g|,\qquad
  S=\{x:0.09n\le d(x)\le0.49n\}.
\]
For a nonzero planted translation use \(d(x+h)\). With probability \(1-o(1)\) over scopes, simultaneously for every planted signing,
\[
   \sup_{0\le\eta\le1}\pi_\eta(S)\le 2^{-n/12000},
   \qquad d(x)>0.49n\ \Longrightarrow\ V(x)\ge r/4.                 \tag{1}
\]
The second display uses translated coordinates. The resulting cores also admit a signing with minimum loss greater than \(r/4\) by the Hamming-volume bound. At \(\eta=2^{-256}\) the two source log partitions differ by more than \(12m\) bits for large \(n\). [Simultaneous scope properties and far cosets](uniform-packet-failures-on-redundant-xor-clauses.md#a-sparse-matrix-with-independent-small-row-sets)

For a fixed word whose fractions of ones are \(p_i\) in the three classes, the three vectors of row labels have the law of independent Bernoulli vectors with parameters \(p_i\), conditioned to have totals \(rp_i\). Each prescribed total is a binomial mode of probability at least \(1/(r+1)\), including deterministic endpoints. Before conditioning, row failures are independent with mean \((1-y)/2\), \(y=\prod_i(1-2p_i)\). Thus
\[
  \mathbb E_D\eta^{V(x)}
     \le(r+1)^3\left[\frac{1+\eta}{2}(1+zy)\right]^r,
     \qquad z=\frac{1-\eta}{1+\eta}.                                 \tag{2}
\]
Take a nearest translate of \(x\), so \(\alpha=d(x)/n\le1/2\). At most one of its three spin means is strictly negative, since flipping two negative classes strictly lowers the distance. Consequently \(y\le(1-2\alpha)^3\): a negative product already satisfies the inequality, and for nonnegative means apply arithmetic-geometric mean. A vanishing mean gives zero product. An exact distance layer has at most \(4{n\choose \alpha n}\) words.

For every realized core \(Z(\eta)\ge1\), and
\[
 Z(\eta)=2^n\!\left(\frac{1+\eta}{2}\right)^r
                \sum_{a:D^\mathsf Ta=0}z^{|a|}
         \ \ge\ 2^n\!\left(\frac{1+\eta}{2}\right)^r.
\]
Expand each factor in its parity character and sum over the full cube. All terms surviving on a consistent translation are nonnegative. The two lower bounds meet at \(z_*=2^{1/8}-1\). Relative to their maximum, (2) with \(y\) replaced by \(x^3=(1-2\alpha)^3\) is largest at \(z_*\). Below \(z_*\) the remaining factor \((1+zx^3)^r\) increases. Above it the factor \([(1+zx^3)/(1+z)]^r\) decreases.

In natural logarithms the entropy deficit per variable at this maximum is
\[
 g(x)=\tfrac12[(1+x)\log(1+x)+(1-x)\log(1-x)]-8\log(1+z_*x^3).
\]
For \(0.02\le x\le0.82\) it exceeds \(1/6000\), also giving at least \(1/6000\) bits. A rational certificate partitions this interval at steps of \(1/5000\). On each cell \([l,u]\) take the lower bound
\[
   \sum_{k=1}^{12}\frac{l^{2k}}{2k(2k-1)}
      -8(v-v^2/2+v^3/3),\qquad v=(9051/100000)u^3 .
\]
The entropy series has positive coefficients, the alternating logarithm upper bound applies at \(v\), and \((1+9051/100000)^8>2\). All 4,000 lower bounds exceed \(0.00019404\). [Rational certificate](../experiments/tempering_signed_native_xor.py)

To take the supremum before expectation, group the shell numerator by its integer loss \(k=0,\ldots,r\). For each bin the maximizing temperature of \(\eta^k/\max(1,2^n[(1+\eta)/2]^r)\) is deterministic. Its expected contribution is at most the bound for the whole shell at that temperature. Summing these \(r+1\) estimates and the at most \(n+1\) distance layers gives
\[
     \mathbb E_D\sup_\eta\pi_\eta(S)
                   \le4(n+1)(r+1)^4\,2^{-n/6000}.
\]
Markov's inequality gives the first part of (1). For \(d(x)>0.49n\) the unconditioned Bernoulli failure probability is at least \((1-.02^3)/2>.499\). The probability of fewer than \(r/4\) failures is bounded by \((r+1)^3[3^{1/4}(1-2\cdot.499/3)]^r\), using the moment of \(3^{-V}\). The eighth power of the bracket is strictly below \(1/2\). Since \(r=8n\), a union bound over \(2^n\) words proves the second part. Translation makes both conclusions simultaneous in \(h\).

## Warm hitting and replica flow

Let any sequence of transition kernels preserve one augmented law whose conditional raw distributions are the scalar Gibbs laws above. Each move may change its temperature and arbitrary auxiliary data but changes at most \(2n/5\) old bits. Start with the conditional augmented law at the uniform level of mass \(w_0>0\). The initial law is dominated by the stationary law times \(1/w_0\), and every transition preserves that domination. The \(G\)-distance is 1-Lipschitz. From \(d>0.49n\) a move to \(d<0.09n\) would require more than \(2n/5\) edits. All visited passing words either are in \(S\) or need such an intervening visit. A uniform word lies within distance \(0.49n\) of one of the four centers with probability at most \(4e^{-n/5000}\) by the binomial tail. Hence
\[
     \Pr(\text{native pass by step }T)
        \le 4e^{-n/5000}+(T+1)2^{-n/12000}/w_0 .                    \tag{3}
\]
This proof also allows a different initial domination factor and initial inner probability when they are supplied. On the physical target the event \(E\) of an active word with \(V<r/4\) has probability at least \(1-2^{-4p/5}\), \(p=20r+4\). For any completion retaining a candidate among \(R\) honest trajectories, \(C_{\rm phys}\ge(1-2^{-4p/5})^2/[R\,\mathrm{RHS}(3)]\). The source choices may use the signs throughout. [Full physical comparison](uniform-packet-failures-on-redundant-xor-clauses.md)

For a replica ladder take a product of \(M\) such laws, one at \(\eta=2^{-256}\). The cold law gives \(V\ge r/4\) probability at most \(2^{n-64r}\). With (1), its mass in the four disjoint balls \(d_g=|x+g|<0.09n\) tends to one. Each ball has the same probability by the \(G\) symmetry. Fix one ball. Its cold indicator has probability in \([1/5,1/4]\) eventually and is independent of the other replicas. The total count of replicas in this ball consequently has largest atom at most \(4/5\). Its first cumulative probability at least \(1/10\) defines a cut with both stationary masses at least \(1/10\).

Allow arbitrary permutations of the replicas combined with edits of at most \(2n/5\) bits in each matched old word. Moving between different inner balls needs more edits, since the centers are \(2n/3\) apart. Entering or leaving the fixed ball from the exterior without a shell word is also impossible. Thus any transition changing the count has a shell word before or after the move. Its stationary probability is at most \(2M2^{-n/12000}\). This proves exponentially small balanced flow for polynomial \(M\), including ladders with no intermediate chart near phase coexistence. Starting from the stationary law conditioned on the smaller side, the probability of crossing by \(T\) is at most \(20TM2^{-n/12000}\). This is a worst-start mixing obstruction. Equation (3) is the separate uniform-start hitting estimate.

## Coherent transport across the same set

Let \(P\) project onto a particular inner ball on the old register and \(P_S\) onto the shell, with identity on arbitrary ancillas. Suppose \(H(t)\) has zero matrix elements between old words at distance greater than \(2n/5\). Then \(PH(I-P)=PH P_S\). For any density operator evolving unitarily,
\[
    \left|\frac{d}{dt}{\rm Tr}(P\rho_t)\right|
       \le2\|H(t)\|\sqrt{{\rm Tr}(P\rho_t)\,{\rm Tr}(P_S\rho_t)}.
\]
This follows by Hilbert–Schmidt Cauchy–Schwarz on the factors of \(\rho_t^{1/2}\). A trajectory with instantaneous shell mass at most \(L\,2^{-n/12000}\) that takes a uniform raw marginal to the cold one must have \(\int\|H(t)\|\,dt=\Omega(2^{n/24000}/\sqrt L)\). In particular it applies when the instantaneous marginal is pointwise dominated by \(L\) times a mixture of scalar temperatures.

At the cold endpoint alone, let a ground vector \(\psi\) of a Hamiltonian with the same locality have the exact cold raw marginal and set \(a=\langle P\rangle_\psi\). The vector \(P\psi-a\psi\) is orthogonal to \(\psi\), with squared norm \(a(1-a)\). Its energy against \(H-E_0\) is at most \(\|H-E_0\|\sqrt{a\pi_{\rm cold}(S)}\) by the same support identity. Since \(a\in[1/5,1/4]\) for large \(n\), the gap counting multiplicity is at most \(4\|H-E_0\|2^{-n/24000}\). The phase and ancilla state of each measured old word are unrestricted. These bounds price transport with the indicated support or intermediate occupation. Elimination can instead compute the target's planted center directly from the signed input. [Earlier source-projection variational argument](entropy-barrier-ground-words.md)

The reproducer checks 5,985 exact conditional temperature weights, the literal signed losses of all 32,768 words on the 120-row fixture, seven native partitions, 5,376 changes of phase type and 256 product-replica count distributions. The finite fixture supplies algebraic and signed-clause controls. The envelope and the hitting and flow bounds are asymptotic in the regular family. [Executable checks](../experiments/tempering_signed_native_xor.py)
