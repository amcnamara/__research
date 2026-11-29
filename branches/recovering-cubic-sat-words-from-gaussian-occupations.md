# Recovering a cubic SAT word from fermionic Gaussian occupation probabilities

Consider the \(3m\) occurrence bits of a positive exact-one formula with \(m\) distinct-variable triples and three occurrences of each variable. Write \(Rx\) for the three identical copies of each source bit in clause order. A verified word has the form \(Rx\) with a singleton at every clause. A sample is repairable if replacing at most \(h\) whole clause records can produce any verified word. The edits can depend on the entire sample and the formula. These are the actual equality and clause conditions of the planar pinned-factor reduction. [Source reduction and complete witness lift](planar-hardness-of-pinned-even-factors-on-cubic-permissions.md)

Suppose occupation measurement of a fermionic Gaussian state on these modes has repairable mass at least \(\rho>0\). Its **one-mode occupation probabilities alone** suffice to find a verified word deterministically in \(\exp(O(h))\operatorname{poly}(m,1/\rho,L)\) time, where \(L\) includes the bit length of the supplied rational data. The same running-time cap holds on every input. Mixed states, pairing, nonlocal correlations and unobserved auxiliary modes are allowed. Total additive error at most one in the \(3m\) reported probabilities preserves the result. The guarantee applies to every YES for which such data are available. A procedure that supplies suitable data for every YES of the planar NP-complete source remains open.

## Occupation products with arbitrary pairing

Let \(Y_i\in\{0,1\}\), \(p_i=\Pr(Y_i=1)\), and \(Z_i=1-2Y_i\). Use the adjacent Majorana order with \(Z_i=-i\gamma_{2i}\gamma_{2i+1}\). The real antisymmetric covariance \(\Gamma\) has off-diagonal entries \(\langle-i\gamma_a\gamma_b\rangle\), operator norm at most one, and diagonal blocks \(g_iJ_2\) where \(g_i=1-2p_i\) and \(J_2=\bigl(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\bigr)\). For any collection of modes \(S\), Wick's rule gives \(\mathbb E\prod_{i\in S}Z_i=\operatorname{Pf}(\Gamma_{[S]})\), using both indices of each selected mode. This convention includes pure states of either parity and restrictions of a Gaussian state to a set of measured modes. Bravyi's v2 covariance calculus appeared in *Quantum Information and Computation* in 2005. The earlier project application estimated approximate NAE loss through a conditional coupling. Here exact cubic SAT recovery uses a product inequality. [Bravyi](https://arxiv.org/abs/quant-ph/0404180) · [Earlier occupation-bias test](occupation-biases-of-gaussian-nae-words.md)

For arbitrary nonnegative functions \(f_i\) on a single occupation,
\[
       \mathbb E\prod_i f_i(Y_i)
       \ \le\ \prod_i\bigl((1-p_i)f_i(0)^2+p_i f_i(1)^2\bigr)^{1/2}. \tag{1}
\]
Write \(f_i=\alpha_i(1+t_i Z_i)\) with \(\alpha_i=(f_i(0)+f_i(1))/2\). An identically zero factor settles the assertion. Let \(J=\oplus_i J_2\), \(D=\oplus_i\operatorname{diag}(t_i,1)\), and \(T=\oplus_i t_i I_2\). Expanding \(\operatorname{Pf}(J+D\Gamma D^\top)\) selects a full adjacent pair from \(J\) or leaves that pair to the Wick minor. Removing whole adjacent pairs contributes positive permutation sign. The expectation therefore equals \((\prod_i\alpha_i)\operatorname{Pf}(J+D\Gamma D^\top)\). Its square divided by \(\prod_i\alpha_i^2\) is \(\det(I-TJ\Gamma)\), by \(J^{-1}=-J\), \(\det J=1\), \(\det(I-AB)=\det(I-BA)\) and \(D^\top JD=TJ\). This identity allows zero and negative \(t_i\).

Each of the two rows for mode \(i\) in the last determinant has squared norm at most \(1+2t_i g_i+t_i^2\). Indeed the associated diagonal entry of \(J\Gamma\) is \(-g_i\), and the full row of \(J\Gamma\) has norm at most one. Hadamard's inequality, followed by a square root, gives (1). Identical nonnegative functions on the two modes of \(\sqrt{1-p}|00\rangle+\sqrt p|11\rangle\) give equality. A fair pair and the indicator of zero show that every common exponent below two fails. An even four-bit cat has mass \(1/2\) at zero and fair marginals, violating (1). The Gaussian hypothesis matters even in a common parity sector.

## Where the majority word lies

Use single-bit indicator functions in (1). For any specified cylinder its probability is at most the square root of the product of its one-site probabilities. For the three occurrences \(e\) of variable \(v\) put
\[
 b_v=\sqrt{\prod_{e\in v}p_e}+\sqrt{\prod_{e\in v}(1-p_e)},\qquad
 r_e=\min(p_e,1-p_e).
\]
All stars in a set \(U\) are unanimous with probability at most \(\prod_{v\in U}b_v\), by summing the cylinder bound over their bit choices. Three-factor Hölder gives \(b_v\le\prod_{e\in v}[p_e^{3/2}+(1-p_e)^{3/2}]^{1/3}\). On \([0,1/2]\) the convex function \(r^{3/2}+(1-r)^{3/2}\) lies below the chord \(1-cr\), \(c=2-\sqrt2\ge7/12\). Thus \(1-b_v\ge(c/3)\sum_{e\in v}r_e\) by arithmetic-geometric mean.

Let \(B\) count the nonunanimous stars. A repairable sample has \(B\le3h\). Expand \(2^{-B}=2^{-m}\prod_v(1+\mathbf1_{\text{star }v\text{ unanimous}})\). The preceding joint bounds give
\[
 \rho\,2^{-3h}\le \mathbb E\,2^{-B}\le\prod_v(1+b_v)/2
 \le e^{-\frac12\sum_v(1-b_v)},\qquad
 \sum_e r_e\le (72/7)\bigl(3h\ln2+\ln(1/\rho)\bigr).                 \tag{2}
\]
Form the occurrence-by-occurrence majority word, breaking ties at zero. If \(D_b\) counts its individual bit disagreements with the measurement, (1) gives \((\mathbb E2^{D_b})^2\le M=\prod_e(1+3r_e)\). Set \(t=\lfloor\tfrac12\log_2(M/\rho^2)\rfloor\). Then \(\Pr(D_b>t)<\rho\). Some repairable sample differs in at most \(t\) bits and hence at most \(t\) clauses from the computed center. A genuine solution lies in its ball of \(t+h\) clauses. From (2) and \(\ln M\le3\sum_e r_e\), a sufficient search radius is
\[
   R=\min\{m,\ t+h,\ \lfloor(331h+115\ell)/7\rfloor\},\qquad
   \ell=\lceil\log_2(1/\rho)\rceil .                                   \tag{3}
\]
The last bound caps the running time whenever the mass assumption fails as well.

For estimates \(\hat p_e\in[0,1]\) with \(\sum_e|\hat p_e-p_e|\le E\), take the estimated majority. Its disagreement probability at site \(e\) is at most \(\hat r_e+|\hat p_e-p_e|\) and at most \(r_e+2|\hat p_e-p_e|\). Repeating the two moment estimates permits adding \(\lceil5E/2\rceil\) to the data-dependent bound computed from the estimates and \(\lceil5E\rceil\) to the uniform bound in (3). This uses \(3/\ln2<5\). For fixed \(E\), the same polynomial guarantee covers rational approximations to covariances or estimated one-site means.

At each search node, branch on a nonsingleton clause or on the three clauses of one inconsistent variable. Change an unlocked record to one of three singletons and lock it. Relative to a solution inside the initial ball, a violated condition contains an unlocked position where the current word differs, as long as locked entries match that solution. This gives a successful branch at depth at most \(R\), with at most nine children per node. Verify the final source word, then use the published polynomial lift, with fixed choices wherever choices are allowed, to obtain the original perfect factor and the complete numbered native assignment. The product tables formed from the supplied single-site data in the implementation only order the children of this search. [Recovery implementation](../experiments/recovering_cubic_sat_words_from_gaussian_occupations.py) · [Capped clause search](../experiments/recovering_cubic_sat_words_from_independent_clause_tables.py)

## Exact samples, coherent sums and the missing construction

For any Boolean predicate on sources with three copies of each variable, let \(w(x)=\prod_e\Pr(Y_e=x_{v(e)})\). Three-factor Hölder at each star gives \(\sum_{x\in\{0,1\}^m}w(x)^{1/3}\le1\). Put \(P_x=\Pr(Y=Rx)\). Equation (1) gives \(P_x\le w(x)^{1/2}\), hence \(\sum_x P_x^{2/3}\le1\). With exact acceptance mass at least \(\rho\), some verified atom has \(P_x\ge\rho^3\), and some verified \(w(x)\ge\rho^6\). Enumerate the words with \(w(x)\ge\rho^6\) by extending source prefixes if their best possible suffix meets threshold. There are at most \(\rho^{-2}\) such leaves, and each surviving prefix extends to one. The same argument for \(d>2\) copies uses exponent \(2/d\) on the atom probabilities. At two copies, independent fair equal BCS pairs give uniform mass on all \(2^m\) repeated words, so a heavy atom need not exist.

For a normalized pure state with an explicit coherent decomposition \(\Psi=\sum_{j=1}^K c_j G_j\) into normalized Gaussians, suppose \(\sum_j|c_j|\le W\). Project onto the repairable occupations, allowing unmeasured registers. The triangle inequality gives at least one component of repairable mass \(\rho/W^2\) whenever the total mass is at least \(\rho\). Run the near decoder on every component with this adjusted floor. Mixed Gaussian components are sufficient for classical mixtures by averaging. For a coherent decomposition on an extended register, take the occupation marginals of each pure component there. Polynomial \(K,W,1/\rho\) and logarithmically many edits suffice.

For example, interleave arbitrary specified Gaussian unitaries with \(t\) specified ordinary gates on at most \(q\) occupation qubits each, starting in a pure Gaussian state. The Pauli expansion of each such gate has at most \(4^q\) terms, with squared coefficient sum one and absolute sum at most \(2^q\). Each Pauli string is a Majorana monomial up to phase in the fixed Jordan–Wigner order, acting on covariances by an orthogonal change of signs. This yields \(K\le4^{qt}\) and \(W\le2^{qt}\); thus \(qt=O(\log m)\) is covered given polynomial-time access to the individual Gaussian transformations to sufficient precision. The quantum data needed for the near decoder also admit ordinary simultaneous occupation sampling to additive summed error one using polynomially many independent preparations.

A deterministic polynomial-time producer of these marginal data on every YES would put this planar NP-complete source in P. A uniform bounded-error quantum producer with a known inverse-polynomial success floor and logarithmic repair radius on every YES would put it in BQP. Under the external premise \(P=BQP\), the latter would imply \(P=NP\). Existence of a suitable producer is the unresolved step. A Fock basis vector for an already known solution is itself Gaussian.

The exact controls compare the determinant with dense Fock amplitudes of both parities, test reduced sets of modes, match the two-mode equality cases, and search correlated BCS-pair laws with perturbed marginals. A connected planar family has completions under correlated errors on distant pairs of modes. The checker scores complete lifted physical words, including a 912-vertex host. [Reproducer](../experiments/check_recovering_cubic_sat_words_from_gaussian_occupations.py)
