# One strictly positive, bounded-occurrence spin marginal distinguishes arbitrary SAT

There is a polynomial-time reduction from SAT to additive \(1/(8\cdot1024)\) estimation of one named ternary spin probability. The ternary spins form one ordinary HT-CYCLE chain, every edge has the original two weights 341 and 342, and exactly one edge has nonzero demand. Every Boolean occurrence count is bounded by an absolute constant. All physical unary fields are either uniform or \((1,2,2)\). The number of factors is linear in the bounded-occurrence gap-PCP instance. The Boolean body has a known unique satisfying word in its default selector branch on every input. The measurement is an ordinary Gibbs marginal with every configuration of positive weight. A supplied low-width source admits a different uniform approximation guarantee on the same architecture when the strength of the selector couplings and spacer lengths are adjusted to the requested precision. [Physical model and earlier marginal reductions](pinned-gibbs-clauses.md) · [Existing collective-update controls](selector-block-mixing.md)

## IS-BRIDGE. Controlled edges on a single positive ring

Write \(A=341,\ W=3A+1=1024\). A controlled edge on two private ternary spins has table \(T_c(u,v)=A+\mathbf1[u=cv]\), where \(c\in\{0,1\}\) is the truth value of its controlling Boolean clause. Give its left site the positive unary \((1,2,2)\), and leave its right site uniform. Its isolated sums at false and true are
\[
 z_0=15A+3,\qquad z_1=15A+5 .
\]
Thus \(a\) identical clause gadgets contribute, after a common normalization, the factor \(\lambda^{1-c}\) with \(\lambda=(z_0/z_1)^a\). One isolated read-only edge, controlled by a named bit \(t_v\), has both fields uniform. It has total \(3W\) for either control. Its left-spin probability of zero equals \(p_0=(A+1)/W\) at \(t_v=0\) and \(p_1=1/3\) at \(t_v=1\). Their difference is \(g=2/(3W)\).

Assemble the private edges and this probe in any order on a single cycle, connecting each right endpoint to the next private left endpoint by \(K\) always-true edges. All intermediate fields are uniform. If the syntax requires a nonempty clause, use selector tautologies on the connectors, distributing them round-robin across the selector pool. This adds no Boolean variables, and at constant spacer length and constant clause multiplicity it adds only constant occurrence per selector. Put the single nonzero demand on one connector edge. The normalized transfer on each connector of length \(K\), after scaling away a common factor \(W^K/3\), is
\[
 B(u,v)=1+W^{-K}\big(3\mathbf1[u=v+d]-1\big),
\]
with \(d=0\) or 1 as appropriate. This follows from \(T_1=A\mathbf1\mathbf1^\top+I\) and the commuting cyclic shift on the exceptional bridge. Write \(b_-=1-W^{-K}\), \(b_+=1+2W^{-K}\), \(\rho=b_+/b_-\). Conditional on a Boolean word \(x\), integrating the ring multiplies the product of the isolated edge normalizers by
\[
 U(x)=\mathbb E_{\mu_x}\prod_j B_j(v_j,u_{j+1}),
\]
where \(\mu_x\) is the product of the normalized private pair laws, including the neutral probe. In particular \(b_-^M\le U(x)\le b_+^M\) for \(M\) private edges. If \(x,x'\) change at most \(d\) private controls, then
\[
                   U(x)/U(x')\le \rho^{2d}.
\]
Delete the bridges incident to these private pairs. At most \(2d\) disappear and the remaining expectation is identical. Likewise, given \(x\), the actual named probability differs from \(p_{t_v}\) by at most \(\rho^2-1\). Dropping the two incident bridges makes the probe independent of all remaining pairs, and reinstating them changes its marginal likelihood ratio by at most \(\rho^2\). These local comparisons hold at every word, even when \(M\) grows.

## IS-PHASE. A constant entropy advantage and a named selector

Use the bounded-degree, perfect-completeness gap-PCP in PG-PIN. On the resulting width-three formula with \(m\) clauses, YES gives at least one satisfying assignment; on NO every word violates at least \(\gamma m\) clauses for an absolute \(\gamma>0\). Remove isolated variables, giving \(n\le3m\), and use a fixed number of disjoint copies if necessary so \(m\ge16\). Pad shorter nonempty clauses by repeating a literal. Trivial empty-clause inputs can be replaced by a fixed contradictory gap instance. [Dinur’s gap reduction](https://www.cs.umd.edu/users/gasarch/TOPICS/pcp/dinur.pdf) · [Boolean bounded-arity conversion](bounded-occurrence-fourier.md)

Use a connected explicit constant-degree expander with \(N\) selector bits \(t_i\), where \(n+m\le N\le16m\). For example choose the Margulis–Gabber–Galil construction on \(q^2\) vertices with \(q=\lceil\sqrt{n+m}\rceil\), counting edge multiplicities and dropping loops from the coupling clauses. Write \(\Delta\) for its maximum degree and \(h>0\) for a fixed edge expansion constant, so a set of at most \(N/2\) vertices has at least \(h|S|\) boundary edges. Allocate disjoint selector sites to variables and clauses. [Explicit expander and spectral bound](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html)

The body has the following clauses.

- At the site of \(x_i\) impose \(t\lor\neg x_i\).
- At the site for clause \(\ell_1\lor\ell_2\lor\ell_3\) introduce a private bit \(s\). Impose \(s=t\land\neg\ell_1\) by the four ternary row clauses, one for each incorrect local triple. Also impose \(\neg s\lor\ell_2\lor\ell_3\).
- At every selector give a private reward bit \(y_i\) the clause \(t_i\lor\neg y_i\).
- For each expander edge use \(J\) copies of the two implications enforcing equality; they give exactly \(J\) violations on a disagreement.

Here a row clause is the disjunction falsified on its one forbidden triple. In the equality-satisfying branch with all selectors zero there is exactly one satisfying Boolean word, the all-zero assignment to \(x,s,y,t\). With all selectors one, complete satisfaction requires a source witness, fixes its \(s\)'s uniquely, and permits each of the \(N\) reward bits both values. The probe reads the first selector; the known word is for the body before this measurement, as in PG-MARGINAL. Every source bit has constant occurrence, including appearances in the gate rows. Every selector appears in at most \(B=5\) work clauses outside the equality clauses.

First ignore bridges and the neutral probe, and assign the ideal weight \(\lambda^V\) where \(V\) is the body violation count. Write \(Z_b\) for the restricted partition with every selector equal to \(b\), dropping common factors. The bounds are
\[
 1\le Z_0\le(1+\lambda)^{2N},\qquad
 Z_1\ge2^N\quad(\mathrm{YES}),\qquad
 Z_1\le 2^{2N}\lambda^{\gamma m}\quad(\mathrm{NO}).
\]
For \(t=0\) every nonzero \(x,s,y\) contributes at least one distinct violation per nonzero bit. There are at most \(2N\) such bits. For \(t=1\) every failed source clause costs at least one private violation irrespective of its auxiliary. Thus these bounds hold even after summing every auxiliary value. The physical homogeneous-sector partitions \(\widetilde Z_b\) satisfy \(b_-^M Z_b\le\widetilde Z_b\le b_+^M Z_b\) after dropping the common bridge and edge scales.

Choose \(J\) with \(Jh-B\ge1\). Then choose the constant repetition \(a\) large enough that
\[
 \lambda\le 1/(200\Delta^2),\qquad
                 4\lambda^{\gamma/16}\le1/16.
\]
Realize every occurrence of a body clause with \(a\) private edges. Flipping a set \(S\) of selectors changes the truth values of at most \(D_1|S|\) private edges for \(D_1=a(B+2J\Delta)+1\), including the read-only probe. The total number \(M\) of private edges is at most \(D_0N\) for an absolute constant \(D_0\), for example \(a(7+J\Delta)+1\). Choose a constant \(K\) large enough that \(\rho^{D_0}\le1.01,\ \rho^{2D_1}\le2\) and \(\rho^2-1\le1/(64W)\).

Fix all nonselector Boolean values. Comparing a selector word of majority \(b\) to the homogeneous \(b\) word, let \(S\) be the minority set and fix either deterministic tie rule. Its ratio of full integrated weights to that homogeneous word is at most
\[
 \big(\lambda^{Jh-B}\rho^{2D_1}\big)^{|S|}
              =\zeta^{|S|},\qquad \zeta\le 1/(100\Delta^2).
\]
Equality disagreements cost at least \(Jh|S|\); work clauses can recover at most \(B|S|\) violations. The bridge comparison accounts for the change of all private pair laws. Summing over \(S\) gives total phase mass between \(\widetilde Z_b\) and \((1+\zeta)^N\widetilde Z_b\). In YES the probability of the zero phase is at most \([(1+\zeta)1.01(1+\lambda)^2/2]^N<1/32\) for \(N\ge16\). In NO the probability of the one phase is at most \([(1+\zeta)1.01/16]^N<1/32\).

Within a phase the named selector also rarely disagrees with the majority. If it does, flip its connected minority component \(C\). Its whole boundary disagreed before flipping; expansion applies since \(|C|\le N/2\). The same ratio bound \(\zeta^{|C|}\) holds against the resulting word, which stays in the same phase. At fixed \(C\) this map is injective, and there are at most \(\Delta^{2(j-1)}\) connected \(j\)-sets containing the named site by a deterministically chosen depth-first tree traversal. Thus the conditional minority probability is at most \(\zeta/(1-\Delta^2\zeta)<1/32\). It follows that \(\Pr[t_v=1]\le1/16\) in NO and \(\Pr[t_v=1]\ge15/16\) in YES.

The normalized threshold for the physical probability of zero is \(\theta=p_0-g/2\). In NO the marginal exceeds \(\theta\) by at least \(7g/16-1/(64W)>1/(8W)\); in YES it falls below \(\theta\) by the same margin. Hence a deterministic polynomial-time additive \(1/(8W)\) estimator on the full class gives P=NP. A randomized bounded-error estimator gives NP=RP by SAT self-reduction with amplified success and final witness verification. No normalizing subtraction of two nearly equal bulk partition sums is needed. The two large-constant prices are the multiplicities allowed by the bounded-occurrence class and the number of true spacer edges. Every unary and interaction is strictly positive. The physical fields on gadget endpoints can more generally be chosen as \((1,1+\delta,1+\delta)\) for any fixed rational \(\delta>0\): the two isolated sums are \(3A(3+2\delta)+3\) and \(3A(3+2\delta)+3+2\delta\). Adjusting \(a,K\) by constants preserves the proof.

## IS-WIDTH. Computing the marginal on a source decomposition, including a tie

Consider the same guarded architecture on an arbitrary bounded-occurrence width-three source without the gap promise. Keep fixed \(a\) and strengthen \(J,K\) with an accuracy parameter \(0<\eta\le1/4\). One can deterministically approximate the named marginal to additive \(\eta\) from a supplied width-\(w\) tree decomposition of the **source clause primal graph**, in \(2^{w+1}\operatorname{poly}(L,\log(1/\eta))\) bit time, where \(L\) includes the printed physical model and source. This result concerns parameters selected as follows.

Choose \(J=O(\log((N+1)/\eta))\) with \(\lambda^{Jh-B}\le \eta/(100N)\). For the resulting \(M\), take \(K=O(\log((M+1)/\eta))\) such that \(\rho^M\le1+\eta/20\). In the ideal isolated-edge model the mass of all nonhomogeneous states relative to \(Z_0+Z_1\) is at most \((1+\eta/(100N))^N-1\le\eta/50\), by the same set comparison before inserting bridges. Conditional on a homogeneous selector the probability of the one branch is exactly \(Z_1/(Z_0+Z_1)\) when conditioning only on homogeneity. Calculating \(p_0-gZ_1/(Z_0+Z_1)\) therefore approximates the ideal marginal within \(\eta/50\). Multiplication of the full isolated private-pair joint weights by bridges with global density ratio at most \(\rho^M\) changes any event probability by at most \(\eta/20\). This controls the actual connected chain, with no assumed separation of \(Z_0,Z_1\).

At fixed homogeneous selector the \(y\)'s integrate independently and each private \(s\) produces a positive ternary factor on just the original clause literals. The \(x\)-pins are unary. Exact sum-product on the supplied source decomposition gives both rational \(Z_b\) in the stated bound. Powers of the fixed rational \(\lambda\) have bit length polynomial in the printed model, as do their numerators after summing Boolean words. This works, for example, at logarithmic source width even though the physical model contains the bounded-degree selector expander as a minor of its primal graph, whose balanced separators have linear size. The accuracy-dependent equality multiplicity grows; the fixed-occurrence hardness construction above instead only requires a fixed additive accuracy.

The checker compares 336 bridge ratios and 28 named conditional probabilities by exact integer transfer matrices and checks 1,024 complete Boolean words against the selector comparison by rational arithmetic. On two small connected rings with the literal 341/342 tables and 32,000 repetitions per body clause, separately scaled floating matrix powers give named zero probabilities 0.333405672 on the satisfiable example and 0.333984298 on the contradictory example. The asymptotic PCP claim uses the explicit inequalities above. [Checker](../experiments/interior_selector_marginal.py)
