# Optimal local parity choices and the cost of representing nonlinear witnesses

On an explicit bounded-occurrence extension of raw gap-3SAT, the clauses reveal an optimal choice of local protecting equations for every added gate. It keeps one independent free bit per gate. The actual satisfying law has two free bits per gate even after fixing the entire old word. At **every fixed** penalty \(0\le\eta<1\), approximating the resulting word law by a mixture of uniform affine spaces requires exponentially many components, even with unrestricted, formula-dependent offsets and dense equations. A nonlinear sampler exactly regenerates the added variables from the old word with independent errors. The original raw loss count and its YES/NO budget are preserved at optimum.

## Raw clauses, their selector and their exact affine dimension

Start with any old formula \(F\) on \(n_0\) used sites and \(m\) proper ternary clauses. For each of \(b\) modules choose one old site \(x\) as anchor, and add four private sites \(u,v,t,w\). Print four ordinary clauses on \((u,v,t)\), one forbidding each row with \(t\ne uv\). Print four ordinary clauses on \((t,w,x)\), one forbidding each row with \(w\ne x+t\), where addition is modulo two. For example attach a fixed number of modules per old clause at its first site. The formula remains of bounded occurrence, has \(m+8b\) proper raw clauses, and stays connected if the old incidence graph was connected. Each module costs exactly
\[
             [t\ne uv]+[w\ne x+t].
\]
At each old word, choosing arbitrary \(u,v\), then \(t=uv,\ w=x+t\), gives \(4^b\) different zero-additional-loss extensions. In particular the old raw threshold \(\gamma m\) remains valid. All added clauses concern the actual measured bits of this ordinary SAT instance. A ternary clause here excludes its specified single corner.

The source-independent local selection \(u=0,\ t=0,\ w=x\) protects every added clause, leaving \(v\) and every old bit free. To give exactly one local equation per printed clause, inspect its forbidden corner. In an AND clause retain \(u=0\) if the corner has \(u=1\), and \(t=0\) otherwise. In a parity clause retain \(t=0\) for a corner with \(t=1\); otherwise its two other bits differ, so retain \(w=x\). The construction also transports through known literal flips. The packet can be found on inputs with the displayed role structure: group consecutive or marked packets, or on a raw multiset group clauses by their unordered triple and enumerate fixed-size packet tables. On the declared family, the new sites are private and the two four-clause tables have the displayed signs and share only the gate output. The AND output is the unique coordinate with an unbalanced true-row count, and the parity table is symmetric. An identified anchor distinguishes the other two positions in that table. Where input syntax is ambiguous, verifying a supplied decomposition or testing it using the explicit raw word score suffices for the stated controlled family.

This selection is optimal in affine dimension. For fixed anchor the four valid local rows lie in the three-dimensional hyperplane \(w=x+t\). In its coordinates \((u,v,t)\), the AND graph has four affinely independent points, since its rows are \(000,010,100,111\) in that order of coordinates. Hence a uniformly valid affine slice has dimension at most one. If an affine space of complete words protects all the modules, condition on the old bits and expose the private blocks in sequence. Every conditional fiber is uniform affine; the innovation dimension at each module is at most one, since its conditional projection lies inside this graph. Their dimensions add, so the total affine dimension is at most the dimension of the old projection plus \(b\). The explicit equations attain equality over **any** old affine domain. In particular the largest affine dimension of a fully satisfying space increases by exactly \(b\) over its value for the old formula, when the latter is satisfiable.

For a fixed old word the \(4^b\) valid extensions need exactly \(2^b\) affine spaces for a cover consisting solely of valid extensions. Each such space contains at most \(2^b\) words. Conversely fix the vector of all \(u\)'s: now every \(uv\) is a linear function of \(v\), providing one affine space of size \(2^b\) for each of the \(2^b\) possible vectors. These spaces partition the actual solutions.

## Raw loss of a high-dimensional affine proposal

Take an arbitrary uniform affine proposal of dimension \(d\) on **all** the raw sites; no packet factoring or locality of its own equations is assumed. On conditioning successively on the old sites and earlier modules, the current four private bits are uniform on an affine space of dimension \(r_j\in\{0,1,2,3,4\}\). These ranks depend only on the direction and order; by the dimension formula, \(\sum_j r_j=d-\dim(\text{old projection})\ge d-n_0\).

The maximum number of valid local words in a rank-\(r\) slice at either fixed anchor, for \(r=0,\ldots,4\), is \(1,2,3,4,4\), respectively. A plane cannot contain four affinely independent points; three span a plane, and all four span a three-space. It follows that the conditional chance of at least one failed test in this module is at least \(p_j=(r_j-1)_+/4\). For the total number \(Y\) of faulty modules, \(\sum_j p_j\ge(d-n_0-b)/4\). Centering each revealed Bernoulli variable by its conditional mean, Hoeffding's martingale bound with unit conditional ranges gives
\[
 \Pr\!\left[Y\le (d-n_0-b)/4-s\right]\le \exp(-2s^2/b),\qquad s>0 .
\]
Since raw loss dominates \(Y\), this tests an affine proposal against the actual rejection budget. For example set \(b=8m\). With \(n_0\le3m,\ \gamma\le1/8\), every component of dimension \(d\ge12m\) passes \(\gamma m\) with probability at most \(\exp(-m/256)\): its conditional sum lower bound is at least \(m/4\), exceeding even \(m/8\) by \(m/8\). Every satisfying old word nevertheless has \(2^{16m}\) different valid extensions. A single lower-dimensional affine law can produce perfect words here when supplied a satisfying old word. The bound on high-dimensional proposals concerns direct sampling without changing their word.

## Sharp affinity obstruction at any fixed temperature

Let the raw law have weight \(\eta^{V}\) at \(0<\eta<1\), with \(V\) the full raw loss. Conditional on an old word, use fair independent \(u,v\) at every module, then generate \(t=uv+e_1,\ w=x+t+e_2\) with independent errors of probability \(\eta/(1+\eta)\). This is exact: conditioning on \(u,v,x\) gives the two unnormalized error factors \(\eta^{e_1+e_2}\); the module has total mass \(4(1+\eta)^2\) at each \(x\). Thus the exact old marginal is its original Gibbs law. At \(\eta=0\) the same conditional construction gives a uniform satisfying extension of any old satisfying word. More generally the following comparison applies to any old distribution completed by this procedure.

For laws \(P,Q\), let \(B(P,Q)=\sum_z\sqrt{P(z)Q(z)}\) be their root fidelity. Project to the \(b\) AND triples only. The target marginal is a product of identical tables \(P_\eta\), with mass \(1/[4(1+\eta)]\) at each correct word and \(\eta/[4(1+\eta)]\) at each incorrect one. The maximum number of correct words of a rank-\(r\) affine flat of these **three** coordinates is \(h_r=1,2,3,4\) at \(r=0,1,2,3\). Hence the maximum one-block root fidelity with any uniform affine law is
\[
 \lambda(\eta)=
 \max_{0\le r\le3}
 \frac{h_r+(2^r-h_r)\sqrt{\eta}}{2\sqrt{1+\eta}\,2^{r/2}}
 =
 \max\left\{\frac{3+\sqrt\eta}{4\sqrt{1+\eta}},
             \frac{1+\sqrt\eta}{\sqrt{2(1+\eta)}}\right\}.
\]
The rank-zero and rank-one terms are dominated by the rank-two term; the two displayed terms are each strictly below one for \(0\le\eta<1\). Their maxima are attained on a plane containing three correct rows or on the entire cube. At zero weight \(\lambda=3/4\).

The maximum root fidelity on \(b\) such independent blocks against **arbitrary joint uniform affine laws** is exactly \(\lambda^b\). Condition a candidate successively on all preceding measured blocks. Each next-block conditional remains uniform on an affine projection on every supported prefix. Its root fidelity with the corresponding independent target block is at most \(\lambda\). Sum the product of square-root conditional probabilities from the last block backwards; each step contributes at most that factor. The product of the optimal one-block flats attains equality. Projection can only increase root fidelity by Cauchy–Schwarz on each fiber. Projection of any full uniform affine law to these triples is uniform affine, so on the full raw word the bound \(\lambda^b\) holds for every such proposal \(Q\).

For any mixture \(Q=\sum_{j=1}^L a_j Q_j\) of uniform affine laws, the square-root triangle inequality and \(\sum_j\sqrt{a_j}\le\sqrt L\) give
\[
 B(P,Q)\le\sqrt L\,\lambda^b,\qquad
 \|P-Q\|_{\rm TV}\ge1-\sqrt L\,\lambda^b,\qquad
 1+\chi^2(P\Vert Q)\ge (L\lambda^{2b})^{-1}.
\]
For the second inequality use \(\min(p,q)\le\sqrt{pq}\). For the third apply Jensen to \(v\mapsto v^{-2}\) under \(P\), at \(v=\sqrt{Q/P}\), with infinite divergence if the target support is missed. Thus every subexponential-size affine mixture is exponentially separated in overlap and incurs exponential relative second moment for all sufficiently large \(b\), at each fixed \(\eta<1\). This is true even if all the individual affine equations, dimensions, mixture weights and offsets were selected after seeing the formula and knowing its witnesses.

A pure stabilizer state's computational-basis probabilities are uniform on an affine space; summing over unmeasured bits preserves that property. Consequently the absolute overlap of the full positive Gibbs state (or of a pure state with the same word magnitudes) with any pure stabilizer state on those sites is at most \(\lambda^b\) by the triangle inequality on amplitudes. For an exact decomposition into normalized stabilizer states \(\sum_j c_j|\phi_j\rangle\), taking the target inner product shows \(\sum_j|c_j|\ge\lambda^{-b}\), or stabilizer extent at least \(\lambda^{-2b}\). This controls coefficient norm and gives no superpolynomial lower bound on the number of terms with unrestricted coefficients. The AND graph state at zero temperature is the standard three-qubit CCZ magic state after a Hadamard on the output. The calculation here prices the finite-temperature raw Gibbs marginal using the actual attached clause packets and arbitrary affine classical proposals. [Computational affine support](source-stabilizer-words.md) · [Bravyi et al., stabilizer extent and CCZ states](https://arxiv.org/abs/1808.00128)

The exact checker enumerates all 26,387 affine flats of six bits at five temperatures, verifies the two-block upper bound and its attainment, checks both local intersection tables including either anchor, and verifies the one-equation-per-clause selector on a two-module example. [Checker](../experiments/clause_parity_selection.py)
