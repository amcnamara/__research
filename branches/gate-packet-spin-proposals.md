# Sampling a spin ring from an acyclic Boolean circuit

The four clauses in the truth table of a Boolean gate have an exact sampling interpretation in the positive IS spin compiler. At homogeneous active selectors, each gate independently flips its prescribed output with a known probability. This gives an evaluable source proposal for circuits of arbitrary depth and width, including nonlinear gates sharing inputs. A separate construction lifts a proposal on the source bits to an evaluable proposal on **every physical variable** at logarithmically strengthened selector and bridge parameters. A fixed-strength result for bounded causal depth uses a different sampling algorithm. [Spin compiler](interior-selector-marginal.md) · [Importance-sampling criterion](quantum-spin-contraction-scale.md#sampling-the-normalized-spin-marginal) · [Fixed-strength algorithm](causal-polymer-rejection.md)

## The clause weights and a connected circuit proposal

Use the order of the three literal ports in the actual compiler. Let \(u,v,w\) be their truth bits. Summing the private gate bit of one isolated clause at homogeneous selector \(b\) gives
\[
 G_b(u,v,w)=h(v,w)\,a^{\,b(1-u)(1-v)(1-w)},\quad
 h(0,0)=1+\lambda^2,\quad h(v,w)=1+\lambda\ \text{otherwise},
 \qquad a=\frac{2\lambda}{1+\lambda^2}.
\]
Indeed, when either trailing literal is true, one private bit value is correct and the other pays \(\lambda\). When both are false, an inactive clause or a true first literal gives the two extension weights \(1,\lambda^2\). In the remaining case both extensions pay \(\lambda\). Here and below the common isolated edge factors are removed.

For an arbitrary two-input gate \(o=f(i,j)\), print four clauses, each excluding the wrong output on one parent pair. Use the output literal first throughout. On any source word precisely one clause has both trailing literals false. Thus one packet has passive weight \(h_*=(1+\lambda)^3(1+\lambda^2)\) and active weight \(h_*a^{[o\ne f(i,j)]}\). AND, XOR and all other two-input truth tables have the same normalization at a given error value.

Use one packet per gate output in a directed acyclic circuit. The map from free inputs and gate errors to source words is a bijection by forward evaluation. The active source law therefore samples fair inputs and independent errors with probability
\[
                         p=\frac{a}{1+a}=\frac{2\lambda}{(1+\lambda)^2}.
\]
All wires are shared consistently. A proposed word's probability is the product of its input and gate-error probabilities. In the passive phase the source pins give independent bits with probability \(\lambda/(1+\lambda)\) of one. The private reward bits and the constant clause factors have computable normalizers in each chart.

The same calculation allows \(u_g\) copies of \(f_g\) and \(v_g\) of its complement on each output. Given the parents, the weights of gate error zero and one are proportional to \(a^{v_g}\) and \(a^{u_g}\). Their sum is independent of the parents. This gives exact homogeneous normalizers and evaluable probabilities even when the error rates vary by gate. One sufficient recognition algorithm groups ordered source clauses by output and the unordered pair of distinct parent variables, aligning the two tail positions first. Tabulate the two forbidden-output multiplicities at each parent assignment. Check the claimed packet multiplicities and a topological ordering of the resulting directed graph. This takes polynomial time from the source. Output-first printing is part of the hypothesis.

**Connected YES and gap-NO controls.** On a connected gate DAG, place two copies of each gate packet on YES and one copy each of a gate and its complement on NO. The two sources have the same incidence skeleton. Every NO assignment fails exactly one of the eight raw clauses at every gate. YES has faithful computations for every free input. For an explicit unbounded-width example, take a square grid of free inputs \(x_v\) and one output \(y_e=f_e(x_v,x_w)\) per grid edge. Its clause incidence graph contains the subdivided grid as a minor, by retaining one clause incident to both grid endpoints per edge. The depth is one and the occurrences are bounded. Gates may alternate AND and XOR. The arbitrary-depth calculation also permits gates to use previous gate outputs.

**Extra clauses on designated wires.** Suppose an additional collection of checks involves only \(k\) designated source wires. After gate integration this multiplies the homogeneous law by a positive function \(R_b\) of those wires. Use the unmodified circuit proposal. If the input and gate-output probabilities of either bit, conditional on earlier values, are at least \(p_*>0\), each assignment to the \(k\) designated wires has probability at least \(p_*^k\). Reveal them in topological order, averaging over unseen earlier wires at each step. Hence \(\mathbb E R_b\ge p_*^k\max R_b\), and the tilted source density is pointwise at most \(p_*^{-k}\) times the proposal. This is polynomial for \(k=O(\log |F|)\) at fixed clause and gate multiplicities. It allows repeated checks on the same wires. The compiler's work bound per selector still holds when each check receives its own site. Retain bounded source occurrences when claiming the original occurrence promise.

This explains a limitation of output pinning. For a DAG with one packet per gate, any pattern on \(k\) wires can be forced by overwriting their values during forward evaluation. At most \(k\) gate clauses fail. If \(d\) is the minimum violation count of the extra checks alone, the combined minimum lies between \(d\) and \(d+k\). A single output constraint retains circuit-SAT decision hardness, while an unsatisfiable circuit so encoded can violate as few as one clause. The paired complementary packets above supply genuine constant-gap negative controls, with the contradiction visible locally.

## Lifting a source proposal to every physical variable

Fix the compiler's rational penalty \(0<\lambda<1\). Let \(x\) denote only the original source bits and \(z\) the private Boolean gate and reward bits. Write \(V(t,x,z)\) for the isolated violation count, \(F_t(x)=\sum_z\lambda^{V(t,x,z)}\), \(H_b=\sum_xF_{b^N}(x)\) and \(\mu_b(x)=F_{b^N}(x)/H_b\). Given \(t,x\), the isolated conditional \(\nu_t(z\mid x)=\lambda^{V(t,x,z)}/F_t(x)\) is an explicitly normalized product, since each private bit occurs only in its own gadget. After these bits are fixed, the actual ternary ring conditional \(P(\sigma\mid t,x,z)\) is computable and sampleable by three-state transfer matrices. Integrating it multiplies the isolated Boolean weight by \(U(t,x,z)\in[b_-^M,b_+^M]\), after a common scale is removed.

Suppose \(Q_b\) can be sampled in polynomial expected bit time and their rational point probabilities can be evaluated in polynomial time, with \(\mu_b\le DQ_b\) for both phases. Choose \(b\) fairly, draw \(x\sim Q_b\), then independently flip each of \(N\) selector sites away from \(b\) with probability \(r/(1+r)\). Refresh the private bits with \(\nu_t\) at the **resulting** selector word and complete the actual ternary ring conditionally. The proposal probability sums the two anchor contributions, including their source probabilities, and multiplies by these two conditional probabilities.

For the canonical majority \(b\) of the resulting selector word, let \(j=d(t,b^N)\). Expansion \(h\), equality multiplicity \(J\), and the work bound \(B\) give the pointwise isolated comparison
\[
       V(t,x,z)-V(b^N,x,z)\ge (Jh-B)j.
\]
Choose rational \(r\ge\lambda^{Jh-B}\). Summing over the private bits gives \(F_t(x)\le r^j F_{b^N}(x)\). Both homogeneous sectors occur in the true partition, so its reduced normalizer is at least \(b_-^M(H_0+H_1)\). Keeping just the majority term of the proposal gives
\[
             \frac{\pi(t,x,z,\sigma)}{q(t,x,z,\sigma)}
             \le 2\,D\,\rho^M(1+r)^N,\qquad \rho=b_+/b_- .
\]
This pointwise bound also bounds \(C(\pi,q)=\sum\pi^2/q\). If only the second moment \(C(\mu_b,Q_b)\le D_2\) is known, the same calculation before maximizing \(\mu_b/Q_b\) gives \(C(\pi,q)\le 2D_2\rho^{2M}(1+r)^{2N}\). Indeed the sum over source bits in phase \(b\) becomes \(\sum_x\mu_b^2/Q_b\), the sum over its selector flips is at most \((1+r)^N\), and the squared homogeneous mass fractions sum to at most one.

Take \(r=1/N\) and \(J=O(\log(N+1))\) so \(\lambda^{Jh-B}\le1/N\). Once the \(M=O(N\log(N+1))\) private edges are known, choose \(K=O(\log(M+1))\) so \(\rho^M\le2\). Also enforce the original compiler's local probe and phase inequalities by increasing \(J,K\) as needed. Then \(C(\pi,q)\le4eD\), or \(C(\pi,q)\le8e^2D_2\) under the weaker hypothesis. The ring, conditional probabilities and evaluated likelihoods have polynomial bit length. Exact rational draws take expected polynomial time and can be time-capped with a charged failure event in a bounded-error decision algorithm. These parameters increase selector occurrences and spacer lengths. The theorem does not establish the same iid-flip bound at fixed strengths.

When the two \(H_b\) are known and \(D=1\), choosing the anchor proportionally to \(H_b\) also gives an **exact rejection sampler**. In reduced units the true unnormalized weight is at most \(b_+^M(1+r)^N(H_0+H_1)q\). Evaluate the physical weight and \(q\), accept by their ratio to this envelope, and repeat. The expected number of trials is at most \(\rho^M(1+r)^N\le2e\). This applies to the packet-only YES and gap-NO examples above at arbitrary circuit depth.

## Removing the trailing-literal bias from an arbitrary formula

There is a constant-size padding that isolates the remaining source problem for arbitrary clauses. Retain the original ordered clause \((u,v,w)\). For the other three signed tail choices \((v',w')\) obtained by toggling the polarity of the last two positions, append the ordered tautology \((\neg v',v',w')\). Exactly one of the four tails is false at both positions on every assignment, including when variables repeat. The three added clauses are always true. The combined homogeneous factor is consequently the constant \(h_*\) on the passive chart and \(h_*a^{[C\ {\rm fails}]}\) on the active chart. Thus the passive source distribution is an explicit product and the active source distribution is exactly
\[
                    \mu_1(x)=\frac{a^{V_F(x)}}{\sum_y a^{V_F(y)}} ,
\]
where \(V_F\) counts failed **original** clauses. The construction preserves every satisfying assignment and divides a source violation fraction by four. Use the resulting gap constant in choosing the spin parameters. Occurrence inflation from this padding is bounded by an absolute constant.

In fact a global physical sampler is unnecessary for the one-sided decision target once this law is exposed. Consider a perfect-completeness gap reduction with \(m\) nonempty clauses, \(n\le3m\), and NO violation fraction \(\gamma>0\) before padding. Choose the fixed repetition so \(2^{3m}a^{\gamma m/2}\le1/2\) for all \(m\ge1\). On YES one witness contributes unit weight, hence \(\mu_1(V_F<\gamma m/2)\ge1/2\). Any evaluable or sample-only proposal \(Q\) with \(C(\mu_1,Q)\le P\) on YES puts at least \(1/(4P)\) probability on that event by Cauchy–Schwarz. Its violation count can be verified directly. No gap-NO source passes. A uniform polynomial sampler with a known polynomial \(P\) on those YES inputs would give \(\mathrm{NP}=\mathrm{RP}\), and \(\mathrm P=\mathrm{BQP}\) would then imply \(\mathrm P=\mathrm{NP}\). Finding this proposal on the output of a general gap reduction remains open.

## When a sequential proposal already gives deterministic gap search

There is a stronger implication for one common way of proving an importance bound. Suppose a full-support sequential source proposal \(Q\) gives deterministically comparable next-bit probabilities in polynomial time on any prefix on either outcome. Its bit order may depend on the prefix, provided every completed word has one path. Suppose that on every gap-YES instance the following *range* is at most a fixed polynomial \(D(|F|)\):
\[
 \frac{\max_x a^{V_F(x)}/Q(x)}
      {\min_x a^{V_F(x)}/Q(x)}\le D(|F|).
\]
Then the proposal would give **deterministic** polynomial-time SAT decision. At each node choose the more probable next bit, breaking ties arbitrarily. The resulting \(x_g\) has \(Q(x_g)\ge2^{-n}\). On YES choose one witness \(x_*\). Comparing just these two likelihood ratios gives
\[
                a^{V_F(x_g)}\ \ge\ \frac{Q(x_g)}{D\,Q(x_*)}
                  \ \ge\ 2^{-n}/D,\qquad
                V_F(x_g)\le\frac{n\log2+\log D}{\log(1/a)}.
\]
At the fixed low temperature above, \(3\log2/\log(1/a)<\gamma/2\). The standard bounded-occurrence gap source has polynomial encoding length in \(m\) after relabeling, so \(\log D=O(\log(m+1))\) when the bound is polynomial in this source length. For large \(m\) the greedy word violates fewer than \(\gamma m\) clauses. Small instances can be enumerated. If the bound is polynomial only in the pre-reduction length, enumerate the gap instance whenever \(m=O(\log |F_{\rm original}|)\), choosing the constant using the polynomial bound. No gap-NO word passes the violation test. The proof uses the lower end of the likelihood range at the greedy word. A bound on the second moment alone gives the randomized implication in the preceding section.

For example, assign the original violation terms to bounded, explicitly tabulated groups in an acyclic order, one output bit per group with earlier parents. Write \(e_i(u,b)\) for the local violation count. The proposal draws \(b\) proportionally to \(a^{e_i(u,b)}\). Model a free input by a group with both costs zero. The likelihood \(a^{V_F(x)}/Q(x)\) is the product of the visited row sums. A polynomial product of their maximum-to-minimum ratios therefore suffices for deterministic search. Exact row balance is particularly transparent when \(a<1/2\). Two equal row sums \(a^s+a^t\) must have the same smaller exponent, since increasing the minimum by one makes even two terms too small. Subtracting that first term determines the larger exponent. Thus a balanced binary-output group has the same unordered pair of costs at every parent word, and greedily choosing its cheaper output at every step exactly minimizes the global violation count.

The constructive test that survives the circuit examples is to control the weight of many **mutually dependent** residual checks on a noisy computation. A single accepting output gives too little soundness, while complementary packets give the desired soundness through immediately recognizable contradictions. A genuinely distributional second-moment argument can also tolerate bad likelihood ratios on rare paths, beyond what the deterministic range test permits. [Exact finite checks](../experiments/gate_packet_spin_proposals.py)
