# Physical XOR copies remain dependent given their actual parents

Take the connected path of \(k\) XOR edges with 24 copies per edge. Give the proposal the **exact physical marginal of all \(k+1\) parent vertices**. After observing the entire parent vector and all previously emitted blocks, allow arbitrary site-specific probabilities in a product draw for the next block. The proposal may mix \(R\) such policies and complete all other physical variables from their exact conditional. An explicit legal layout has full relative second moment at least \(R^{-1}\exp[\Omega_{a,J,K}(k)]\) in each of two regimes:

* For any allowed body repetition \(a\), sufficiently large fixed selector coupling \(J\), and admissible \(K\le b_aJ\) as specified below, the exponent per block is at least \(c_a1024^{-2K}\). Each parent setting selects its own pair of interacting copies.
* For **every** prescribed allowed \(a,J\), the same layout has the obstruction at **all sufficiently long fixed spacers** \(K\). The bound sums every selector configuration.

The proof also allows the proposal to choose a different parent marginal. Along a typical actual physical trajectory a positive fraction of prefixes, with the parents retained, have a two-output table with a positive determinant bounded away from zero. The physical result concerns the joint parent/output distribution. Conditioning further on all selectors, gates and ternary spins gives the previously established product law. The parameter intervals below leave some intermediate spacers open. [Connected source](product-weights-on-repeated-terminal-witnesses.md#transfer-to-the-full-positive-spin-law) · [Complete exterior](forests-for-thermal-xor-outputs.md#the-physical-exterior-leaves-independently-noisy-outputs)

## One selector allocation and one private order

In each block dedicate one pair of distinct copies to each parent row \(00,01,10,11\), using eight copies in total. For a pair labelled \(r\), take one physical repetition from the tail of the XOR clause for forbidden parent row \(r\) at each copy, and keep these two different copies' repetitions together as one unit. Leave all remaining active guard and tail edges as single units. Insert at least \(\lfloor J/2\rfloor\) existing selector-equality private edges after each unit, in a fixed order. Append the usual probe and exceptional connector. The available \(4aJN\) equality edges suffice for at most \(480ak\) units. All other private edges, true when all selectors are active, can be placed in the intervening runs. [Original-edge buffering and matrix bounds](three-rates-in-a-physical-xor-block.md#an-existing-tail-clause-records-the-parent-pair)

For the selector slots use the original square graph of side \(q=\lceil\sqrt{121k+1}\rceil\). Within row \(y\) choose the longer cycles of the two shifts \(2y\) and \(2y+1\), breaking ties by the first shift. Their respective greatest common divisors with \(q\) are coprime divisors of \(q\), so at least one shift has order at least \(\sqrt q\). Split its row cycles into disjoint six-site paths, discarding each final remainder. When \(q\ge144\) each cycle length \(l\ge12\) supplies \(\lfloor l/6\rfloor\ge l/9\) paths. Thus there are at least \(q^2/9\ge12k\) paths for the \(12k\) consecutive copy pairs. Along each path put the selectors for the \(00\) clause, variable pin and \(11\) clause of the first copy, followed by those same three selectors of the second. Put the two odd-row clause selectors of every copy and all remaining controls into the unused slots in fixed order. Each even-row clause selector is now a graph neighbor of its own pin, and pins of consecutive paired copies are at graph distance at most three. These choices use every printed literal in its original output-first order.

## A marked pair for every parent setting

Use the homogeneous active comparison in which the intervening true runs are replaced by their Perron projectors. Write \(s=1024^{-K}\), \(t\) for the ordinary scalar clause penalty, and \(1+e=\kappa\) for the scalar multiplier of two adjacent false letters compared with two separated false letters. At fixed \(a\), \(t\to\lambda>0\) and \(e=\Theta(s)>0\) as \(s\downarrow0\). A unit with one false letter and one true letter has exactly the separated scalar value, because the true letter acts by its Perron eigenvalue on both boundary directions. Thus a grouped pair of different tail clauses contributes the additional factor \(1+e\) precisely if **both** tails fail. [Literal Perron computation](three-rates-in-a-physical-xor-block.md#an-existing-tail-clause-records-the-parent-pair)

Fix the actual parents in a block. Only one pair has both tail tests enabled. Without its extra multiplier, the two output error indicators have independent probability \(p=2t/(1+t)^2\). Given a correct output the probability that its matching-row gate is one is \(\alpha=t^2/(1+t^2)\), from the two weights \(1,t^2\). Given an incorrect output the gates have equal weights \(t,t\), so this probability is \(\gamma=1/2\). A matching-row gate at one makes that tail false. Put \(u=(1-p,p)\), \(v=(\alpha,\gamma)\). After summing gates, the pair's error table is
\[
     M_{ij}=\frac{u_i u_j(1+e v_i v_j)}{1+e(u\cdot v)^2},\qquad
     \det M=\frac{e[p(1-p)(\gamma-\alpha)]^2}{[1+e(u\cdot v)^2]^2}
             \ge d_s=c_a s .                                           \tag{1}
\]
Changing from errors to the raw output bits either leaves both labels alone or complements both, preserving the determinant. The same normalizing factor arises for each parent setting, so this comparison law \(P\) has uniform independent parent vertices. Given the vertices, the blocks are independent and exactly one pair in each has the displayed dependence. It can be sampled by one four-entry table and 22 ordinary writes per block.

The two-by-two table of any product proposal has rank one. Since \(\|M\|_2\le1\), (1) makes its spectral distance from every rank-one table at least \(d_s\). The full conditional block laws therefore have total variation distance at least \(d_s/2\) and affinity at most \(e^{-d_s^2/8}\). Given the entire parent word, multiply over the emission tree. Summing parent affinities only multiplies the result by a factor at most one. A mixture of \(R\) policies has affinity at most \(\sqrt R e^{-kd_s^2/8}\) with \(P\).

The normalized physical subprobability \(\pi_A\) of the active selector majority satisfies the pointwise bound on **joint** parent/output atoms
\[
       e^{-\epsilon_J k-D} P\le\pi_A\le e^{\epsilon_J k+D}P,\qquad
       \epsilon_J=O_a(2^{-J/2}+\lambda^{Jh_0-5}).
\]
Here \(D\) is fixed in \(k\) and \(h_0>0\) is the selector expansion bound. The entrywise replacement of each true run and the pointwise deletion of minority selectors hold with the parent word fixed, so the earlier proof applies to these joint atoms. The passive-majority mass is \(e^{-\Omega(k)}\). Put \(c_0=\min\{(\ln2)/2,h_0\ln(1/\lambda)\}\) and \(b_a=c_0/(4\ln1024)\). Then for all sufficiently large fixed \(J\) and admissible \(K\le b_aJ\) one has \(\epsilon_J<d_s^2/128\). Since \(C(P,Q)\ge(\sum\sqrt{PQ})^{-2}\), projection to the joint register proves the first claim. One explicit spacer choice is \(K=\lceil\log_{1024}(10^8(a+1)J)\rceil\). [Physical normalization and parameter choices](three-rates-in-a-physical-xor-block.md#what-it-costs-to-retain-the-actual-selectors-and-ternary-ring)

## Selector attraction after conditioning on the entire parent vector

For the second regime start with the isolated positive model \(P_I\) of weight \(\lambda^V\), summing **all** selectors. Given the parents and selectors, outputs are independent after gates are summed. For one copy let \(T\) denote its pin selector, \(S\) its matching parent-row clause selector, \(b\) the true parent XOR and \(o\) its output. The other three tails are true. Up to the common \((1+\lambda)^3(1+\lambda^2)\), its factor is
\[
           \lambda^{(1-T)o}\,r^{S{\bf1}\{o\ne b\}},
                  \qquad r=\frac{2\lambda}{1+\lambda^2}.
\]
At an observed output this is a product of unary factors in \(T,S\). An unobserved even-parent copy gives \(F_0(T,S)=1+\lambda^{1-T}r^S\). Its odds ratio \(F_0(0,0)F_0(1,1)/[F_0(0,1)F_0(1,0)]\) is \((1+\lambda)(1+r)/[2(1+\lambda r)]\ge1/2\). Its two selectors are adjacent by construction, so their native equality restores pair odds at least \(\lambda^{-2J}/2\). An unobserved odd-parent copy gives \(F_1(T,S)=r^S+\lambda^{1-T}\), whose determinant is \((1-\lambda)(1-r)>0\). No native edge pays for more than one even-parent interaction. All remaining parent pins and integrated rewards are unary. After any preceding output prefix and the whole parent vector are supplied, the selector measure is therefore an attractive binary pair model. Every native edge retains odds ratio at least \(\lambda^{-2J}/2\ge2\).

Increasing functions of this finite selector measure are positively correlated. For completeness, condition on the last bit and induct on the number of spins. Its two conditional laws are attractive. Switching the clamped bit from zero to one multiplies the remaining weight by an increasing function, so the inductive association makes conditional expectations of increasing functions increase. The law of total covariance gives association for the full measure. This is the binary pair case of the FKG inequality. [Fortuin, Kasteleyn and Ginibre](https://math.bme.hu/~balint/oktatas/perkolacio/percolation_papers/fortuin_kasteleyn_ginibre.pdf)

There is a uniform positive covariance along each of the three-step pin paths. Set \(l=\lambda^{8J+2}/8,\ \eta=l/(1+l),\ a_0=l^3/4\). Each one-site conditional selector odds lies in \([l,1/l]\). Its native degree is at most eight, its reward ratio lies between \(1/2\) and two, and it touches at most one packet or parent pin. Each possible observed packet's nontrivial unary ratios are at least \(\lambda\) in the smaller direction, and each summed \(F_b\) entry lies between \(\lambda\) and two. In particular each selector value has conditional probability at least \(\eta\). Flipping one native neighbor from zero to one at least doubles the conditional odds. The increase in conditional probability is at least \(a_0\), by taking the difference of \(y/(1+y)\) and \(x/(1+x)\) with \(y\ge2x\), \(x\ge l\), \(y\le1/l\).

Write \(m_v\) for the single-site conditional mean at \(v\) given the other selectors. For a native neighbor \(u\), \(m_v-a_0 T_u\) is increasing in all those selectors. For \(i\ne v\), positive association gives
\[
       \operatorname{Cov}(T_i,T_v)=\operatorname{Cov}(T_i,m_v)
                   \ge a_0\operatorname{Cov}(T_i,T_u).
\]
Induct along the simple pin path starting from \(\operatorname{Var}(T_i)\ge\eta^2\). In an odd-parent copy its conditional probability of one is
\[
       f(T,S)=\frac{\lambda^{1-T}}{\lambda^{1-T}+r^S}.
\]
Both \(f\) and \(f-(\lambda/8)T\) are increasing, since the pin increment at \(z=r^S\) is \(z(1-\lambda)/[(1+z)(\lambda+z)]\ge\lambda/8\). The two outputs are conditionally independent given selectors, so applying association to these decompositions gives the actual conditional covariance of the first two copies on an odd-parent block at least
\[
                   A_*=(\lambda/8)^2\,a_0^3\,\eta^2>0.                 \tag{2}
\]
For binary outputs this covariance equals their two-by-two table determinant. Every bound holds for arbitrary previously emitted blocks.

Under \(P_I\), conditionally on earlier parent vertices, the next vertex gives an odd difference with probability at least \(g=\lambda^{193}/2\). Holding every other Boolean value fixed, its flip touches its pin and at most \(2\cdot24\cdot4\) clause tails. The resulting uniform lower bound persists when the exterior is summed. Conditional binomial domination and the lower Chernoff bound give probability at most \(e^{-gk/8}\) of fewer than \(gk/2\) odd blocks. At each other parent vector, (2) costs a conditional affinity factor at most \(e^{-A_*^2/8}\) per odd block. Cauchy–Schwarz on the exceptional parent vectors allows any proposal parent law. The joint affinity is at most \(2\sqrt R e^{-gA_*^2k/16}\).

Restoring the ternary ring changes every normalized joint parent/output probability by a factor between \(\rho^{-M}\) and \(\rho^M\), with \(\rho=(1+2s)/(1-s)\) and \(M\le1536D_0 k\) the number of private edges, including the probe. The pointwise bridge bound applies before summing all Boolean auxiliaries, and the isolated probe sum is constant. Thus, for example, whenever \(1536D_0\ln\rho\le gA_*^2/512\),
\[
               C_{\rm full}(\pi,Q)\ge\frac{1}{4R}\exp(gA_*^2k/16).
\]
Every fixed original \(a,J\) has an admissible fixed \(K\) beyond which this holds. The required spacer may be very long. [Bridge restoration and selector constants](interior-selector-marginal.md)

## Dependence at prefixes of the physical law

For either reference let \(H_0\) be its parent affinity with the actual physical law and \(H_j\) the conditional next-block affinity given all parents and the earlier output. Under the physical law, the square root of the joint reference/physical likelihood ratio divided by \(H_0\prod H_j\) has mean one by conditional normalization. A conditional physical pair determinant below half its reference lower bound \(D_*\) gives total variation at least \(D_*/4\). Indeed determinant differences are bounded by the entrywise sum of absolute differences for two probability tables. Such a prefix gives \(H_j\le e^{-D_*^2/32}\).

In the buffered regime use \(D_*=d_s\) at every block. Except on a set of physical probability at most twice the passive-majority mass, the joint physical/reference ratio is at most \(2e^{\epsilon_J k+D}\). Markov's inequality on the mean-one variable then makes the probability of at least \(k/2\) deficient prefixes exponentially small. In the long-spacer regime use \(D_*=A_*\) at odd blocks. The joint physical/reference ratio is everywhere at most \(e^{gA_*^2k/512}\), so the physical probability of fewer than \(gk/2\) odd blocks is still exponentially small. The same mean-one bound gives exponentially small probability of \(gk/4\) or more deficient odd prefixes. This proves the positive-density assertion for the actual parent-conditional writes. Supplying a different parent sampler cannot remove the joint moment lower bound.

The checker sums the literal gates for 64 distinct grouped-tail comparisons and 512 individual selector/packet configurations. It verifies 2,916 disjoint six-slot paths in four canonical square allocations, 14,336 conditional selector-edge odds and 32 exact pin and write covariance bounds. Eight four-gate-pair clamped ternary calculations have strictly positive determinants at the two tested spacers. [Exact controls](../experiments/parent_conditioned_xor_pairs.py)

    python3 -B experiments/parent_conditioned_xor_pairs.py
