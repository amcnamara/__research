# Random restrictions of the native Fourier cycle sum

For the positive signed-NAE filter, opening a random subset of the Fourier label packets makes every remaining cycle sum an exactly evaluable quadratic Gauss sum. The optimal one-sample vector importance distribution has relative mean-square error determined exactly by the uniform-word partition function. Even estimating **one scalar**, allowing an optimal importance law specific to that scalar, incurs exponential relative second moment on **every YES of the original guarded reduction at zero temperature**. A negative quadratic phase contributed by four of its existing prefix gadgets gives this stronger conclusion. Conversely, an explicit polynomial-size coherent sum of phase functions permits deterministic word recovery whenever its squared amplitudes put inverse-polynomial mass a constant distance below the native threshold. [Native Fourier labels](native-fourier-decoding.md) · [Square, prefix and synchronization gadgets](contextual-plane-relaxation.md#the-guard-and-the-classical-loss)

## Exact normalization after opening tests

Let \(e\) run over the \(N\) signed distinct-site NAE triples on \(n\) bits. Put \(f_e(x)=1\) for a failed test, \(V=\sum_e f_e\), and let \(s_e\in\mathbb F_2^2\) be the forbidden relative-bit assignment. The two relative bits are \((x_i+x_j,x_i+x_k)\), and \(Bu\) is the syndrome of the label packets \(u_e\in\mathbb F_2^2\). In the Fourier sum omit the common positive scalar per packet. For \(0\le\lambda<1\), write \(t=(1-\lambda)/(3+\lambda)\), \(|u|=|\{e:u_e\ne0\}|\) and \(q(u)=\sum_e\mathbf 1[u_e\ne0]\bmod 2\). The weighted sum at syndrome \(b\) is
\[
 W_b=\sum_{Bu=b}(-1)^{q(u)+s\cdot u}t^{|u|}.
\]
Open each packet independently with probability \(t\), obtaining \(S\). Define \(G_{b,S}\) by the same sum restricted to \(u_{S^c}=0\), with the weight \(t^{|u|}\) removed. Then \(W_b=\mathbb E G_{b,S}\). The restricted affine equations either are inconsistent or can be parametrized by elimination. Since \(\mathbf1[(a,b)\ne0]=a+b+ab\) over \(\mathbb F_2\), a quadratic Gauss sum evaluates the resulting scalar in polynomial bit time. [Elimination of quadratic phases](native-quadratic-masks.md)

The unnormalized Walsh transform of \(G_{\cdot,S}\) at \(x\) is \(2^{|S|}(-1)^{\sum_{e\in S} f_e(x)}\). For one open packet the transform is \(-2\) at its forbidden relative assignment and \(+2\) at the other three. Plancherel therefore gives the exact Euclidean norm \(\|G_{\cdot,S}\|_2=2^{|S|}\) for every mask, independently of cycles, literal signs and syndrome rank. Under a unitary Walsh transform the vector \(G_{\cdot,S}/2^{|S|}\) becomes the flat phase state \(2^{-n/2}(-1)^{\sum_{e\in S}f_e(x)}\).

For any expansion \(W=\sum_S w_S G_S\) with \(w_S\) the product Bernoulli-\(t\) weights, a standard single summand estimator takes \(w_S G_S/Q_S\) on sampling \(S\sim Q\). Cauchy–Schwarz bounds its second moment by \((\sum_S w_S\|G_S\|_2)^2\) from below, with equality for \(Q_S\propto w_S\|G_S\|_2\). Here that law opens packets independently with probability \(p=2t/(1+t)=(1-\lambda)/2\). After division by \((1+t)^N\), the optimal estimator returns one unit vector and its mean has word amplitudes \(2^{-n/2}\lambda^{V(x)}\), taking \(0^0=1\). Thus when \(P=\mathbb E_x\lambda^{2V(x)}>0\), the optimal relative squared error of the average of \(L\) independent single samples is exactly
\[
                       \frac{P^{-1}-1}{L}.
\]
With maximum site occurrence \(D\), greedily matching disjoint triples yields at least \(N/(3D)\) independent tests. Each fails with probability \(1/4\) for a uniform word. Dropping all other factors bounds \(P\le ((3+\lambda^2)/4)^{N/(3D)}\). This vector variance statement applies at every fixed \(\lambda<1\). The next argument concerns a scalar for which the optimizing proposal can be entirely different.

## Exponential scalar cancellation on the original guarded reduction

For a mask \(S\) put \(Y(S)=\mathbb E_x(-1)^{\sum_{e\in S}f_e(x)}\). This equals \(2^{-|S|}G_{0,S}\). With each mask bit independently present with probability \(p=(1-\lambda)/2\), its expectation is the scalar \(Z_\lambda=\mathbb E_x\lambda^{V(x)}\). Even the unrestricted optimal importance proposal for a single mask term has relative second moment
\[
            \left(\frac{\mathbb E_{p}|Y(S)|}{Z_\lambda}\right)^2
\]
when \(Z_\lambda>0\). The lower bound follows by scalar Cauchy–Schwarz and equality is attained formally by sampling in proportion to the original mask mass times \(|Y(S)|\), omitting its zeros. This formula gives the proposal its ideal normalizing constant for the purpose of a lower bound.

**Theorem.** On every YES of the specified source-first guarded square reduction with \(m\) old clauses and \(\lambda=0\), the ratio \(\mathbb E_{1/2}|Y(S)|/Z_0\) is at least \((1+2^{-15})^{6m}\).

At \(p=1/2\), averaging an unmodified mask bit replaces its phase by the pass indicator of its test. The dual inequality \(\mathbb E|Y|\ge \mathbb E[H(S)Y(S)]\) permits any real \(|H|\le1\). Use a product of signs on the \(6m\) square parity contexts. Each context contributes four guarded six-literal clauses, each converted to four ternary clauses in the specified ordering. A ternary clause with literals \(a,b,c\) gives the two NAE tests on \((a,b,s)\) and \((1+s,c,r)\). The final ternary of each guard has \(a=1+h_3, b=d_5, c=d_6\). Its private prefix bit \(h_3\) also occurs as the third literal of the preceding ternary, where it enters just the *second* NAE test. The final helper \(s\) occurs only in the two final tests.

In each context multiply by \(-1\) exactly when the eight final mask bits (both in each of the four final ternaries) are present and the four preceding second mask bits are absent. Otherwise use \(+1\). These twelve specified bits give event probability \(2^{-12}\), and all other mask bits in the context remain free. No synchronization mask is used in \(H\). Averaging synchronization first keeps exactly the words with a common reference \(r\), because both complementary synchronization tests pass precisely at equal endpoints. The graph is connected, so this applies throughout. This averaging enforces the same condition for the original scalar and its signed lower bound, even though a single mask imposes no such condition.

Condition on the common reference, all old variables and all square variables. Relative to \(r\) the two final tests have reference zero. For fixed relative literal bits \(b,c\) their signed product averaged over the independent fair \(a,s\) equals
\[
     \mathbb E_{a,s}(-1)^{f(a,b,s)+f(1+s,c,0)}
               =\tfrac12(-1)^{\mathbf1[b=c=0]} .
\]
When \(c=1\) the second test always passes, and the first contributes mean \(1/2\). When \(c=0\), summing over \(a\) gives zero for \(s=b\) and one for \(s\ne b\), while the second phase is negative precisely at \(s=1\). Changing the common reference simply complements all relative bits, including the two private ones. Across the four forbidden rows of a fixed ternary parity context, their projections on the last two coordinates traverse all four possibilities. For any fixed square bits exactly one of the four resulting literal pairs has \(b=c=0\) relative to \(r\). Thus these four independent signed averages multiply to \(-1/16\).

Let \(B\) be the conditional probability the entire context passes. Let \(A\) be the conditional probability that all tests outside its twelve specified positions pass. Then \(A\ge B\ge0\). On the specified event, averaging the other masks within the context supplies the indicator for \(A\). This indicator uses none of the four \(h_3,s\) pairs, since the only additional test involving \(h_3\) is among the four omitted positions. The contribution conditioned on that mask event is therefore \(-A/16\). Flipping its sign changes the entire conditional transfer from \(B\) to \(B+2^{-15}A\ge(1+2^{-15})B\). The conditioned private variables and masks are disjoint across contexts, including contexts sharing square sites now fixed. Multiplying these inequalities and averaging the fixed values gives the theorem. In particular the optimized relative second moment is at least \((1+2^{-15})^{12m}\) and the relative variance is this lower bound minus one. On NO at zero temperature the scalar vanishes, making a relative variance ratio undefined.

The result charges one independently importance-sampled mask **after** exact summation of the affine cycle fiber. It leaves open deterministic combinations of masks, conditional summation within larger packets, and other estimator classes. The native vector bound above already covers positive fixed temperatures.

## A cold interval on the native compiler

Take its allowed synchronization strength \(J\) with strict margin \(Jh>1\), where \(h\) is the reference graph's certified edge expansion and \(\Delta\) bounds its degree. On this choice of the original compiler the scalar relative second moment is exponential on **every output** at every sufficiently small fixed \(0<\lambda<1\). Perfect satisfiability is only needed to define relative error at zero temperature.

Use the same context events, now each of probability \(w=p^8(1-p)^4\). Multiply by \(1-2\eta\) on each event instead of by \(-1\), with \(0<\eta\le1\) chosen below. Fix the old sites, square sites and arbitrary reference bits. Write \(B_c\) for the private mean of \(\lambda^{V_c}\) in context \(c\), and \(A_c\) for its mean after deleting the twelve specified tests. Always \(1\le A_c/B_c\le\lambda^{-12}\). The masked event integrates to \(-\sigma_c A_c/16\), where \(\sigma_c\in\{-1,1\}\) is determined by the four final references and the fixed square. Indeed each final pair still integrates to one half times a sign, now negative precisely when both last literals equal *its own* reference. More precisely, let \(i_0\) be the row whose two last literals are both zero on the fixed square and \(i_1\) the row whose two last literals are both one. They are distinct and the other two rows have unequal literals. Thus \(\sigma_c=(-1)^{r_{i_0}+r_{i_1}}\). In particular it is positive whenever the four references coincide. Thus the modified context contributes \(B_c+d\sigma_c A_c\), with \(d=\eta w/8\).

Let \(\nu\) be the Gibbs law on the fixed variables with all the original tests, summing out private variables. Replacing one factor \(B_c\) by \(A_c\) yields the Gibbs law \(\nu_{-c}\) with just those twelve tests deleted, and partition function \(Z_{-c}\ge Z_\lambda\). We have
\[
 \mathbb E_\nu[\sigma_c A_c/B_c]
    = (Z_{-c}/Z_\lambda)\,\mathbb E_{\nu_{-c}}\sigma_c .
\]
Under the deleted-test law, any particular reference belongs to the minority of the entire reference graph with probability at most \(\sum_{k\ge1}(\Delta^2\lambda^{Jh-1})^k\), breaking a tie by a fixed rule. To prove it, lift to the full word Gibbs law and take the connected component \(U\) of minority references containing the site. For fixed \(U\) of size \(k\), flipping exactly these references is injective. Every boundary edge was disagreeing and the flip removes exactly \(J\) failures per boundary edge for every value of its synchronization helpers. Each reference occurs in at most one non-synchronization test, so the flip adds at most \(k\) other failures even after the deletions. Since \(k\) is at most half the vertex count, the net decrease is at least \((Jh-1)k\). There are at most \(\Delta^{2k}\) candidate connected sets, as each has a rooted spanning-tree traversal of at most \(2(k-1)\) edge steps (one can use exactly \(2(k-1)\)). This bounds their total probability by the stated series.

Take \(\Delta^2\lambda^{Jh-1}\le1/17\). The quartet is unanimously in the majority except with probability at most \(4/16\), hence \(\mathbb E_{\nu_{-c}}\sigma_c\ge1/2\). Choose \(d=\min(w/8,\lambda^{24}/4)>0\). The product of modified conditional transfers divided by the original partition function has expectation ratio
\[
 \frac{\mathbb E[H Y]}{Z_\lambda}
 =\mathbb E_\nu\prod_c (1+d\sigma_c A_c/B_c)
 \ \ge\ \exp\!\left(\sum_c\mathbb E_\nu\log(1+d\sigma_c A_c/B_c)\right).
\]
Each factor is positive, and \(\log(1+u)\ge u-u^2\) for \(|u|\le1/2\). Each expected logarithm is therefore at least \(d/2-d^2\lambda^{-24}\ge d/4\). This proves \(\mathbb E_p|Y|/Z_\lambda\ge\exp(6md/4)\) for these fixed temperatures. The argument does not require independent reference quartets, a lower bound on the satisfying fraction, or uniform sampling of rare satisfying words. At any other fixed temperature, the same argument applies if the average over contexts of \((Z_{-c}/Z_\lambda)\mathbb E_{\nu_{-c}}(-1)^{r_{i_0}+r_{i_1}}\) has a positive constant lower bound, by choosing the dilution small relative to this bound. This is a specific reference-correlation test after local deletions. Its behavior at warmer fixed temperatures on the unpadded image remains open.

## All temperatures with a specified reference placement

The square compiler assigns the distinct real clause references to vertices of its synchronization expander. There is a polynomial-time choice of this placement, using exactly the same tests and strengths, for which the optimal single-mask scalar relative second moment is exponential on every output at **every fixed** \(0<\lambda<1\). The zero-temperature YES theorem already holds for any placement. This construction does not require strict margin \(Jh>1\).

In the connected reference graph on \(k\ge96m\) vertices, greedily remove disjoint connected sets of exactly four vertices until none remain. Every remaining component has at most three vertices and is adjacent to a removed vertex. With maximum degree \(\Delta\), removing \(s\) sets therefore accounts for \(k\le(4+12\Delta)s\) vertices (for \(k\ge4\)). Assign four final-ternary references of one square context to each of \(s'=\min(s,6m)=\Omega(m)\) such sets. Place the other real references on distinct remaining slots. Choose a spanning tree with three edges on each selected four-set. Along each of these three edges, reserve one existing copy of the complementary synchronization pair.

In each selected context, flip the mask sign on the previous twelve-bit event **only if exactly one synchronization mask in each reserved pair is present**. Include these three pairs with their context when summing over its private bits. The extended event probability is \(v=p^8(1-p)^4[2p(1-p)]^3\). For unequal endpoints the single selected synchronization test fails on exactly half the values of its private helper, so its signed average is zero. With equal endpoints its signed average is one. Thus the three helper averages give exactly the indicator \(I_c\) that all four final references coincide. Conditioned on the boundary variables, let \(B_c\) be the ordinary positive context transfer including its reserved tree tests, and \(A_c\) the transfer with the twelve special positions and the six tree tests deleted. The signed transfer after flipping is \(B_c+(v/8)I_c A_c\). These selected trees share no helpers and all their references are conditioned on. Since \(A_c\ge B_c\), Jensen's inequality lower bounds the scalar ratio by
\[
    \mathbb E_\nu (1+v/8)^{\sum_c I_c}
                 \ \ge\ (1+v/8)^{\sum_c\Pr_\nu(I_c=1)} .
\]
At any fixed positive temperature, even conditioned on **every other word bit**, setting the four references to zero has probability at least \(\lambda^{4(1+J\Delta)}/16\). Flipping them changes at most four non-synchronization test outcomes and at most \(4\Delta\) incident edge costs of size \(J\), regardless of their helpers. The original Gibbs measure has full support. This gives a strictly positive fixed exponent per selected context. It also gives the same bound for any previously specified placement and any collection of disjoint connected quartets already present there. At \(p=1/2\) the eight synchronization endpoint/helper possibilities and both possible singleton mask choices verify the forced-equality identity directly.

## A finite-temperature scalar control

A connected attachment extends the scalar conclusion to every fixed \(0\le\lambda<1\) on one specified gap-preserving image. For each of the \(M\) old signed NAE tests pick its first site as anchor and attach two fresh sites. Put three signed NAE tests on the anchor and the pair, forbidding three different relative patterns. Each old word extends perfectly at all attachments. The absolute minimum loss is preserved and the NO fraction changes from \(g\) to \(g/4\). Bounded occurrence and connectivity of the old instance are preserved, where connectivity means incidence-graph connectivity.

Conditioned on the anchor spin, the fresh relative pattern is uniform on four points. If exactly \(k\) of the three new mask bits are present, their private spin average is \(1-k/2\), independently of the anchor. Thus \(Y\) factors as its value on the old core times one such scalar per attachment, on every mask. For one attachment, under the Bernoulli-\(p\) law the signed mean is \(a=1-3p/2\), and its absolute mean is \(a+p^3\) since only \(k=3\) is negative. On every YES the optimal scalar relative second moment is at least
\[
                    (1+p^3/a)^{2M}.
\]
Exact conditional summation of all masks of each attachment instead gives the known positive factor \(a^M\) and reduces the target to the old scalar. This exhibits why an independent single-mask variance bound does not extend to algorithms that group terms.

## Exact inference for sparse coherent sums

Suppose a constructor prints \(K\) quadratic binary phases \(q_j(x)\) and rational complex coefficients \(c_j\), all of polynomial bit length. For \(F(x)=\sum_j c_j(-1)^{q_j(x)}\) with positive norm, use the word law proportional to \(|F(x)|^2\). For any affine evidence \(E\) its unnormalized mass is
\[
       \sum_{j,k}c_j\overline{c_k}
                 \sum_{x\in E}(-1)^{q_j(x)+q_k(x)}.
\]
All \(K^2\) inner terms are exact quadratic Gauss sums. Common denominators of bit length polynomial in the input and \(K\) suffice, including for cancellation on very rare positive evidence. In particular, pinning a prefix and any extra test coordinates gives exact conditional means. Repeatedly choosing a supported next bit with minimum conditional mean loss returns a concrete word below threshold whenever the initial mean is below it. More generally polynomial \(K\) gives exact prefix-evidence marginals on any logarithmically many bits in polynomial bit time. By the native verifier walk theorem, inverse-polynomial probability of beating the budget by constant slack on every YES then suffices for deterministic word recovery and **P = NP** under a uniform deterministic polynomial-time constructor. The walk uses the same strict native threshold. The malformed or zero-norm case can reject and the final word is checked. [Word recovery from the bounded-degree walk](verifier-walk-marginals.md#recovering-a-word-on-the-same-native-instance)

For any word event \(A\), this phase sum puts mass at most \(\Pr_{\rm unif}(A)(\sum_j|c_j|)^2/\mathbb E_x|F(x)|^2\) on it. Bounded differences gives exponentially small uniform density for below-budget words of any constant-gap bounded-occurrence NAE instance with threshold fraction strictly below \(1/4\). Thus a successful coherent sum must have an exponentially large ratio of coefficient one-norm to root-mean-square amplitude. The exact pair evaluation still works under such cancellation. Constructing the phases and coefficients with the required word law on every YES remains open. [Uniform-word tail](native-fourier-decoding.md#end-to-end-success-for-the-positive-real-filter) · [Exact finite checks](../experiments/cycle_gauss_contraction.py)
