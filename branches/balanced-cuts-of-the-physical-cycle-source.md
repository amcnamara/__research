# Extensive correlations across balanced cuts of the physical cycle source

Fix a balance fraction \(0<\delta<1/2\). Use the zero-sign equality cycle on \(n\) source bits with its square Margulis selector graph on \(N=\lceil\sqrt{3n}\rceil^2\) vertices. Its two implication slots per edge, the allocation of variable and clause selectors, and the physical ordering may all be arbitrary legal choices. Fix the compiler's body repetition and positive selector equality multiplicity \(J\). There exists a sufficiently long **constant** spacer length \(K_0\), depending on these fixed parameters and \(\delta\), such that for every \(K\ge K_0\) the physical source marginal \(\pi_X\) has the following property, uniformly over these layouts. For every partition \(L,R,S\) of the source sites with \(|L|,|R|\ge\delta n\), and every law \(Q\) under which \(X_L\) and \(X_R\) are independent given \(X_S\),
\[
 H(\pi_X,Q)=\sum_x\sqrt{\pi_X(x)Q(x)}\le e^{-c n},
 \qquad I_{\pi_X}(X_L:X_R\mid X_S)\ge 2c n
\]
for a constant \(c>0\) and sufficiently large \(n\). The same assertions hold for the isolated Boolean model with all selector configurations included. In particular, a source proposal proportional to \(t^{\#\mathrm{walls}}v^{\#\mathrm{ones}}\) has exponential full second moment for every field \(v>0\), even with an exact physical conditional for the other variables. This settles the proposed field test at sufficiently long fixed spacers. The proof does not give this field obstruction at every shorter compiler-permitted spacer. [Candidate field and original wall-location test](wall-locations-in-the-fixed-physical-cycle.md)

## Source bits which interact attractively with the selectors

In the isolated model integrate the private clause gates and rewards, retaining every selector. Up to constants its joint weight on \(x,\tau\) is
\[
 \lambda^{J|\partial\tau|}
 \prod_i (1+\lambda^{1-\tau_i})
 \prod_v\lambda^{(1-\tau_{p(v)})x_v}
 \prod_{e:\, x_u\ne x_v}t^{\tau_{g(e,x)}},
 \qquad t=\frac{2\lambda}{1+\lambda^2}.
\]
Here \(p(v)\) is the distinct pin selector for \(v\), and \(g(e,x)\) is the selector of the equality implication violated at this oriented wall. A satisfied implication's factor is independent of its selector; the violated one contributes the wall odds if active. This expression permits any slot order. [Local gate factors](sampler-counterexamples.md#a-connected-source-with-two-concentrated-phases)

For a source site whose two neighbors both equal one, its change from zero to one removes two walls. Its conditional weight ratio given all selectors is
\[
                \lambda^{1-\tau_{p(v)}}t^{-\tau_{g_1}-\tau_{g_2}}.
\]
The two gate selector indices here are fixed by the neighboring ones and by the printed layout. Thus each surviving free source site of this kind has *positive* pair couplings to its pin and its two gate selectors. If these sites are mutually at distance at least three on the cycle and every other source site is pinned, their joint model with all selectors is pairwise ferromagnetic with external fields. Every edge odds ratio (the product of the equal cell weights divided by the product of the unequal ones) is at least
\[
                  a_*=\min\{\lambda^{-2J},\lambda^{-1},t^{-1}\}>1 .
\]
Because degrees, local weights, and fields are bounded at fixed parameters, every single-site value has conditional probability at least a uniform \(\epsilon>0\), even after pinning arbitrary other sites. Explicitly one may take the smaller of \(1/(1+\lambda^{-1}t^{-2})\) for source sites and \(1/(1+2\lambda^{-J\Delta-1}t^{-1})\) for selector sites, with \(\Delta=8\). These bounds follow directly by comparing the two weights with everything else fixed and then averaging. The source-site bound holds for arbitrary source neighbors even before selecting any centers.

Here is a uniform lower covariance for a pair of the free centers if their pin selectors are within graph distance \(d\). In the graph on all selectors and these two endpoints, take a shortest path between the endpoints. It has length at most \(d+2\) and has no chord. Freeze all off-path sites, including any other centers for this calculation. On the resulting chain a transition from bit zero or one at the preceding site has next-site one probabilities \(p_0,p_1\). Summing the suffix changes only a unary factor. Thus \(p_1-p_0=(a_e-1)p_0(1-p_1)\ge(a_*-1)\epsilon^2\), where \(a_e\) is the pair odds ratio. Iterating affine conditional expectations on the binary chain gives endpoint covariance equal to the initial variance times the product of the transition differences. A uniform lower bound is
\[
           \gamma=\epsilon(1-\epsilon)
                    \big[\min\{1,(a_*-1)\epsilon^2\}\big]^{d+2}>0 .
\]
Removing the temporary off-path pinning preserves this lower bound. Indeed total covariance adds the covariance of the two conditional endpoint means, which are increasing functions of the off-path configuration. This monotonicity follows, for example, by ordered single-site heat-bath coupling under ordered boundary conditions. The ferromagnetic law and its marginals positively associate increasing functions by the FKG inequality. The same reasoning holds after previously observed free centers have been pinned, since the selector path remains available. [Fortuin, Kasteleyn and Ginibre, 1971](https://doi.org/10.1007/BF01651330)

## A constant density of pairs across any balanced cut

Fix a proposed partition \(L,R,S\). First select \(k=\lfloor\delta n/20\rfloor\) source centers from \(L\) and \(k\) from \(R\) with all centers mutually at cycle distance at least three. Greedy selection works: every chosen center excludes at most five positions, so even the second side still has enough available sites. The two sets of pin selectors each have positive density in the selector expander, since \(N=O(n)\) and the pins are distinct. There is a matching of at least \(\lfloor k/2\rfloor\) cross pairs with their pin distances at most a fixed \(d=d(\delta)\). While at least half of each pin set remains, a fixed number of neighborhood expansions brings each remaining set above \(N/2\); their expanded sets then intersect. Edge expansion \(h>0\) and maximum degree \(\Delta\) give growth by at least \(1+h/\Delta\) until half size. Pair two resulting sites and delete those endpoints. Paths for different pairs can overlap because the selectors are never observed in the comparison.

Retain just the matched centers. Reveal all other source variables. A pair is eligible when all four source neighbors of its two endpoints are one. These sets of four sites are disjoint across the matching. The source finite-energy bound gives probability at least \(\epsilon^4\) for each such prescription under any preceding reveals of the other pairs' neighbors. Consequently except on an event of isolated probability \(e^{-\Omega(n)}\) there are at least a fixed positive fraction of \(n\) eligible pairs, by binomial domination. Pin both centers of all ineligible pairs. This full record leaves precisely the eligible center bits unobserved; eligibility depends only on already revealed neighbors.

Now expose the remaining pairs in order. Under the isolated target, each conditional two-bit table has covariance at least \(\gamma\), even after summing all future pairs. Under \(Q\), it is a product table: the record fixes \(S\), and fixing extra sites on the two sides preserves their conditional independence. Histories of zero proposal probability contribute zero affinity. A table of covariance \(\gamma\) has total variation at least \(\gamma/3\) from any product, by comparing its \(11\)-probability and its two one-site expectations. The conditional affinity is at most \(\sqrt{1-(\gamma/3)^2}\). Sum the joint affinity backwards over the eligible pairs, bound the bad-record contribution by the square root of its target mass, and the good-record affinity by the product of the uniform pair bounds. Hence \(H(P_X,Q)\le e^{-c_0 n}\) for the isolated source marginal \(P_X\), uniformly over the cut and the proposal.

## Transfer, mixtures, and the calibrated field

Relative to the isolated joint law, integrating the physical ring multiplies each weight by a factor between \(b_-^M\) and \(b_+^M\), after a common normalization. In particular \(\pi_X(x)\le\rho^M P_X(x)\) with \(\rho=b_+/b_-\). At fixed body and coupling strengths \(M\le D_0N=O(n)\), independently of spacer length. Choose a fixed \(K_0\) so \((M/2)\log\rho\le c_0 n/2\) for all sufficiently large \(n\) and \(K\ge K_0\). This leaves \(H(\pi_X,Q)\le e^{-c_0 n/2}\). All cuts and layouts use the same \(K_0\). The conditional mutual information statement follows by taking \(Q=\pi_S\pi_{L\mid S}\pi_{R\mid S}\) and using \({\rm KL}(\pi_X\|Q)\ge-2\log H(\pi_X,Q)\). [Uniform bridge comparison](interior-selector-marginal.md#is-bridge-controlled-edges-on-a-single-positive-ring)

A mixture of \(r\) conditional products, each with its own balanced partition, has affinity at most \(\sqrt r\,e^{-c n}\) by square-root subadditivity. Even when its mixing weights for a given cut depend on the exposed separator value, absorb each weight into that component's separator marginal and then normalize. It follows by \(C\ge H^{-2}\) and by projection to the source that every physical completion has
\[
                               C_{\rm full}\ge e^{2cn}/r .
\]
Arbitrary inhomogeneous nearest-neighbor fields on the source cycle have a balanced separator of two sites. Range \(o(n)\) Gibbs factors on cyclic intervals have a balanced separator of two buffers of total size \(o(n)\); two roughly equal remaining arcs work. These applications use a factorization of the actual source density. A finite-radius generator using shared or overlapping randomness need not have this conditional independence.

There is also a consequence for laws depending only on the wall count and number of ones. Cut the cycle into two arcs, retaining the two separating sites in \(S\). Conditional on their values, both statistics are sums of the two arc contributions and known boundary constants. Conditioning further on the left arc's two contributions uses at most \((n+1)^2\) possibilities. Under any law whose atom is a function of the two totals, the two arcs now factor, including when the function has zeros. Hence even using the *true joint histogram* of those statistics, uniformly inside each fiber, incurs exponential cost. For any fixed block length \(b\), the same argument applies to arbitrary histograms of all cyclic length-\(b\) source words: use two separating buffers of length \(b\) and at most \((n+1)^{2^b}\) possible count vectors on one arc. The field which passes the earlier single-wall test belongs to the two-statistic family for every value of its parameters.

## Separators in a representation with hidden variables

Suppose a proposal is the visible marginal of a finite graphical model with nonnegative factors. In the primal graph each factor scope is a clique. Delete a separator bag \(B\) whose remaining components can be grouped into two sides, each containing at least \(\delta n\) source sites. Take \(S\) to be the visible sites of the bag, and let
\[
             A_B=\prod_{u\in B\ {\rm hidden}}|\mathcal A_u|
\]
be the number of possible hidden bag assignments. Conditional on the entire bag, the two sides factor, including after summing away their own hidden sites. For each hidden bag assignment of positive probability its conditional visible law is therefore a product across the cut given \(S\). Mixing over that assignment costs at most \(A_B\) terms. This also allows the distribution of the hidden bag given \(S\) to vary with its visible value. The theorem gives \(H(\pi_X,Q)\le\sqrt{A_B}\,e^{-cn}\), and every physical completion has \(C_{\rm full}\ge e^{2cn}/A_B\). The balance concerns the number of **visible** source sites. Hidden-only components may be put on either side.

For example, take a tree decomposition of width \(w\) with \(w+1\le n/4\), regardless of the number of hidden vertices. Assign each source site a unit weight at any one bag containing it. A weighted centroid bag leaves at most \(n/2\) assigned weight in each branch of the decomposition tree. Each graph component outside that bag belongs to one branch, by connectedness of the bags of a vertex and the edge-cover property. The remaining components consequently have at most \(n/2\) visible sites apiece and at least \(3n/4\) in total. If one contains at least \(n/4\), put it on the first side. Otherwise accumulate components until reaching \(n/4\), with total less than \(n/2\). Either choice leaves at least \(n/4\) on the other side. Use the theorem with \(\delta=1/4\). If all hidden alphabets have size at most \(a\), the second moment is at least \(e^{2cn}/a^{w+1}\). This excludes sublinear treewidth at fixed alphabet and polynomial second moment. For nonuniform alphabets the same argument charges \(\log A_B\) on the actual balancing bag.

## Nonnegative decomposable circuits

Let a circuit on the visible and any finite hidden variables have nonnegative unary or constant leaves, nonnegative weighted sums on identical scopes, and binary products on disjoint scopes. Assume its root covers all visible sites and its normalized function is the proposal law. Sum over hidden variables at the leaves. Smoothness permits the sum to pass through each sum gate, and disjoint scopes permit it to pass separately through the two factors of a product gate.

A circuit with \(s\) gates now yields a mixture of at most \(s\) balanced products. Start from the root, expand all children of a sum and follow the child with more visible variables at a product, retaining its sibling as a factor on the complementary sites. Use any fixed tie rule. Stop the first time the followed gate has at most \(2n/3\) visible sites. Its last decrease was from a product of scope larger than \(2n/3\), so the stopped scope contains more than \(n/3\) sites. Every occurrence stopping at gate \(g\) contributes its function times a nonnegative function on its complement. Grouping all such occurrences at \(g\) still gives just one product, even when the DAG shares gates. Normalize each nonzero product and use its total mass as its mixture weight. Thus \(H(\pi_X,Q)\le\sqrt{s}\,e^{-cn}\) and \(C_{\rm full}\ge e^{2cn}/s\), with \(\delta=1/3\). The constants and the required spacer length correspond to that balance. The circuit may be chosen from the whole printed layout. Products of larger fan-in can first be binarized, charging the resulting gate count. [Prior balanced-gate decomposition on source coordinates](sampler-counterexamples.md)

## Repairs chosen after seeing the sampled word

Let \(Q\) be a mixture of \(r\) conditional products as in the theorem. After drawing \(x\), use an arbitrary randomized rule \(T(y\mid x)\) to change at most \(k\) source bits. The decision may depend on the entire word and on further information from the proposal, since this information can be integrated into the conditional kernel. Put \(V_k=\sum_{j=0}^k {n\choose j}\). Pointwise \(QT(y)\le\sum_{|e|\le k}Q(y\oplus e)\). Each fixed translation of \(Q\) preserves its mixture representation with the same cuts, including translations of separator bits. Square-root subadditivity yields \(H(\pi_X,QT)\le V_k\sqrt r\,e^{-cn}\).

A second bound uses the isolated weight ratio \(D=\lambda^{-1}t^{-2}\). For any fixed selectors, flipping one source bit changes its pin weight by a factor at most \(\lambda^{-1}\) in either direction and changes at most two wall weights, each by a factor at most \(t^{-1}\). Summing over selectors gives \(P_X(y)/P_X(x)\le D^k\) inside a radius-\(k\) ball. Hence
\[
 \begin{split}
 H(P_X,QT)
 &\le \sum_x\sqrt{P_X(x)Q(x)}
      \sum_{y:\,d(x,y)\le k}\sqrt{T(y\mid x)}\sqrt{P_X(y)/P_X(x)}\\
 &\le \sqrt{V_k D^k}\ H(P_X,Q).
 \end{split}
\]
The second step is Cauchy–Schwarz on the at most \(V_k\) outputs. Transfer the isolated affinity by the same \(\rho^{M/2}\) comparison as before. With the common weakened exponent \(c\) of the physical theorem this gives
\[
 H(\pi_X,QT)\le\sqrt r\,e^{-cn}\min\{V_k,\sqrt{V_kD^k}\},\qquad
 C_{\rm full}\ge \frac{e^{2cn}}{r\min\{V_k^2,V_kD^k\}} .
\]
In particular every \(k=o(n)\) and \(r=e^{o(n)}\) retain exponential cost. A sufficiently small fixed positive edit fraction also works, using \(V_k\le\exp[n h(k/n)]\) for \(k/n\le1/2\), with \(h\) the binary entropy in nats. When the edit budget can be exceeded with probability \(\theta\), the good subkernel obeys the same affinity bound and the rest contributes at most \(\sqrt\theta\). A bound on the mean edit count alone permits an exact target draw with probability \(1/n\). Such a rule uses at most one edit in expectation yet has \(C_{\rm full}\le n\) when the remaining physical variables are completed exactly.

The finite covariance control sums the isolated native model on eight source spins and 25 Margulis selectors under four layouts. In all twelve tested pair tables the covariance is strictly positive, including after summing a third eligible spin. It also checks the selector-path determinant for all 256 exterior words of a four-site chain. The asymptotic separator and repair bounds above follow from the uniform affinity proof. [Exact covariance and conditional-product checks](../experiments/selector_correlations_between_separated_cycle_spins.py)
