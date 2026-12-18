# Connected SAT counterexamples for clause-dependent spin samplers

[All notes](README.md) · [Full source](../../branches/sampler-counterexamples.md) · [Part 1](sampler-counterexamples-1.md) · [Part 2](sampler-counterexamples-2.md) · **Part 3** · [Part 4](sampler-counterexamples-4.md)

[Source line 1847](../../branches/sampler-counterexamples.md#L1847)

At original physical strengths, every fixed list of at most $`2^{n/9}`$ arbitrary-size flip masks admits a balanced signed equality expander on which any raw-invariant schedule from zero has passing probability at most $`T2^{-n}`$. The hard signing can be constructed deterministically for a listed menu. Even a signing-independent transition graph allowing different moves at every word has a bound of $`T2^{-2n/3}`$ for polynomial outdegree. A single sign-derived spanning-tree gauge still supplies an effective nonlocal move. [Proof and observable bounds](../../branches/unsigned-move-menus-on-a-hidden-gauge.md) · [Exact controls](../../experiments/unsigned_raw_move_menus.py)

[Source line 1855](../../branches/sampler-counterexamples.md#L1855)

From an exact passive-majority sample, stationary jumps of radius $7n/16$ hit a passing word by time $T$ with probability at most $`(T+1)2^{-n}`$. A sign-derived half-size move passes with probability approaching one. Its fixed orbit still has full $`C\ge2^{703n/16-3}`$, and any prescribed sequence obeys $`C\ge\exp(3\lambda n/512)/(9\prod_t L_t)`$ for maximum incoming column sums $`L_t`$. [Sector comparison](../../branches/escape-from-the-exact-passive-sector.md) · [Exact checks](../../experiments/escape_from_a_physical_passive_sector.py)

At the original physical couplings, any prescribed sequence preserving the raw marginal and changing at most $7n/16$ bits per update from zero has passing probability at most $`T2^{-n}`$ by time $T$. The full moment of any completion is at least $`2^{n-2}/T`$. A tree recovers the balanced gauge, and at the fixed clamped-sampling strengths one exact two-word heat bath of radius $n/2$ succeeds with probability $`1-2^{-\Omega(n)}`$. A fixed-strength choice can exclude any specified fraction strictly below $1/2$. [Proof and executable orbit update](../../branches/passive-escape-on-a-signed-expander.md) · [Exact controls](../../experiments/signed_expander_passive_escape.py)

[Source line 1861](../../branches/sampler-counterexamples.md#L1861)

At fixed isolated output error rate $`0\lt p<1/2`$, center-side bridges give a sufficient edit density at most $`\min\{3(1/2-p),\rho-(\sqrt2-1)p/(1-p)\}`$. Polynomial mixtures below the noisy matched-pair and cleanup lower bounds have exponential moment. A one-component count editor works on every error type and at $k=64,p=1/3$ has cap 33 and $C=6.93403905$. [Thermal proof](../../branches/noisy-center-side-edits-on-the-xor-star-chain.md) · [Exact control](../../experiments/noisy_center_side_star_edits.py)

With the internal bridge outputs on their centers' side, the leading clean edit density $`\rho`$ is between $`2(\sqrt2-1)+1/512`$ and $`1-3(3-2\sqrt2)/16`$. An $m$-star transport bounds it to width $1/(2m)$. Any fixed smaller density costs exponentially, and a polynomial menu costs $O(k)$ at $`\lceil\rho k+1/2\rceil`$. At $`r\le3k/4`$ the original full physical moment is at least $`\exp(k/2^{33})/(16R)`$ for $`k\ge64`$. Eight components suffice for a rational clean sampler at $31k/32+O(1)$ edits. [Center-side proof](../../branches/center-side-bridges-on-the-xor-star-chain.md) · [Printed-word checks](../../experiments/center_side_star_repairs.py) For $`k\ge2^{14}`$ the physical bound reaches $`r\le[2(\sqrt2-1)+1/1024]k`$, with exponent $`k/2^{82}`$. [Adjacent-pair proof](../../branches/adjacent-xor-transport-gap.md)

On $k$ three-leaf stars put the leaf outputs and the internal bridge outputs on each half's leaf side. A polynomial mixture of independent-across-cut draws followed by at most $r$ actual vertex or output edits has polynomial clean cost exactly when $`(k/2-r)_+=O(\sqrt{k\log k})`$. At $`r=\lfloor k/2\rfloor`$ at most eight components sample the full clean source exactly. Output-only correction on this placement needs asymptotically $2k$ edits. For $`r\le k/3`$ every polynomial mixture also has exponential full physical cost. [Proof and both bridge placements](../../branches/source-edits-on-a-chain-of-xor-stars.md) · [Enumeration](../../experiments/source_edits_on_xor_stars.py)

[Source line 1869](../../branches/sampler-counterexamples.md#L1869)

At original fixed strengths a polynomial mixture with zero visible block and unit visible activities has joint $`C,D=1+O(n^{-2})`$ at every hidden cut-rank deficit $`g\le c_\epsilon n`$, including $`\lceil n/\sqrt{\log n}\rceil`$ asymptotically. Here $n=24k$ and $`c_\epsilon=(\epsilon/(1-\epsilon))^2/65536`$ at the physical conditional floor. A binary check matrix with overlapping rows absorbs flagged zero sites. Logarithmic sections give a polynomial density calculation. The true exterior law is the sampling assumption at arbitrary original strengths. [Proof](../../branches/overlapping-dependencies-for-thermal-xor-outputs.md) · [Exact switch-minor checks](../../experiments/overlapping_thermal_rank_dependencies.py)

[Source line 1873](../../branches/sampler-counterexamples.md#L1873)

At the original fixed strengths, the full physical 24-copy XOR path has a polynomial mixture of terminal marginals with visible/hidden rank $`24k-\lceil\sqrt{k}\rceil`$ and joint importance moment $1+o(1)$. Conditional on all remaining spins and Boolean bits, each output is independent and both of its values have probability bounded below. Hidden incidence trees recover a uniform subset by deleting one vertex. A polynomial family of translations makes the resulting mixture dominate every full physical atom within $1+o(1)$. The unknown cost at arbitrary original parameters is sampling the exterior. [Proof](../../branches/forests-for-thermal-xor-outputs.md) · [Exact controls](../../experiments/thermal_xor_forest_proposal.py)

[Source line 1877](../../branches/sampler-counterexamples.md#L1877)

On the signed equality cycle with $n$ edges and fixed defect probability $p$, the bounded and polynomial minimax moment thresholds for $k$ unread signs remain $`(k-2pn)_+=O(\sqrt n)`$ and $`O(\sqrt{n\log n})`$. For exact sampling one sign may always remain unread. With $u=1-2p$, the exact minimum worst-signing mean number of reads is $`n(u-u^{2n-1})/(1-u^{2n})`$. The optimal sampler copies every queried sign and has the same read cost on every signing. Two unread signs on every draw are impossible. [Parity comparison](../../branches/thermal-queries-on-a-signed-equality-cycle.md) · [Optimal variable stopping and rational LPs](../../branches/exact-mean-reads-on-a-hidden-signed-cycle.md)

[Source line 1881](../../branches/sampler-counterexamples.md#L1881)

On three length-$`L`$ equality paths joining the same endpoints, some signing forces an exact active sampler to read every edge with probability at least $`2u^{3L}/(1+3u^{2L})`$, where $u=1-2p$. The optimal expected-read excess above the edgewise stopping bound has exponential rate $`3\log u`$ per unit path length. At six edges and $p=1/4$ the mean error parity $-1/38$ gives a rational certificate raising the bound from $279/95$ to $284/95$. A positive residual sampler attains the matching exponential rate in $L$. At $L=2,p=1/4$, an optimal rational decision tree uses $859/285$ expected reads in the worst case and $571/190$ under fair signs. These costs add over bridge-connected copies, with an additional $1/2$ per bridge. [Growing-length theorem](../../branches/exact-sign-reads-on-a-theta-graph.md) · [Finite optimum and direct sum](../../branches/optimal-sign-reads-on-six-edge-theta-chains.md)

[Source line 1885](../../branches/sampler-counterexamples.md#L1885)

For two public edge error probabilities $`p_i`$ on positive fractions $`n_i/n`$ of a signed path, the optimal bounded and polynomial unread budgets are centered at $`2\sum_i n_ip_i`$. For sublinear excess $`\delta`$ the whole active-word minimax log moment is $`\delta^2/(4\sum_i n_ip_i^2)+O(1+\delta^3/n^2)`$. A fixed within-class allocation attains this rate, while an independent uniform mask moves the center down to $`2n\min_i p_i`$. On two edges randomizing which sign to query strictly improves the finite optimum over fixed splits. [Proof and query model](../../branches/sign-queries-at-two-thermal-rates.md) · [Exact controls](../../experiments/unequal_signed_path_queries.py)

[Source line 1889](../../branches/sampler-counterexamples.md#L1889)

For every fixed legal layout and hidden signing on the $n$-edge path, the physical source error count lies in $`[7pn/8,9pn/8]`$ except with probability $`8e^{-pn/1000}+2e^{-N/2}`$, where $`p=2\lambda/(1+\lambda)^2`$. Counting connected minority selectors gives an $O(Nu^2)$ normalization penalty at the inflated body activity $u$. If a generator leaves $`k>0`$ signs unread before emitting the source, some signing gives $`C\ge(9/16)\exp((k-9pn/4)_+^2/(2k))`$ for large $n$, even with exact physical completion. A parameter-specific binomial divergence bound sharpens the unread fraction. [Proof and exact controls](../../branches/sign-queries-on-the-fixed-physical-path.md)

[Source line 1893](../../branches/sampler-counterexamples.md#L1893)

For the homogeneous active signed path with edge error probability $p$, $n$ edges and a hard budget leaving $k$ signs unread, the optimal worst-signing maximum likelihood ratio lies between $`L=\max(1,2^k(1-p)^n)`$ and $2048L$. This holds even for $p$ varying with $n$. A uniform query subset, two endpoint shifts and a target-binomial shift clipped to the queried-error count range give exact polynomial-time probabilities on all layers. For one unread sign the exact optimum is $1+(1-2p)^n$. The full physical all-correct test rules out $`k\ge1.46pn`$ at original strengths, while the scorable construction achieves $`\lceil pn\rceil`$ at its specified fixed strengths. [Full layer proof and LP controls](../../branches/pointwise-sign-reads-on-the-thermal-path.md)

[Source line 1897](../../branches/sampler-counterexamples.md#L1897)

On a path of $n$ independently signed equalities with fixed active defect probability $`0\lt p<1/2`$, let $k$ signs go unread by an adaptive sampler. Its minimax full-source relative second moment is bounded exactly when $`(k-2pn)_+=O(\sqrt n)`$, and polynomial exactly when $`(k-2pn)_+=O(\sqrt{n\log n})`$. Symmetrization reduces the exact optimum to the count $`\mathop{\mathrm{Bin}}\nolimits(k,1/2)+H`$ with an independent optimizable $H$ on queried edges. A two-component proposal attains the bounds in all thermal layers. Exact sampling costs all $n$ queries. [Proof](../../branches/thermal-query-threshold-on-a-signed-equality-path.md) · [Adaptive trace check](../../experiments/signed_path_thermal_query_threshold.py)

**Joint wall and ones counts at every permitted spacer length.** On the zero-sign equality cycle, fix the implication slots and selector allocation arbitrarily. At every compiler-permitted fixed $K$, some legal order of the private physical edges gives exponential full cost for every proposal uniform inside each joint wall/ones fiber, including arbitrary uniform-field mixtures and exact conditional completion. Averaging orders compares the literal transfer to polynomially many isolated activities. The all-orderings result uses sufficiently long fixed spacers. [Proof and literal transfer checks](../../branches/permuted-private-edges-on-the-physical-cycle.md)

[Source line 1903](../../branches/sampler-counterexamples.md#L1903)

**Adaptive signed-edge queries on one expander.** For $n$ hidden gauge bits, query rank $r$ leaves $k=n-r$ independently oriented components. Conditional on the transcript the hit probability of either radius-$`d`$ phase is at most $`2\Pr(\mathop{\mathrm{Bin}}\nolimits(k,1/2)\le d)`$. A fixed connected tree of $r$ edges comes within a factor of two of the optimal adaptive rule for every signing. At $`d=\lfloor n/64\rfloor`$, a deficit $`k-2d=\omega(\sqrt{n\log n})`$ forces superpolynomial full physical second moment on some signing. On 4,096 sites rank 3,840 forces $`C>2^{48}`$. [Exact minimax formula and physical transfer](../../branches/adaptive-edge-queries-on-a-hidden-gauge.md) · [Decision-tree enumeration](../../experiments/adaptive_gauge_queries.py)

**Computable starting defects.** For the frustrated triangle chain at $t=1/3$, a uniform finite-field generator attains the fast burn-in using $`O(k(5/9)^{2s})`$ fair seed bits. This is within a constant factor of the optimal stored menu. Balanced one-site marginals and character bounds control the inverse likelihood on every singleton mask, giving a full active moment ratio $1+O(1/k)$ against independent starts. Both initialization and exact endpoint density evaluation take polynomial time. [Construction and spin checks](../../branches/explicit-defect-seeds-on-triangles.md)

**Seed size for the faster frustrated-triangle burn-in.** At the first $s$ with $`k[(1-t)/2]^{2s}\le\ln k`$, the sharp leading number of bits selecting a list of minimum-error starts is $`k\beta^{2s}/(v\ln2)`$, where $`\beta=(1-t)(1-t/2)`$ and $v=3/(3+t^2)$. Some equal-weight list attains the full active moment of independent starts within a $1+o(1)$ factor. A matching bound follows from the joint count of final positions agreeing with a listed start. [Proof and finite controls](../../branches/seeded-defects-on-frustrated-triangles.md)

**Fixed defects on a chain of frustrated triangles.** On $k$ triangles joined by bridges, start a signed Swendsen–Wang chain from any minimum-error word. For fixed $`0\lt t<1`$ its full active moment is polynomial exactly when $`k[(1-t)(1-t/2)]^{2s}=O(\log k)`$, even for a polynomial mixture of such starts. Independently randomizing the initial defect location in every triangle gives the faster criterion with $(1-t)/2$. The global recoloring factors on the wall coordinates, including the bridges. [Exact moment and spin checks](../../branches/cluster-recoloring-on-a-frustrated-cactus.md)

**One frustrated equality cycle.** From a uniformly placed single violation, signed Swendsen–Wang sweeps have polynomial active importance second moment exactly when $`n((1-t)/2)^{2s}=O(\log n)`$. Every old wall forces an open bond, so the kernel on odd wall pairs equals twice the independent edge kernel. Conditioning backward controls each endpoint. The marked initial edge contributes an explicit affine factor in the final wall count. At $n=48,t=1/3$ one through four sweeps give moments $7.233521245,1.195960897,1.019058344,1.002066970$. [Proof and exact checks](../../branches/cluster-recoloring-on-a-frustrated-cycle.md)

**Swendsen–Wang sweeps on one equality cycle.** Start at either global solution and retain agreeing bonds with probability $1-t$ at fixed $`0\lt t<1`$. For the homogeneous active target, the relative second moment after $s$ sweeps is polynomial exactly when $`n((1-t)/2)^{2s}=O(\log n)`$. It is exponential for fixed $s$. Given the opened bonds, the new walls are uniform over even subsets. The resulting transition is twice the independent-edge path transition on even words, with a correction at zero. Conditioning the product history backwards bounds the probability of **every** final wall word, including rare ones. The even-wall count recurrence evaluates the proposal exactly. At $n=48,t=1/3$ the first two moments are 10.40127 and 1.23839 after one and two sweeps respectively. [Cycle proof and finite bounds](../../branches/swendsen-wang-burn-in-on-an-equality-cycle.md) · [Exact spin and bond enumeration](../../experiments/equality_cycle_cluster_burn_in.py)

**05:00 audit, November 28.** Ordinary positive marginalization preserves the sharp two-word inequality for Hurwitz-stable multiaffine supports, at every latent dimension. The full positive ring law on the 24-fold XOR path therefore has exponential relative second moment against polynomial mixtures of these proposals. A seven-site nonstable binary support disproves the previously proposed cut-frequency lemma; its ordinary endpoints each have mass $1/6$ and it fails as an independent-block sampler. The three-site inequality below extends the physical variance bound to coupled nonstable components. [Proof and exact enumeration](../../branches/complementary-minors-after-summing-private-sites.md)

[Source line 1923](../../branches/sampler-counterexamples.md#L1923)

On the connected 24-fold XOR path with $k$ independent differences, let $`\pi`$ be the full fixed-strength positive spin law. Suppose a proposal $Q$ induces on the repeated output sites a mixture of $R$ ordinary marginals of binary symmetric terminal laws. Each component may choose its matrix, bit flips, activities and any finite number of hidden sites after reading every clause. Its unnormalized joint weight on a set $S$ is

```math
              {\bf1}_{\det_{\mathbb F_2} A[S\triangle T]=1}
                     \prod_i w_{i,{\bf1}_{i\in S}},
```

where $A$ is symmetric, $T$ is a fixed twist, the activities are nonnegative, and the normalizer is positive. Hidden words contribute their ordinary positive weights. The completion on all other physical variables is arbitrary. Then

```math
             C(\pi,Q)=\sum_\omega\frac{\pi(\omega)^2}{Q(\omega)}
                          \ \ge\ \frac{2^{k/24}}{16R}.
```

The source has $96k$ clauses and bounded occurrence. A polynomial number of components gives superpolynomial relative second moment in the indexed input length. The proof observes just three of the 24 outputs per difference. It allows full visible/hidden cut rank. [Source and fixed-strength comparison](../../branches/product-weights-on-repeated-terminal-witnesses.md#transfer-to-the-full-positive-spin-law)

[Source line 1937](../../branches/sampler-counterexamples.md#L1937)

Let $q$ be any component's law on three selected sites after summing every other site. Write $a=q(000)$, $b=q(111)$, and $L=1-a-b$. For the fair law $`P_3`$ on these two endpoints, the Hellinger affinity satisfies

```math
       H(P_3,q)^2=\frac{(\sqrt a+\sqrt b)^2}{2}\le\frac{31}{32}.
```

This holds under every positive-probability pinning of other sites, since a pin is a zero activity for its disallowed value. The threshold of three sites is necessary for a uniform gap of this kind. A two-site matrix with zero diagonal and off-diagonal ones has the exact fair law on $00,11$ at unit activities.

Take the ordinary real basis generating polynomial of the binary column matroid $`[I\mid A]`$. Choosing the column of $A$ at sites in $S$ and the identity column elsewhere gives a basis exactly when $`A[S]`$ is nonsingular. Swapping the two column labels at each site of $T$ implements the twist. For every hidden site $i$, substitute $`w_{i0}t_i,w_{i1}t_i`$ for its two variables and extract the coefficient of $`t_i^1`$ by differentiating once and setting $`t_i=0`$. This counts each admissible hidden word with its specified weight. The resulting polynomial $G$ is a homogeneous multiaffine cubic in the three surviving pairs $`(x_i,y_i)`$. Basis polynomials of matroids are Lorentzian. Nonnegative linear substitutions, derivatives and zero specializations preserve that property. These are the only polynomial closure results used here. [Brändén and Huh, Theorems 2.10, 2.25 and 3.10, and Example 2.26](https://annals.math.princeton.edu/wp-content/uploads/annals-v192-n3-p04-s.pdf)

For positive visible activities, rescale the pair at each site to have product one. This multiplies every transversal weight by the same constant. Apply those activities to the visible columns of $G$, then divide by the sum of its eight transversal coefficients to make them the probabilities $q$. The other twelve coefficients play a role in the proof. For any three-column set $D$ its coefficient equals the coefficient of the complement of $D$ with every pair interchanged. Indeed the dual representation of $`[I\mid A]`$ over the binary field is $`[A^\top\mid I]`$. Symmetry identifies the two matroids after pair interchange. A hidden transversal is fixed by complement followed by interchange. For visible columns the operation preserves every singleton choice and exchanges doubled and empty pairs, each of product weight one. The same involution works after twisting. When a visible activity vanishes, one endpoint already has zero probability.

Write $`a_i`$ for the probability with only bit $i$ set, and $`b_i`$ for the probability with only bit $i$ clear. Starting at the three $x$ columns, replace $`x_i`$ by $`y_j`$ and denote this coefficient by $`c_{ij}`$. Then $`c_{ii}=a_i`$ and the involution gives $`c_{ij}=c_{ji}`$. For $i,j,k$ distinct, differentiate $G$ by $`x_k`$ and restrict to $`x_i,x_j,y_i,y_j`$. The quadratic has a zero-diagonal Hessian with at most one positive eigenvalue. Its determinant is nonpositive, since a nonsingular Hessian with zero trace has one positive and three negative eigenvalues. The three products of entries on complementary pairs are $`a b_k`$, $`a_i a_j`$, and $`c_{ij}^2`$. Expanding the determinant yields

```math
       (c_{ij}^2-a b_k-a_i a_j)^2\le4a b_k a_i a_j,
       \qquad c_{ij}\le\sqrt{a b_k}+\sqrt{a_i a_j}.
```

Set all $`x_i=s`$ and all $`y_i=t`$ in $G$. The resulting cubic has coefficients $a,U,V,b$ in order from $s^3$ to $t^3$, with $`U=\sum_{i,j}c_{ij}`$. Its binomially normalized coefficients $a,U/3,V/3,b$ are log-concave with no internal zeros. Thus $`U\ge3a^{2/3}b^{1/3}`$. Summing the quadratic bounds, using $`2\sqrt{a_i a_j}\le a_i+a_j`$ and Cauchy–Schwarz on the three $`\sqrt{b_k}`$, gives

```math
      3a^{2/3}b^{1/3}
         \le U\le 3\sum_i a_i+2\sqrt{3a\sum_i b_i}
         \le 3L+2\sqrt{3L}.
```

If both endpoints have probability at least $1/4$, the left side is at least $3/4$. The right side at $L=1/32$ is smaller than $3/4$, so $`L>1/32`$ and $`H^2\le a+b<31/32`$. If the smaller endpoint has probability at most $1/4$, maximizing over the other endpoint subject to $`a+b\le1`$ gives $`H^2\le(2+\sqrt3)/4<31/32`$.

[Source line 1963](../../branches/sampler-counterexamples.md#L1963)

Inside each fixed hidden assignment the characteristic-two Plücker relation bounds two opposite exchanges using the same pair of visible activity ratios. Summing the two orientations gives $`6\sqrt{ab}\le6L+\max(a,b)`$, where $a,b$ are the endpoint probabilities and $L=1-a-b$. Balancing the endpoint weights by a common visible tilt gives conditional squared affinity at most $12/17$ at arbitrary hidden cut rank. A real self-dual Lorentzian cubic attains $3/4$ exactly, and a genuine binary terminal law attains $1/2$. On the fixed-strength 24-copy path every $R$-component mixture in the product-weighted class has full physical $`C\ge 2^{k/2}/(16R)`$. [Proof and exact checks](../../branches/binary-three-site-exchange-gap.md)

[Source line 1967](../../branches/sampler-counterexamples.md#L1967)

Under the clean target, the $k$ observed triples are independent and have law $`P_3`$. For one proposal component expose the triples in path order. At any prefix of positive probability, the conditional law of the next three sites is covered by the inequality, including all couplings through the unexposed sites. When summing $`\sqrt{Pq}`$ over the last triple, its conditional affinity is at most $`\sqrt{31/32}`$. Zero-probability prefixes contribute zero. Iterating gives $`H(P,q)\le(31/32)^{k/2}`$. For a mixture, subadditivity of square root and Cauchy–Schwarz on the mixture weights yield $`H(P,Q_{\rm obs})\le\sqrt R(31/32)^{k/2}`$.

The physical marginal on the observed sites dominates $`\alpha P`$ pointwise, with $`\alpha\ge[4(1+u)^{1656k}]^{-1}`$ and $`u\le2^{-95}`$. Each clean difference vector has exactly two path vertex preimages. Projecting the second moment by Cauchy–Schwarz and using Jensen's inequality for $`t^{-2}`$ under $P$ gives

```math
       C(\pi,Q)\ \ge\ \frac{\alpha^2}{H(P,Q_{\rm obs})^2}
         \ \ge\ \frac{(32/31)^k}{16R(1+u)^{3312k}}.
```

A missing target atom gives infinite second moment. Since $`32^{23}>2\cdot31^{23}`$ and $`3312\log_2(1+u)\le6624\cdot2^{-95}<1/(23\cdot24)`$, the stated bound follows. It decides the full path variance question independently of the optimal decay rate for two distant endpoint probabilities in one marginal. [Clean mass and physical transfer](../../branches/product-weights-on-repeated-terminal-witnesses.md#transfer-to-the-full-positive-spin-law)

A full-support control for the clean target draws one fair difference per block and flips each of its 24 writes independently with probability $`p_k=1/(24k)`$. For a block of Hamming weight $h$ its probability is $`\bigl(p_k^h(1-p_k)^{24-h}+p_k^{24-h}(1-p_k)^h\bigr)/2`$. The full clean-code second moment is exactly $`[(1-p_k)^{24}+p_k^{24}]^{-k}`$, which tends to $e$. Drawing the shared bit is an explicit operation of this proposal.

On the full physical law, every completion preserving these output probabilities satisfies $`\log C(\pi,Q)\ge12k\log k-O(k)`$. Prescribe one word with exactly twelve ones in each block and call this output event $E$. Its proposal probability is $`[p_k(1-p_k)]^{12k}`$ for either choice of each shared difference. At fixed values of every other variable, flipping one output can change at most $`D=17m_{\rm rep}`$ private edge factors, where $`m_{\rm rep}`$ is the fixed number of private edges per body clause. The output appears in four gate rows for each of its four source clauses and in one source pin. Each changed physical factor is 341 or 342. Either value of the output therefore has conditional probability at least $`\sigma=[1+(342/341)^D]^{-1}`$. Averaging over the unfixed variables retains this floor after every prescribed prefix. Thus $`\pi(E)\ge\sigma^{24k}`$ and Cauchy–Schwarz gives

```math
       C(\pi,Q)\ \ge\ \frac{\pi(E)^2}{Q(E)}
              \ \ge\ \bigl[\sigma^{48}(24k)^{12}\bigr]^k .
```

The isolated active packet instead has fixed error probability $`2\lambda/(1+\lambda)^2`$. The existing bounded-depth packet sampler uses the two selector phases and a bridge correction to sample the full physical law at its certified fixed strengths. [Physical factors and body clauses](../../branches/interior-selector-marginal.md) · [Exact bounded-depth sampler and parameter scope](../../branches/causal-polymer-rejection.md)

[Source line 1988](../../branches/sampler-counterexamples.md#L1988)

```math
 C(\pi,Q)\ \ge\ \frac{2^{k/22}}{16(\sum_j\sqrt{w_j})^2}
              \ \ge\ \frac{2^{k/22}}{16R}.
```

Here $`w_j`$ are the probabilities of the $R$ components for the given formula. The proof applies to any component laws with the conditional property below, including ones with arbitrary dependence across their blocks.

Let $`P=P_3^{\otimes k}`$ on the observed triples, where $`P_3`$ gives $000$ and $111$ probability $1/2$ each. Call a prefix *clean* if all its triples are endpoints. For one component $q$ and each clean prefix $z$ with $`q(z)>0`$, let $`a_z,b_z`$ be its two next endpoint probabilities conditional on this prefix, summing all other visible and hidden sites. The local promise used here is $`h_z=(\sqrt{a_z}+\sqrt{b_z})/\sqrt2\le\sqrt c`$, where $c=31/32$. In a positive terminal law the conditional is obtained by setting the forbidden activity to zero at each observed prefix site. For every next triple its unnormalized pinned mass is precisely the sum of complete joint weights with those two observations. The sum of these eight masses is the prefix weight, so normalizing also includes the change in the hidden law given the prefix.

Under $P$, let $`Y_i=\sqrt{2^i q(Z_1,\ldots,Z_i)}`$, with $`Y_0=1`$. Its expectation is the affinity of the first $i$ observed triples. At a positive clean prefix the two equally likely target extensions give $`\mathbb E_P[Y_{i+1}\mid z]=Y_i h_z`$. At a zero-mass prefix every extension also has zero mass. Thus $`\mathbb E_P Y_k\le c^{k/2}`$ with no condition on histories containing an off-code triple. More precisely the ratio of successive expectations, when the denominator is positive, is the mean of $`h_z`$ under prefix weights proportional to $`\sqrt{P(z)q(z)}`$. An independent block law putting $c/2$ on each endpoint and splitting $1-c$ among the other outcomes attains both $`H(P,q)=c^{k/2}`$ and $`C(P,q)=c^{-k}`$.

For the visible mixture $`Q_{\rm obs}=\sum_j w_jq_j`$, the pointwise inequality $`\sqrt{\sum_j w_jq_j}\le\sum_j\sqrt{w_jq_j}`$ gives $`H(P,Q_{\rm obs})\le c^{k/2}\sum_j\sqrt{w_j}`$. The component index is chosen once per draw. If every clean word has positive proposal probability, Hölder applied to $`P=(P^2/Q_{\rm obs})^{1/3}(\sqrt{P Q_{\rm obs}})^{2/3}`$ on the clean support gives $`1\le C(P,Q_{\rm obs})H(P,Q_{\rm obs})^2`$ after cubing. If a clean word is missing, the full physical moment is infinite. Cauchy–Schwarz on each observation fiber and pointwise domination $`\pi_{\rm obs}\ge\alpha P`$ now give $`C(\pi,Q)\ge\alpha^2/H(P,Q_{\rm obs})^2`$. These are finite-distribution instances of data processing and order monotonicity for Rényi divergence. [Van Erven and Harremoës](https://doi.org/10.1109/TIT.2014.2320500)

For the physical factor, the $k+1$ path bits give exactly two preimages of every difference vector. All selectors active, zero violations and arbitrary rewards contribute $`2^{N+k+1}U_*`$ after the common ring scales are removed. At fixed parent bits, enumeration of the output and four private gate bits gives violation-count coefficients $(1,5,10,10,5,1)$ for each XOR packet. Its weight sum is $(1+u)^5$ for the inflated penalty $`u=\lambda\rho^{2a}\le2^{-95}`$. There are $24k$ packets, $96k$ clauses and $`N\le16\cdot96k`$ selectors. The active homogeneous partition is $`2^{N+k+1}(1+u)^{120k}`$, whereas the passive one is at most $2^N$. The selector minority sum costs at most $(1+u)^N$, and the bridge comparison with the clean word costs at most $`\rho^2\le2`$ in addition to replacing $`\lambda`$ by $u$. This gives $`\alpha\ge[4(1+u)^{1656k}]^{-1}`$. To check the remaining exponent without logarithmic rounding, let $`m=22\cdot3312`$. The integer inequalities $`100\cdot32^{22}>201\cdot31^{22}`$ and $`201m<2^{95}`$ give

```math
 (1+u)^m\le(1-mu)^{-1}<201/200,\qquad
 \big[(32/31)/(1+u)^{3312}\big]^{22}>2 .
```

The first bound follows by comparing binomial coefficients to $m^j$ and summing a geometric series. This proves the stated physical inequality at the original strengths. [Selector and bridge comparison](../../branches/sampler-counterexamples.md#transferring-the-uniform-code-to-the-physical-ring)

**A shared switch defeats the unconditioned test.** With probability $p=23/24$ draw $P$, and otherwise draw all $k$ triples independently and uniformly on their eight outcomes. This full-support law has unconditioned squared affinity $31/32$ at every triple. After the first clean triple its next squared affinity is $123/124$. Its clean second moment is exactly $`[p+(1-p)4^{-k}]^{-1}`$, tending to $24/23$. In the two-block case the joint squared affinity is $`123/128>(31/32)^2`$. Even for an arbitrary full physical target, mixing that target with weight $c$ and an off-code law with weight $1-c$ keeps every unconditioned triple affinity squared at most $c$ while $`C(\pi,Q)\le1/c`$, provided the off-code law always prints a nonendpoint in each observed triple. This is a probability counterexample to the weaker premise. Sampling that mixture requires access to its target component.

[Source line 2015](../../branches/sampler-counterexamples.md#L2015)

Let $`F_7`$ be the feasible-set polynomial of the seven-site matrix with row masks $(98,57,112,26,46,55,69)$. Give the 24 sites in each path block types with multiplicities $c=(4,4,4,3,3,3,3)$. Form $B$ by assigning $`B_{ij}`$ the original matrix entry for the types of $i,j$, including the diagonal. Use the matrix

```math
              \begin{pmatrix}0&I\\ I&B\end{pmatrix}
```

with visible sites first, $n=24k$ hidden sites second, and all activities one. The interface has rank $n$ and the common type matrix couples different path blocks. A visible set $S$ requires its matching hidden indices. Eliminating these matched pairs leaves the principal minor of $B$ on the remaining chosen hidden indices. Two remaining indices of one type give identical rows, so at most one per type can occur. The visible weight is exactly $`F_7`$ evaluated at the seven remaining type counts. Summing all visible bits gives $`Z=2^{24k}F_7(kc/2)`$. In particular, on the full clean 24-copy code the relative second moment is

```math
       \frac{Z}{4^k}\sum_{j=0}^k \frac{\binom kj}{F_7((k-j)c)}
                  \ =\ 2^{23k}(1+o(1)).
```

To see the asymptotic, divide by $`2^{23k}`$. The ratio is the expectation of $`F_7(kc/2)/F_7((k-J)c)`$ for $J$ binomial with parameters $k,1/2$. Within $`k^{2/3}`$ of the mean this ratio tends uniformly to one by fixed polynomial degree. The complement has probability at most $`2e^{-2k^{1/3}}`$ and the ratio is at most $`F_7(kc/2)`$ since the denominator has constant term one. [Seven-site matrix and original control](../../branches/complementary-minors-after-summing-private-sites.md)

The positive *visible marginal itself* is nonstable for every $`k\ge11`$. Its polynomial is $`\prod_i(1+x_i)F_7((\sum_{i\ {\rm of\ type}\ t}(1+x_i)^{-1})_{t=0}^6)`$. Set $`z_1,\ldots,z_5=1/32-\mathrm i`$ and $`z_6=1/32`$, then choose $`z_0`$ to solve $`F_7(z)=0`$. For every visible index of type $t$ take $`x_i=kc_t/z_t-1`$. The reproducer verifies $`11c_t\Re(1/z_t)>1`$ for all seven types with integer arithmetic. Thus all $`x_i`$ have positive real part and the marginal vanishes there.

[Source line 2034](../../branches/sampler-counterexamples.md#L2034)

On the connected 24-copy path, let $`R\ge2`$ be the menu size and $b$ the maximum number of switches after the initial draw. If $`(b+1)\log_2 R\le k/1024`$, the full physical second moment is at least $`2^{k/3}/16`$. This allows switches inside a block and even permits a stopping controller to inspect one fresh candidate per segment. In the causal model, fixing the switch positions costs at most the square of the number of possible schedules in the moment bound. Each selected label costs a factor $R$, and a block with no internal switch retains its three-copy affinity gap. Deterministic public switches at whole-block boundaries incur no timing factor.

The segment count is sharp up to constants when label selection may use arbitrary conditional tables. With $`g=\lfloor\log_2R\rfloor`$, encode $g$ physical sites per label using their target conditional and a small independent write noise. Exact physical completion gives $`C\le2`$. On the clean target, packing $g$ fair logical differences per label is efficient. The physical construction needs the actual target conditionals. [Proof and sampling rules](../../branches/refreshing-terminal-laws-on-the-xor-path.md) · [Exact stopping traces](../../experiments/adaptive_labels_on_repeated_xor.py)

[Source line 2040](../../branches/sampler-counterexamples.md#L2040)

At every original fixed strength, a legal layout of the 24-copy XOR path gives full physical moment at least $`(31/32)^2 e^{c k}/(\sum_j\sqrt{w_j})^2`$ for independent draws on the parts of any proper partition of each block. The partition, its internal joint tables and the next block index may depend on every parent and every earlier output. Observed zero parents provide true private-edge buffers around a connected set of 24 pin selectors. On a positive fraction of actual prefixes all 23 tree edges have positive output covariance, so every partition cuts a dependent pair. The bound persists with $o(k)$ unrestricted complete-block draws. A separate buffered layout gives exponent $`c_a1024^{-2K}`$ in its specified regime. A fresh shared label inside every block can represent arbitrary block laws. [Theorem and finite controls](../../branches/partitioning-writes-in-a-physical-xor-block.md)

With fresh shared labels and exact parents on the all-strength layout, the minimum expected conditional Shannon cost at full moment budget $M$ is $`\Theta(k/M)`$ through $`M\le e^{c k}`$ for a sufficiently small fixed $`c>0`$. The lower bound charges only information the outputs reveal about their entire label history. It also prices residual dependence across the selected parts. At cost at most $`h_2(1/M)+k/M`$, a rare exact branch shares one chosen site's bit and samples the other 23 from their conditional law. The maximum likelihood-ratio budget has the same order. [Information inequality and literal controls](../../branches/shared-information-for-partitioned-xor-writes.md)

Given the entire parent vector, the singleton, other 23 writes and full completion have exact expected-polynomial draws after any prior output pins, at every original strength and in every individual private-edge order. Deterministic relative scores allow total pointwise distortion at most $`e^\epsilon`$ using relative child accuracy $`\epsilon/(192k)`$. Exact vacancy draws at inverse-polynomial scaling slack implement the two-chart choice and cover $M=1$. The printed parent vector itself has an exact expected-polynomial draw and uniform relative scores after arbitrary prior parent pins. This supplies the initialization and gives $C=D=1$ for the unrestricted two-stage path sampler. [Physical parent law](../../branches/obtaining-the-physical-parents-on-the-printed-xor-path.md) [Theorem, implementation and literal controls](../../branches/physical-xor-tables-with-the-parents-supplied.md)

[Source line 2048](../../branches/sampler-counterexamples.md#L2048)

Even an exact draw of the physical parent vector leaves an exponential full-moment cost for a product law on each next 24-copy block. The site odds can use all parents, the entire layout and all previous blocks. One explicit layout pairs private tails separately for each parent setting and puts each copy's even-row selectors next to its pin. The marked-tail proof covers sufficiently large fixed $J$ and legal $`K\le b_aJ`$. An attractive selector law covers every prescribed allowed $a,J$ at all sufficiently long fixed $K$. In both regimes positive pair determinants recur on physical trajectories. [Joint parent/output bound and exact controls](../../branches/independent-xor-writes-given-the-actual-parents.md)

[Source line 2052](../../branches/sampler-counterexamples.md#L2052)

A fixed layout at admissible original strengths gives $`C_{\rm full}\ge R^{-1}\exp[c_a1024^{-4K}k-O(1)]`$ when each of $R$ causal policies emits the next block from two products with arbitrary site-specific odds. In every copy, two adjacent repetitions mark the tail for parents $00$. Existing equality edges between the other units are true in the homogeneous active sector. This gives three conditional output probabilities, and at least half the four-copy tables on a typical physical trajectory have a third singular value bounded below. The proof covers any allowed $a$, sufficiently large fixed $J$, and legal $`K\le b_aJ`$, including an explicit logarithmic choice. [Theorem and literal matrix checks](../../branches/three-rates-in-a-physical-xor-block.md)

[Source line 2056](../../branches/sampler-counterexamples.md#L2056)

On one legal connected XOR-path layout at every original fixed strength, a sampler that gives equal odds to $10$ and $01$ on the first two copies before each block has $`C_{\rm full}\ge 9\exp(\beta^2\lfloor k/2\rfloor/8)/64`$ for all sufficiently large $k$, with fixed $`\beta>0`$. It may use the complete layout and all earlier ordered blocks. Grouping two or three repetitions of the left copy's pin supplies a signed preference on at least one group after averaging orders. A sequential score test selects a common fixed layout. Typical physical histories encounter a positive density of prefixes with equal-count 24-bit words whose conditional probabilities differ by a constant. [Proof and exact checks](../../branches/exchanging-copies-in-physical-xor-blocks.md)

[Source line 2060](../../branches/sampler-counterexamples.md#L2060)

On the original physical path, suppose $R$ latent charts make the first and third copies of each block conditionally independent given the middle copy, the entire preceding blocks and the chart. Then $`C(\pi,Q)\ge\exp(kp^{2/3}/2)/(64R)`$ with $`p=2v/(1+v)^2,\ v=\lambda\rho^{-2a}`$. A computable example fits the exact isolated two-copy transition, combines it with the passive product, and updates phase odds from the whole prefix. Isolated middle errors expose the missing dependence. Full-prefix transfer and deterministic chart counts give bounded moment at the separately strengthened strip constants. On a legal original instance with $J=15$, a fully pinned run violates the scalar component bound of that construction. [Physical bound, prefix evaluator and finite checks](../../branches/evaluating-chunks-on-the-xor-path.md)

[Source line 2064](../../branches/sampler-counterexamples.md#L2064)

An unbounded menu of terminal laws can use a rare expensive label. If $B$ is the sum of expected conditional Shannon label entropies under the proposal and each choice precedes a whole block, both the clean and full physical moments obey $`B\ge(k/8)(C^{-1/2}-3\,2^{-k/8})_+^2`$. The physical proof bounds its output marginal above by the active noisy repeated law times $`2(1+u)^{1656k}`$, plus an exponentially small passive measure. Truncating the total realized label information gives a bound even when the controller uses the emitted prefix. The minimum $B$ for polynomial $`C\le M`$ is $`\Theta(k/M)`$. A branch of weight $1/M$ realizing the target attains the order. Allowing choices inside a block permits zero private label entropy and exact clean sampling by copying the first public bit. [Proof and finite checks](../../branches/shannon-cost-of-terminal-choices.md)

[Source line 2068](../../branches/sampler-counterexamples.md#L2068)

Allow each component one binary symmetric terminal support, product activities on the $24k$ visible outputs and an arbitrary joint nonnegative weight on its hidden sites. All these choices may depend on the clauses. For $k$ path differences, polynomially many such components of visible/hidden cut rank at most $23.99k$ have full physical relative second moment at least $`2^{k/4096}/128`$ for sufficiently large $k$.

For two feasible full words, freeze their respective hidden completions. At visible distance $d$, matchings using $s$ edges across the visible/hidden cut contribute an $s$-rowed binary minor of the cross block. With cut rank $r$, the complementary-swap polynomial has degree at most $`\lfloor(d+\min(d,r))/2\rfloor`$. Its nonzero value at zero forces at least $`2^{\lceil(d-r)_+/2\rceil}`$ visible exchanges of equal paired weight. Within one hidden completion, two repeated words differing in $j$ logical bits admit at least $`2^{12j}`$ exchanges and each resulting pair has at most $2^j$ original orientations. These counts bound the total mass of light repeated words in each completion. The uniform clean law gives almost all its mass to words that are light in every component, giving the physical bound.

For the clean target, any fixed fractional rank deficit gives exponential second moment. In the enlarged class, mirroring $k-s$ logical blocks and using twelve independent equality pairs in each other block gives cut rank $24(k-s)$ and clean second moment $`2^{11s}`$. For $k=8,s=2$ the exact value is $`4{,}194{,}304`$. Run the checker from the repository root. [Proof and constants](../../branches/cut-rank-of-projected-terminal-laws.md) · [Exact controls](../../experiments/cut_rank_of_projected_terminal_laws.py)

[Source line 2078](../../branches/sampler-counterexamples.md#L2078)

With the same joint hidden weights, let every component have binary cut rank at most $`24k-\Delta`$. For the uniform clean repeated code, polynomial mixtures have superpolynomial second moment at every $`\Delta=\omega(\log k)`$. The partial mirror attains polynomial cost at logarithmic deficit. For $R$ components the lower bound is $`2^{\Delta/2048}(1-R e^{-\Delta/192})_+^2`$. Exact sampling takes precisely $`2^{\lceil\Delta/24\rceil}`$ components at minimum.

To see what fixes the threshold, contract the selected columns of a hidden word in the paired column matroid. Linear forms annihilating *all* hidden columns give $`\Delta`$ shared leading columns, so every fiber has a maximum-weight word agreeing at the same $`\Delta`$ sites. A fair repeated word typically disagrees on at least a quarter of those sites. In each fiber, the three-site cubic gives $`\sum_x p_h(c(x))^{255/256}\le1`$, which charges the combined probability of all such light words. The full fixed-strength comparison still pays for the probability of the clean event. [Proof and exact-cover construction](../../branches/near-full-rank-clean-xor-sampling.md) · [Exact checks](../../experiments/common_mode_pivots_on_repeated_outputs.py)

[Source line 2086](../../branches/sampler-counterexamples.md#L2086)

**Theorem.** There is an explicit connected family of satisfiable 3-CNFs with $n=s^2$ free vertex bits, $`s\ge2`$, bounded variable occurrence and linear source treewidth. Write $`\pi`$ for the **full** normalized physical law of the IS compiler with its original fixed parameters. Let $q$ be any proposal whose marginal on all original source variables is a mixture of $R$ probability distributions. Each component must factor across some partition $A,B$ of those variables, with between $n/3$ and $2n/3$ **vertex bits** in $A$. The partition may differ for every component. The edge bits may be assigned to either side. Each side's distribution, the partition, and the mixture weights may use the whole signed formula. Then

```math
 C(\pi,q)=\sum_\omega \frac{\pi(\omega)^2}{q(\omega)}
 \ \ge\ \frac{2^{n/64}}{16R}.
```

A positive target atom assigned probability zero gives $`C=\infty`$. With fixed parameters the printed model has $O(n)$ local factors and $`O(n\log n)`$ bits in an indexed encoding. Polynomial $R$ therefore gives superpolynomial relative second moment even in printed bit length. The theorem applies to every choice of the completion on selector, private Boolean and physical spin variables.

[Source line 2095](../../branches/sampler-counterexamples.md#L2095)

Take the Margulis–Gabber–Galil multigraph on $`(\mathbb Z/s\mathbb Z)^2`$. From $(i,j)$ insert one undirected edge to each of $(i+2j,j),(i+2j+1,j),(i,j+2i),(i,j+2i+1)$, reducing coordinates modulo $s$. Omit loops and keep each printed nonloop edge, including parallel copies. For each edge $e=vw$ introduce its own bit $`o_e`$. Enforce $`o_e=x_v\mathbin\oplus x_w`$ with four clauses, one forbidding the incorrect output at each input pair. Put the output literal first in every clause. This has $`m=4|E|`$ clauses and exactly $2^n$ satisfying source words. Each vertex bit occurs at most 32 times and each edge bit occurs four times. The incidence graph is connected. The source primal graph contains the underlying expander on the vertex bits. Denote by $`\mu`$ the uniform law on the satisfying words. [Expander definition and verified eigenvalue bound](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html)

The degree-eight graph with loops included has second adjacency eigenvalue at most $`5\sqrt2`$. Applying the spectral bound to the centered indicator of a vertex set $S$ gives $`|\partial S|\ge(8-5\sqrt2)|S|(1-|S|/n)`$. Deleting loops preserves every cut. In particular $`|\partial S|>(2/5)|S|`$ for $`0<|S|\le n/2`$. This also gives linear treewidth. Indeed a graph of treewidth $w$ has a bag of size at most $w+1$ whose removal leaves components of size at most $n/2$, by taking a weighted centroid in a tree decomposition of the vertex graph. If the bag uses fewer than $n/4$ vertices, some union of components has between $n/4$ and $n/2$ vertices (take a single such component or accumulate smaller ones). Its boundary runs into the bag, which therefore has size at least $n/80$ by the degree bound.

Fix any partition in the theorem and take $S$ to be the smaller vertex side. For each crossing edge mark the endpoint on the side **opposite** the edge bit $`o_e`$. At most eight marks land at one vertex. There are consequently

```math
 k\ \ge\ |\partial S|/8\ >\ n/60
```

distinct marked vertices. Retain one incident crossing edge per marked vertex. Under $`\mu`$, both sides can recover the same $k$-bit vector. One side reads a marked vertex directly and the other reads its neighbor and the edge bit, whose XOR equals the marked vertex. This holds simultaneously even when some retained edges share a neighbor. The vector is uniform because the marked vertices are distinct free inputs.

For probability laws $P,Q$, set $`H(P,Q)=\sum_z\sqrt{P(z)Q(z)}`$. Grouping outcomes increases this affinity by Cauchy–Schwarz. Applying the two side-specific decoders to a product component $`q_j`$ gives a product of two laws $a,b$ on $k$-bit vectors. Applying them to $`\mu`$ gives the uniform diagonal. Thus

```math
 H(\mu,q_j)\le 2^{-k/2}\sum_z\sqrt{a(z)b(z)}\le 2^{-n/120}.
```

For the full source mixture $`Q=\sum_j w_jq_j`$, subadditivity of the square root and $`\sum_j\sqrt{w_j}\le\sqrt R`$ give $`H(\mu,Q)\le\sqrt R\,2^{-n/120}`$. The decoders are used separately inside each component's proof. The sampler can choose its cuts after reading every clause.

[Source line 2113](../../branches/sampler-counterexamples.md#L2113)

Write $V$ for a complete Boolean word's body violation count, $a$ for private-edge repetitions per body clause, and $U$ for its integrated bridge factor. The read-only probe contributes the same isolated normalizer at either control. Ignore the common isolated edge and bridge scales, so the Boolean weight is $`\lambda^V U`$. On every word with all selectors active, every work clause satisfied and all source gates correct, every private body control and the probe control are true. Hence all these words have the **same** $`U_*>0`$, including all choices of the free rewards. In an arbitrary Boolean word, exactly $aV$ body controls and at most one probe control differ from that pattern. The bridge deletion comparison gives

```math
 \lambda^V U\ \le\ \rho^2 U_* u^V,\qquad u=\lambda\rho^{2a}.
```

This comparison holds on every satisfiable source of the compiler. It charges the bridges incident to changed controls. The fixed parameter inequalities give $`\rho^2\le2`$ and $`\rho^{2a}\le2`$. The source gap parameter satisfies $`0<\gamma\le1`$, so $`4\lambda^{\gamma/16}\le1/16`$ implies $`u\le 2^{-95}`$. [IS-BRIDGE and IS-PHASE](../../branches/interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

Let $N$ be the selector count and $`Z_b(u)`$ the isolated partition for homogeneous selectors $b$ with penalty $u$. At fixed other bits, changing a minority set of size $j$ from its majority word incurs at least $`(Jh-B)j\ge j`$ additional violations, using selector expansion and the work-occurrence bound. Summing $u^V$ over all selectors thus costs at most $`(1+u)^N[Z_0(u)+Z_1(u)]`$, with either deterministic tie convention. At zero selectors each nonzero source bit, auxiliary gate bit and reward bit incurs a distinct violation, giving $`Z_0(u)\le(1+u)^{2N}\le2^N`$.

At active selectors, fix an edge's input pair. Three of its four clauses have a true tail and each contributes $1+u$ on summing its private auxiliary. The fourth contributes $1+u^2$ for the correct output and $2u$ for the incorrect output. This follows from the four rows enforcing $`s_C=t\land\neg\ell_1`$ and the final clause $`\neg s_C\lor\ell_2\lor\ell_3`$. Summing the two outputs gives $(1+u)^5$. The inputs are shared consistently and all edge outputs are private to their four clauses, so $`Z_1(u)=2^{N+n}(1+u)^{5|E|}`$. [Gate packet identity](../../branches/gate-packet-spin-proposals.md#the-clause-weights-and-a-connected-circuit-proposal)

Let the clean event mean all selectors are active and $V=0$, with arbitrary physical spins. It has weight $`2^{N+n}U_*`$. Conditional on it the original source law is exactly $`\mu`$. Its physical mass $`\alpha`$ satisfies

```math
 \alpha\ge \frac1{2\rho^2(1+u)^{N+5|E|}}
 \ge \frac1{4(1+2^{-95})^{276n}},
```

because $`N\le16m=64|E|`$ and $`|E|\le4n`$. In particular the source marginal $`\pi_{\rm src}`$ dominates the subprobability $`\alpha\mu`$ at every word. Cauchy–Schwarz on each projection fiber and Jensen's inequality for $`t\mapsto t^{-2}`$ give

```math
 C(\pi,q)\ \ge C(\pi_{\rm src},Q)\ \ge\space
 \alpha^2\mathbb E_\mu\!\left[\left(\sqrt{Q/\mu}\right)^{-2}\right]
 \ \ge\ \alpha^2/H(\mu,Q)^2 .
```

The expectation is over the support of $`\mu`$. Since $`\log_2(1+u)\le 2u`$ and $`1/60-1104\cdot2^{-95}>1/64`$, this proves the theorem.

[Source line 2138](../../branches/sampler-counterexamples.md#L2138)

- A component with a balanced cut of nonnegative rank $r$ counts as $r$ products. This includes sampling the two sides independently given an $r$-valued interface, even with the partitions and both conditional laws tailored to the full formula. A mixture of such models uses the sum of their component ranks as $R$.
- A one-pass generator in a clause-chosen **fixed** output order counts by the number of states retained when half the vertex bits have been emitted, provided future outputs are conditionally independent of past outputs given that state. A nonnegative binary tree tensor network with source variables on leaves counts by the dimension of a bond separating a balanced vertex set. Such an edge exists by the vertex-weighted centroid property on a degree-three tree. Mixtures can use different orders and trees.
- A smooth decomposable probability circuit of $S$ gates with nonnegative unary tables, nonnegative weighted sums on identical scopes, and binary products on disjoint scopes counts as at most $S$ products. The circuit may share gates and choose its structure from all clauses. Starting at the root, expand every sum and follow the child containing more vertex bits at each product, accumulating the other child in an outside factor. Stop when the count first falls to at most $2n/3$. It then exceeds $n/3$, as the preceding product had more than $2n/3$ bits. All paths stopping at the same gate multiply its function by a sum of nonnegative functions on its complement. Grouping by stopping gate and normalizing each nonzero product gives the mixture. Auxiliary variables in a joint circuit can first be summed out at their unary leaves by smoothness and decomposability. This proves $`C\ge2^{n/64}/(16S)`$ even for unstructured circuits. The argument uses the standard balanced-product decomposition, here with weight only on vertex bits. [de Colnet and Mengel, Theorem 2](https://proceedings.kr.org/2021/20/kr2021-0020-de-colnet-et-al.pdf)


**A sampler that carries the shared inputs.** On the homogeneous active isolated source, draw $`x_v`$ independently fair, then set each $`o_e=x_v\oplus x_w`$ with an independent flip of probability $`p=2\lambda/(1+\lambda)^2`$. This gives the exact source law and has an $O(n)$-factor evaluable probability. Reusing the sampled vertices conveys linearly many bits across the cuts above. The full physical guarantee additionally requires the selector and bridge analysis appropriate to the chosen strengths. The counterexample concerns the indicated second-moment guarantee at the gap-source interface. A guarantee only on a specified outer PCP image, or a variance claim for the single named observable, requires further evidence. [Constructive physical proposals](../../branches/gate-packet-spin-proposals.md)

[Source line 2146](../../branches/sampler-counterexamples.md#L2146)

The cut bound also holds on the image of a specified reduction from arbitrary SAT. Start with any perfect-completeness bounded-occurrence gap-3SAT reduction, remove unused variables and handle empty clauses in the usual fixed trivial instances. Let its output $F$ have $`m\ge1`$ nonempty clauses, $`v\le3m`$ variables $`z_i`$, and NO gap $`\gamma`$. Keep every old clause. Choose $`n=\lceil\sqrt{1024m}\rceil^2`$ fresh vertex bits, append the expander packets above and, for each old variable $`z_i`$, append one four-clause XOR packet with parents $`z_i,x_i`$ and a fresh output. Use distinct vertices $`x_i`$. Thus $`1024m\le n\le1089m`$, and $`m'=m+4(|E|+v)\le16n+13m\le17437m`$. Each old variable gains four occurrences. All components are joined through genuine constraints to the expander. An old word has a unique consistent vector of new outputs for each value of the $n$ free bits. Every satisfying old word therefore has $2^n$ satisfying extensions. An old gap-NO gives at least $`\gamma m`$ violations on every extended word, a fraction at least $`\gamma/17437`$. Choose the compiler constants once for this gap. [Bounded-occurrence gap source and fixed spin parameters](../../branches/interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

**Bound on every YES.** If the proposal marginal on the new expander vertices and their edge bits belongs to the $R$-component class above, then

```math
                         C(\pi,q)\ge 2^{n/100}/(16R).
```

In particular the conclusion holds for every smooth decomposable nonnegative circuit of $R$ gates on the entire instance, by marginalizing the old variables and the attachment outputs. No assumption on the number or arrangement of old solutions is needed.

In the clean event the expander codeword has law $`\mu`$, since the number of possible old satisfying words is independent of the new input. The clean weight is at least $`2^{N+n}U_*`$. At penalty $u$ each old clause contributes at most $1+u$ when its private gate is summed at active selectors. The summed new packet contributes exactly $(1+u)^5$ for every pair of parents. Consequently

```math
 Z_1(u)\le 2^{N+n+v}(1+u)^{m+5(|E|+v)},\qquad
 \alpha\ge\frac{2^{-v}}{4(1+2^{-95})^{293n}} .
```

Here $`N\le16m'\le272n`$, $`m+5(|E|+v)\le21n`$, and the passive and minority bounds are those proved above. Applying the affinity estimate loses at most $`2v\le 6n/1024`$ bits in the exponent from this additional factor in $`\alpha^2`$. The inequality $`1/60-6/1024-1172\cdot2^{-95}>1/100`$ proves the claim. This covers the stated postcomposition of any such outer reduction. Membership in the original reduction's unmodified image remains a separate question.

There is a direct proposal for the new homogeneous active variables given any proposal for the old ones. Sum all appended outputs analytically, draw the $n$ independent fair vertices, then generate every edge and attachment output with the exact independent flip probability $p$. The constant row sums preserve the old normalized active source law on $z$. The conditional draws are exact under that law, so the combined relative second moment equals the old source proposal's relative second moment by cancellation of the common conditional distribution. This gives a way to remove the cost of the appended constraints while retaining the actual residual SAT sampling problem.

[Source line 2165](../../branches/sampler-counterexamples.md#L2165)

Run these commands from the repository root. The second prints the ordered clauses in DIMACS. Variable IDs $`1,\ldots,n`$ are vertex bits and the remaining IDs follow the printed edge order.

[Source line 2172](../../branches/sampler-counterexamples.md#L2172)

Side two has 12 source variables, 32 clauses and 16 satisfying words. The checker exhausts all 1,536 balanced choices of vertex and edge sides and checks both decoders on every model. It also checks all 420 balanced vertex cuts at side three, all eight selected finite gate identities, and 64 physical bridge comparisons using integer matrices for the actual 341/342 interactions. At side 64 the generator prints 20,224 variables and 64,512 clauses. With $R=64$, the physical theorem gives **$`C\ge 2^{54}`$** there. This last number is a bound from the proof. [Generator and exact checks](../../experiments/sampler_cut_mixtures.py)

The two augmented commands apply the stated $`n=\lceil\sqrt{1024m}\rceil^2`$ rule to two-clause sources. Their headers give 10,400 variables and 33,130 clauses on YES, and 10,398 variables and 33,126 clauses on NO. At side two the checker independently enumerates the same attachment on all assignments, finding 32 and zero models respectively. For every old word and every expander input it also checks an extension that attains the original violation count.

One explicit clause-dependent product proposal samples the inputs fairly, uses the correct noisy XOR on every edge internal to either side, and draws a fair output on every crossing edge, independently. If $b$ edges cross, its exact second moment against the homogeneous active source is $`[2((1-p)^2+p^2)]^b`$, by summing each edge error conditional on the input. At side two a horizontal bisection has $b=4$. At the illustrative penalty $`\lambda=1/8`$, enumeration gives $(8962/6561)^4$. Mixing the horizontal and vertical proposals with equal weights gives moment $688747536/17850625$ **against the uniform clean law**. These two finite computations use different explicitly specified targets. The theorem above supplies the full physical bound at the compiler strengths for both proposals.

[Source line 2184](../../branches/sampler-counterexamples.md#L2184)

On the full positive Margulis XOR ring let a clause-informed mixture of $R$ balanced-cut products draw the source bits. An arbitrary randomized rule may inspect the entire draw and change up to $n/100$ vertex and edge-output bits. Its full physical second moment is at least $`2^{n/2^{42}}/(16R)`$. A crossing matching yields more than $n/39$ independent fair common bits on the clean law, and each printed edit changes at most one of the two decoded words' bits. Tilting to the common diagonal and revealing dependent coordinate pairs bounds the affinity after repair. The decoded edit threshold is exactly $`\sqrt2-1`$ per common bit. On the printed side-two graph, correcting up to zero through four crossing outputs gives clean moments $16,16/5,16/11,16/15,1$. [Proof, exact scoped threshold and finite controls](../../branches/sparse-repair-xor-expander.md) · [Reproducer](../../experiments/sparse_repair_xor_expander.py)

[Source line 2188](../../branches/sampler-counterexamples.md#L2188)

Attach a Margulis XOR graph of $`n=\lceil\log_2(M+2)\rceil^2`$ fresh vertices to one old variable of a connected $M$-clause gap source using a single extra packet. On every YES the new clean code has physical subprobability at least $`(31/32)(1+2^{-94})^{-45n}`$ times its uniform law, even when old clauses have defects. Clearing only minority selector components touching the new controls and comparing weights at each fixed exterior removes any dependence on the old source size in this bound. A smooth decomposable proposal of size $S$ with $n/100$ adaptive edits thus incurs $`C\ge2^{n/2^{42}}/(2S)`$. Adding these clauses preserves the old minimum loss exactly. The same transfer works at every polynomial-time constructible square size $`\omega(\log M)=n=o(M)`$. [Proof, source construction and physical checks](../../branches/local-clean-xor-padding.md)

[Source line 2192](../../branches/sampler-counterexamples.md#L2192)

On compatible buffered layouts the exact unpadded old law has bounded second moment against the padded old law on both promises. A connected contradictory-unit cycle nevertheless has an all-one atom with padded-to-unpadded likelihood ratio at least $`2^{0.99n}/4`$. The active phase is common at that atom and exponentially rare overall. One $`2^{-p}`$ branch enumerating the padded active weights corrects the pointwise loss at expected polynomial cost for $p$ old bits. [Construction, two-word matrix test and correction](../../branches/comparing-the-old-word-before-and-after-xor-padding.md)

[Source line 2198](../../branches/sampler-counterexamples.md#L2198)

**Sampler and bound.** Let $`\pi`$ be the full positive ring law with the original fixed strengths on the connected $n=s^2$ vertex source. Write $P$ for its marginal on the vertex and edge-output bits. A proposal $q$ has source marginal $`Q=\sum_{j=1}^R w_jQ_j`$. Component $j$ partitions those bits across two sides with between $n/3$ and $2n/3$ vertices on each. It chooses a finite-dimensional pure state across that cut. Each side measures its own systems to print all its local bits. The cuts, states, mixing probabilities and measurements may use every clause. Local ancillas, hidden outcomes and private randomness are arbitrary. All resources shared between the sides enter the component label or the state. The full proposal may use any conditional completion on the remaining physical variables. Local generation of a joint law from a shared quantum state is the correlation-complexity model of Jain, Shi, Wei and Zhang. [Bipartite correlation complexity](https://arxiv.org/abs/1203.1153)

For the Schmidt coefficients $`s_i`$ of one normalized component, define $`h_\beta=(1-\beta)^{-1}\log_2\sum_i s_i^{2\beta}`$. If every component has $`h_\beta\le h`$ for a fixed $`1/2\le\beta<1`$, then

```math
 C(\pi,q)\ \ge\ \frac1R
       \left(\frac{2^{n/40-h}}{8}\right)^{(1-\beta)/\beta}.
```

In particular, at order $1/2$ a Schmidt rank bound $r$ gives $`C\ge 2^{n/40}/(8Rr)`$ because $`(\sum_i s_i)^2\le r`$. Polynomially many components with $h=o(n)$ therefore have exponential second moment in $n$ and superpolynomial second moment in the indexed input length $`O(n\log n)`$. The conclusion for $`0<\beta<1/2`$ follows from monotonicity of Rényi entropy. A complex-amplitude tree tensor network with a balanced bond of dimension $r$ supplies one such rank-bounded component.

[Source line 2209](../../branches/sampler-counterexamples.md#L2209)

For any bipartite target $P$, let $`B_{ab}=\sqrt{P(a,b)}`$ and $`L=\|B\|_{\rm op}`$. This is exactly the maximum Hellinger affinity $`H(P,\ell\otimes r)`$ with a product law. The square roots of the two probability vectors are unit vectors, and replacing a maximizing pair of vectors by entrywise absolute values preserves optimality for $`B\ge0`$. A pure shared state with squared Schmidt coefficients of entropy $`h_\beta`$ obeys

```math
 H(P,Q_j)\le \big(L\,2^{h_\beta/2}\big)^{(1-\beta)/\beta}.
```

To see this, write the state as a coefficient matrix. Dilate the local measurements with effects $`E_a,F_b`$ by the isometries $`v\mapsto\bigoplus_a\sqrt{E_a}v`$ and $`v\mapsto\bigoplus_b\sqrt{F_b}v`$. The resulting amplitude matrix $M$ has the original singular values $`s_i`$ and outcome blocks satisfying $`\|M_{ab}\|_F^2=Q_j(a,b)`$. Set $`W_{ab}=B_{ab}M_{ab}/\|M_{ab}\|_F`$ on nonzero blocks and zero elsewhere. Then $`\mathop{\mathrm{Tr}}\nolimits(W^\dagger M)=H(P,Q_j)`$ and $`\|W\|_F\le1`$. In a bilinear form of $W$, replace each left and right block vector by its Euclidean norm. Since $`\|W_{ab}\|_{\rm op}\le B_{ab}`$, this gives $`\|W\|_{\rm op}\le L`$.

Take $`p=2\beta`$ and its Hölder conjugate $p'$. For $`p'\ge2`$ the singular values give $`\|W\|_{p'}\le\|W\|_{\rm op}^{1-2/p'}\|W\|_F^{2/p'}`$, with the operator norm at $`p'=\infty`$. Schatten Hölder applied to the displayed trace now gives the claim, since $`1-2/p'=(1-\beta)/\beta`$ and $`\|M\|_p=2^{(1-\beta)h_\beta/(2\beta)}`$.

At order $1/2$ there is also a pointwise statement. In the Schmidt basis let $`\ell_i(a),r_i(b)`$ be the individual basis states' local measurement probabilities. The triangle inequality for the measured amplitude and Cauchy–Schwarz give

```math
 Q_j(a,b)\le \left(\sum_i s_i\sqrt{\ell_i(a)r_i(b)}\right)^2
       \le \left(\sum_i s_i\ell_i(a)\right)\left(\sum_i s_i r_i(b)\right).
```

Normalizing each factor gives a product envelope with multiplier $`(\sum_i s_i)^2`$. Measurement in the two Schmidt bases attains the smallest possible multiplier for that diagonal law. Indeed any product envelope with multiplier $K$ has $`\sum_i s_i\le\sqrt K\sum_i\sqrt{\ell(i)r(i)}\le\sqrt K`$.

[Source line 2227](../../branches/sampler-counterexamples.md#L2227)

For each balanced cut we show $`L\le 2\sqrt2\,2^{-n/80}`$. Using the physical probabilities of configurations with defects gives a bound that works even for fixed $`\beta`$ arbitrarily close to one.

Decompose the normalized source marginal into subprobabilities $`P_0+P_1`$ according to the majority selector, assigning ties deterministically. Use the bridge comparison, minority-selector bound and clean partition contribution from the physical transfer above. At any fixed source word $x$, summing minority sets costs at most $(1+u)^N$ times the homogeneous weight with penalty $u$. Here $`u=\lambda\rho^{2a}\le2^{-95}`$, $`\rho^2\le2`$, $`N\le256n`$, and $`N+5|E|\le276n`$. The clean contribution is $`2^{N+n}U_*`$. Dividing by this lower bound on the actual partition gives

```math
 \|P_0\|_1 \le 2(1+u)^{256n}2^{-n},\qquad
 P_1(x)\le 2(1+u)^{276n}\nu_e(x),\qquad
 e=\frac{2u}{(1+u)^2}.
```

For the first inequality the homogeneous passive partition is at most $2^N$. For the second, each active four-clause packet has total factor $(1+u)^5$ when its output is summed. Its incorrect output fraction is exactly $e$ for either input parity. Thus under the normalized comparison law $`\nu_e`$ the vertices are independent fair bits and each edge prints their XOR with an independent Bernoulli($e$) error. [Bridge and partition estimates](../../branches/sampler-counterexamples.md#transferring-the-uniform-code-to-the-physical-ring) · [Active packet identity](../../branches/gate-packet-spin-proposals.md#the-clause-weights-and-a-connected-circuit-proposal)

Use the marked-vertex decoders above, retaining one distinct crossing edge per marked vertex. For the smaller vertex side $S$, the expansion estimate and maximum degree eight give

```math
 k\ge |\partial S|/8\ge (8-5\sqrt2)n/36>n/39 .
```

Indeed $`|S|(1-|S|/n)\ge2n/9`$. Each left label bit is the marked vertex bit, possibly flipped by the retained edge's error. The right label differs from the left precisely by that error. The vector of left labels is uniform even after all errors are fixed. The decoded $`\nu_e`$ law is therefore $`2^{-k}`$ times the transition matrix of $k$ independent binary symmetric channels. The entrywise square root has operator norm

```math
 \left(\frac{\sqrt{1-e}+\sqrt e}{\sqrt2}\right)^k .
```

[Source line 2247](../../branches/sampler-counterexamples.md#L2247)

For any product law the $`P_0`$ contribution to the affinity is at most $`\sqrt{\|P_0\|_1}`$. The $`P_1`$ contribution is at most $`\sqrt{2}(1+u)^{138n}`$ times the displayed norm. Use $`\sqrt{x+y}\le\sqrt{x}+\sqrt{y}`$, $`\log_2(1+x)\le2x`$ for $`x\ge0`$, and $`\sqrt e\le2^{-47}`$. The two decay exponents per vertex are at least $1/2-256u$ and $`(1/2-2^{-46})/39-276u`$, respectively. Each exceeds $1/80$.

On every component-specific cut apply the quantum affinity bound to this same $P$. Subadditivity of the square root and $`\sum_j\sqrt{w_j}\le\sqrt R`$ bound the mixture affinity. Grouping the other physical variables by their source word gives $`C(\pi,q)\ge C(P,Q)`$ by Cauchy–Schwarz. Jensen applied to $`(\sqrt{Q/P})^{-2}`$ under $P$ gives $`C(P,Q)\ge H(P,Q)^{-2}`$. A missing positive target atom gives infinite second moment. These inequalities prove the stated full-law bound.

[Source line 2253](../../branches/sampler-counterexamples.md#L2253)

Fix a cut and let $`U_A,U_B`$ be the binary row spaces of the two linear maps taking a free vertex word to that side's vertex and edge bits. Write $`t=\dim(U_A\cap U_B)`$. A basis of the intersection extends separately to bases of $`U_A,U_B`$. The common basis and the two extensions together form a basis of all $n$ vertex forms, since all vertex bits appear. In these local coordinates the uniform clean law $`\mu`$ has a shared uniform $t$-bit label $z$ and independent uniform private coordinates on each side. The product affinity is exactly $`2^{-t/2}`$ by the uniform-diagonal calculation, with equality for the two uniform local marginals.

For $`0\le b\le t`$, the minimum clean second moment across this cut using a single state of Schmidt rank at most $2^b$ is **exactly $`2^{t-b}`$**. The order-$`1/2`$ inequality gives the lower bound. To attain it, measure $b$ maximally entangled qubit pairs in the same basis, use their bits as the common prefix, and choose the remaining $t-b$ label bits independently on each side. Draw the private coordinates independently and invert the local changes of basis. Each clean atom receives $`2^{b-t}`$ times its target probability. At $b=t$ this constructs an exact clean sampler from the printed XOR constraints.

One can compute $t$ without building the codeword table. For side $A$ form the graph of edges whose **outputs** belong to $A$, retaining isolated vertices. Let $`c_A`$ count its connected components containing no vertex bit assigned to $A$. The kernel of the side's observation map consists of bits constant on each component and zero on those containing an assigned vertex. Hence its row rank is $`n-c_A`$, and $`t=n-c_A-c_B`$.

[Source line 2260](../../branches/sampler-counterexamples.md#L2260)

```math
 \sqrt{1-\epsilon}\,|0,0\rangle_A|0,0\rangle_B+
 \sqrt{\epsilon}\sum_{a,b}\sqrt{P(a,b)}\,|1,a\rangle_A|1,b\rangle_B .
```

On flag zero print a fixed source word, and on flag one measure the two data registers. The resulting law dominates $`\epsilon P`$ pointwise. Use the target conditional completion on the other physical sites. This gives $`C(\pi,q)\le1/\epsilon`$. The two flag sectors are orthogonal on each side, so the entanglement entropy is at most $`H_2(\epsilon)+\epsilon(n+|E|)`$ bits, where $`H_2`$ is binary entropy. With $`\epsilon=n^{-2}`$ this tends to zero while $`C\le n^2`$. The state uses the physical source probabilities and its completion uses the target conditionals. It establishes an existence counterexample to a bound based on von Neumann entropy alone. Efficient preparation on a general input is a separate requirement.

[Source line 2271](../../branches/sampler-counterexamples.md#L2271)

On side two, the 1,536 balanced allocations have shared dimension $2,3,4$ in 44, 392 and 1,100 cases. Direct enumeration of the proposal checks all 7,200 cut and rank combinations against $`2^{t-b}`$. At the illustrative error probability $49/625$, enumeration of all 4,096 source words gives the 256 decoded label probabilities and exact maximum product affinity $923521/1562500$ for the decoded pair. The same enumeration checks the flagged mixture on this noisy source. A separate rational calculation checks 432 Born probabilities with real rotations and complex relative phases. Rational root enclosures verify 216 order-$`3/4`$ bounds with projective and noisy local measurements. The fixed-strength physical exponents above follow from the inequalities, with their margins checked in rational arithmetic. [Born and cut checks](../../experiments/born_expander_cut.py) · [Source generator and physical bridge checks](../../experiments/sampler_cut_mixtures.py)

[Source line 2275](../../branches/sampler-counterexamples.md#L2275)

On every original-strength ring, full importance moment at most polynomial $B$ forces $`\Omega(N/B)`$ bits of classical mutual information between the output records across a balanced selector cut. With interactive local measurements this information is at most the initial pure-state entanglement plus the entropy of the public transcript. The optimal combined budget of entanglement plus expected bits is $`\Theta(N/B)`$. With a product start the optimal prefix-free expected length is $`\Theta(\max\{1,N/B\})`$. A rare exact-target transfer attains the communication bound as a representation using access to the target law. [Proof and interactive controls](../../branches/communication-across-physical-selector-cuts.md)

[Source line 2279](../../branches/sampler-counterexamples.md#L2279)

On every original fixed-strength square-selector ring, including both gap-YES and gap-NO inputs, a component that splits the selectors nearly evenly and makes local measurements across that cut faces an exponentially small product affinity. The bound holds with the original source bits distributed arbitrarily between the parties. For polynomial mixtures, sublinear Rényi entanglement at any fixed order below one gives exponential full physical relative second moment. At order one, the least average von Neumann entanglement compatible with a polynomial moment budget $B$ is $`\Theta(N/B)`$ bits. A pure state with local flags attains the upper scale when exact target amplitudes are available. [Full statement, Schmidt truncation and physical controls](../../branches/entanglement-across-physical-selector-cuts.md)

[Source line 2283](../../branches/sampler-counterexamples.md#L2283)

Take $k$ vertex-disjoint equality triangles and join the last vertex of each to the first vertex of the next by one equality edge. Print two padded implications per edge. The resulting satisfiable source has $3k$ variables, maximum graph degree three and $8k-2$ clauses. Its isolated homogeneous active law $P$ gives a spin word weight $`t^{d(x)}`$, where $d(x)$ counts disagreeing edges and $`0\lt t<1`$ is fixed. The gate calculation gives $`t=2\lambda/(1+\lambda^2)`$ at physical body penalty $`\lambda`$. [Padded clauses and their active edge weights](../../branches/sampler-counterexamples.md#a-connected-source-with-two-concentrated-phases)

A component may use all clauses to select a spanning tree and individual nonnegative odds on its retained edges. Its zero-field law draws a fair root spin and independent disagreement bits on the tree. This includes limits with deterministic edges. For a mixture $Q$ with weights $`w_j`$ on $R$ such components, define

```math
  A(t)=\frac12\left(1+\sqrt{1-4\left[\frac{t(1-t)}{1+3t^2}\right]^2}\right).
```

```math
   C(P,Q)=\sum_x \frac{P(x)^2}{Q(x)}
    \ \ge\ \frac{A(t)^{-k}}{(\sum_j\sqrt{w_j})^2}
    \ \ge\ \frac{A(t)^{-k}}R .
```

Here $`A(t)<1`$ throughout the stated interval. At $t=2/5$ it is $36/37$. The bound grows exponentially with $k$ for polynomially many components.

**Optimal local affinity.** Every spanning tree retains all bridges and deletes one edge of each triangle. In the two retained disagreement bits the deleted disagreement is their XOR. The target probability table is $(1,t^2,t^2,t^2)/(1+3t^2)$ in order $00,01,10,11$. The product law of the two retained bits has square roots of its probabilities given by an outer product of nonnegative unit vectors. Its maximum affinity $`H(P,Q)=\sum_x\sqrt{P(x)Q(x)}`$ is therefore the top singular value of the entrywise square-root table

```math
              \frac1{\sqrt{1+3t^2}}
                  \begin{pmatrix}1&t\\t&t\end{pmatrix}.
```

The top squared singular value is $A(t)$ since the squared singular values sum to one and their product is $`[t(1-t)/(1+3t^2)]^2`$. Take $`r=2t/[1-t+\sqrt{(1-t)^2+4t^2}]`$. Both singular vectors are proportional to $(1,r)$ and both optimizing edge odds are $r^2$. Permuting which edge is deleted gives the same optimum. The square-root product calculation also underlies the bipartite affinity test elsewhere in this branch. [Product affinity](../../branches/sampler-counterexamples.md#from-a-product-affinity-to-a-bound-for-quantum-measurements) · [Wei and Goldbart, bipartite product overlap](https://doi.org/10.1103/PhysRevA.68.042307)

The root spin, the $k-1$ bridge differences and the $2k$ retained triangle differences are bijective coordinates on full spin words. In them $P$ factors into a fair root, independent bridge disagreements of odds $t$, and $k$ independent copies of the triangle table. The tree component factors in the same coordinates. Its affinity with $P$ is at most $`A(t)^{k/2}`$, attained by matching the bridges and using the local maximizing odds. The coordinates can change with the component. Subadditivity of square root gives $`H(P,Q)\le A(t)^{k/2}\sum_j\sqrt{w_j}`$. Applying Jensen to $`u^{-2}`$ with $`u=\sqrt{Q/P}`$ under $P$ proves the moment bound. A missing target word gives infinite cost.

For a single tree the second moment can also be minimized directly. If the two retained odds are $`x,y>0`$, the triangle cost times $(1+3t^2)^2$ is $`(1+x)(1+y)[1+t^4(1/x+1/y+1/(xy))]`$. Its logarithm is strictly convex in $`(\log x,\log y)`$ by the two strictly convex unary terms and the convex logarithm of the remaining exponential sum. It diverges at the boundary and is symmetric, so the optimum has $x=y=s$. Differentiating gives $s^3+t^4s^2-t^4s-t^4=0$, with one positive root by the single sign change. With this choice on each triangle and the exact bridge odds, the full single-tree minimum is

```math
  \left[\frac{(1+s)^2(1+2t^4/s+t^4/s^2)}{(1+3t^2)^2}\right]^k .
```

**Exact source sampler.** The triangle table can be drawn using a local activation of probability $4t^2/(1+3t^2)$. An inactive triangle writes two zero disagreements. An active one draws two independent fair disagreements. Draw the root and bridges from their laws above, then reconstruct all spins. This uses linear work and gives $C(P,Q)=1$. Conditional on all $k$ activations the draw is a tree law with fixed odds, so the construction also gives an explicit mixture using at most $2^k$ labels. Its independent local choices have a linear description.

**How many fixed activation patterns suffice?** At $t=2/5$ the sharp exponential rate for polynomial active second moment is $`I_*=h(12/37)-(16/37)h(3/4)=0.55819918\ldots`$ bits per triangle. The binomial layer of typical nonzero triangles gives the lower bound. A deterministic cover at each layer attains an inverse-polynomial likelihood ratio on every target word with at most $`(k+1)^2(k+2)2^{kI_*}`$ patterns. At $k=4096$, $`C\le4097^2`$ already needs more than $`2^{1964}`$ patterns. Exact sampling uniquely requires all $2^k$ in a fixed menu. The independent local activation sampler above generates their weights in linear time. [Rate proof and exact checks](../../branches/activation-patterns-on-triangles.md)

**Full physical transfer at specified fixed strengths.** Write $`G=1/A(t)>1`$. Fix any admissible clause repetition and its penalty $`\lambda`$ first. The selector equality multiplicity $J$ and spacer length $K$ can be chosen once, independently of $k$, so every full physical proposal with the stated tree-mixture source marginal has $`C(\pi,Q)\ge G^{k/2}/(4R)`$. Here are sufficient conditions in the ring compiler's notation. Put $`\xi=\lambda^{Jh-B}`$, with selector expansion $h$ and work occurrence bound $B=5$. Take $`\log(1+\xi)\le(\log G)/160`$. After that choose $K$ so $`D_0\log\rho\le(\log G)/160`$, where $`M\le D_0N`$ bounds the private edge count by the selector count and $`\rho=(1+2\cdot1024^{-K})/(1-1024^{-K})`$. Both choices can also meet the original compiler inequalities. [Ring weights and selector comparison](../../branches/interior-selector-marginal.md)

After common factors are removed, the active homogeneous contribution at any source word $x$ is at least $`b_-^M Z_1P(x)`$. Here $`Z_1`$ denotes the isolated active partition. The full partition is at most $`b_+^M(1+\xi)^N(Z_0+Z_1)`$. At fixed nonselector bits a minority selector set $S$ costs at least $`(Jh-B)|S|`$ isolated violations, yielding the stated binomial factor. The satisfiable source gives $`Z_1\ge 2^N`$ and $`Z_0\le(1+\lambda)^{2N}\le 2^N`$. Also $`N=\lceil\sqrt{11k-2}\rceil^2\le20k`$ for large $k$. Thus the physical source marginal dominates $`\tfrac12G^{-k/4}P`$ pointwise. Projecting the second moment to the source proves the claim for every completion to selectors, auxiliary bits and physical spins. The active bound holds for every fixed $`0\lt t<1`$. The full physical bound above uses the two stated strength inequalities.

[Source line 2325](../../branches/sampler-counterexamples.md#L2325)

A diamond has four spins $a,b,c,d$ and five equality edges $ab,ac,bc,ad,bd$. Join $k$ disjoint diamonds by single equality bridges into a path. The connected source has $4k$ variables and $12k-2$ padded implication clauses. Give each disagreeing edge active weight $`t\in(0,1)`$ and each agreeing edge weight one. Write $`D_i=a_i\oplus b_i`$ for the shared-edge disagreement. [Paired clause factors](../../branches/sampler-counterexamples.md#a-connected-source-with-two-concentrated-phases)

At fixed $a,b$, summing either outer spin gives $`h_0=1+t^2`$ when $D=0$ and $`h_1=2t`$ when $D=1$. The two outer spins are conditionally independent. Let $`r=h_1/h_0=2t/(1+t^2)<1`$. An isolated triangle assigns disagreement odds $v=tr$, while the diamond assigns odds $o=tr^2$. The shared edge is charged once and each incident outer spin contributes one factor $r$.

For arbitrary bridge attachment sites, take a fair global spin, both outer spins relative to $`a_i`$ in every diamond, all $`D_i`$, and every bridge disagreement as coordinates. They determine the entire spin word uniquely by propagation along the path. The bridges are independent with disagreement probability $t/(1+t)$, and block-relative coordinates are independent between diamonds. Given agreement on the shared edge, an outer spin differs from $`a_i`$ with probability $t^2/(1+t^2)$. Given disagreement, it is fair. Consequently multiplying the isolated-triangle shared odds by $r$ and using these conditionals samples the full active source exactly in linear many local draws. Its probability at any word is the product of the displayed factors. A rational $t$ gives an exact rational implementation.

If the proposal uses the isolated-triangle odds $v$ and gets the bridge and outer-spin conditionals exactly right, its full active reverse importance moment is

```math
  C(P_{\rm act},Q_{\rm iso})
     =\left[\frac{(1+v)(1+o^2/v)}{(1+o)^2}\right]^k
     =\left[1+\frac{tr(1-r)^2}{(1+tr^2)^2}\right]^k .
```

This grows exponentially for every fixed $`0\lt t<1`$. At $t=2/5$ the shared-edge odds are $8/29$ and $160/841$ respectively, and the moment is $(1020793/1002001)^k$.

In fact this is the **minimum** active moment among all source laws whose disagreement probabilities at every reachable discrepancy prefix are at least $`q_*=v/(1+v)`$. Project to the $`D_i`$. The target's next-bit probability is $`p=o/(1+o)\lt q_*`$. For probabilities $`p\lt q`$ the one-bit moment is

```math
             f(p,q)=\frac{p^2}{q}+\frac{(1-p)^2}{1-q}
                    =1+\frac{(q-p)^2}{q(1-q)} .
```

It decreases with $p$ and increases with $q$ on this range. Summing over the last discrepancy at each prefix therefore multiplies the lower bound by $`f(p,q_*)`$. Iterating proves the claim, with infinite cost if any required word is missed. The isolated-triangle construction attains equality because its other conditionals agree.

[Source line 2352](../../branches/sampler-counterexamples.md#L2352)

Attach both adjacent bridges of every diamond at its designated shared endpoint $`a_i`$. Use the original physical strengths with body penalty $`\lambda\le2^{-96}`$ and $`t=2\lambda/(1+\lambda^2)`$. Let $P$ be the physical source marginal conditioned on the active selector majority. Conditional on all spins outside $`b_i,c_i,d_i`$, including $`a_i`$, the odds that $`D_i=1`$ under $P$ are at most $2o$.

Indeed require the three source-pin selectors of the unfixed spins and all ten internal clause selectors to be active. At each complete source word the active-majority conditional probability of an exception is at most $13/396$ by the fixed-word minority-component estimate. Hold the remaining Boolean variables fixed except for the three unfixed spins and the ten local gate bits. On the good selectors the isolated ratio after summing the wings and gates is $o$. No source bridge touches a changing spin. Across this local sum only the $`53a_{\rm rep}`$ private controls for the three pins and fifty gate body clauses can vary. The bridge factor has span at most $`\rho^{106a_{\rm rep}}\le1.01^{18}`$, since $`D_0\ge6a_{\rm rep}`$ at the original strengths. Summing the remote choices and restoring exceptional selectors costs at most a further $396/383$ at the level of odds. The product is strictly below two. [Local selector and bridge comparison](../../branches/interior-defects-after-a-joined-cluster-sweep.md#a-physical-conditional-odds-estimate)

After conditioning only on previous discrepancies, averaging retains the target probability ceiling $`p_*=2o/(1+2o)`$. Under the exact passive source product the disjoint endpoint pairs have independent discrepancy probability $`t/(1+t)\ge q_*=2t^2/(1+3t^2)`$. The inequality reduces to $`t(1-t)^2\ge0`$. The isolated-triangle rule has discrepancy probability exactly $`q_*`$, so an arbitrary mixture retains the same floor after each prefix. Repeating the one-bit moment argument yields, for any physical completion and all sizes where the compiler's phase guarantee applies,

```math
 C(\pi,Q_{\rm full})\ge(31/32)^2
      \left[1+\frac{(q_*-p_*)^2}{q_*(1-q_*)}\right]^k
       \ge (31/32)^2(1+t^2/2)^k .
```

The phase factor comes from pointwise domination of the projected conditional law by the physical law with weight at least $31/32$. At original strengths $`p_*\le8t^3\le q_*/4`$ and $`q_*\ge t^2`$. The logarithm of the first base is $2t^2+O(t^3)$ as $`t\to0`$. This comparison covers every proposal with the stated prefix floor. The exact active sampler uses a smaller shared-edge probability. Its full fixed-strength physical moment requires a separate comparison.

The checker enumerates 26,160 spin-word probabilities and fifteen exact active moments, including different bridge attachment sites. A finite control sums 65,536 selector/source terms on a 13-selector cycle with padded gates, integrated rewards and a synthetic gate-dependent bridge multiplier of span $65/64$. It checks all sixteen pin-event bounds, both shared-edge odds and 276 adaptive discrepancy paths. [Reproducer](../../experiments/diamond_separator_moments.py)

[Source line 2368](../../branches/sampler-counterexamples.md#L2368)

For every sufficiently long anchor-joined diamond chain there is a legal ordering of the two padded clauses on each equality such that every mixture of the exact active and passive source laws has full physical $`C\ge e^{\Omega(k)}`$ at the original strengths, even with the exact conditional on all other variables. Flipping a long monochromatic run of complete diamonds moves one bridge wall and preserves all labelled within-diamond relative spin patterns. The inactive source pins bias its orientation by an amount detectable across disjoint windows. The same layout rules out every law with uniform bridge-wall locations conditional on their number and the within-diamond patterns, with arbitrary global lift. A rational uniform source field on the corrected chain passes this event and has a two-state anchor transfer. [Proof and checks](../../branches/corrected-diamonds-in-the-physical-source.md)

[Source line 2376](../../branches/sampler-counterexamples.md#L2376)

Let $G$ be the degree-eight Margulis–Gabber–Galil multigraph on the $n=s^2$ vertices of a square torus, $`s\ge4`$. Omit loops and retain parallel edges with their multiplicities. Fix vertex identifiers, clause order, selector allocation and physical wiring independently of the signs. Choose $`h\in\{0,1\}^n`$. Each edge $ij$ carries the sign $`\sigma_{ij}=h_i\oplus h_j`$. Put $`b=x_j\oplus\sigma_{ij}`$ and print the two clauses

```math
 (\neg x_i\lor b\lor b),\qquad (x_i\lor\neg b\lor\neg b).
```

Here $b$ is a literal on $`x_j`$. Connectivity leaves exactly the two source models $`h,\bar h`$. The degree and raw literal occurrence count are bounded uniformly. The adjacency bound $`5\sqrt2`$ gives $`|\partial D|\ge\beta |D|`$ for $`|D|\le n/2`$, with $`\beta=(8-5\sqrt2)/2>9/20`$, by applying the Laplacian bound to the centered indicator of $D$. Dropping loops preserves cuts. Every balanced separator has linear size by expansion and bounded degree, and the clause incidence graph contains the underlying expander as a minor. The source itself therefore has growing treewidth. [Formalized construction and spectral bound](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html)

[All notes](README.md) · [Full source](../../branches/sampler-counterexamples.md) · [Part 1](sampler-counterexamples-1.md) · [Part 2](sampler-counterexamples-2.md) · **Part 3** · [Part 4](sampler-counterexamples-4.md)
