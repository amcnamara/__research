# Partitioning the 24 physical XOR writes after reading their parents

At **every original fixed choice** of body repetition \(a\), selector coupling \(J\) and spacer length \(K\), the connected path of \(k\) XORs with 24 printed outputs per edge admits a deterministic legal layout with the following property. In component \(j\) a proposal may draw the entire parent vector from any law, including its exact physical marginal. Before each block it uses the parents, the printed layout and all earlier outputs to choose a partition of the 24 sites into at least two nonempty parts. It draws the parts independently, using an arbitrary joint law within each part. The order of distinct blocks may also depend deterministically on this history. After the last block it may use the exact physical completion. For a mixture with weights \(w_j\) its full relative second moment satisfies
\[
 C(\pi,Q_{\mathrm{full}})\ \ge\
       \frac{(31/32)^2\exp(c_{a,J,K}k)}{(\sum_j\sqrt{w_j})^2}
                      \qquad(k\ \text{sufficiently large}).                 \tag{1}
\]
In particular this covers all history-dependent matchings with arbitrary two-copy tables, as well as a single group of 23 copies and one independent write. One connected tree of conditional covariances obstructs **all** proper partitions at the same physical prefixes.

The proof adapts the two-replica comparison for joined equality expanders. The available donor bits here are parents supplied before the first output. The selector patch holds every clause and pin for a whole 24-copy block. This also gives the full-strength conclusion for independent writes. The earlier two-regime construction gives a quantitative buffered exponent on a different layout. [Joined-expander comparison](pairwise-sources-on-joined-expanders.md) · [Parent-conditioned independent writes](independent-xor-writes-given-the-actual-parents.md) · [Original compiler](interior-selector-marginal.md)

## Assigning the roles and true buffers

The \(k+1\) parents and \(24k\) output variables use \(25k+1\) variable-pin slots. Each output has four output-first XOR clauses, with a distinct selector slot for each. The selector graph has \(N=\lceil\sqrt{121k+1}\rceil^2\) vertices and degree at most eight, including multiplicities after loops are dropped. Write \(h_0>0\) for its edge expansion and \(\lambda=((15\cdot341+3)/(15\cdot341+5))^a\) for the original scalar penalty. The compiler bounds imply \(Jh_0-5\ge1\) and \(\lambda\le2^{-96}\). On this satisfiable path the physical active selector majority has probability \(1-\exp[-\Omega(k)]\), in particular at least \(31/32\). Use \(P\) for the physical law conditioned on that majority.

Choose fixed integers \(r,L\) as below. Reserve \(m=\lfloor c_1k\rfloor\) disjoint parent edges of the source path. For each, take a connected 120-vertex seed in the selector graph. Put the 24 distinct output pins on the first 24 vertices of a breadth-first traversal, retaining its 23 connecting tree edges. Put the 96 associated clause selectors on the remaining seed vertices. Let \(V\) consist of the seed and its radius-\(r\) neighborhood. Reserve also its outer layer. Give every additional vertex of \(V\) the pin role of a distinct *parent* of the path. All parents will be observed. Keep the measured selector outside these neighborhoods.

List every individual private edge of every gate, pin and reward hosted in \(V\), including the tails of its gate clauses. Include the two implications, with all their repetitions, for every native selector edge incident to \(V\). There are at most \(D=a(7+16J)B\) listed letters per patch, where \(B=120\sum_{i=0}^r8^i\) bounds \(|V|\). Place the list contiguously on the physical ring, with a run before its first letter, between each two letters and after its last. Make each run from all \(a\) original pin repetitions of each of \(\lceil L/a\rceil\) distinct donor parents. A donor parent at zero makes every such letter true for *both* values of its selector. Place these donor pin hosts outside all reserved neighborhoods. Require at most \(d=(D+1)\lceil L/a\rceil\) donor parents for each patch. If a list uses fewer, designate enough additional distinct parents to make a set of \(d\) prescribed zeros. Leave their other occurrences in their original clause packets.

These choices are possible at a fixed positive \(c_1=c_1(a,J,K)\). Take greedily separated seed starts at mutual distance greater than \(2(r+120)+2\), excluding the measured selector and its corresponding fixed neighborhood. Each start removes at most a fixed number of candidates. The first 120 breadth-first vertices fit inside distance 119 and their first 24 form a connected tree. Use distinct parent vertices for the tested endpoints, the additional interior roles and the \(d\) donors. Their required number is at most \(m(2+B+d)\), smaller than \(k+1\) for small enough \(c_1\). Disjoint tested edges can be chosen first from every second edge. Reserve enough remaining selector slots for all other parent pins and assign the remaining clause and variable roles bijectively, with the prescribed padding. Take the probe and its exceptional connector outside the lists. Lexicographic ties complete the construction. All runs use original private edges, at the original spacer length.

A tested block is eligible if its two parents are \(0,1\) in this order and all its designated donors are zero. At fixed values of the other Boolean and ternary variables, a parent flip changes at most \(193a\) private factors of value 341 or 342. The one pin and the four possible tails on each of at most 48 incident copies suffice for this count. Active-majority conditioning preserves this flip. Either bit value therefore has conditional probability at least \(e_0=[1+(342/341)^{193a}]^{-1}\), also after arbitrary other parent observations. The eligibility patterns use disjoint parent sets. Revealing these sets successively gives conditional success probability at least \(b=e_0^{d+2}>0\) at each one. The lower binomial tail bound yields
```math
             P_H\{\#\mathrm{eligible}<bm/2\}\le e^{-bm/8},              \tag{2}
```
where \(P_H\) is the parent marginal. The same finite-energy calculation applies under the full law.

## A connected set of simultaneous conditional covariances

Fix **all** parents at a word making this block eligible, and fix arbitrary outputs on any subset of other complete blocks. Write \(\mu\) for the resulting active-majority physical law after integrating ternary spins. The observed parents make the donor runs true irrespective of all other observations. For the true and false positive transfer matrices \(T,F\), let \(\Lambda,u,v\) be the Perron eigenvalue and right and left eigenvectors of \(T\), with \(v^\top u=1\). Define the local scalar penalty \(t=(v^\top F u/\Lambda)^a\). For \(\rho=(1024^K+2)/(1024^K-1)\), one has
\[
              \lambda\rho^{-2a}\le t\le\lambda\rho^{2a}\le2\lambda.
\]
Entrywise \(\Lambda^{-\ell}T^\ell\to uv^\top\), a strictly positive matrix. At the fixed \(K\), choose \(L\) sufficiently large to replace all the runs **of this patch alone** by their Perron projectors, with a factor \(e^{\pm\eta}\) on each unnormalized Boolean atom. This uses at most \(D+1\) entrywise comparisons in a positive matrix trace. After normalization the law \(\widetilde\mu\) differs from \(\mu\) by factors \(e^{\pm2\eta}\). All listed edges are now scalar, with penalty \(t\) per violated body clause. The exterior ring factor can depend arbitrarily on the remaining physical variables. It touches the patch through the exterior selectors or the fixed parents. [Transfer comparison and activity](pairwise-sources-on-joined-expanders.md#the-scalar-law-inside-an-eligible-pairs-patch)

Define the reference \(\nu\) using exactly these scalar factors in \(V\), with exterior selectors fixed to one, the same parents, and the 24 current outputs free. Sum the private gates and rewards. For an output \(o\), denote its pin selector by \(T_i\) and the selector of its matching parent-row clause by \(S_i\). The other three tails are true. Since the actual parent XOR is one, the integrated factor is
\[
     (1+t)^3(1+t^2)\,t^{(1-T_i)o}
                      z^{S_i(1-o)},\qquad z=2t/(1+t^2).                \tag{3}
\]
Indeed the mismatched rows sum to \(1+t\) each. In the matching row the two gate values give \(1+t^2\) or \(2t\), according to the demanded Boolean guard and the output. Thus both the pin and matching-row interactions with \(o\) are attractive. Native equalities are attractive, rewards sum to unary factors, and the additional interior roles all give unary factors at the observed parents. This proves positive association for the entire wired binary law. [Gate identity and binary association proof](independent-xor-writes-given-the-actual-parents.md#selector-attraction-after-conditioning-on-the-entire-parent-vector)

Here is a uniform covariance bound independent of \(r,L\). Set \(\ell=t^{8J+2}/8\), \(\epsilon=\ell/(1+\ell)\) and \(\delta=(t^{-1}-1)\epsilon^2\). Every one-site conditional puts at least \(\epsilon\) on each value. A selector has at most eight native neighbors, one reward and one hosted role. Their smaller factors in a flip ratio are at least \(t^{8J},1/2,t\) respectively. An output has just its two factors in (3), each of ratio at least \(t\) in the smaller direction. For a pin interaction or a native equality, the cross odds \(A\) are at least \(t^{-1}\). The conditional one-probabilities across that edge satisfy \(p_1-p_0=(A-1)p_0(1-p_1)\ge\delta\). For the conditional mean \(f_v\) at a site \(v\) and such a neighbor \(u\), \(f_v-\delta X_u\) is increasing in all other spins. By positive association, for \(i\ne v\),
\[
        \operatorname{Cov}_\nu(X_i,X_v)
        =\operatorname{Cov}_\nu(X_i,f_v)
        \ge\delta\,\operatorname{Cov}_\nu(X_i,X_u).
\]
Apply this down \(o_i,T_i,T_j,o_j\) for every pin-tree edge \(ij\). All 23 output pairs at the same prefix therefore have
\[
          \operatorname{Cov}_\nu(o_i,o_j)\ge
                      \gamma=\epsilon(1-\epsilon)\delta^3>0.            \tag{4}
\]

## Keeping the exterior physical

For clarity, apply the joined-expander exchange with this seed of size 120 and the entire output block. In two independent replicas from \(\widetilde\mu,\nu\), extend the second selector word by ones outside \(V\). Let \(U\) be the component of the connected seed in the union of the seed and both sets of zero selectors. Put \(D_1=a(5+16J)+1\) and
\[
        \xi=\max\{\lambda^{Jh_0-5}\rho^{2D_1},\,t^{Jh_0-5}\}\le2\lambda.
\]
For any specified union of whole zero components of size \(j\), its event has probability at most \(\xi^j\) under either \(\mu\) or \(\nu\). Flip the specified set to one, holding all nonselector Boolean values fixed. The map is injective, preserves the raw observations, and preserves the active majority in the physical replica. Expansion removes at least \(Jh_0j\) equality violations, and the work clauses can gain at most \(5j\). In \(\mu\), deleting the bridges touching the changed private controls costs a factor at most \(\rho^{2D_1j}\). In \(\nu\) each component is contained in \(V\), and all its incident native edges have been included. Take \(k\) large enough for \(|V|<N/4\). [Original component deletion](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

If \(U\) has size \(j\), it contains whole zero components of both replicas and at least \(j-120\) zero vertices counted with multiplicities. Rooting at one seed vertex bounds the number of connected choices by \(8^{2(j-1)}\), via a depth-first traversal. There are at most \(4^j\) choices of the two masks inside a proposed set. Use independence under \(\mu\otimes\nu\) and the likelihood bound for \(\widetilde\mu/\mu\) once. The probability that \(U\) leaves \(V\) is at most \(e^{2\eta}\xi^{-120}\sum_{j\ge r+1}(256\xi)^j\). The probability that the first replica has at least \(N/4\) zeros outside \(V\) is at most \(e^{2\eta}2^N\xi^{N/4}\), by the same deletion applied to its entire minority set.

Otherwise interchange the selectors in \(U\), their hosted gate and reward bits and all 24 tested outputs. The union \(U\) and the exterior of the first replica stay fixed by this exchange. Every selector neighbor outside \(U\) is one in both samples. All factors touching a transferred output are hosted in the seed. The remaining interior pin roles refer to identical observed parents in the two samples. The first replica stays in the active majority because it has fewer than \(N/4\) zeros outside \(V\). Thus all constraints are preserved and the joint weight is unchanged. This involution interchanges the whole output block, giving a total variation bound on its marginal by the sum of the two bad probabilities. [Replica exchange](pairwise-sources-on-joined-expanders.md#comparing-a-physical-pair-with-the-wired-reference)

Choose \(r\) so the geometric tail with \(e^{2\eta}\le2\) is below \(\gamma/100\), then \(L\) so \(e^{2\eta}-1<\gamma/100\), then \(k\) large enough for the global tail to be below \(\gamma/100\). The gap in (4) was fixed before choosing \(r\). The actual conditional block under \(\mu\) is within \(3\gamma/100\) in total variation of the wired block. Each binary covariance changes by at most three times that distance. All 23 tree edges therefore retain covariance at least \(\gamma/2\) under \(P\), at every eligible parent word and every earlier block prefix.

This has a trajectory statement for the *unconditioned* physical law. In its filtration of all parents and successive complete outputs, the posterior probability of the passive majority is a nonnegative martingale with initial expectation \(\exp[-\Omega(k)]\). The probability that any of these posteriors exceeds \(\gamma/12\) is exponentially small by the maximal inequality. Off this event each physical conditional differs from its active conditional by total variation at most \(\gamma/12\). By (2), with physical probability \(1-\exp[-\Omega_{a,J,K}(k)]\) at least \(bm/2\) visited prefixes have **every** tree covariance at least \(\gamma/4\). The assertion holds for each specified predictable block order.

## Price of a partition

At an eligible block every proper partition cuts a tree edge. In a single component the two sides of that edge are independent given the parents and prior outputs, so the proposal covariance there is zero. The conditional total variation distance from \(P\) is at least \(\gamma/6\). Its square-root affinity is at most \(d_*=\sqrt{1-(\gamma/6)^2}<1\). The cut edge can depend on the past. Given the parents, backward summation of square-root trajectory weights charges this factor once at each eligible block. For a predictable order this follows also by normalizing each conditional square-root product to a distribution and taking the expectation of the product of the conditional affinities. Histories of zero affinity contribute zero.

For a component with any parent law, sum first over parent words with at least \(bm/2\) eligible blocks. These contribute at most \(d_*^{bm/2}\). The remaining words contribute at most $`\sqrt{P_H(\#\mathrm{eligible}<bm/2)}`$ by Cauchy–Schwarz. Consequently
\[
  H(P_{H,O},Q_{H,O})\le
       (\sum_j\sqrt{w_j})\,[e^{-bm/16}+d_*^{bm/2}] .                  \tag{5}
\]
Projection to \((H,O)\) decreases the relative second moment, the physical law dominates \((31/32)P\), and \(C(P,Q)H(P,Q)^2\ge1\). Since \(m=\lfloor c_1k\rfloor\), (5) proves (1). If each trajectory may instead use an arbitrary full-block table up to \(B_0\) times, replace the last exponent \(bm/2\) by \((bm/2-B_0)_+\). Every \(B_0=o(k)\) still gives exponential cost.

A shared label drawn afresh *inside* the block changes the law of the parts given the observed history. In fact \(2^{22}\) possible fresh labels suffice to represent any 24-bit law by paired writes. Draw the first 22 bits as a label, emit them deterministically, then use the conditional joint table for the last two. This construction concerns representation with the requisite conditional probabilities supplied. Formula (1) prices an initial mixture of complete policies.

## Quantitative control for adjacent tail repetitions

A second legal layout gives the more explicit exponent \(c_a1024^{-2K}\) throughout the buffered regime of the earlier parent-conditioned result. In each of the four parent-row clause types group one physical tail repetition from copy \(i\) with one from copy \(i+1\), for \(1\le i<24\). Each internal tail uses two distinct repetitions. Leave the remainder as single letters and insert \(\lfloor J/2\rfloor\) original selector-equality letters between units, as in the independent-write proof. There are at most \(480ak\) sensitive units and at least \(4aJN\) available buffer letters. For fixed parents just their matching row can generate a false tail. The homogeneous Perron projection multiplies its adjacent double failures by \(1+e\), where \(e=\Theta(1024^{-K})>0\), and leaves the separated scalar weights unchanged otherwise. [Scalar marker and parameter regime](three-rates-in-a-physical-xor-block.md#an-existing-tail-clause-records-the-parent-pair)

Write \(u=t/(1+t)\). Before the adjacent-pair factors, the matching gate \(G_i\) and error \(E_i=o_i\oplus h_j\oplus h_{j+1}\) have unnormalized weights \(1,t,t^2,t\) in the four combinations \((G,E)=(0,0),(0,1),(1,0),(1,1)\), respectively. Their sum is \((1+t)^2\). Thus \(G_i\) has probability \(u\) of being one and \(E_i\) is \(G_i\) flipped independently with probability \(u\). After including all markers the reference law of a block is
\[
 \Pr(G)\ \propto\ \prod_i u^{G_i}(1-u)^{1-G_i}
          \prod_{i=1}^{23}(1+eG_iG_{i+1}),\qquad
          E_i=G_i\oplus Z_i,\qquad Z_i\overset{\mathrm{iid}}{\sim}\operatorname{Bernoulli}(u).
\]
The same block normalizer at each parent case leaves the parent vector fair in the reference. Conditioned on parents the blocks are independent. For adjacent gates their table \(M\) has cross odds exactly \(1+e\), since summing either side of the chain supplies only a unary endpoint factor. Therefore
\[
   \operatorname{Cov}(E_i,E_{i+1})
       =(1-2u)^2 e M_{01}M_{10}\ge d_s=c_a1024^{-K}.
\]
The bound is uniform over all edges for small \(s=1024^{-K}\), since \(t\to\lambda\in(0,1)\) and \(e\to0\). Complementing both output labels preserves covariance. A conditional product across any proper partition has a rank-one cut-pair table. The comparison table has determinant at least \(d_s\) and operator norm at most one, so its distance from rank one is at least \(d_s\) in operator norm. Each conditional affinity is at most \(e^{-d_s^2/8}\). The previous buffered active/physical pointwise sandwich applies at each joint parent/output atom because its bounds on the number of units, true-run lengths, minority selectors and passive mass all apply to this layout. Choose \(J\) sufficiently large and admissible \(K\le b_aJ\) with \(b_a=\min\{(\ln 2)/2,h_0\ln(1/\lambda)\}/(4\ln1024)\). The per-block error is then below \(d_s^2/128\), giving \(C_{\mathrm{full}}\ge\exp(c'_a1024^{-2K}k-O_{a,J,K}(1))/(\sum_j\sqrt{w_j})^2\). The reference can be sampled and scored by a two-state transfer along the 24 matching gates. [Joint-atom sandwich](independent-xor-writes-given-the-actual-parents.md#a-marked-pair-for-every-parent-setting)

The checker sums the literal printed gates, builds explicit selector patches, tests all 23 tree-edge output marginals together and enumerates every proper partition of an eight-site tree. It sums two adjacent output tables on a finite three-copy ternary ring with its pin selectors and gate bits free. The replica test includes an outside interaction favoring unequal selectors, earlier pins and a summed future bit. The checker verifies 768 packet weights, 192 buffered traces, 690 wired edge covariances, 4,139 proper partitions and 4,980,736 weighted three-output exchanges. The 16 literal clamped-ring determinants at two spacer lengths are strictly positive. The finite ring and geometry fixtures use small multiplicities for direct tests of their respective calculations. The asymptotic theorem uses the original compiler strengths. [Exact controls](../experiments/partitioned_xor_writes.py)

    python3 -B experiments/partitioned_xor_writes.py
