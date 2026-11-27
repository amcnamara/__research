# Switching a cubic clause objective after finding exceptional sites

Take the original bounded-occurrence formula on proper signed ternary clauses. Write \(V\) for the number of violated clauses and \(s_i=(-1)^{x_i}\) for its old spins. Summing the Fourier expansion of each forbidden corner gives
\[
 8V=M+\sum_i a_i s_i+\sum_{i<j}A_{ij}s_i s_j+
                       \sum_{i<j<k} C_{ijk}s_i s_j s_k .
\]
All coefficients are integers, with polynomial total absolute weight. The quantity of interest is the actual raw loss of one shared old word. The known zero-pin test recognizes a switching that makes the entire cubic submodular. The parameter below finds a minimum set of sites whose values can be enumerated before that test. [Original source expansion](source-planar-residual.md#a-planar-source-quadratic-with-additional-parity-tests) · [Zero-pin test](signed-source-core-sampling.md)

## An exact pinning parameter and a word algorithm

For each pair set \(W_{ij}=\sum_{k\notin\{i,j\}}|C_{ijk}|\), indexing each unordered triple by its three sites. Call \(S\) admissible if there is one switching \(s_i=t_i v_i\) on the sites outside \(S\) making the restriction submodular for **every** assignment to the pins. The switching can be computed without a satisfying word. For each pair outside \(S\) the exact condition is
\[
                          t_i t_j A_{ij}+W_{ij}\le0 .
\]
Indeed, fixing all other spins, the signed mixed derivative in bit coordinates has the sign of the switched pair coefficient plus the linear combination of the remaining spins from triples containing that pair. Maximizing over all other coordinates gives this display, since distinct third sites are independent coordinates in this maximum. Requiring it for every setting of the pins and the other free coordinates tests submodularity in every fiber. Linear terms impose no demand.

If \(A_{ij}=W_{ij}=0\), print no edge. If \(|A_{ij}|\ge W_{ij}\) with \(A_{ij}\ne0\), demand \(t_i t_j=-\operatorname{sign}(A_{ij})\). If \(|A_{ij}|<W_{ij}\), put both opposite demands on the pair. The minimum number \(k\) of admissible pins is exactly the minimum number of vertices whose deletion leaves consistent signed demands. This can be computed in \(2^{O(k)}\operatorname{poly}(M+n)\) time. For example represent an inequality of bits by an edge and an equality by a two-edge path on a fresh internal vertex. Ordinary bipartiteness is then consistency of all surviving demands. An odd-cycle transversal deleting a new internal vertex can instead delete either old endpoint of that path. Restoring the internal vertex now adds at most a leaf, so the replacement costs no extra deletion. This also handles a pair carrying both demands. [Reed–Smith–Vetta, odd-cycle transversal](https://doi.org/10.1016/j.orl.2003.10.009) · [Single-exponential algorithms](https://www.sciencedirect.com/science/article/abs/pii/S0022000018307050)

The accompanying implementation works with the signed graph directly by iterative compression. When the previous solution plus a new vertex gives a deletion set \(X\) of size at most \(k+1\), enumerate for each of its sites the three states deleted, positive, negative. Check all edges inside the assigned part. The graph outside \(X\) already has a consistent signing. Relative to any such signing, each edge to an assigned vertex prescribes a component flip at its outside endpoint. A minimum vertex cut separating the sites forced to opposite flips is the fewest remaining deletions. Use vertex splitting with capacity one; infinite-capacity demand arcs allow a forced endpoint itself to be deleted by cutting its split edge. The remaining components then accept a common flip each. Conversely any extension avoiding further deletions in \(X\) must separate those two forced sets. Thus at most \(3^{k+1}\) minimum cuts per compression suffice.

Recover a switching by graph propagation. At each of the \(2^k\) pin assignments, minimize the actual switched cubic exactly and lift its word. For an explicit flow construction, expand that restricted cost in \(0,1\) coordinates. Each positive cubic coefficient \(w\) takes \(-w\) from the quadratic coefficient of each of its three pairs, using
\[
 w\big(xyz-xy-xz-yz\big)=\min_{h\in\{0,1\}}wh(1-x-y-z).
\]
Here the *residual* coefficient on a pair is its original coefficient plus the weights of its positive incident cubics. Submodularity makes this residual nonpositive by the mixed derivative test. Each negative cubic uses \(-wxyz=\min_h wh(2-x-y-z)\) with \(w>0\). All resulting pair coefficients are nonpositive. The identity \(-2xy=|x-y|-x-y\) converts twice the quadratic cost into one network cut with signed unary terms, which are handled by terminal edges and constants. Every auxiliary has its own minimum. Score the best recovered word on all original clauses. This is deterministic exact search for \(k=O(\log n)\), allowing many nonzero cubic coefficients on nonplanar graphs. The parameter optimizes a *common* switching across fibers. A different successful switching in each fiber could allow other pin sets. [Graph cuts for ternary energies](https://doi.org/10.1109/TPAMI.2004.1262177)

For a connected example with an unbounded number of necessary pins, start with a connected bounded-degree grid, or a bounded-degree expander, and use a private third variable \(z\) at each edge \(uv\). Print the nine proper ternary clauses realizing the cost \((1-x_u x_v)(1+z)\) by corner multiplicities. Their aggregate is submodular. At \(k\) distinct base sites attach disjoint fresh positive three-literal ORs, each on new bits \(a,b,c\). Join its site \(a\) to its designated base site by an equality preference. Express each of the two binary implications of this equality by two proper ternary ORs with opposite signs of the same fresh dummy. Their aggregate is exactly the equality loss. Every new positive triple has a frustrated triangle of pair-switch demands, independent of the base and the attachment. Hence at least one pin per new triple is necessary. Pin each \(a\); its two remaining ports have one consistent switch demand and their graph is disjoint from the base. The exact parameter is \(k\). Taking \(k=\lfloor\log_2 n_{\rm base}\rfloor\) retains polynomial word search on arbitrarily large graphs. Independent site switches and permutations of the printed lists may hide this presentation. [Original nine-clause packet](signed-source-core-sampling.md)

There is also a loss bound if some mixed derivatives are left positive. For any supplied switching put \(D_{ij}=[t_it_j A_{ij}+W_{ij}]_+\). Subtract \(\sum D_{ij}v_iv_j\) from the switched polynomial \(8V\). This gives a submodular cubic by the same derivative calculation. A minimizer of the corrected polynomial has original loss at most \(\min V+\sum D_{ij}/4\), since the correction varies by at most \(2\sum D_{ij}\). The correction minimizes the sum of absolute pair-only coefficient changes at the specified switching. Optimizing that sum over switches is a weighted signed pair problem: the smaller local value is \([W_{ij}-|A_{ij}|]_+\), and choosing the other switch product adds \(|A_{ij}|+\min(W_{ij},|A_{ij}|)\). This can itself be minimized on a planar demand graph. The found word can always be checked directly. Uniform guarantees on general gap sources are limited by the next example.

## A violated lattice rectangle on the original clauses

Suppose any two clauses share at most one site and the maximum site occurrence is \(D\ge1\). For **every** switching of the old sites and every submodular function \(G\) in that switching, including higher-order functions, the following bound holds on the original source, even after a branch pins \(k\) sites:
\[
    \omega(V-G)\ \ge\ \frac{\max(0,M-3Dk)}{128\lceil\sqrt D\rceil^2},
    \qquad \omega(H)=\max H-\min H.
\]
A witnessing lattice rectangle can be found from the source and switching in deterministic polynomial time without knowing \(G\). This applies to the existing high-girth gap lift without appending selectors. At fixed occurrence it excludes sublinear uniform error after sublinear pinning. Whether the displayed numerical lower bound exceeds a particular verifier's raw gap depends on its constants. [Complete linear-incidence gap image](source-incidence-powering.md#a-full-gap-image-with-prescribed-constant-incidence-girth)

First consider the untouched clauses on three free sites. Work in the specified switched signs, and independently label each free site \(A,B,C\) with probabilities \(\alpha,\alpha,1-2\alpha\), where \(\alpha=1/(8\lceil\sqrt D\rceil)\). Take the two words obtained by flipping class \(A\) or class \(B\) from the common lower corner, with fixed spins on \(C\). Their meet and join flip neither or both classes. The mixed difference, in the order meet plus join minus the two words, is half the sum of (i) all switched pair coefficients crossing \(A,B\) in \(8V\), and (ii) switched cubic coefficients with one site in each class, multiplied by the spin on their \(C\)-site. Every other character cancels. Maximize (ii) by choosing each \(C\)-spin independently.

Each untouched clause's three pair coefficients sum to at least \(-1\) in any switching because they are the three pair products of a sign triple. Each pair crosses with probability \(2\alpha^2\). For a site incident to \(d\) untouched clauses, conditional on its label \(C\), the other two sites of each incident clause straddle \(A,B\) with probability \(2\alpha^2\), independently across these clauses by the intersection hypothesis. If exactly one straddles, the absolute cubic sum at this site is one, regardless of signs. If there are \(M_0\) untouched clauses, their total expected mixed difference is at least
\[
 \alpha^2 M_0\big[3(1-2\alpha)(1-2\alpha^2)^{D-1}-1\big]
       \ \ge\ \alpha^2 M_0 .
\]
Indeed \(1-2\alpha\ge3/4\) and Bernoulli's inequality gives \((1-2\alpha^2)^{D-1}\ge31/32\). A clause touching a pin has at most two remaining sites. Its mixed difference is zero unless two such sites straddle \(A,B\), in which case it is at least \(-1\) in raw units. Its contribution thus costs at most \(2\alpha^2\) in expectation. Since \(M-M_0\le Dk\), the expected defect is at least \(\alpha^2(M-3Dk)\). The corresponding defect for \(G\) is nonpositive, while every rectangle for \(V-G\) is bounded by \(2\omega(V-G)\).

For derandomization use the computed crossing-pair contribution, one unit per \(C\)-site with *exactly* one straddling untouched incident pair (before the factor one half), and the actual two-site mixed differences from the restricted clauses. Their sum with the indicated factors lower-bounds the final maximized defect. At a partial labeling the straddling probabilities \(p_j\) for the partner pairs at a site remain independent, and the probability of exactly one is \(\sum_j p_j\prod_{i\ne j}(1-p_i)\). Multiply by the conditional chance that the site itself is in \(C\). Fix the three-valued labels to preserve or increase the conditional mean; then set the free \(C\)-spins from the true cubic coefficients. All probabilities are rational with polynomial bit length.

## A gap image far from every switched submodular surrogate

For each original signed clause on old literals \(l_1,l_2,l_3\) use three private selector bits \(h_1,h_2,h_3\). Print their positive 3OR. For each \(i\) print \((\neg h_i\lor l_i\lor z_i)\) and \((\neg h_i\lor l_i\lor\neg z_i)\) on a fresh \(z_i\). These seven proper clauses have total loss exactly
\[
       [h_1=h_2=h_3=0]+\sum_i h_i[\,l_i=0\,],
\]
independently of the dummies, on every word. Minimizing this expression in the selectors gives exactly the old clause loss at every old word. Thus the transformation preserves the raw minimum and perfect completeness, changes a fractional NO gap \(\gamma\) to \(\gamma/7\), and has bounded occurrence. A connected used incidence graph stays connected.

Take any pins on \(k\) printed sites, any assignment to them, and any switching on the remaining sites, even one chosen after reading the pin values. At least \(m-k\) selector triples of the \(m\) old clauses are untouched. On a common slice fix all remaining old bits and all dummy bits. Each implication cost is now a unary function of its selector. On each untouched triple consider its forbidden corner in the switched lattice. At least two of its bits have the same value. Take two words obtained from that corner by flipping, respectively, one of those two coordinates. Their meet or their join is the forbidden corner, the other extremum is its double flip, and neither of the two words is forbidden. Make these choices simultaneously on all untouched triples and keep the remaining selectors identical in the two words. The resulting \(x,y\) satisfy
\[
 V(x\wedge y)+V(x\vee y)-V(x)-V(y)\ \ge\ m-k
\]
in raw printed clause units. All unary costs cancel from this difference. With more pins the zero lower bound also applies.

For every function \(G\) submodular in this switched lattice, writing \(\omega(F)=\max F-\min F\) gives
\[
             \omega(V-G)\ge\max(0,m-k)/2 .
\]
Indeed the displayed defect for \(V-G\) is at least the one for \(V\) and is at most twice its oscillation. This applies to higher-order functions and to profiles obtained by minimizing a jointly submodular function over additional Boolean sites: choosing minimizing extensions of \(x,y\) and taking their meet and join proves submodularity of the profile. Thus exact submodularity in even one pinned branch on this full gap image requires at least \(m\) pins. A uniform comparison with oscillation below the original budget \(\gamma m\) requires \(k>(1-2\gamma)m\) on every output, including every YES. This is a bound on a uniform surrogate; an optimizer might find a good original word by other means.

## Which local LPs see the old variables on this image?

With a separate satisfying test table for each printed OR and agreement only on singleton marginals, the zero-loss projection onto the old marginals is the **whole cube**. Give the selectors the one-hot distribution uniform on their three positions and each dummy marginal \(1/2\). For each implication OR separately the sum of literal truth probabilities is \(2/3+\Pr[l_i=1]+1/2\ge1\). Such marginals always have a satisfying table: the convex hull of the seven nonzero Boolean triples is the unit cube intersected with the halfspace that their sum is at least one. Hence even pinning a completely false old clause, or the entire old word on a NO instance, preserves zero LP loss with these separate tables.

Suppose instead that the two opposite-dummy tests on the same scope share one table, equivalently both failures are minimized in the same local table. Require consistency on all scope intersections. The projection of zero loss is now given *exactly* by the ordinary fractional OR constraints
\[
          0\le p_v\le1,\qquad \sum_{i=1}^3\Pr_p[l_i=1]\ge1
                   \quad\text{for each old clause}.
\]
In a zero solution the selector marginals sum to at least one, and each \(\Pr[h_i=1]\le\Pr_p[l_i=1]\) because the implication is enforced within its common table. Conversely choose one-hot selector probabilities summing to one below these three respective bounds. Couple each literal to its selector by putting all selector-one mass on literal one and filling the remaining two cells, then choose its dummy independently and fairly. Different grouped scopes intersect only on singleton sites. This constructs the required consistent tables.

In particular every assignment to an independent set in the old primal graph extends to a zero-loss solution of this stronger LP even on NO. Set the other old sites fairly: every clause then has at least two fair sites and meets the displayed inequality. There is such a set of at least \(n/(2D+1)\) old sites by greedy selection at maximum occurrence \(D\). Thus both values at every old site survive even this zero-loss single-site pin test. A local pass can be converted into a genuine old word only under further information about the shared choices. [Finite controls and flow construction](../experiments/cubic_source_contractions.py)
