# Learned interaction graphs on the joined equality expanders

At each original choice of \(a,J,K\), one sequence of legal joined-expander layouts defeats polynomial mixtures of raw Gibbs laws on **arbitrary learned graphs of bounded maximum degree**. It also defeats bounded chromatic number, including arbitrarily dense bipartite graphs. Components may select their graphs and all nonnegative potentials using the entire physical instance. The completion on other physical variables is arbitrary.

More precisely, write \(\alpha(G[S])\) for the largest independent set in an induced subgraph and let
\[
         h(G)=\max_{\varnothing\ne S\subseteq V(G)} |S|/\alpha(G[S])
\]
be the Hall ratio of the raw graph. There are fixed constants \(A,B\ge2\) depending only on the physical compiler such that, for all sufficiently large \(n=2s^2\), \(8\mid s\), and \(1\le t\le(\log n)/8\), every mixture with \(h(G_j)\le t\) has
\[
        C(\pi,Q_{\rm full})\ \ge\
        \frac{(31/32)^2}{4(\sum_j\sqrt{w_j})^2}
                \exp\!\left[n\exp\{-A(t+1)^B\}\right].
\]
The layout is independent of \(t\), the component graphs, and their mixture weights. In particular a fixed \(t\) gives exponential full importance cost. For some \(c>0\), even \(t\le c(\log n)^{1/B}\) gives at least \((31/32)^2e^{\sqrt n}/[4(\sum_j\sqrt{w_j})^2]\) for all sufficiently large \(n\). A \(d\)-degenerate graph has Hall ratio at most \(d+1\) by greedy coloring of every induced subgraph. The same bound applies to maximum degree \(d\). Any graph with a proper \(k\)-coloring has Hall ratio at most \(k\). [Hall-ratio terminology](https://doi.org/10.1007/s00493-025-00164-0)

## Putting many source pins in one protected region

Use \(P\) for the physical law conditional on the active selector majority, whose probability is at least \(31/32\). Begin with a group of \(b\ge2\) raw sites and later choose **any** two of them as free centers. All potential centers across all groups have mutual raw distance at least three. The source degree is at most nine. Give all \(b\) raw pins and the selectors of all their incident source clauses distinct hosts in a connected selector seed \(S_b\) of size at most \(19b\). Each vertex of \(S_b\) has a path **within the seed** of length at most \(u_b=O(\log(b+1))\) to the same root. Indeed selector expansion \(h_0>0\) and maximum degree eight grow a ball of size at most \(N/2\) by a factor at least \(1+h_0/8\). Take a breadth-first tree and its first \(19b\) sites. Here \(N=\Theta(n)\) and we will use \(b\le\log n\). [Physical source and original two-site construction](pairwise-sources-on-joined-expanders.md#a-source-pair-and-its-selector-neighborhood)

Reserve \(V_b\), the radius-\(r_b\) neighborhood of \(S_b\), and its outer layer. Use one contiguous patch of the ring containing every private work edge hosted in \(V_b\), every private selector equality incident to \(V_b\), and the trailing rows of every hosted gate. Each entry includes all printed repetitions. Bracket the individual private edges with runs of true source pins exactly as in the two-site construction. Each run uses distinct donors outside all groups and their neighbors, and donor pin selectors outside all reserved regions. The probe and the exceptional connector are elsewhere. A group is eligible when its donors are zero and the raw neighbors of all its centers are one. The other \(b-2\) group bits may take **arbitrary revealed values**.

Let \(k=(v^\top P_0u/\Lambda)^a\) be the scalar penalty obtained from the true-letter Perron projector, with \(0<k\le 2\lambda\). This number depends only on \(a,K\). In the scalar reference with exterior selectors wired to one, every free raw center with neighbors one interacts attractively with its pin and with the selectors of the implications it can violate. Every other raw site in this group is fixed. Selector-selector interactions are attractive. The full one-site conditional floor \(\epsilon>0\) depends only on the compiler, since each selector hosts at most one raw site or clause and degrees are bounded. From either free center one can reach its pin host, then follow the seed tree via the root to the other pin and center, in at most \(2u_b+2\) edges. Use a shortest path in the attractive interaction graph so it has no chord. Its edge cross odds are at least
\[
                  a_*=\min\{k^{-1},k^{-2J},(1+k^2)/(2k)\}>1 .
\]
Condition off the path, propagate the endpoint covariance using the binary transition differences \((a_e-1)p_0(1-p_1)\), and use positive association to remove the off-path pins. This gives covariance at least
\[
 \gamma_b=\epsilon(1-\epsilon)
          [\min\{1,(a_*-1)\epsilon^2\}]^{2u_b+2}
          \ \ge\ c_0(b+1)^{-C_0}
\]
for constants \(c_0,C_0>0\). We may decrease \(\gamma_b\) further to a fixed small constant times \(1/(b+1)\), retaining an inverse-power floor. All bounds hold when earlier free pairs elsewhere have been observed and future ones have yet to be drawn. The reference law uses the same fixed values for every raw bit from an outside group occurring in this patch. Such a site is unselected since all incident clause hosts of every possible center were assigned to its own seed. [Wired conditional covariance](pairwise-sources-on-joined-expanders.md#the-scalar-law-inside-an-eligible-pairs-patch)

## The cost of protecting a pair chosen after the layout

For a specified pair only its two pin hosts and at most 36 clause hosts read its free bits. Connect these at most 38 sites to the seed root by their breadth-first tree paths. The resulting connected set \(S_{xy}\subseteq S_b\) has size at most \(1+38u_b\). The *layout* still protects all \(b\) candidate sites. The *replica exchange* for this pair only needs to contain \(S_{xy}\). This difference bounds the required radius.

In the original two-replica comparison the exchanged set is the component of \(S_{xy}\) in its union with the two zero-selector sets. Every clause touching the transferred raw bits has its host in \(S_{xy}\). Other revealed bits see the same fixed values in the two replicas. The rest of the exchange, including the active-majority test on the unchanged exterior, therefore applies verbatim. With \(\xi\le2\lambda\) the original minority-removal constant, the probability of reaching outside \(V_b\) is bounded by
\[
         e^{2\eta}\xi^{-(1+38u_b)}
                            \sum_{\ell\ge r_b+1}(256\xi)^\ell .
\]
Here \(e^{\pm\eta}\) bounds the unnormalized weight change from replacing this group's true runs by rank-one projectors. The distance from \(S_{xy}\) to the outer layer is at least \(r_b+1\). Take \(e^{2\eta}\le2\) and choose \(r_b=O(\log(b+1))\) to make this tail at most \(\gamma_b/100\). The probability of at least \(N/4\) minority selectors outside \(V_b\) is at most \(2^{N+1}\xi^{N/4}\); this is below \(\gamma_b/100\) uniformly for \(b\le\log n\) and large \(n\). [Shielding with an arbitrary exterior](pairwise-sources-on-joined-expanders.md#comparing-a-physical-pair-with-the-wired-reference)

The entire enlarged region lies in a root ball of radius \(u_b+r_b+1\), so its size and the number \(D_b\) of listed private edges are bounded by a fixed polynomial in \(b+1\). For the positive true matrix \(T\), relative entrywise errors in \(\Lambda^{-\ell}T^\ell\to uv^\top\) are at most \(C_1\theta^\ell\), \(0<\theta<1\). This follows from the simple strictly dominant Perron eigenvalue, absorbing a fixed polynomial from the other Jordan blocks into a larger \(\theta<1\). A run length \(L_b=O(\log(b+1))\) makes the cumulative log error across \(D_b+1\) replacements sufficiently small that \(e^{2\eta}-1\le\gamma_b/100\). Round the length up to a multiple of \(a\). The number of required donor bits and the \(9b\) prescribed neighbors together are polynomial in \(b+1\).

It follows that, for constants \(A_1,B_1\) independent of the scale and pair, the eligibility probability is at least
\[
                p_b=\exp[-A_1(b+1)^{B_1}]
\]
after any earlier disjoint group-pattern observations. This uses the original physical raw floor \([1+(342/341)^{100a}]^{-1}\) and disjoint prescribed raw bits. In estimating this probability the current pattern has yet to be revealed. Conditional on *all* unselected raw sites, an eligible pair has covariance at least \(\gamma_b/2\) under \(P\), uniformly after any prefix of pairs from other groups. Indeed the two bad-event bounds and the projector error give total variation at most \(3\gamma_b/100\) from the wired pair law. The regions have size less than \(N/4\) uniformly in the stated range.

## One layout for all learned graphs

Use dyadic scales \(b=2,4,8,\ldots\le\log n\). Choose a polynomial \(U(b)=C_2(b+1)^{C_3}\), with \(C_3\ge3\), that bounds the raw exclusions and donors per group, its selector slots, and the size of a ball of radius \(2(u_b+r_b+1)+2\). The bounds may be chosen nondecreasing with \(b\). At scale \(b\) reserve
\[
                  m_b=\left\lfloor c_2 n/[(b+1)^2U(b)]\right\rfloor
\]
groups. A sufficiently small fixed \(c_2>0\) suffices simultaneously. Greedily select selector roots in decreasing scale. A previously chosen root at scale \(b'\ge b\) excludes at most \(U(b')\) new roots to keep the regions and their incident edges disjoint. The total exclusion is bounded by \(c_2 n\sum_b(b+1)^{-2}\), and a further polynomial in \(\log n\) keeps the measured selector outside all regions. Choose all raw centers at mutual distance at least three, then distinct donors outside their closed raw neighborhoods. The same sum bounds the number of forbidden sites and selector roles reserved for donors. Complete the other variable and clause roles using the unused slots. The lists use only the private edges of the original compiler. For large \(n\), uniformly in these scales, \(m_b\ge c_3 n/(b+1)^{C_3+2}\).

In an individual component with \(h(G)\le t\), choose the first dyadic \(b\ge2t\). Then \(b<4t\) except possibly at the first scale, and it exists when \(t\le(\log n)/8\). On the union of this scale's \(m_b b\) centers there is an independent set \(I\) of size at least \(m_b b/t\). If \(M\) groups contain at least two vertices of \(I\), then \(|I|\le m_b+M(b-1)\). Hence
\[
                    M\ge m_b\frac{b/t-1}{b-1}\ge m_b/(2t).
\]
Choose two vertices of \(I\) in each of those groups, exposing every other raw site. There are no learned edges between any two of the remaining \(2M\) sites, even across different groups. Conditional on any exterior of positive proposal mass, their law is a product. This uses neither a supplied coloring nor an efficient procedure for finding \(I\); the test may choose its observed coordinates separately for each component. The same proof applies to factors of arbitrary arity if their primal graph obeys the stated Hall-ratio bound.

Under \(P\), fewer than \(p_bM/2\) eligible groups have probability at most \(e^{-p_bM/8}\), by the conditional Bernoulli bound. At a typical exterior, expose the eligible pairs first. Every physical pair then has affinity at most \(\sqrt{1-(\gamma_b/6)^2}\) with the component's product pair, because changing a binary covariance by \(\gamma_b/2\) costs at least \(\gamma_b/6\) in total variation. Backward summation of the conditional affinities gives
\[
 H(P_X,Q_j)\ \le\ e^{-p_bM/16}
       +\exp[-p_bM\gamma_b^2/144]
       \ \le\ 2\exp[-n\exp\{-A(t+1)^B\}/2]
\]
after increasing fixed \(A,B\). Square-root subadditivity gives the factor \(\sum_j\sqrt{w_j}\) for the mixture. Projection decreases the second moment, \(\pi_X\ge(31/32)P_X\), and \(C(P_X,Q_X)\ge H(P_X,Q_X)^{-2}\). This proves the full bound.

## What a linear edge count permits

A graph with only \(O(n)\) edges can contain every candidate group as a clique: \(\sum_b m_b\binom b2=O(n)\) on this layout. On each disjoint clique consider the pairwise law proportional to \((1+1/b)^{\#\mathrm{equal\ pairs}}\). The single-site floor is at least \(1/(1+e)\), since \((1+1/b)^{b-1}\le e\). Every direct pair has cross odds \((1+1/b)^2\). Conditioning all other clique bits, its covariance is at least \(c_4/b\) for some absolute \(c_4>0\) by the single-edge transition formula. Summing some of the other bits preserves the bound by positive association. Choose the harmless weakening of \(\gamma_b\) above so this control meets each named lower covariance threshold.

These clique laws have an exact normalized density and a polynomial-time sampler. Draw the number \(j\) of ones with weight \(\binom bj(1+1/b)^{\binom j2+\binom{b-j}2}\), then draw a uniform \(j\)-subset. Use independent fair bits elsewhere. This specific completion of the raw law fails a different physical test. Choose the packing constant small enough that all clique centers together occupy at most \(n/100\) sites. The original graph has minimum degree four and maximum degree nine. After deleting all clique centers at least \((2-9/100)n\) raw edges remain, so greedy selection gives a matching of size at least \(n/10\) (each choice removes at most 18 edges). Its disagreements are independent fair bits under the trial. The chance of at most \(n/32\) total disagreeing edges is at most \(e^{-n/300}\), since the binomial mean is at least \(n/20\) and the relative shortfall at least \(3/8\). The same event has physical active-majority probability at least \(1-2^{-n/2}\). Every physical completion of this specific clique trial therefore has \(C\ge e^{n/300}/4\) for all large \(n\), despite its positive conditional covariance at all named pairs. [Physical cut estimate](interior-defects-after-a-joined-cluster-sweep.md#an-event-observable-on-the-source-word)

The finite checker sums 5,112 wired pair tables with every pattern of pinning or summing the other group centers on the tested selector trees. It checks the independent-set count and 54,700 factorized conditional atoms in 720 learned-graph and scale cases, including hard zeros. It also verifies 472 clique covariance floors and three joined-graph matching tails. The original two-site checker exercises the literal buffer replacement and the majority-preserving exchange used here. [Group and graph checks](../experiments/learned_joined_raw_graphs.py) · [Physical exchange checks](../experiments/joined_pairwise_source.py)
