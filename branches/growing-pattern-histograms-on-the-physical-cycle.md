# Logarithmic pattern lengths for physical cycle histograms

On a binary cycle of \(n\) labeled sites let \(H_\ell(w)\) count all \(n\) cyclic length-\(\ell\) patterns, including multiplicity. A calibrated proposal can assign any probability to each feasible histogram and draws a uniform labeled word within that histogram. The histogram weights may use the entire physical layout. Let \(C\) be the full relative importance second moment.

* At every compiler-permitted fixed spacer length on the zero-sign equality cycle, and for each fixed slot and selector allocation, some legal physical edge order gives \(C\ge e^{cn}\) for **every** such proposal at every \(\ell\le\lfloor\log_2 n\rfloor-B\), for fixed \(c>0,B<\infty\) and all sufficiently large \(n\). This allows the exact target conditional on the remaining variables. At sufficiently long fixed spacers the conclusion holds for every order.
* For **every** layout, take the true physical histogram probabilities and a uniform word in each fiber. At \(\ell=O_\epsilon(\log n)\) the source moment is at most \(n+1\), and exact conditional completion gives that same full bound. Here \(\epsilon>0\) is the original fixed single-bit probability floor. The upper bound holds for any binary cycle law with this floor, including laws with long-range dependence.

Thus the length required for polynomial cost in the worst layout has logarithmic order. The constants on its two sides differ. The earlier joint wall/ones obstruction corresponds to fixed statistics. [Cycle layout comparison](permuted-private-edges-on-the-physical-cycle.md) · [Balanced-cut affinity](balanced-cuts-of-the-physical-cycle-source.md)

One legal order attaining the simultaneous lower bound can now be generated in randomized polynomial time at all original fixed spacers, with failure $e^{-\Omega(n)}$. [Order generator](generating-adverse-orders-on-the-physical-cycle.md)

The same range now holds with a deterministic ordering of any supplied roles and with exponentially high probability for an ordinary uniformly shuffled private body. [Cross-arc physical comparison](the-logarithmic-histogram-threshold-under-uniform-shuffling.md)

## A conditional product covering every histogram calibration

Use two separator intervals of \(\ell-1\) bits, leaving two nearly equal open arcs. For \(\ell=1\) take empty separators. In the range of the lower bound both interiors have at least \(n/3\) sites for large \(n\). Every length-\(\ell\) window meets exactly one interior. For a fixed separator word \(s\), its contribution to the left or right partial histogram thus depends only on the corresponding interior word. There are \(m_L,m_R\) windows of each kind, with \(m_i=|\text{interior}_i|+\ell-1\) and \(m_L+m_R=n\).

Define \(Q_0\) by drawing \(s\) uniformly. Independently on each side, choose a feasible partial histogram uniformly, then a uniform interior word with those counts at \(s\). A fixed pair of partial histograms gives a Cartesian product with, say, \(b_L b_R\) words. All of them share the same full histogram. Any calibrated source probability at such a word is therefore at most \(1/(b_Lb_R)\). Counting multisets of \(m_i\) windows among \(d=2^\ell\) patterns gives the common pointwise envelope
\[
     Q(w)\le K_\ell Q_0(w),\qquad
     K_\ell=2^{2(\ell-1)}
             \binom{m_L+d-1}{d-1}\binom{m_R+d-1}{d-1}.               \tag{1}
\]
The partial-count consistency constraints can only reduce the two factors. In particular
\[
       \ln K_\ell\le 2\ell\ln2+
                          2d\,[1+\ln(1+n/d)].
\]
This is \(o(n)\) for \(d=o(n)\). For \(d\le2^{-B}n\) its linear coefficient can be made arbitrarily small by increasing the fixed \(B\).

The normalized layout-averaged source law \(\bar P\) is pointwise bounded by a polynomial times a sum of \(O(n)\) isolated source laws with activities in a fixed compact subinterval. Each has affinity at most \(e^{-c_0n}\) with \(Q_0\) by the balanced-cut theorem, since its two interiors are independent given \(s\) under \(Q_0\). The exponent \(c_0>0\) is uniform in these activities and in the choice of balanced arcs. Subadditivity gives \(H(\bar P,Q_0)\le\operatorname{poly}(n)e^{-c_0n}\). Concavity in the first law selects a single normalized layout with at most this affinity. At sufficiently long spacers the existing physical balanced-cut bound already applies to every layout. These uses of the earlier theorems require no counting of the global histogram components. [Short-spacer comparison and layout selection](permuted-private-edges-on-the-physical-cycle.md#selecting-one-legal-layout) · [Physical balanced-cut theorem](balanced-cuts-of-the-physical-cycle-source.md)

By (1) even the best calibrated \(Q\) gains at most \(\sqrt{K_\ell}\) in affinity. Choose \(B\) so the envelope leaves a positive linear decay exponent at \(\ell=\lfloor\log_2 n\rfloor-B\). Projection and \(C\ge H^{-2}\) give the full lower bound. Summing counts by their prefixes determines every shorter histogram from the longest one. Hence the very same layout covers all shorter lengths.

## Bounding the expected size of the fiber, including rare words

Let \(P\) be a binary law for which either value at each site has conditional probability at least \(\epsilon\) given every other site. The same bound holds after conditioning on fewer sites by averaging. Denote the histogram fiber by \(F(w)\). For the proposal with true histogram weights, \(Q(w)=P(F(w))/|F(w)|\). Therefore
\[
     C(P,Q)=\sum_F |F|\frac{\sum_{w\in F}P(w)^2}{P(F)}
                  \le \mathbb E_P |F(W)| .                          \tag{2}
\]
This requires an expectation bound on large fibers even when most individual words reconstruct uniquely up to rotation.

Take \(\ell=2r\le n\). A starting position is repeated if its length-\(r\) pattern has at least two distinct cyclic occurrences. Let \(A\) be all repeated starts and \(t(w)\) the maximum number of disjoint length-\(r\) intervals starting there. Every maximal such packing covers \(A\) by at most \(2r-1\) start positions around each packed start, so \(|A|\le(2r-1)t(w)\). The number \(|A|\) itself is determined by \(H_{2r}\), by summing multiplicities of the repeated length-\(r\) patterns.

To encode any word in this fiber, choose a cyclic start for a grid of \(\lfloor n/r\rfloor\) consecutive length-\(r\) blocks. Averaging the grid start uniformly, the expected number of repeated grid starts is \(\lfloor n/r\rfloor |A|/n\le |A|/r\). Choose a start meeting that bound. Record its labeled position and first block, with at most \(n^2\) choices. A unique current block determines its following \(r\) letters from the observed length-\(2r\) word list. At a repeated block record one index into this list of at most \(n\) distinct choices. The same step supplies the remaining shorter suffix if needed. The decoder knows which blocks are repeated from the histogram and a choice list can be padded to \(\lfloor |A|/r\rfloor\). This bounds the entire fiber containing the original word by
\[
       |F(w)|\le n^{2+2t(w)}.
\]
If \(t(w)=0\), following the unique successors instead gives at most the \(n\) rotations of a single word.

For a fixed certificate of \(j\) disjoint repeated intervals, choose one other occurrence of each interval. These choices involve at most \(n^{2j}\) pairs of starting-position lists. The certificate requires \(rj\) bit equalities. Draw a directed edge from each source position to its corresponding witness position. Each edge has different endpoints and each vertex has at most one outgoing edge because the source intervals are disjoint. In every nontrivial connected component with \(v\ge2\) vertices, a spanning tree imposes \(v-1\ge v/2\) equalities, and the number of directed edges is at most \(v\). Thus the equalities require at least \(rj/2\) tree edges in total, even with overlapping witnesses or reciprocal matches. Revealing roots first and then children shows their simultaneous probability is at most \((1-\epsilon)^{rj/2}\). In particular
\[
      \Pr_P\{t(W)\ge j\}\le
             [n^2(1-\epsilon)^{r/2}]^j .                            \tag{3}
\]
Choose \(r=\lceil14\ln n/[-\ln(1-\epsilon)]\rceil\). For large \(n\), \(2r\le n\), and \(z=n^4(1-\epsilon)^{r/2}\le n^{-3}\). The no-repeat fibers in (2) cost at most \(n\). The other fibers contribute at most \(n^2\sum_{j\ge1}z^j\le1\) by (3). Longer pattern lengths refine the fibers and cannot increase their expected size. The proof uses arbitrary dependent binary words and bounds a mean size. Related sequence reconstruction results use uniqueness with high probability for specified random source models. [Motahari, Bresler and Tse](https://arxiv.org/abs/1203.6233)

In the physical cycle, fix all other Boolean variables and all ternary spins. A source flip affects its pin and at most five body clauses for each of its four incident raw implication clauses. Every one of the at most \(21a\) changed factors at repetition \(a\) is 341 or 342. Thus one can use \(\epsilon=[1+(342/341)^{21a}]^{-1}\) uniformly, including after summing all private variables. [Literal physical factors](interior-selector-marginal.md)

## Sampling an indexed word with the supplied pattern counts

Given a feasible histogram, make each observed length-\(\ell\) pattern a directed edge between its prefix and suffix of length \(\ell-1\), with multiplicity \(c_e\). An indexed source word is an Euler tour written from its first position, with copies of the same edge indistinguishable. Write \(d_u\) for the outdegree at a used vertex \(u\) and \(\tau_v\) for the number of directed spanning trees toward \(v\) with edges labeled. The fiber size is
\[
    |F|=\frac{\sum_v \tau_v \prod_u
                      (d_u-1+{\bf1}_{u=v})!}{\prod_e c_e!}.
\]
Indeed, for a tour with start vertex \(v\), the last departing edges from all other vertices form a tree toward \(v\). Conversely choose such a tree and order the outgoing labeled edges at each site, putting its tree edge last when present. Following those lists exhausts the graph: an early stop must occur back at \(v\), and any remaining unused edges would have an unused last-exit path into \(v\), contradicting exhaustion at \(v\) and balance of the remaining edges. Every unlabeled indexed tour has \(\prod_e c_e!\) labelings.

The directed matrix-tree determinant computes \(\tau_v\). Draw a root proportionally to its summand, then a uniform labeled tree toward it by edge deletion or fixing one outgoing edge at a time with determinant counts. Randomly order the remaining edges as above. This gives an exact polynomial-bit-time draw conditional on any feasible histogram, including a periodic word. The graph has at most \(n\) edges counting multiplicity and all factorials have \(O(n\log n)\) bits.

The upper result grants the histogram its true physical weights, as allowed by the sampler class. At the stronger fixed strip parameters one can get a histogram by projecting an exact physical draw, then carry out the conditional Euler draw and the clamped physical completion. At arbitrary original strengths, constructing the histogram weights from the printed instance is a separate algorithmic cost. [Exact fixed-width physical sampler](regeneration-blocks-for-physical-cycle-sampling.md) · [Clamped physical completion](completing-raw-words-on-the-full-spin-reduction.md)

At a specified packet ordering and original parameters outside the earlier strip certificate, every raw-pinned physical partition can now be approximated. This yields a computed histogram law with exact normalized scores in expected polynomial time on generated samples and full moment at most $(1+\eta)(n+1)$ under ideal completion. [Scored short-spacer construction](scoring-logarithmic-histograms-on-a-packet-ordered-cycle.md)

The checker verifies the reconstruction and packing bounds on 8,864 indexed words, all 878 tested Euler fiber counts, 1,984 rectangle and envelope tests, and 675 constraints with overlapping repeated-pattern witnesses. A positive inhomogeneous ten-site model with the true length-four histogram has \(C=1.08937371\). [Exact checker](../experiments/growing_cycle_pattern_histograms.py)

    python3 -B experiments/growing_cycle_pattern_histograms.py
