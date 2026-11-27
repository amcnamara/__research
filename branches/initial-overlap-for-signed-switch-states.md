# Initial overlap with the zero-energy switch states

On the [native bounded-occurrence switched-cover image](switching-expander-covers-for-sat.md), the proportion of right sign words that can be completed to an exact split is exponentially small on **every** output, including YES. Free scaffold signs are optimized in this count. This gives an initialization obstruction for the [bosonic readout](extending-product-amplitudes-on-signed-switches.md) on the family of equivalent right-coordinate sign encodings.

## Many independent failures under fair right signs

There are \(M\) native blocks and at most \(D\) occurrences of each site. Let \(d_{i,+},d_{i,-}\) be the two incidence counts of left color \(i\), by polarity. The all-word gate comparison gives \(|\mathbb E(F+GH)|\le24\alpha\) for every fixed left and right word, with the average over blocks. Average now over independent fair right site signs. The two right sites are distinct, so \(\mathbb E_{y,e} GH=0\). Choose the left signs maximizing \(\mathbb E F\). This proves
\[
 \sum_i|d_{i,+}-d_{i,-}|\le24\alpha M,
 \qquad L:=\sum_i\min(d_{i,+},d_{i,-})\ge(1-24\alpha)M/2.
\]
Within each color pair its opposite-pole edges into any matching of size equal to the smaller count. Every resulting pair uses four distinct right sites because two blocks sharing their left site and a right site would make a four-cycle in the block incidence graph. Each right site occurs in at most \(D\) selected pairs. Greedily retain a pair and erase all pairs meeting its four sites. This gives at least \(L/(4D)\) tests with mutually disjoint right supports.

For a fair right word each test has probability exactly \(1/4\) that **both** signed equalities fail. In that event neither left setting can satisfy this pair. The chosen tests are independent, so if \(K\) is the number of compatible right words modulo global sign on the \(N\) real and dummy sites, then
\[
        f:=K/2^{N-1}\ \le          (3/4)^{(1-24\alpha)M/(8D)}.
\]
Dummy sites and common signs cancel in the fraction. The proof also gives a binomial lower bound on the number of failing native blocks after optimizing all left choices, by one failure per triggered test. Its mean can be smaller than the original raw rejection budget. Here the exponential conclusion concerns **exact** splits.

## A constructive test using only the left incidence counts

For any fixed right word choose the better left value at each color. Its optimized gated loss is
\[
 U^*(y)=M^{-1}\sum_i\min(A_i,B_i),
\]
where the two counts record wrong right equalities on the two poles. Within one color all edges have disjoint endpoints. For fair right signs its counts are independent binomials on \(d_{i,+}\) and \(d_{i,-}\) trials with parameter one half. Therefore its exact mean depends only on the printed counts:
\[
 \mu=\tfrac14-\frac1{2M}\sum_i
       \mathbb E\big|\operatorname{Bin}(d_i,1/2)-d_{i,-}\big|,
       \qquad d_i=d_{i,+}+d_{i,-}.
\]
Here the difference of two independent binomials equals in law their common total-binomial trial count minus the size of the negative pole, after complementing its individual trials. Under any partial assignment of right sites the fully exposed edges contribute fixed counts. Every other edge of that color still has an independent fair failure. Thus all conditional means can be evaluated deterministically, despite possible dependence *between* colors. Fix right bits successively to achieve \(U^*\le\mu\), then read the minimizing left signs. If \(\mu<h=1/4-10\alpha\), the algorithm returns a native word below the original NO threshold. This is a direct constructive test on the actual reduction.

For each nonempty color the absolute deviation of the fair binomial is minimized at its central value. Its central second and fourth moments give mean absolute deviation at least \(\sqrt{d_i}/(2\sqrt3)\) by Hölder's inequality. Hence \(\mu\le1/4-\sum_i\sqrt{d_i}/(4\sqrt3 M)\). In particular any NO in this image must have maximum left degree at least \(1/(4800\alpha^2)\). The full degree-profile test may be stronger. The reduction permits larger degrees.

Conversely, changing right bit \(j\) changes \(M U^*\) by at most its incidence count \(d_j\), since this is so for each fixed left setting. The sum of squared right counts is at most \(2DM\). Bounded differences give \(\Pr[U^*\le\mu-\delta]\le\exp(-\delta^2 M/D)\) for \(\delta>0\). The paired tests also give \(\mu\ge L/(4M)\) by summing their expectations, since every failed pair uses different native edges even before the disjoint-support thinning. The exponential word-count estimate therefore extends to every cutoff a constant below the computed mean.

## One projection from a prescribed starting state

For each word modulo its common sign take the normalized site vector \(u_w=w/\sqrt N\) and its unit tensor power \(v_w=u_w^{\otimes t}\). Choose either representative once per class. At \(t\ge N\ln(4N)\), put \(\eta=(1+e^{-2t/N})^N-1<1/3\). The Gram of all these powers has diagonal one. The sum of the absolute off-diagonal entries in a row is at most \(\eta\): for a class at projective Hamming distance \(s\le N/2\), the absolute inner product is \((1-2s/N)^t\le e^{-2ts/N}\), and there are at most \(\binom Ns\) classes at that distance. Every principal Gram therefore has eigenvalues in \([1-\eta,1+\eta]\). This also bounds the nonzero eigenvalues of the full frame operator \(\sum_w |v_w\rangle\langle v_w|\).

Conjugate the right-site basis by a diagonal sign matrix \(G\), choosing its entries independently and fairly. Native edge signs transform by \(G_jG_k\), both scaffold choices remain available, and the compatible word set becomes \(G\mathcal W\). On remaining native clauses this is just complementing the corresponding right variables where needed. These are explicitly computable, equivalent encodings of each reduction output, with the same gap and incidence graph. Equivalently, add this arbitrary coordinate change as a last step of the reduction. A specific deterministic upstream printer need not output every sign encoding.

Let \(\Pi_G\) be the exact zero-energy projector **in the bosonic space** for this encoding. The [tensor characterization](extending-product-amplitudes-on-signed-switches.md) says that its range is the span of the \(v_w\) for \(w\in G\mathcal W\), since \(t\ge N+1\) at these horizons for \(N\ge2\). The lower principal-Gram bound gives
\[
       \Pi_G\ \preceq\ (1-\eta)^{-1}
                 \sum_{w\in G\mathcal W}|v_w\rangle\langle v_w|.
\]
Every word class belongs to \(G\mathcal W\) with probability \(f\). Thus for every prescribed density operator \(\rho\) independent of the encoding signs,
\[
      \mathbb E_G\operatorname{Tr}(\Pi_G\rho)
          \le \frac{1+\eta}{1-\eta}\,f.
\]
For a state invariant under all site sign changes this bound holds individually in every encoding. For an arbitrary fixed state, Markov's inequality bounds the fraction of encodings with overlap above any specified threshold. A single exact projection from such a start consequently has exponentially small mean success. The same estimate permits a polynomial list of prescribed starts by a union bound. The same frame argument bounds the overlap with the span of all word powers having \(U^*\le\mu-\delta\), using the bounded-differences estimate for their fraction. This latter span is defined by its classical word scores. A start that uses the actual edge signs to construct amplitudes falls outside this calculation.

The matching readout gives an additional bound even without the long-horizon frame estimate. Given an encoding-independent starting state, its measured spanning-tree word is independent of \(G\) before the final compatibility test. Its chance over encodings of recovering a compatible word is at most \(f\), at any number of registers, when disconnected transcripts are rejected. In particular the positive-energy readout theorem prevents the same encoding-independent state from meeting its sufficient energy tolerances throughout the family. This locates the outstanding constructive step in the dependence of preparation on the input signs.

[Finite overlap and counting checks](../experiments/initial_overlap_for_signed_switch_states.py)
