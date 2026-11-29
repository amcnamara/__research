# Every output tree has a large bond for the sparse SAT Gibbs profile

For the same actual degree-128 signed row profile that admits polynomial-time coherent Gibbs preparation, every binary tree tensor state whose local row measurements approximate the profile law within total variation \(0.01\) has a bond of dimension \(\exp[\Omega(d)]\). Here \(d\) is the minimum nonzero dependency size of the *retained* row system, at least \(\Omega_D(P^{4/5})\) on the successful reduction. The tree may depend on the entire signed input. The conclusion also applies to classical hidden-state trees with their maximum separator alphabet in place of bond dimension. It concerns direct row outputs, one per leaf; the polynomial circuit prepares site variables first and then computes the rows. [Preparation and native scope](coherent-dispersed-error-preparation-on-the-sparse-signed-sat-lift.md)

Kashyap's published work on minimal tree realizations of linear codes characterizes exact linear tree realizations. Here arbitrary local tensors, an approximation of the output distribution, and a signed nonuniform Gibbs weight are allowed. The proof uses a relative-entropy cover of the site registers followed by a partition of the actual proposed tree. The entropy cover is an elementary instance of subset entropy inequalities, developed more generally by Madiman and Tetali in IEEE Transactions on Information Theory 56 (2010). [Kashyap, primary manuscript](https://arxiv.org/abs/0711.1383) · [Madiman and Tetali, published paper](https://tetali.math.gatech.edu/PUBLIS/ieee-0814.pdf)

## Entropy of small independent row blocks

Let \(B\) have \(m\) retained rows on \(N\) site bits, rank \(r\le N\), and at most \(h=128\) occurrences of any site. Give \(x\in\mathbb F_2^N\) probability proportional to \(e^{-\lambda|Bx+t|}\) for an arbitrary signed target \(t\), and let \(Y=Bx\). We use natural logarithms. Denote the uniform independent site law by \(U\). Since the energy ranges from zero to \(m\) as bounds,
\[
                    D(X\|U)\le \lambda m .
\]
Indeed the Gibbs density relative to \(U\) is \(e^{-\lambda|Bx+t|}/\mathbb E_U e^{-\lambda|Bx+t|}\le e^{\lambda m}\). At either registered activity, \(\lambda\le\log(32769/32767)\).

Partition the rows into \(q\) nonempty blocks \(S_j\), each of size strictly less than \(d\). Their rows are individually independent as a set within each block. Under uniform site bits, the row bits of that block are consequently a uniform cube. Let \(W_j\) be the set of its incident sites. Data processing gives
\[
 |S_j|\log2-H(Y_{S_j})\le D(X_{W_j}\|U_{W_j}).
\]
Order the sites once. In the chain expansion of the right hand side, the deficit of a site conditional on its earlier neighbors in \(W_j\) is at most its deficit conditional on *all* earlier sites, by monotonicity of conditional entropy. Each site appears in at most \(h\) blocks. Summing the deficits therefore costs at most \(hD(X\|U)\). Since \(H(Y)\le r\log2\), the total correlation between the blocks obeys
\[
        \sum_j H(Y_{S_j})-H(Y)\ \ge\ (m-r)\log2-h\lambda m.       \tag{1}
\]
This step works also at signatures for which the Fourier signs cancel. It needs no uniformity of the signed energy and no independence of the site Gibbs bits.

Let \(Z\) be any output law within total variation \(\delta\le0.01\) of \(Y\). On a \(k\)-bit alphabet the entropy change is at most \(\delta k\log2+H_2(\delta)\), with \(H_2\) the binary entropy in nats. To see this, couple the samples with disagreement probability at most \(\delta\), reveal the disagreement bit first and bound the remaining conditional entropy by \(k\log2\) on disagreement. Every marginal has no greater TV. Thus the left side of (1) for \(Z\) is at least
\[
  m\!\left[(1-r/m)\log2-h\lambda-2\delta\log2\right]
                      -(q+1)H_2(\delta).                       \tag{2}
\]
Here \(m\ge0.9999(26/25)N\). Even with the crude global entropy bound \(h\lambda\), the coefficient in square brackets exceeds \(0.0049\) at \(\delta=0.01\). This positive slack is the reason to keep both actual row density and maximum occurrence in the calculation.

## A cut of the proposed tree

Set \(s=\lfloor d/2\rfloor\). In any tree of maximum degree three with the named rows at its leaves, cut off connected pieces of between \(s\) and \(2s-1\) surviving leaves until the remainder has fewer than \(2s\). To find a piece, root the current tree at an endpoint and choose a deepest subtree with at least \(s\) named leaves. Its children each have fewer than \(s\). When the current tree has at least \(2s\) leaves the chosen root of the piece is below the tree root; internal nodes then have at most two children. Previously detached pieces have no surviving leaves in this count. The resulting \(q\) blocks satisfy \(q-1\le m/s\). Each is independent since it has fewer than \(d\) rows. The construction cuts actual edges of the proposed tree, even when removed branches lie on both sides of a later cut.

The total correlation in (2) telescopes along the recursive splits as the sum of \(q-1\) mutual informations between the two newly separated groups. Each is bounded by the mutual information of the complete leaf sets across its original tree edge, by data processing. As \(d\) grows, (2) exceeds \(0.004m\). Some original edge must therefore have mutual information at least \(0.004s\). For a pure tree tensor state of bond dimension \(\chi\) on that edge, its Schmidt rank there is at most \(\chi\). Quantum mutual information is at most \(2\log\chi\); local measurements and independent local output channels can only reduce it. This also covers local ancillary registers when included in the state. For a classical tree with at most \(\chi\) hidden symbols on that separator, conditional independence gives mutual information at most \(\log\chi\). These bounds prove the assertion. If \(M\) classical alternatives share a fixed tree layout, charging their common alternative index adds at most \(\log M\) to the classical cut bound.

For the exact support-amplitude tensor, the linear algebra at a cut \(A,\bar A\) is explicit. The two attainable marginal code images have dimensions \(r_A,r_{\bar A}\), with \(2^{r_A+r_{\bar A}-r}\) possible common linear labels. The feasible pairs are the disjoint products of fibers with matching labels: the two local restrictions agree on the intersection of their row spans, and any two agreeing linear functionals extend to the total span. Each nonempty label gives a rank-one block. Multiplying by strictly positive local signed Gibbs amplitudes preserves this exact matrix rank. The entropy argument supplies a lower bound even when the approximation only reproduces classical measurement probabilities.

## Randomly choosing the tree layout

The trees in a classical mixture can even have different layouts. Let \(J\) be its random component index, \(Z\) its measured output and \(\chi_J\) the maximum bond on its selected tree. Couple \(Y\) from the genuine target to \(Z\) with disagreement probability \(\delta\), draw \(J\) conditional on \(Z\) using the mixture posterior, and lift \(Y\) to a uniformly random site preimage \(X\). This restores the genuine site law. The extra information about sites in the component index has a single entropy price:
\[
   \sum_j p_jD(X\mid J=j\,\|\,U)
                =D(X\|U)+I(X;J)\le D(X\|U)+H(J).
\]
For each layout choose its own partition as above. Apply the site-overlap inequality to \(X\mid J=j\); the conditioned \(Y\) still has entropy at most \(r\log2\). Let \(\delta_j\) be the conditional probability of disagreement. Apply the coupling entropy bound to each pair of conditional blocks using \(\delta_j\), then average. Concavity of binary entropy charges at most \((q_{\max}+1)H_2(\delta)\), where \(q_{\max}\le1+m/s\). The conditional output law of \(Z\) is exactly the chosen tree's measurement law, so its recursive splits charge at most \(2(m/s)\log\chi_j\). Altogether,
\[
  2(m/s)\mathbb E\log\chi_J+hH(J)
  \ \ge\ (m-r)\log2-hD(X\|U)-2\delta m\log2
                    -(2+m/s)H_2(\delta).
\]
Thus even a polynomial mixture of arbitrarily different tree layouts still needs \(\mathbb E\log\chi_J=\Omega(d)\) on these instances. With small bonds, selecting a sufficiently rich mixture requires \(\Omega(m/h)\) bits of index entropy. A classical sampler using many fresh site bits can spend that resource. The same argument applies to the full NO bound below with its full occurrence count.

## The full original profile on good NO

There is also an approximate tree obstruction for the *unthinned*, decision-relevant Gibbs profile on genuine good NO. In the preceding derivation keep the actual site deficit instead of the upper bound \(\lambda m\). On the full matrix every row is nonzero, so the mean loss under uniform sites is \(P/2\). Jensen bounds the log partition sum relative to uniform from below by \(-\lambda P/2\). The energy of every word is at least \(d_*\), giving
\[
 D(X\|U)=-\lambda\,\mathbb E_X|Bx+t|-\log\mathbb E_U e^{-\lambda|Bx+t|}
             \le \lambda(P/2-d_*).
\]
On the established full-parity good-NO event, \(d_*>199P/400\). This sharper endpoint bound is available for the all-odd sector used here. Each full site occurs \(D=60\cdot59522\) times. The cost of the entropy cover per full row is therefore at most \(D\lambda/400<0.546\), even at the larger registered activity. The uniform rank term per row is at least \((1-1/59522)\log2\). At TV \(0.01\) the linear coefficient remaining after the two continuity allowances exceeds \(0.13\). On intersection with the parent expansion event, the same tree-cut proof gives bond dimension \(\exp[\Omega_D(P^{4/5})]\) for approximating this full NO row distribution. The two parent event probabilities \(13/16\) and \(95/128\) alone give a joint lower bound \(71/128\). This does not assert a full Gibbs preparation or a single-marginal complexity lower bound. [Full signed endpoint and its quantitative floor](one-exterior-parity-per-pivot-on-the-complete-regular-reduction.md) · [Expanded true lift](short-pair-products-and-long-triangle-audits-on-signed-sat-stars.md)

The checker evaluates 36 nonuniform finite Gibbs laws against the site-overlap and energy-floor entropy bounds and constructs the required cut partitions on binary trees at several sizes and scales. The approximate-rank theorem is a mathematical derivation. Classical sampling of the actual restricted site law, coherent preparation of its row profile and the stated tree obstruction hold simultaneously. Sampling the much colder \(1/256\)-weight restricted profile which would return a full native witness remains a separate problem. [Finite checks](../experiments/check_dispersed_gibbs_preparation_and_row_tree_cost.py) · [Hot preparation and cold witness transfer](coherent-dispersed-error-preparation-on-the-sparse-signed-sat-lift.md)
