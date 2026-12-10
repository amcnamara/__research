# Fair seed neighborhoods on the full signed SAT pivot incidence

**December 10, 2026.** On each successful signed SAT lift at the registered exterior degree \(D=3{,}571{,}320\), fair outputs of independent sources visible on incidence forests have expected optimized loss greater than
\[
                  (45/16+1.023286290\cdot10^{-9})P.
\]
Here \(P\) counts the thirty-row pivot stars. Each source may influence whole neighboring stars. The site functions may use the entire signed input to choose their tables. All sixty outputs at a star may be correlated across its two banks. With local sources on the full pivot–exterior graph, either orientation passes with probability at most \(2\exp[-\Omega(P^{15/16})]\) throughout the certified radius range. The lower bound covers actual perfect YES inputs. Their coherent satisfying word and the registered fallback's perfect fair law remain available to their respective constructors.

The previous exterior-ball estimate required independence across the thirty row cones. The earlier Gaussian construction supplies a deterministic passing word through degree 1,337,313 at its specified girth and bounds Gaussian fields with three covariance parameters at degree at least 1,352,000. Another local-access lower bound randomizes gauges and names, and permits biased algorithms with layout-independent advice. Here the signed file is fixed and every response table may depend on all signs. Only the sources of the sampled outputs are localized. [Exterior-ball estimate](fair-local-words-on-growing-exterior-balls-of-the-signed-sat-lift.md) · [Cross-row Gaussian comparison](gaussian-waves-between-different-rows-of-the-balanced-pivot.md) · [Local computation with hidden names](local-words-on-the-exactly-sign-balanced-sat-reduction.md)

## Incidence expansion and entropy

Let \(S_p\) be the sixty distinct exterior names of pivot \(p\), and \(N=60P/D\) the number of exterior sites. An independent source \(Z_i\) can be read at the sites of a specified set \(W_i\). Each site outputs a binary function of its available sources. Private coins can be included as singleton sources. Let \(\Gamma(U)=\{p:S_p\cap U\ne\varnothing\}\). The condition used below is
\[
              |\Gamma(U)|\ \ge (D-1-\eta)|U|
        \quad\text{for all }i,\quad \varnothing\ne U\subseteq W_i.         \tag{1}
\]
We use \(\eta=0\) first. The incidence graph on \(U\) and \(\Gamma(U)\) has exactly \(D|U|\) edges. If the incidence graph on \(W_i\) and all its touched pivots is a pseudoforest (each connected component contains at most one cycle), every such subgraph has at most \(|U|+|\Gamma(U)|\) edges. This proves (1). Just checking the whole set can fail. At exterior degree two, let three sites all join the same two pivots and a fourth join two new pivots. All four sites touch four pivots, while the first three touch only two.

Apply the finite hypergraph entropy theorem of Csóka, Harangi and Virág to the labelled scopes \(S_p\). Distinct signs and ordering in a scope preserve its entropy. Repeated scopes, if allowed, have their corresponding weights. With natural logarithms the theorem gives \(\sum_p H(Y_{S_p})\ge(D-1-\eta)\sum_v H(Y_v)\). Put \(d=N^{-1}\sum_v[\log2-H(Y_v)]\), and write \(Q_p\) for the actual signed exterior truth law at \(p\). Subtracting from \(60P\log2\) yields
\[
 \frac1P\sum_p D_{\rm KL}(Q_p\Vert U_{60})
 \ \le\ \frac{60}{D}\big[(1+\eta)\log2+(D-1-\eta)d\big].                \tag{2}
\]
For fair outputs on forests or pseudoforests this is \(60\log2/D\). The entropy inequality is a published input. Its use on these particular sixty-slot costs, with the source's signed count constraint, supplies the loss bound. [Csóka, Harangi and Virág, Theorems 2.4 and 2.5](https://arxiv.org/pdf/1811.09560)

## Native tilt and the degree boundary

At each pivot let \(F\) be the smaller of the two counts of doubly false exterior pairs and \(K\) the total number of false exterior literals. For every single word, in each orientation, \(\sum_p K_p=30P\). Each exterior name has exactly \(D/2\) occurrences of each sign. Choosing the best pivot costs exactly \(F\) ordinary clauses. The original bare and decorated encodings have a named completion with that loss, and arbitrary private completions cannot lower it at their given anchor frame. Granting both anchors and both orientations therefore permits precisely the two optimized comparisons here. [Signed count, exact tilts and honest YES transport](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md) · [Pointwise native verification](lean-pointwise-loss-for-both-five-row-printers.md)

Use the registered rational \(z=0.994972537353826466283963\) and \(u=1.001150902242120987965758\). Put \(M=\mathbb E_{U_{60}}z^Fu^{K-30}\). The relative entropy of each \(Q_p\) against the positive normalized tilted law is nonnegative. Hence
\[
 \sum_p D_{\rm KL}(Q_p\Vert U_{60})
 \ \ge\ \log z\,\mathbb E L+\log u\,\mathbb E\sum_p(K_p-30)-P\log M,
\]
where \(L=\sum_p F_p\). With \(t=45/16\) and \(a=t\log z-\log M-60\log2/D\), this gives
\[
 \frac{\mathbb E L}{P}\ \ge\
  t+\frac{a-(60/D)[\eta\log2+(D-1-\eta)d]}{-\log z}.                   \tag{3}
\]
Equation (3) uses the complete joint bank law, including its optimized physical pivots. The rate \(a\) uses an exactly uniform reference at every parsed star. The earlier compiler used the same tilts in a union bound over clone words and tracked a base approximation and a switching allowance in its soundness proof.

The independent integer histogram has 376 nonempty \((F,K)\) classes. Starting with an empty bank, its checker adds each pair's four literal states, combines both banks by their actual minimum, and encloses the logarithms by rational series. Its outward bounds give
\[
 5.157509085\cdot10^{-12}<a<5.157509086\cdot10^{-12},
 \qquad
 1.023286290\cdot10^{-9}<a/(-\log z)<1.023286291\cdot10^{-9}.
\]
The result persists for fair sites with \(\eta\le4.4\cdot10^{-7}\). Separately, at \(\eta=0\) it persists if the root-mean-square spin bias is at most \(1/4{,}000{,}000\), since the entropy deficit of one binary spin is at most its squared mean by the chi-squared bound. Larger deterministic or input-derived biases may contain the satisfying word.

At degree \(D-2\) there is an explicit strictly passing **single-star type** obeying the fair marginal and scalar entropy budget. Start with the rational tilted law \(Q\) above. Require mean \(F=t-10^{-20}\) and mean \(K=30\). Let the required changes in these two means be \(b_F,b_K\). Add mass \(b_F/15\) at \((15,60)\), mass \(b_F/15-b_K/30\) at \((0,0)\), and subtract the sum at \((0,30)\), uniformly within each class. The corrected law \(R\) is positive. The symmetries of \((F,K)\) act transitively on the sixty positions, so the exact mean count gives sixty fair individual marginals. Its relative entropy satisfies
\[
 D_{\rm KL}(R\Vert U_{60})
 \le \sum_c\frac{(R(c)-Q(c))^2}{Q(c)}
       +(t-10^{-20})\log z-\log M
 <\frac{60\log2}{D-2}-1.3640\cdot10^{-12}.
\]
The arithmetic checks positivity, both means and the bound on all classes. This identifies a limit of the scalar entropy test. Extending this local type jointly over a signed lift would require an additional consistency argument.

## Radius and concentration

Give each pivot or exterior site independent seeds and permit each exterior to read seeds within distance \(R\) in the full bipartite incidence graph. For a source at \(s\), all sites of \(W_s\) and all their incident pivots belong to the ball of radius \(R+1\) about \(s\). Any non-tree edge in a bipartite breadth-first ball of radius \(R+1\) gives a cycle of length at most \(2R+2\). Thus if the compiler removed all cycles through length \(g\) and \(2R+2\le g\), condition (1) holds. This allows flows of information through an entire pivot to its other rows.

More generally each independent seed affects at most \(J=\max_i|\Gamma(W_i)|\) pivot costs. The read-\(J\) product bound on centered cost exponentials gives
\[
 \Pr\{\text{either optimized word passes}\}\le
        2\exp[-2\delta^2P/(225J)]
\]
when (3) gives a margin \(\delta>0\). Very large forest-shaped influence sets still obey the mean estimate, while the tail depends on their measured \(J\). At the certified ball radii \(J=O_D(D^{R+1})\). The registered length loop starts at eight, and a larger \(g\) requires \(D^{8g}\le L_{\rm copies}\le P\). This gives \(J=O_D(P^{1/16})\). Polynomially many trials are covered if their fresh conditional laws obey the same hypotheses. The constructor's fallback and globally correlated honest orientations have their own measured source geometries. [Read-\(k\) inequality](https://arxiv.org/abs/1205.1478) · [Registered sizing loop](../experiments/regular_socket_lifts_of_balanced_pivot_rows.py)

## Two neighboring whole stars on the original files

The finite signed socket has 120 pivots with degree-two exterior sites. From the received ordinary rows, turn each exterior name into the edge between its two pivots. The graph is \(K_{60,60}\). Bipartition it and use a sorted perfect matching. A fair bit at each matched exterior reaches both incident pivots' full stars. Suppressing the 119 degree-two exterior sites gives a tree touching all 120 pivots. Each exterior consults one of its two incident pivots with an independent fair choice, multiplies that pivot-pair bit by the received pivot and exterior occurrence signs, and emits the resulting spin. Two exterior names sharing no pivot can now have covariance of magnitude \(1/4\). At a fixed pivot, conditioning on its matching bit leaves distinct other-source bits across its sites. The two cases give the exact bank mean, including the special exterior joining the matched pivots.

Two ordinary rows in a bank have joint critical probability \(41/256\), whereas the product of their marginals is \(25/256\). The true expected optimized loss is \(116.2231212408\ldots\) at cutoff 337.5. Four independent draws produced pairs \(129/110,\ 150/155,\ 102/112,\ 112/105\) on both the 68,400-clause bare file and the 90,000-clause decorated file. The earlier signed planar pair solver returns 0/0 on those same clauses. These are degree-two controls. On the full registered degree the numeric conclusion comes from the analytic and rational bounds.

On the scaled degree-thirty fallback, the two common shore bits give zero loss in all four configurations on the 17,100- and 22,500-clause files. Every star sees both bits and its deficit from uniform is 58 bits. All thirty stars together exceed the 60-site forest budget, and the same shared-shore construction passes on the genuine registered fallback. The checker separately tests all subsets on 1,094 finite degree-two hosts, the hidden three-site expansion failure, and five real compiler sizing calls. [Independent histogram, source construction and literal scoring](../experiments/check_fair_full_incidence_neighborhoods_on_registered_sat_stars.py) · [Prior signed planar incumbent](planar-frustration-in-recovered-sat-pivot-frames.md)
