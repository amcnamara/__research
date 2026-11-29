# Deterministic counts with separated conflicting triangle records

At the native weight \(t=2^{-256}\), the separated-record sampler's **full printed partition** and the probability of every compatible complete printed atom have deterministic fully polynomial relative approximations. At least half the geometric names are pinned to an even record \(\alpha\), and all prescribed records different from \(\alpha\) are at mutual distance at least 201 on the degree-six open host. The supplied layout satisfies the internal-wall promises. The number of exceptions can be linear, their records can differ, and they can meet a printed join. The algorithm sums every private start and restores the original join factors. Its runtime exponent and constants are large. [Native model and wall promises](four-phase-sampling-on-dense-frustrated-triangle-laps.md) · [Component construction, native bounds and exact sampling](isolated-conflicting-records-on-dense-triangle-laps.md)

## An independent choice at each required name

Call the exceptional names roots, and put \(L=100\). A canonical label consists of an even record and three private flags. The first flag of each lap is fixed to zero in the open law. Baseline means \((\alpha,000)\). Each canonical word splits into disjoint connected components of nonbaseline labels, with no host edge between components. Their native open weights multiply. At a root \(a\) a short component contains \(a\), has at most \(L\) names, and respects all evidence. Its support is within distance \(L-1\) of \(a\). Any two short components at different roots can coexist. Let \(U_a\) be the sum of these activities in the baseline exterior, and let \(S_a\) independently have the normalized short-component law. The designated singleton \(s_a\) has the prescribed record, zero flags and weight \(w(s_a)\ge2^{-518}\). A short law can include different flag settings on the same support.

All other allowed components \(Q\) are explicit. Retain each allowed labeling separately. A component must agree with any pins in its support. Exclude candidates adjacent to a required root outside their support, since such a root must be occupied. Write
\[
 b_Q=\frac{w(Q)}{\prod_{a\in Q} w(s_a)},\qquad
 \phi_Q(S)=\prod_{a\in Q}{\bf1}_{S_a=s_a}
            \prod_{a\notin Q}{\bf1}_{\operatorname{supp}S_a\cap N[Q]=\varnothing},
\]
where products run over required roots and \(N[Q]\) is the closed host neighborhood. Fix a finite set \(F\) of available explicit components and any product distribution \(\nu\) on available short choices. Put
\[
 \Xi_F(\nu;z)=\mathbb E_\nu
 \sum_{\substack{\mathcal C\subseteq F\\\text{pairwise disjoint, nonadjacent}}}
 \prod_{Q\in\mathcal C} b_Qz^{|Q|}\phi_Q(S).
\]
For the full family and the independent normalized short laws the original canonical open partition is \((\prod_a U_a)\Xi_F(\nu;1)\). When an explicit component covers \(a\), requiring \(S_a=s_a\) gives probability \(w(s_a)/U_a\). The division in \(b_Q\) cancels its singleton weight. All other explicit components avoid this singleton automatically because they cannot touch \(Q\). The unabsorbed roots are precisely the independent short laws restricted to avoid the entire explicit list. Empty products give the same identity with no roots.

The native estimates give \(b_Q\le g_s\), \(s=|Q|\), where
\[
 g_s=
 \begin{cases}
   \min(2^{-256},2^{-13s}) & 1\le s\le100,\\
   448^{-s}&s>100 .
 \end{cases}
\]
A root-free component has \(w(Q)\le\min(2^{-256},2^{-14s})\). A component with one root has \(s\ge101\), and \(2^{518}\le(2^{14}/448)^{101}\). For \(l\ge2\) roots a depth-first return tour gives \(201l\le2(s-1)\) and \(2^{1036}\le(2^{14}/448)^{201}\). These facts prove the bound with the designated singletons in the denominators. Restricting allowed labels at any names only discards candidates or short choices, provided the baseline remains available at every nonroot and each designated singleton remains available at its root. These restrictions will restore the printed seams.

## A uniform rooted bound

Put \(v=101/100\), \(h_Q=v^{|Q|}g_{|Q|}\). At any name \(i\),
\[
 \sum_{Q\ni i} h_Q\le H=
 \sum_{s=1}^{100} 36^{s-1}31^s v^s\min(2^{-256},2^{-13s})
 +\frac{5}{16}\frac{x^{101}}{1-x}
 <\frac1{4{,}000{,}000},\qquad
 x=\frac{3125\cdot31\cdot101}{256\cdot448\cdot100}.
\]
The first count uses a return walk of length \(2(s-1)\) and at most 31 occupied labels per name. For the second, force \(i\) open in independent site percolation of probability \(1/5\). Each size-\(s\) connected set containing \(i\) occurs as its exact open component with probability \(5^{1-s}(4/5)^{|\partial Q|}\). The degree-six host gives \(|\partial Q|\le4s+2\), hence probability at least \((16/5)(256/3125)^s\). The events for different supports are disjoint. Multiplying the resulting count by \(31^s\) and summing gives the displayed rational expression.

## Nonvanishing for every product distribution

For \(|z|\le1001/1000\), every \(\Xi_F(\nu;z)\) is nonzero and each \(Q\in F\) satisfies
\[
 \left|\log\frac{\Xi_F(\nu;z)}{\Xi_{F\setminus\{Q\}}(\nu;z)}\right|\le h_Q .
\]
Use the analytic logarithm taking value zero at \(z=0\). The induction is simultaneous over all finite families and all product distributions on short choices, allowing point masses. It also allows the predicates at any specified subset of roots to be omitted throughout, retaining the same activities \(b_Q\). The empty family has partition one.

First take a family \(E\) of size strictly less than \(|F|\), so its deletion bounds are available. Hold all other priors fixed and compare two deterministic choices \(S,S'\) at one root \(a\). Fixing \(S\) deletes candidates failing its factor at \(a\), and leaves that root's predicate redundant on the others. The same holds for \(S'\). With this root's predicates omitted globally, the two candidate families differ only among components covering \(a\) or meeting \(N[S]\cup N[S']\). Their summed \(h_Q\) is at most \(\beta=(1+14L)H\), since each closed neighborhood contains at most \(7L\) vertices. Delete down to the common family in the two partition functions. The deletion bounds summed over the symmetric difference give a log ratio bounded by \(\beta\).

Consequently for any reference choice at \(a\), every deterministic choice yields a partition whose ratio to this reference lies within \(e^\beta-1\) of one. A positive convex combination remains in that disk, by linearity in the prior at \(a\). The ratio from either mixed prior to the reference therefore admits a logarithm of absolute value at most \(-\log(2-e^\beta)<2\beta\). The ratio is one at \(z=0\), so this is the same branch used in the induction. Changing from one prior to any other costs at most \(4\beta\) in log ratio, irrespective of the number of short states or the probability of the conditioning event.

For the induction step let \(F_0=F\setminus\{Q\}\), \(s=|Q|\), and let \(E\) remove from \(F_0\) every candidate meeting \(N[Q]\). Insertion gives
\[
 \frac{\Xi_F(\nu;z)}{\Xi_{F_0}(\nu;z)}=1+r,\qquad
 r=z^s b_Q \Pr_\nu(\phi_Q=1)
          \frac{\Xi_E(\nu\mid\phi_Q=1;z)}{\Xi_{F_0}(\nu;z)} .
\]
If the probability is zero, the insertion is zero. Otherwise the conditional prior is a product because \(\phi_Q\) is a product of single-root predicates. At most \(s\) coordinates can change. Each affected root is within distance \(L\) of some site of \(Q\), and a site within distance \(L\) of two roots would contradict separation 201. Deleting the incompatible candidates costs at most \(7sH\) in log ratio. Changing the priors on \(E\) costs at most \(4s\beta\). In particular
\[
 |r|\le g_s\big[(1001/1000)\exp(7H+4\beta)\big]^s
 <g_s(1004/1000)^s ,
\]
since \(7H+4\beta<1/500\). This bound is below \(1/1001\) for every \(s\), by the displayed \(g_s\). Thus \(1+r\ne0\), and
\[
 |\log(1+r)|\le |r|/(1-|r|)
 \le (1001/1000)(1004/1000)^s g_s \le h_Q .
\]
This closes the induction.

## Computing the open count

The degree of \(\Xi_F(z)\) is at most \(n\) because compatible supports are disjoint, and its constant term is one. Write \(R=1001/1000\). Factoring over its complex roots, all of modulus greater than \(R\), bounds the tail after order \(d\) of \(\log\Xi_F(1)\) by
\[
 n\sum_{j>d}R^{-j}/j\le nR^{-d}/[(d+1)(R-1)] .
\]
Taking \(d=O(\log(n/\epsilon))\) gives any requested additive error on the log scale. If this order exceeds \(n\), the finite partition can instead be computed directly in \(32^n\operatorname{poly}(n)\) bit operations, which is polynomial in \(n,1/\epsilon\) in this case.

For a subset \(T\) of names, restrict only the explicit polymers to those wholly contained in \(T\). Keep the original short priors and the original activity and compatibility tests. Denote the corresponding polynomial by \(\Xi[T]\). Join two names in an augmented graph whenever their open-host distance is at most \(2L\). Its maximum degree is bounded by a constant depending only on \(L\). If \(T\) separates into nonempty parts in this graph, \(\Xi[T]\) factors over them. Each explicit support is connected, and supports in different parts cannot geometrically conflict. Nor can their predicates read the same root, since that root would be within distance \(L\) of both parts.

Take the support Möbius differences
\[
 D(T)=\sum_{U\subseteq T}(-1)^{|T|-|U|}\log\Xi[U].
\]
They vanish on disconnected \(T\) by the stated factorization. Their coefficients through order \(d\) vanish for \(|T|>d\). Indeed each degree-\(j\) monomial in the formal logarithm uses a sequence of explicit lists with total size \(j\), and depends on the restriction \(U\) only by containment of its support union of at most \(j\) names. Möbius cancellation retains exactly union \(T\). Thus it suffices to enumerate connected site sets \(T\) of size at most \(d\) on the augmented graph. A return walk gives \(nC_L^d\) possible encodings for a fixed \(C_L\). Count each visited set once.

For \(U\subseteq T\) enumerate at most \(32^{|U|}\) site words. A word specifies the absent sites and an occupied explicit list through the unique connected decomposition of the nonbaseline sites. Reject any component with an impermissible label or type. Evaluate each surviving list using the independent short tables, multiplying its activities and the probabilities of the joint predicates at the affected roots. An absent explicit site at a root leaves its short law present. Sum with \(z\) marking the total explicit size, then compute the formal logarithm through the required order. Inclusion and exclusion over the \(2^{|T|}\) subsets and summation over connected supports use \(n\exp(O_L(d))\operatorname{poly}(n,d)\) bit operations. At the fixed weight each short table has bounded support and bounded denominators depending only on \(L\). Open edge factors are dyadic of bounded bit length, even for a half wall. A common denominator for restricted coefficients through order \(d\) can use powers of \(2\) and of the fixed common multiple of all short-table numerators and denominators, with polynomial-size exponents, and the integers through \(d\) from the formal logarithm. Sums, products, the final exponential and the factors \(\prod_a U_a\) can therefore be evaluated with polynomial bit precision and directed rounding. The coefficient calculation is local even when the number of roots is extensive.

## Restoring the six seam factors

The six omitted printed factors together, averaged over the eight start assignments, form a function \(J\in[2^{-774},1]\) of the labels at at most nine names. Use just the distinct names if several endpoints coincide. At a nonroot let the safe label be \((\alpha,000)\). At a root let it be the prescribed record with flags zero. Both agree with the canonical start conventions. For one endpoint label \(y\) different from its safe value \(b\), write its indicator as
\[
 {\bf1}_{y}={\bf1}_{\{b,y\}}-{\bf1}_{\{b\}} .
\]
For \(y=b\) a single safe singleton restriction suffices. Apply these identities on each endpoint, retaining only domain restrictions within the original evidence. Every resulting open partition preserves all designated singleton weights. For \(m\le9\) distinct names, summing against the exact \(J(y)\) needs at most \(32^m2^m\le64^9\) signed restricted open partitions, each between zero and the unrestricted open mass \(Z_o\). The true seam-weighted sum is at least \(2^{-774}Z_o\). Approximating each restricted count within absolute error \(\eta Z_{\rm restricted}\) thus incurs at most \(64^9\eta Z_o\) in additive error. For \(0<\epsilon\le1\), \(\eta=\epsilon 2^{-776}/64^9\) leaves room for directed arithmetic and gives multiplicative error at most \(1+\epsilon\) in either direction.

Multiply the seam-weighted partition by \(8W_*\) with \(W_*=2^{6n+1}t^{9n/2}\) from the original printer. For a compatible complete assignment its unnormalized native mass is known from its printed loss, so division by the deterministic partition enclosure yields its probability enclosure. The root tables retain all free private flags, and the seam average restores every missing start and join. The earlier exact sampler continues to apply on the same family.

The executable checks sum 232 independent short-root choices and compare 64 support coefficients against direct enumeration. They also check signed restrictions on endpoint labels, positive-width bounds after exponentiation, and twelve absolute partition intervals on printed layouts. The normal entry point is `IsolatedRecordLaps.partition_interval(epsilon)`. The Taylor bound is asymptotic. The small full-layout fixtures use the exact transfer path, while the coefficient and signed-filter checks exercise the expansion separately. [Deterministic evaluator](../experiments/counting_separated_conflicting_records.py) · [Exact checks](../experiments/check_deterministic_separated_record_counts.py)
