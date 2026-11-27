# Encoding a hard quotient in rapidly mixing site components

Take a proper signed 3CNF with \(m>0\) clause occurrences. In its site walk, sample a native incidence, keep the other two sites fixed, and resample a clause containing those two sites uniformly over occurrences. The new endpoint is the remaining site. The transition sign is the product of the two preferred parity signs. Under this walk the stationary mass of a native site is its degree divided by \(3m\).

There is a deterministic polynomial construction with one walk component per used source variable, \(q^7-1\) sites in each component, and **every signed transition equal to \(+1\)**. Each component has absolute spectral gap at least \(1-4/q^3\). Here \(q>m\) may be chosen as large as any specified polynomial. Contracting each component by its constant relative signs recovers the original clause signs and scopes with a multiplicity factor \(q^{18}(1\pm 3/q)\) per original occurrence. Thus learning the relative signs exactly leaves a quotient that can still carry the optimal-gap SAT hardness.

## Dot-product clause sets

Choose a prime \(q>\max(m,48)\) and give each original occurrence \(C\) a distinct \(a_C\in\mathbb F_q^\times\). Make a copy of \(X=\mathbb F_q^7\setminus\{0\}\) for each used site, with \(N=|X|=q^7-1\). For each old ordered scope \((i,j,k)\), emit its same forbidden corner on every triple of twins \(u,v,w\) at those respective sites with
\[
                    u\cdot v=u\cdot w=v\cdot w=a_C .
\]
The old scope has distinct sites, so even equal clone indices give three distinct native sites. The explicit listing costs \(O(mq^{21})\) field operations by direct enumeration. A prime in the required range can be found deterministically, for example by sieving up to twice the lower endpoint. The construction also separates different occurrences on identical old scopes.

For \(a\ne0\), let \(A(u,v)=1_{u\cdot v=a}\). This symmetric zero-one matrix on \(X\) has row sum \(d=q^6\) and density \(p=d/N\). Distinct linearly independent vectors have \(q^5\) common neighbors. Two distinct proportional vectors have none. Consequently
\[
       AA^T=q^5 J+q^6 I-q^5\mathop{\rm blockdiag}_{\ell}J_{q-1},
\]
where the blocks are the nonzero points on the one-dimensional subspaces. On the orthogonal complement of the all-ones vector the operator norm of \(A\) is at most \(q^3\). For functions \(f,g:X\to[-1,1]\) this implies
\[
       |\mathbb E_{u,v} f(u)g(v)(A(u,v)-p)|\le q^3/N .
\]
Replace the three factors \(A(u,v),A(u,w),A(v,w)\) by \(p\) one at a time in their product against \(f(u)g(v)h(w)\). For each replacement, conditioning on the third site leaves a product of a function of each endpoint, bounded in absolute value by one. The error in the normalized triangle count is at most \(3q^3/N\). Since \(N^3p^3=q^{18}\), for *all* \(f,g,h:X\to[-1,1]\),
\[
 \left| q^{-18}\!\!\sum_{u\cdot v=u\cdot w=v\cdot w=a}
                  f(u)g(v)h(w)-(\mathbb E f)(\mathbb E g)(\mathbb E h)\right|
 \le \alpha,\qquad \alpha=3/q .
\]
Indeed the relative error before this simplification is \(3N^2/q^{15}<3/q\). Taking all functions equal to one proves the relative per-occurrence mass claim.

## Pullback of raw loss, parity errors and witnesses

For an arbitrary output word \(Y\), let \(Z\) be the random original word that independently chooses a uniform twin value at each original site. Use corner indicators as \(f,g,h\). Each occurrence's new raw failure count, divided by \(q^{18}\), differs by at most \(\alpha\) from its failure probability under \(Z\). The same estimate holds for its preferred-parity error: its indicator is half the sum of 1 and the signed product of three spin functions. If \(m'\) is the new number of clauses, then \(m'/(mq^{18})\in[1-\alpha,1+\alpha]\). In particular
\[
 \left|\frac{V'(Y)}{m'}-\mathbb E\frac{V(Z)}m\right|\le\delta,\qquad
       |e'(Y)-\mathbb E e(Z)|\le\delta,\qquad
 \delta=\frac{2\alpha}{1-\alpha}=\frac{6}{q-3}.
\]
The original word can also be recovered deterministically with raw loss at most \(m(V'(Y)/m'+\delta)\), by fixing its independent signs using conditional expectations. Conversely any original word extends constantly on its twins and has normalized loss and parity error within \(\delta\) of its original values. A satisfying original word has an exactly satisfying constant extension. The two optimum normalized raw losses thus differ by at most \(\delta\).

For the stronger promise on **every** satisfying output word, mere extension of one original witness would not suffice. If \(Y\) is satisfying, the product of its three independent original forbidden-sign frequencies on each clause is at most \(\alpha\). Set \(t=(6/q)^{1/3}<1/2\), and discard each local sign whose frequency is less than \(t\). Every site retains at least one sign. Every point in the Cartesian product of retained signs satisfies the original formula: a forbidden corner in this product would have independent probability at least \(t^3=2\alpha\). In particular, coordinatewise majority gives an exact original witness. Couple \(Z\) to a word in this product by replacing each discarded sign by its retained alternative. A site's sign changes with probability less than \(t\). If every original witness has \(e<\eta_0\), then every satisfying \(Y\) has
\[
                        e'(Y)<\eta_0+3(6/q)^{1/3}+\delta .
\]
This also proves exact equivalence of satisfiability in both directions. If the original promise guarantees only the existence of one near-parity witness, the construction guarantees such an extension but the displayed universal conclusion requires the corresponding universal original hypothesis.

## Every component has a gap approaching one

A fixed pair of twin sites determines the common tag \(u\cdot v\), hence its original clause occurrence. Every possible completion is a twin of the third *same* original site, and all completions have the same preferred parity. The signed transition is always positive, including loops. We show the full twin set is one connected component for each used site.

Fix one original occurrence at the starting site, with tag \(a\), and a starting twin \(u\). The number \(D_a(u)\) of possible ordered connector pairs \(v,w\) is bounded above by \(q^{11}+q^6\). There are \(q^6\) choices of \(v\) with \(u\cdot v=a\), and for \(v\) independent of \(u\) exactly \(q^5\) completions \(w\). At most one proportional \(v\) is possible, with at most \(q^6\) completions. There are at least \((q^6-1)q^5>0\) pairs, so conditioning on each occurrence is legitimate.

For any target \(u'\) linearly independent of \(u\), there are \(q^5\) vectors \(v\) with \(u\cdot v=u'\cdot v=a\). At most \(q^2\) lie in the span of \(u,u'\). For each remaining \(v\), there are \(q^4\) solutions \(w\) to \(u\cdot w=u'\cdot w=v\cdot w=a\). Exclude at most one \(w\) proportional to \(v\). Every such ordered pair is a possible first connector and, having independent endpoints, has exactly \(q^5\) possible terminal twins, including \(u'\). The transition probability to this target, even conditioned on the starting occurrence, is at least
\[
   \frac{(q^5-q^2)(q^4-1)}{(q^{11}+q^6)q^5}
       =q^{-7}\frac{(1-q^{-3})(1-q^{-4})}{1+q^{-5}}.
\]
Mixing over incident occurrences keeps the bound. From any \(u\) the number of independent targets is \(q^7-q\). This gives a total variation distance from uniform on \(X\) of at most
\[
  1-\frac{(1-q^{-6})(1-q^{-3})(1-q^{-4})}{1+q^{-5}}
    \le q^{-3}+q^{-4}+q^{-5}+q^{-6}<2/q^3 .
\]
Here the per-target lower bound is below \(1/N\), so it can be counted in the common mass with the uniform law. Every independent pair communicates in one step, and proportional points communicate in two via a point outside their line. Thus the twin component is connected. Its two arbitrary transition rows have total variation distance at most \(4/q^3\). The walk is reversible because sampling incidences conditional on the shared pair is symmetric. For any real test function the oscillation of its row averages contracts by at most this maximum row distance. Applying this fact to each nonconstant eigenfunction bounds every nontrivial absolute eigenvalue by \(4/q^3\). The stationary law can differ slightly from uniform; the contraction argument does not assume equality.

## A complete near-parity gap image

Fix \(0<\eta\le1\) and choose a fixed positive rational \(\zeta<\Delta(\eta/2)\) from the [energy reduction](rounding-low-order-clause-energy.md). Run that near-parity reduction with witness-error cutoff \(\eta/2\) and stricter soundness parameter \(\zeta/2\). Increase \(q\) until \(3(6/q)^{1/3}+\delta<\eta/2\) and \(\delta<\zeta/2\), also taking \(q>m\). The new output is satisfiable with **all** witnesses of parity-error fraction below \(\eta\) on YES, and has minimum raw loss fraction at least \(1/8-\zeta\) on NO. These are fixed constants and the reduction is deterministic polynomial time. Any desired fixed lower bound \(1-\epsilon\) on the absolute component gaps is obtained by also requiring \(4/q^3<\epsilon\).

Apply the same dot-product construction to every output of the upstream reduction, *including* its fixed easy-YES replacement. That replacement has only exact-parity witnesses, and the Cartesian-product argument gives the same universal near-parity property after expansion. A fixed NO, if wanted, is the lift of the eight forbidden corners on one triple, with \(q\) chosen by the same conditions. Every emitted instance therefore has the claimed positive signed transitions and nontrivial connected components. The obstacle in this family is the joint choice of a sign per component. There are three distinct components in every clause, and their number can grow with the input. This scope is consistent with algorithms that make the gauge choices efficiently when the number of components is logarithmic or most clauses give unary gauge parities.

[Exact finite-field, transition and loss controls](../experiments/encoding_hard_gauges_in_site_components.py)
