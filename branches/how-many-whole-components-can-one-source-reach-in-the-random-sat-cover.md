# How many whole components can one source reach in the random SAT cover?

On the published random cover of the compact SAT reduction, a single independent source can reach a constant times \(S^{3/4}\) whole exterior components and still have vanishing probability of producing a strict word. Here \(S\) counts the final ordinary clauses. For disjoint groups of at most \(B\) components with uniform complete marginals, the optimum passing probability on the covered YES inputs is
\[
                    \exp[-\Theta(S/B)]
        \qquad (1\le B\le K/16384),\qquad K=\Theta(S^{3/4}).
\]
The upper bound permits arbitrary computation, arbitrary dependence within each group, an input-dependent partition and arbitrary completion on all the small components. The matching lower bound is a construction given a perfect word. It prices the sampling restriction without solving witness acquisition. Either microscopic printer carries the same upper bound after arbitrary completion of the private sites. Its exact completion carries the lower bound.

The obstruction also applies to overlapping independent classical or entangled sources. A large component may read \(a\) sources, each of which reaches at most \(B\) large components, with \(aB\le K/16384\) and the size condition below. For this statement only the critical-row probabilities need be \(1/4\), and the tail is \(\exp[-\Omega(S/(D(1+aB)))]\), with \(D=O(\sqrt{\log S})\). The result holds on one common event of the actual reduction, simultaneously for all these choices. On the nontrivial branch this event has probability \(1-o(1)\) for exact permutations, or at least \(1-1/64-o(1)\) for the published strictly bounded-bit implementation. It holds on perfect and far inputs. [Published component lift, switches and attachment](whole-component-pivot-laws-on-a-linear-cover-of-the-compact-verifier.md) · [Uniform transport and deterministic square-free predecessor](nonlinear-couplings-of-uniform-words-on-compact-exterior-components.md)

## Counting repeated contacts of a set chosen after seeing the whole cover

Write \(s_0\) for the ordinary base size, \(C\) for the number of its exterior components, and \(D\) for the maximum of thirty and their numbers of incident rows. Each base pivot meets thirty different components. The base has \(n_E\le40\eta s_0\) exterior sites with a constant maximum site degree \(\Delta\), \(D=O(\sqrt{\log s_0})\), and exterior girth \(g=\Omega(\log\log s_0)\). Use the original fixed \(\eta<2^{-25}\) and original number \(K=\Theta(s_0^3)\) of copies. Each base incidence carries its own uniform permutation of the copy indices. Put \(N=Ks_0\). Before the switches, for a set \(U\) of component copies let \(m(U)\) be its incident row count and set
\[
        J(U)=\sum_p(\deg_U(p)-1)_+=m(U)-|\{p:\deg_U(p)>0\}|.
\]
The sum runs over the **received pivot copies**. Denote \(L=3+\lceil\log_2(120D)\rceil\). With probability tending to one, simultaneously for every \(1\le x=|U|\le K/2\),
\[
                   J(U)\le (L+1)x+\frac{4x}{K}m(U).                 \tag{1}
\]

First suppose that \(U\) is connected via common pivots. Encode a spanning tree on its members as a rooted plane tree. There are at most \(CK(120D)^{x-1}\) codes. The root has \(CK\) choices, the tree shape at most \(4^{x-1}\), and each tree link specifies a base pivot of its parent and a base component incident to that pivot. A fixed code determines the full list of base types, hence \(m=m(U)\) whenever the code is valid.

Explore this tree in its specified order. Call an exposure from a selected component copy towards its base pivot a forward query. Its answer is the pivot copy in that permutation. To discover a new child, use a forward lookup from the parent and a reverse lookup from that pivot copy to the child's base type. Stop on revisiting a selected component as a new child. Once the tree is complete, reveal all unexposed edges of its components. Repeated lookups add no edges. The \(x-1\) new-child edges each supply one repeated pivot contact. Every other repeat requires a **fresh forward** permutation entry leading to a previously visited pivot copy. The conditional chance of this event is at most \(x/(K-x)\). At most \(x\) copies of any one base pivot have appeared, since each selected component has at most one incidence there. At most \(x\) entries have been used in any one permutation. These facts apply to the actual adaptive history before the next query.

There are at most \(m\) fresh forward queries. Pad their repeat indicators with zeros after completion or a stop. For their sum \(Y\), successive conditioning gives
\[
                  \mathbb E 2^Y\le(1+x/(K-x))^m\le 2^{4xm/K}.
\]
Thus the chance that a given valid code violates (1) is at most \(2^{-Lx}\), meaning the joint event of validity and violation. For \(x\ge t=2\lceil\log_2(CK+2)\rceil\), summing over codes and sizes costs at most \(CK\sum_{x\ge t}2^{-3x}=o(1)\).

For \(x<t\) the chance of \(2x\) fresh repeats in a fixed code is at most \(\binom{Dx}{2x}(2x/K)^{2x}\le(3Dx/K)^{2x}\), with zero cost when there are fewer than \(2x\) queries. For this inequality, summing over the possible positions of the successes and conditioning successively suffices even at an adaptive stop. Put \(u=120D(3Dt/K)^2\). The total chance is at most \(CKu/(1-u)=o(1)\), since \(C\le s_0\), \(K=\Theta(s_0^3)\) and \(D=O(\sqrt{\log s_0})\). Thus \(J(U)\le3x\) throughout this window. Finally split arbitrary \(U\) into the connected components of its overlap graph. Different pieces touch disjoint pivot copies, so \(J\) and \(m\) add and each piece has size at most \(x\). This proves (1).

## A fixed deletion before the component words are drawn

Let \(T=2^{\lfloor(g-1)/2\rfloor}\), using the exterior girth in the compact base. The total row count in base components with fewer than \(T\) sites is at most \(2n_E\), by peeling vertices of degree at most two and the minimum-degree-three tree ball bound. Call the other component copies large. Thus \(T\ge(\log N)^\epsilon\) for a fixed \(\epsilon>0\), and there are at most \(Kn_E/T\) large copies. Allow \(a=a(S)\ge1\) with \(a\log(D+2)=o(T)\). Every fixed \(a\), and also \(a=\lfloor\sqrt T\rfloor\), qualifies. [Compact site counts and small components](choosing-compatible-local-words-on-the-complete-balanced-printer.md)

For each independent resource \(j\), let \(U_j\) be its set of large readers. Apply (1) to these input-dependent sets. At every pivot with multiple contacts in \(U_j\), retain one for this resource and mark its other contacts. Discard the union of the marked rows over resources, and all small rows. At every pivot the surviving component words come from disjoint resource sets. The additional number of discarded large rows is bounded by
\[
 \sum_j J(U_j)
 \le (L+1)aKn_E/T+\frac{4B}{K}\sum_jm(U_j)
 \le o(N)+\frac{4aB}{K}N.                                      \tag{2}
\]
The first term uses the **number of large components**. The second uses each component's actual row count and at most \(a\) incidences with resources. The bound includes every component set selected with knowledge of the signs and the wiring.

Let \(F\) be the sum of optimal pivot losses on the surviving rows. Every full word before the switches costs at least \(F\). At a surviving pivot the critical indicators are independent. If their marginal probabilities are \(q_e\), put \(D_-=\sum(1/4-q_e)_+\) over large rows. Monotone coupling to independent quarter-rate indicators and restoring ideal independent demands on all discarded rows gives
\[
  \frac{\mathbb E F}{N}
   \ge H_0-\frac{n_E}{2s_0}-\frac{aB}{K}-\frac{D_-}{N}-o(1),
 \qquad H_0=\frac{27065987806868645}{288230376151711744}.
\]
Each added fair-corner row can raise the minimum by at most its own demand, of mean \(1/4\). With fair marginal demands, the asymptotic margin above \(3/32\) exceeds \(0.00009\), using \(aB\le K/16384\) and \(n_E/s_0\le40\eta\).

The same estimate applies to the actual repaired print up to \(o(N)\) raw losses. An ordinary square in the lifted pivot–component graph projects to a base square. Above any fixed base square the expected count is one, by the uniform permutation around the cycle. There are at most \(30Ds_0\) base squares by counting the first incidence, another component at its pivot and the next pivot in that component. Thus with probability \(1-o(1)\) at most \(s_0^2\) lifted squares require removal. Each switch changes two rows and eliminates at least one square. At most \(K-1\) further switches connect the lift. At fixed named sites every pivot word, and hence its optimized cost, changes by at most \(2(s_0^2+K)=o(N)\). The switch only reassigns an intact signed exterior row to a different copy of its old pivot. Its marginal critical probability on its component word is preserved. The final charged attachment adds \(N^{o(1)}\) rows and joins just one old exterior component with a new one. Restrict each affected reader's word to its old sites. Every old large component still has a distinct reader. Arbitrary choices on the discarded small rows and the attachment cannot decrease \(F\) beyond the switch allowance. We have \(S=N+o(N)\). The usual NO soundness bound for the initial permutations and the YES constant lift hold on the same event. The published bounded-bit permutation sampler is within \(1/64\) total variation of the exact draw.

For classical independent sources or product multipartite quantum sources with local word outputs and no communication, disjoint resource sets are jointly independent. The dependency graph for the surviving pivot costs has maximum degree at most \(30D(1+a(B-1))\). A component shares a resource with at most \(a(B-1)\) other large components. Each large component touches at most \(D\) pivots. The coloring and bounded-variable exponential moment argument for the square-free cover therefore gives the claimed tail. A fixed smaller allowance for subsequent edits, charged by the number of rows touched, fits in the margin. [Dependency-graph proof](nonlinear-couplings-of-uniform-words-on-compact-exterior-components.md)

## The exact exponential order for disjoint groups

Suppose groups are independent, each contains at most \(B\) large components, and each large component has uniform marginal on **all** of its named bits. Its word consequently has independent bits internally, with arbitrary dependence between whole words in its group. Reveal the groups successively. Conditional on all earlier groups, the conditional expectation of \(F\) as a function of the current group is a constant plus \(\sum_{C}f_C(X_C)\). Each surviving pivot has at most one contact in this group, by the deletion with \(U_j\) equal to the group. The other groups remain independent of this one. A single bit \(v\) in \(C\) changes \(f_C\) by at most its exterior occurrence degree \(d_v\), since this bounds the number of affected clauses and each minimum changes by at most one per affected clause.

For a group containing \(b\le B\) large components, apply Hölder with exponent \(b\) to the exponential of the centered sum. The bounded-differences moment bound within each uniform word applies at argument \(bt\), and gives the conditional martingale bound
\[
 \mathbb E\exp\left[t\sum_C(f_C-\mathbb E f_C)\right]
           \le \exp\left(\frac{t^2B}{8}\sum_{v\text{ in the group}}d_v^2\right).
\]
Iterate over the groups. Since \(\sum_v d_v^2\le 2\Delta N\), a deviation down by \(u\) costs at most \(\exp[-u^2/(B\Delta N)]\). At any fixed fraction within the established margin this gives \(\exp[-\Omega(S/B)]\). A globally chosen classical mixture also obeys the bound when its conditional group laws satisfy the hypotheses.

Conversely, take a supplied perfect exterior word on the final received formula. Sort all exterior components in decreasing order of their sizes \(n_1,\ldots,n_c\). Split the list into successive batches of at most \(B\). Give each batch one uniform bit string of the length of its largest component. At each member XOR the first \(n_i\) seed bits with its reference word. These complete-word marginals are uniform. When all batch seeds are zero, optimizing the pivots and lifting produces a perfect native word. The sum of seed lengths is at most
\[
                      n_1+\frac{\sum_i n_i}{B}.
\]
Each batch maximum after the first is at most the average size in the preceding full batch. Here \(n_1=O(\sqrt{\log S})\), \(\sum n_i=O(S)\), and \(S/B=\Omega(s_0)\) throughout the stated budget. This gives success at least \(\exp[-O(S/B)]\), with a polynomial-time sampler given the reference. Both inequalities concern the same full-word sampling class on a perfect instance. Bounded-error acquisition on every reduced YES instance is still open.

The archive checks 12,943 terminal histories of adaptive lazy permutation exposure, all 1,296 full labelled covers of a four-slot control, 12,950 subsets of an actual lifted component graph, 4,270 resource exclusions and 51,840 literal ordinary row evaluations across a repair. The moment tests cover 10,368 individual-bit differences and uniform nonlinear joint words. Common-seed checks include 4,680 sorted length bounds and exact atom probabilities. The small-code union estimate is already below \(2.2\cdot10^{-6}\) at the stated \(s_0=2^{24}\) numerical control. The asymptotic theorem uses the proof of (1) on the original growing reduction. [Exact replay](../experiments/check_shared_resources_in_the_random_compact_cover.py)
