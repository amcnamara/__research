# What negative-gate certificates cost on cliques and colorings

**Theorem 1 (version 1, November 29, 2026).** Consider a Boolean circuit \(C\) for clique, or a circuit separating the positive and negative graphs defined below. Name any \(e\) of its signals whose replacement by free input wires leaves an AND/OR circuit \(D(x,y)\). Arbitrary gates, depth and sharing are allowed in the computations producing the named signals. Write \(s\) for the size of the remainder, including its used sources. At each positive graph choose a sufficient subset \(S_u\) of the true named signals. At each negative graph choose a sufficient subset \(T_v\) of the false ones. Set
\[
              \mu=\Pr_{u,v}[S_u\cap T_v\ne\varnothing].
\]
If \(\mu\le1/16\), \(\max_u|S_u|\le d\), \(d\ge1\), and \(5\le k\le n^{1/4}\), then \(s+e\ge n^{\Omega(\sqrt{k}/d)}\). There is no upper bound on the number of shared NOT gates in \(C\).

More generally, let \(\mathcal B\) be a public family of subsets of the named signals. If every \(S_u\) is the union of at most \(d\) members of \(\mathcal B\), then
\[
        O\!\left(s+e+\sum_{B\in\mathcal B}(1+|B|)\right)
                         \ \ge\ n^{\Omega(\sqrt{k}/d)}
\]
with the same \(\mu\). In particular all the signals used together at a positive input can share one marker when the distinct sets have an affordable total description. The conditions refer to the decision after clamping the named gates. Their total number and the separate marginal frequencies of their values do not determine the bound.

The external lower bound is Jan Krajíček and Igor C. Oliveira's Theorem 1.2(1), published in *Chicago Journal of Theoretical Computer Science* 2018, no. 1. The arXiv HTML labels it Theorem 2(1). Its exponent is \(\sqrt k/d\). The construction below turns sufficient values of genuine circuit signals into their robust local oracles. It also applies after the positive projection into the fixed three-occurrence half-clique host. [Published article](https://doi.org/10.4086/cjtcs.2018.001) · [Exact theorem, v3](https://arxiv.org/html/1704.06241#S1.SS1) · [Physical projection](clique-permissions-on-a-fixed-three-occurrence-exact-cover-print.md)

## The extremal evaluations

\(U\) consists of graphs having exactly the edges of one \(k\)-clique on \(n\) vertices. \(V\) consists of complete \((k-1)\)-partite graphs with every part nonempty. Choose \(u\) uniformly from \(U\), independently of \(v\). Choose \(v\) by a uniform coloring conditioned on using all \(k-1\) colors. This is uniform over the distinct graphs in \(V\), since each has \((k-1)!\) color labelings. No positive graph is a subgraph of a negative graph.

Let \(a(x)\) be the actual vector of named outputs. An accepting certificate satisfies \(S_u\subseteq\{i:a_i(u)=1\}\) and \(D(u,\mathbf1_{S_u})=1\). A rejecting certificate satisfies \(T_v\subseteq\{i:a_i(v)=0\}\) and \(D(v,\mathbf1-\mathbf1_{T_v})=0\). Both exist by taking all available indices. These clamps are the coordinatewise extremal completions. Replacing a shared node uses one variable on all its outgoing wires.

For signal \(i\) set \(U_i=\{u:i\in S_u\}\) and \(V_i=\{v:i\in T_v\}\). A monotone oracle equal to one on \(U_i\) and zero on \(V_i\) exists by upward closure of \(U_i\). For **every** simultaneous choice of separating monotone oracles, the vector at \(u\) dominates \(\mathbf1_{S_u}\), and the vector at \(v\) is bounded by \(\mathbf1-\mathbf1_{T_v}\). Monotonicity of \(D\) gives the required decisions. The measure of the union of rectangles \(U_i\times V_i\) is exactly \(\mu\). Each positive belongs to at most \(d\) of the \(U_i\), which is precisely the theorem's positive overlap hypothesis. Hardwiring the projection to the half-clique host preserves this construction on the original graph bits.

For the dictionary version replace input \(y_i\) by the OR of the markers of all bundles containing \(i\). For each \(u\) choose at most \(d\) bundles whose union is \(S_u\). Force their markers to one on \(u\). Force a bundle marker to zero on \(v\) whenever the bundle intersects \(T_v\). The resulting positive clamp supplies every bit of \(S_u\), and no bit of \(T_v\) can turn on at the negative clamp. A charged pair occurs exactly when the chosen union intersects \(T_v\). The new OR wires fit the stated incidence budget. Unused names may be pruned. The proof needs existence of the certificate choices, with no algorithmic assumption for finding them. [Circuit and clamping routines](../experiments/active_cut_certificates_on_clique_inputs.py)

There is an exact finite test for a particular cut. Let \(\mathcal P_u,\mathcal N_v\) be the inclusion-minimal sufficient true and false subsets. Among policies using true certificates of size at most \(d\), the minimum numerator of uniform pair locality is
\[
 \min_{\substack{S_u\in\mathcal P_u\\|S_u|\le d}}
     \sum_{v\in V}\min_{T\in\mathcal N_v}
                     |\{u\in U:S_u\cap T\ne\varnothing\}|.
\]
The inner choices are independent after all the positive choices are fixed. Passing to subsets only decreases cost. An absent positive choice makes the cap infeasible. This test can be exponential.

## A useful bundle and a mandatory shared gate

To see the distinction from simply counting gate occurrences, take \(h\) distinct maximal negative graphs \(v_j\). As a monotone test accept if CLIQUE holds or one of those \(v_j\) is a subgraph. AND this test with all \(h\) signals \(g_j(x)=\mathbf1[x\ne v_j]\). Each strict supergraph of \(v_j\) contains a \(k\)-clique. An added edge has both endpoints in one part, and one vertex from each other part completes the clique. Thus the combined circuit computes total clique, and removing an exclusion changes its answer. Every positive input needs all \(h\) cut signals in the displayed remainder. Each exceptional negative needs its own exclusion and every other negative needs none. Locality is \(h/|V|\). One shared bundle gives positive overlap one. At \(n=7,k=3,h=3\), the exact numerator is 105 among 2,205 pairs. The monotone test can be large.

There is also a polynomial-overhead obstruction to transferring the theorem from an arbitrary total clique circuit by keeping its negative gates in place. Assume \(k\ge3\), \(n\ge2k\). Let \(b=\binom{k}{2}\). The bit \(g=[|E|\le b]\) is one NOT of a monotone threshold. It equals one on every \(u\in U\) and zero on every \(v\in V\). The minimum edge count on \(V\) is \((k-2)(n-k+2)+\binom{k-2}{2}>b\), by concentrating all excess vertices in one part.

The predicate \(B=[x\in U\cup V]\) has polynomial-size ordinary circuits. For \(U\), check exactly \(b\) edges and exactly \(k\) incident vertices. For \(V\), check that the nonedge relation with the diagonal is transitive and has \(k-1\) equivalence classes. The least vertex of each class is adjacent in the graph to every earlier vertex, so these representatives can be counted in polynomial size. For **any** total clique circuit \(C\) the selector
\[
                  (B\land g)\ \lor\ (\neg B\land C)
\]
computes the same total function. Keep \(g\) as a distinct named cut and cut the output of \(\neg B\). One can cut \(B\) and any other gates necessary to leave a monotone remainder. Use a separate copy of the monotone threshold inside \(B\) if needed. At a positive input the true vector with \(g\) lowered to zero rejects because \(\neg B=0\). Therefore every truthful accepting certificate contains \(g\). At a negative input the true vector with \(g\) raised to one accepts because \(B=1\). Every truthful rejecting certificate contains \(g\). All pairs are charged. Bundles whose unions preserve these certificates have the same full cost.

This obstruction goes beyond a syntactic NOT count. The single polynomial-size density signal \(g\) already decides the **promise** \(U\) versus \(V\). Replacing just its behavior on that promise by any robust monotone circuit with locality \(\le1/16\) and constant positive overlap requires \(n^{\Omega(\sqrt k)}\) size. The matching \(n^{O(\sqrt k)}\) upper bound with overlap one follows from part (2) of the same external theorem. Taking all raw complement rails at face value also charges every pair, since every maximal coloring graph has an edge incident to an isolate of \(u\). These tests leave open a different representation of the *total* clique decision with inexpensive useful certificates. Neither correctness of a general circuit nor the premise \(P=BQP\) supplies such a representation here.

## Literal checks

The checker verified 18,803 clamped completions, 284 independent optimum comparisons and 8,320 bundle substitutions. A 585-gate selector on six vertices agreed with total clique on all 32,768 inputs. Its density gate occurred in all 620 positive/negative conflicts. On the fixed six-vertex physical host the checker read 765 permission signs, verified 1,020 permitted-clique tests and scored 783,792 clauses on two full lifts. These small controls test the transformation independently of the asymptotic range in the external theorem. [Reproducer](../experiments/check_active_cut_certificates_on_clique_inputs.py)
