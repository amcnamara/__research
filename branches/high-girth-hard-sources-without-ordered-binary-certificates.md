# A high-girth hard source with no ordered binary certificate

Fix any required incidence girth \(g\). The original connected, proper, linear source promise remains NP-hard on a subclass with the following property. On every sufficiently large YES instance in that subclass, **every ordering of the names and every choice of at most \(s/7350\) exceptional rows gives an inconsistent binary formula**. Ordinary rows drop their earliest name, and each exceptional row is free to drop any of its literals. Here \(s\) counts all original source clauses after the reduction. The ordering and exceptions can depend on the complete signed formula and even on a perfect witness.

On NO every source word still loses at least \((3/32+3/44032)s\) clauses. The same two five-row printers and the same strict \(3s/32\) source verifier apply. Thus this excludes a proposed witness method on a hard family. Finding a different witness operation or a \(9s\)-bit estimator for all its images remains open. Such a bounded-error quantum algorithm would give \(\mathrm P=\mathrm{NP}\) under the external premise \(\mathrm P=\mathrm{BQP}\). [Original high-girth hardness reduction](high-girth-source-junctions-at-nine-bits.md) · [Exact native loss and readout](sat-loss-at-five-row-private-junctions.md)

## A fixed guard with a linear ordering cost

Use \(n\) variables and 56 layers of \(n\) clauses. For each layer independently choose two uniform permutations \(\pi,\sigma\) on the names. Its clause with first port \(i\) uses the other ports \(\pi(i),\sigma(i)\). In the first eight layers print \((\neg x_i,x_{\pi(i)},x_{\sigma(i)})\). The last 48 layers have three negative literals. The all-zero word satisfies the source. Each site has degree 168 counting ports.

**Lemma.** For each fixed \(g\), for all sufficiently large \(n\) there exists a connected lift of incidence girth greater than \(\max(g,4)\) with both properties below.

- Zero is the unique perfect word even after a whole specified negative layer is removed.
- With \(w=\lfloor n/24\rfloor\), every \(w\)-set \(W\) has fewer than \(4w\) positive-layer clauses whose head \(i\) and at least one of whose two other names belong to \(W\).

For a nonempty one-set \(W\) of size \(u\le n/4\), every positive clause headed there must have a successor in \(W\). Specify one of its two ports in each of the \(8u\) clauses. In a single permutation, requiring \(j\) distinct images to land in \(W\) costs \((u)_j/(n)_j\le (u/n)^j\), where these are falling factorials. A union bound over the choices of port and \(W\) gives
\[
       \Pr[\text{a surviving }u\text{-set}]
        \le \left[e\,2^8(u/n)^7\right]^u .
\]
The sum through \(\sqrt n\) tends to zero by bounding the base there by \(e2^8 n^{-7/2}\). Above \(\sqrt n\) and through \(n/4\) the base is at most \(e/64<1\).

For \(x=u/n\ge1/4\), consider a negative layer. Among the \(u\) selected heads let \(J\) count those with \(\pi(i)\in W\). Conditional on them, the chance that \(\sigma\) avoids \(W\) at all \(J\) sites is at most \((1-x)^J\). To average this bound, sample without replacement \(u\) weights from a population with weight \(1-x\) on \(W\) and one elsewhere. The mean product is at most the \(u\)-th power of the mean weight. Indeed averaging two entries at fixed sum only increases the elementary symmetric polynomial, since the coefficient of their product is nonnegative. Consequently the chance of no violated negative triple is at most \((1-x^2)^u\le e^{-nx^3}\). The 47 negative layers retained after the deletion give an upper bound \(2^n e^{-47n/64}=o(1)\) for the existence of any such one-set.

For the second property take a fixed \(W\) of the specified size \(w\). If it supports at least \(4w\) owned clauses, choose these from its \(8w\) rows, and choose one internal successor per selected row. The same permutation estimate, now summed also over \(W\), gives
\[
       \binom nw\,2^{8w}2^{4w}(w/n)^{4w}
         \ \le\ [e\,2^{12}(w/n)^3]^w<(8/9)^w .
\]
Connectivity also holds with probability tending to one. A variable component of size \(u\le n/2\) has to be invariant under both permutations even in the first layer. Summing \(1/\binom nu\) over \(1\le u\le n/2\) gives \(o(1)\).

For completeness, fixed incidence girth has positive limiting probability in this permutation model. Regard each layer as one base clause with three labeled parallel ports going to one base variable. Take three independent port permutations per clause type. Reindexing its copies by the first port recovers the normalized model above. Let \(X\) count unoriented simple cycles of length at most \(\max(g,4)\) in the lifted multigraph, including two-edge cycles on distinct parallel ports. For a fixed projected diagram with \(v\) distinct vertices and \(e\) distinct edges, there are \(O(n^v)\) labelings. A consistent labeling has probability \(\prod_p 1/(n)_{\ell_p}=O(n^{-e})\), with \(\ell_p\) the number of distinct images required in port permutation \(p\). Inconsistent specifications contribute zero. There are finitely many diagram types for a fixed number of short cycles. Each single-cycle contribution is a bounded rational function of \(n\) and has a limit. Write \(\mu=\lim \mathbb EX\).

For each fixed \(j\), disjoint ordered \(j\)-tuples of cycles contribute \((\mathbb EX)^j+O(1/n)\). Enforcing disjoint copy names removes \(O(1/n)\) of labelings of fixed types, and the joint falling-factorial factors on those names differ from the separate factors by \(1+O(1/n)\). A tuple of distinct cycles that overlap has a component with at least two cycles, hence \(e\ge v+1\) in the union. Its contribution is \(O(1/n)\). It follows that \(\mathbb E(X)_j\to\mu^j\). Finite Bonferroni upper and lower sums for \(X=0\), followed by increasing the truncation order, give \(\Pr[X=0]\to e^{-\mu}>0\). Intersecting with the three events of probability tending to one proves the lemma. Girth greater than four also gives proper triples and at most one shared site per pair of clauses.

Take any such guard with \(n\ge600\), \(G=56n\) rows, and its unique perfect word. In any priority order look at the first \(w\) **guard** sites. At most \(4w-1\) of their \(8w\) critical clauses could have an earlier peer. More than \(4w\) clauses lose their unique true literal and each requires its own exception. Since \(w\ge n/25\), this exceeds \(G/350\) exceptions. This argument depends only on the relative priority of the guard sites. An external ordering can place arbitrary other sites between them.

The constant guard for a particular \(g\) can be found deterministically by enumerating increasing \(n\), port permutations, and the finite predicates of the lemma. The cost depends on \(g\). It is a fixed precomputation for the stated reduction, and its runtime can be very large. The executable predicate tests the actual graph, prefix sets and all potential nonzero supports. The separate 31-site linear guard has an explicit sharp optimum and supplies a practical girth-six control. [Finite enumeration and certificate](../experiments/high_girth_guards_for_literal_priorities.py) · [31-site proof](frozen-ordinary-cells-against-informed-literal-priorities.md)

## Attachment to the original hard promise

Start with the established connected hard source of \(S\) clauses, girth greater than \(\max(g,4)\), perfect YES and NO loss at least \(2295S/22016\). This is the quantitative high-girth transport of the perfect-completeness E3-SAT gap. [Source reduction and constants](high-girth-source-junctions-at-nine-bits.md) · [Kun, twisted products](https://arxiv.org/abs/0706.1701) · [Håstad, Theorem 6.5](https://johanhastad.se/optimalinap.pdf)

Append \(m=\lfloor S/[9(G+1)]\rfloor\) disjoint guards in a chain. Each connection adds one clause \((\neg a_j,b_{j-1},p_j)\), where \(a_j\) belongs to the new guard, \(b_{j-1}\) to the preceding guard or the old source, and \(p_j\) is fresh. Use different incoming and outgoing sites at each guard. These connections form a tree after contracting components. Every incidence cycle stays in its original component. All scopes stay proper and linear, and only one old site's occurrence increases, by one. The attached input can inherit nonregular degrees from the original hard source.

For **each old word**, setting the guards to zero satisfies every extra clause, and additions can only increase the loss. Thus the minimum over all extensions equals that word's old loss exactly. Every perfect extension has all guards zero. The new size \(S'=S+m(G+1)\le 10S/9\) gives NO fraction at least
\[
                 \frac{2295}{22016}\frac9{10}
                      =\frac3{32}+\frac3{44032}.
\]
When \(S\ge18(G+1)\), \(m\ge S/[18(G+1)]\), so \(mG/S'\ge G/[20(G+1)]\ge1/21\). Every priority needs more than \(mG/350\ge S'/7350\) exceptions just on the guards. The bound holds simultaneously for all algorithms choosing orders or exceptions. For fixed \(g\), omitting bounded old input sizes does not affect hardness. Any finite exceptional sizes can be decided directly. The remainder of the transformation takes polynomial time in the original input.

## Cost of falling back on guard assignments

For a complete source assignment call a guard bad if it violates at least \(3G/32\) internal source clauses. On the exact native target, condition on all source bits outside one guard after summing the original microscopic degrees of freedom. At most two connecting clauses affect its conditional. A zero guard satisfies its internal clauses. In either printer at \(t=2^{-256}\), the contracted weight of a clause with \(j\) true literals is between \(L t^{\mathbf1\{j=0\}}\) and \(8L t^{\mathbf1\{j=0\}}\). Comparing all bad guard words to its zero word gives the uniform conditional bound
\[
 \Pr_{\rm native}(\mathrm{bad}\mid\mathrm{outside})
       \le 2^n 8^{G+2}\,t^{3G/32-2}
       =2^{n-21G+518}<1/1024 .
\]
It holds after coarser conditioning outside the guard by averaging. It is independent of the old source's promise. [Exact private sums used in this comparison](sat-loss-at-five-row-private-junctions.md)

For a fair word on an intact guard, the mean failed fraction is \(1/8\) since every triple is proper. Even if a bad word failed every row, this mean would require bad probability at least \((1/8-3/32)/(1-3/32)=1/29\). Fair independent guard bits make these events independent across guards. Let \(B\) be the number of bad guards and \(E=\{B\le m/64\}\). On the target, iterated conditioning gives \(\mathbb E2^B\le(1+1/1024)^m\). On the independent fair fallback, \(\mathbb E2^{-B}\le(1-1/58)^m\). Markov's inequality yields
\[
                P_{\rm native}(E)\ge 1-e^{-m/128},
                 \qquad Q_{\rm fair}(E)\le e^{-m/160}.
\]
For a proposal that requires a satisfiable priority projection before using any other source law and otherwise uses independent fair guard bits, the projection always fails below the exception budget. Arbitrary sampling of the other source bits and arbitrary microscopic completion are allowed. Its full reverse moment on **both promises** is at least \((1-e^{-m/128})^2e^{m/160}\).

A menu of \(T\) fallbacks can keep any joint law on guard names if that law is independent of their literal sign rotations. Rotate all sites of the guards independently and consistently, including their bridge occurrences. Averaging a fixed candidate over these rotations gives fair independent bits in the original coordinates. Thus some signing has total candidate mass on \(E\) at most \(T e^{-m/160}\), allowing an informed selector and dependent candidates. The moment bound on that signing loses at most a factor \(T\). A rule that recognizes the guard and explicitly reconstructs its orientation can use that information.

## Finite controls

The two checkers exercise the reduction's arithmetic and its native readout separately. The arbitrary-girth guard existence is proved above. The explicit girth-six cell is an actual cyclic permutation lift. Its greatest number of supported critical rows over prefix sizes 1, 2, 3 and 4 is \(0,1,3,6\), from all 36,456 subsets. The tests compare 2,079 exact hypergeometric avoidances to the single-layer bound, enumerate 15,016 pairs of small port permutations, and check the hard-gap and exception constants at 1,742,373 clause budgets. Two unrestricted native bridge clauses give local high-loss probability upper bounds with base-two floors \(-3067,-3046\) on the 31-site cell in the two printers.

Attaching one intact linear guard to a 1,550-row linear source preserves incidence girth six. Attaching six to each published two-sheet ordinary control gives 17,320 clauses. The old NO floor \(1662\) exceeds \(3(17320)/32\). Explicit source words have losses 0 and 1,792 across the two inputs, and their complete minimizing lifts attain exactly those losses on 329,080 bare or 433,000 decorated rows per input. [Exact guard bounds and budget tests](../experiments/check_high_girth_guards_for_literal_priorities.py) · [Literal attachments and regular controls](../experiments/check_frozen_cells_for_ordered_binary_projections.py)

    python3 -B experiments/check_high_girth_guards_for_literal_priorities.py
    python3 -B experiments/check_frozen_cells_for_ordered_binary_projections.py
