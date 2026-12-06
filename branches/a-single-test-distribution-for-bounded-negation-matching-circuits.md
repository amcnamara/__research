# One distribution of ordinary matching inputs for shared-negation circuits

**Theorem 1 (December 6, 2026).** Fix a size exponent \(D\). There is an absolute construction of a distribution \(\mu_{n,q}\) of labelled ordinary \(n\)-by-\(n\) bipartite adjacency matrices. The labels are their true perfect-matching decisions. For sufficiently large \(n\) and
\[
 0\le q\le\log_2 n-2\log_2\log_2 n-C_D,
\]
every size-\(n^D\) fan-in-two AND/OR circuit with at most \(q\) shared NOT gates has error at least \(2^{-q-3}\). A fixed final output complement may be free. Drawing the graph and its label takes expected polynomial bit time. The sampler uses only \(n,q\) and independent random bits.

A polynomial list of independent draws hits an error of **every** circuit with these budgets simultaneously with high probability. On the same distribution, \(q+1\) NOT gates suffice for an explicit polynomial-size circuit to achieve zero error. Among circuits whose output on the full cube depends only on the total number of edges, the optimal error with \(q\) internal NOT gates is exactly \(1/4\), even with the free final complement.

The external quantitative premise is Rao's monotone theorem for matching with a variable rank gap. Cavalar, Göös, Riazanov, Sofronova and Sokolov use a uniform permutation and a random odd cut to analyze monotone circuits. Our recursive negative graph needs at least the entire next block's number of unmatched vertices. Andrades' orbit amplification for CLIQUE motivates the averaging step below. The two-block installation and growth estimate come from the preceding total-matching restriction. [Rao, Theorem 1](https://homes.cs.washington.edu/~anuprao/pubs/matchinglowerbound.pdf) · [Cavalar et al., §3](https://arxiv.org/html/2507.16105v2#S3) · [Andrades, §4](https://arxiv.org/html/2611.41792v1#S4) · [Total-matching restriction](shared-negation-lower-bounds-for-ordinary-bipartite-perfect-matching.md)

## Uniform anchors with a matching-size gap

At side \(k\), let \(P\) be a uniform permutation graph. For \(1\le r\), \(2r<k\), independently choose uniform \(r\)-subsets \(U,V\) of the two shores. Let \(B\) consist of every edge incident to \(U\) or \(V\). Its rank (maximum matching size) is \(2r\). Match \(U\) to the first \(r\) columns outside \(V\), and \(V\) to the first \(r\) rows outside \(U\). The union \(U\cup V\) bounds the size of any matching from above.

Every perfect graph contains a permutation graph. Every graph of rank at most \(r\) is contained in a relabelling of \(B\). Indeed, alternating reachability from unmatched rows in a maximum matching gives a cover consisting of the unreached rows and reached columns. Each matched pair contributes one name, and every edge is covered. Enlarge each shore of this cover to size \(r\).

For a size-\(S\) monotone circuit \(g\), write \(u=\mathbb E g(P)\), \(v=\mathbb E g(B)\). If \(u-v>\epsilon\), evaluate \(g\) on \(M\) independent, uniform row and column relabellings of the same input. Monotonicity and the containments give expectation at least \(u\) on every perfect graph and at most \(v\) on every graph of rank at most \(r\). A threshold at \(M(u+v)/2\) distinguishes the two kinds except with probability at most \(\exp(-M\epsilon^2/2)\) per graph. Taking \(M=\lceil 4(k^2+1)/\epsilon^2\rceil\) and a union bound fixes one set of relabellings that works on every graph. Monotone sorting or elementary threshold gates compiled into AND/OR give total size \(O(M(S+1)+M^2)\). Rao's Theorem 1 with \(2k\) vertices and exclusion of a matching of size \(r+1<k\) requires \(\exp(\Omega((r+1)/\sqrt k))\) gates. Under this size threshold, \(u-v\le\epsilon\). The monotone circuit can output one on most members of both orbits. The difference of its two acceptance probabilities is what the restriction uses.

## Drawing a graph with a known label

For base side \(s\ge3\), set \(m_0=s\). At level \(i\) put
\[
 d=\lceil\sqrt{s m_i}\rceil,\quad k=m_i+d,\quad r=\lfloor d/2\rfloor,\quad
 m_{i+1}=m_i+k.
\]
Choose the largest integer \(s\) with \(m_q\le n\). The construction applies whenever \(m_q(3)\le n\). Since \(\sqrt{m_{i+1}}\le\sqrt2\sqrt{m_i}+\sqrt s\), we have \(m_q<(2+\sqrt2)^2 2^q s<12\cdot2^q s\), with the first inequality also valid at \(q=0\). Thus \(s\ge\lfloor n/(12\cdot2^q)\rfloor\) whenever the latter is at least three. Also \(k\le2m_i\) and \((r+1)/\sqrt k\ge\sqrt{s}/(2\sqrt2)\). At the base use \(r_*=\max(1,\lfloor s/4\rfloor)\), with \((r_*+1)/\sqrt s\ge\sqrt{s}/4\). With \(\epsilon=1/(2(q+1))\), one sufficiently large \(C_D\) assures the orbit bound at every level and at the base. Indeed \(M(S+1)+M^2\) is polynomial in \(n\) and \(\sqrt{s}\) exceeds a sufficiently large multiple of \(\log n\).

The base law gives probability \(1/4\) each to the empty graph, the complete graph, \(P\), and \(B\) at side \(s\) with parameter \(r_*\). Their matching labels are \(0,1,1,0\), respectively. Given a child \(W\) with side \(m=m_i\), choose a fair branch independently of it.

1. Draw \(Z=P\) on \(k\) per shore. Output the disjoint sum of \(W\) and \(Z\).
2. Draw \(Z=B\) with parameter \(r=\lfloor d/2\rfloor\). From the \(k-2r\) unmatched vertices on each shore of the specified maximum matching, select the first \(m\) for a copy of \(W\). Join the remaining \(k-2r-m\) pairs by an identity \(J\). Output the disjoint sum of the complete side-\(m\) graph and \(Z\cup J\cup W\).

In branch two the old graph, identity and child use disjoint edge positions. Matching number is subadditive under their union. Their separate maximum matchings can be taken on disjoint vertices using the specified old maximum matching. Hence the rank of the union is \(k-m+\nu(W)\). Both branches preserve the child's true matching label. After the last level, pad by a disjoint identity to reach \(n\). Uniform permutations and subsets can be drawn exactly by sampling without replacement with rejection of out-of-range random integers. The overall side, work per extension and number of levels are polynomial in the explicit input size. Independent row/column relabelling of the *entire* final graph may optionally be added. Conditioning on fixed relabellings gives the same circuit-class lower bound.

## Conditioning and simultaneous errors

For a monotone output at the base, the contributions of \(P,B\) to error sum to \((1-u+v)/4\ge(1-\epsilon)/4\). For the complement of a monotone output, at least one of the empty and complete inputs must be wrong. This contributes \(1/4\). In fact the complemented threshold for at most \(s\) edges separates the two interior anchor orbits perfectly. The two extreme graphs ensure the bound holds for both output polarities.

At an outer level fix any candidate circuit of the given size. With its first block complete and its second block variable, the input \(g\) of the first NOT is monotone. Define a good anchor as \(g=0\) on the permutation branch or \(g=1\) on the cover branch, measured **before inserting the child**. Its probability is \(((1-u)+v)/2\ge(1-\epsilon)/2\). In the first branch only deleting edges from the complete first block is necessary to install the child. In the second branch only adding edges to the second block is necessary. Both operations preserve the calibrated value of \(g\) on a good anchor. Fixing that anchor removes the first NOT at all its uses. Every free input of the smaller circuit is an original child adjacency bit. Output polarity survives. If the circuit has no internal NOT at this level, every anchor already gives a circuit with the requisite smaller budget.

For each fixed good anchor the conditional child law is **exactly the original child law**. The anchor and branch are drawn independently of it. The restricted circuit may depend on the anchor, so induction applies to each such circuit individually. At depth \(q\) the true error is at least
\[
 \frac{(1-\epsilon)^{q+1}}{4\,2^q}\ \ge\ \frac{1}{8\,2^q}.
\]
The same average error holds for a randomized mixture of circuits in the size and inversion budget whose choice is independent of the test graph.

There are at most \((c(n^2+S+2)^2)^{S+1}\) choices of an ordered circuit of size at most \(S\), output and polarity included, for an absolute \(c\). Thus
\[
 T=O\!\left(2^q\left[(S+1)\log(n^2+S+2)+\log(1/\delta)\right]\right)
\]
independent labelled draws give, with probability at least \(1-\delta\), a single list meeting the error set of every circuit in the class. Verification of an error for a supplied circuit takes a circuit evaluation. Efficient deterministic certification that a particular list hits the entire class remains open. If the distribution must also be independent of \(q\), mix uniformly over all feasible depths at side \(n\). There are at most \(1+\log_2 n\) of them. Each admissible \(q\) then has error at least \(1/[8(1+\log_2 n)2^q]\).

## An exact reader one inversion above the tested budget

At the base the four possible edge counts in increasing order are \(0,s,2sr_*-r_*^2,s^2\), and their labels alternate \(0,1,0,1\). At an extension the same child edge count \(w\) becomes \(w+a\) or \(w+b\), where
\[
 a=k,\qquad b=m^2+2kr-r^2+k-2r-m.
\]
We have \(b-a-m^2=(2r-1)k-r^2+d-2r>0\), since \(r\ge1\) and \(k\ge2r\). Even the full possible interval \(0\le w\le m^2\) is separated between these two branches. Identity padding adds a common shift. Every one of \(4\cdot2^q\) distinct edge counts has probability \(1/(4\cdot2^q)\), and the labels alternate along the whole sorted list.

A monotone sorting circuit supplies every threshold of the input edge count. There are \(2^{q+1}-1\) positive intervals followed by an upper endpoint, plus a final positive ray. Use Fischer's shared inverter on the upper threshold of each bounded interval. Its \(q+1\) NOT gates give all negated upper tests. Intersect each with its lower test and take the union with the ray. This is a polynomial-size exact circuit on the sampled support since \(2^q\le n\). [Fischer's inverter](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TM-065.pdf) · [Literal shared implementation](../experiments/check_residue_and_shared_inverters_on_clique_permissions.py)

For a symmetric reader with \(q\) NOTs, traverse a maximal increasing chain of adjacency matrices. Its output before the optional final complement can have at most \(2^q-1\) decreases. To see this, the input of the first NOT increases along the chain, so its output splits the chain into at most two constant intervals. Repeating with the remaining NOTs leaves at most \(2^q\) intervals of monotone output. This also bounds the decreases on a subsequence. On the supported weights, the target has \(2^{q+1}-1\) disjoint downward transitions and \(2^{q+1}\) disjoint upward transitions. An erroneous weight can destroy at most one transition of either specified direction. For the normal polarity count decreases, and for the free complemented polarity count increases. At least \(2^q\) of the equally likely weights must be wrong, giving error \(1/4\). Keeping just the last positive weight of each four-weight block attains this error with \(2^q-1\) upper tests and \(q\) NOTs. The global symmetry hypothesis ensures that the representative on an arbitrary chain has the reader's value for the sampled graph at that weight.

## Finite tests

At \(m=3,k=6\) the checker took all 756 outer anchors and all 17 distinct child atoms, calculated the matching rank of every one of the 12,852 graphs, and compared the conditional atom probabilities exactly. For \(g=X_{00}\land Z_{00}\) the certified event has mass \(41/72\) and preserves every child probability. A different filter that inspects the final sampled gate has mass \(19/432\) and forces the child's \(00\) entry to zero. The \(s=4\) complemented edge threshold made zero errors on the two interior orbits and had error \(1/2\) on the four-way law.

The previous literal 497,168-gate, one-NOT four-layer matching reader made 205 errors on 512 seeded true inputs of side nine. Independent augmentations checked another 864 graphs through depth three, including 360 nonempty identity pads. The two symmetric circuits were evaluated on every edge count at five choices of side and depth, for 1,680 literal outputs. Their budgets and errors agreed exactly. A further 1,000 draws checked the budget-specific weight labels and the mixed-budget matching labels. All counts concern this sampler and the specified circuits. The unrestricted decision has its usual polynomial-time matching algorithm. [Executable sampler and checks](../experiments/sampling_test_graphs_for_bounded_negation_matching_circuits.py)
