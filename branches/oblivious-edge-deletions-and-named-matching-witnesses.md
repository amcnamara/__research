# Oblivious edge deletions and named matching witnesses

A test of a matching selector may sample its entire deletion sequence before receiving any answers. On \(n\) vertices per shore, let \(V_n\) be the supremum over laws of such nested feasible graphs of the minimum expected number of changes of the **whole named perfect matching**. The minimum ranges over deterministic selectors valid on every feasible graph. All updates can be single edge deletions. Writing \(H_a=\sum_{j=1}^a 1/j\), we obtain

\[
 (n+1)H_n-2n\ \le V_n\le H_{n!}-1 .
\]

Thus \(V_n=n\ln n+O(n)\). The exact values at sides two and three are \(1/2\) and \(17/12\). A single polynomially sampled matrix also tests selectors allowed to give wrong answers. If a circuit has \(q\) shared NOT gates its probability of naming a legal matching on this distribution is at most \(2^q/((n+1)H_n-2n)\) for \(n\ge2\). A globally shuffled process retaining only one hidden permutation gives the same leading change rate and is invariant under independent relabellings of both shores.

The adaptive test on the very same decision domain can force \((n-1)^2\) changes by choosing a facet after seeing each answer. In the oblivious tests the future deletions are hidden. An algorithm that sees the whole chain can use a matching of its smallest graph throughout. Bernstein and Dudeja study random arrivals of edges and maximum matchings of potentially different cardinalities. Their statistic adds the sizes of successive symmetric differences and their lower bound permits advance knowledge of the whole order. [Adaptive face-chain theorem](the-inversion-cost-of-returning-a-perfect-matching.md) · [Bernstein and Dudeja, §2 and Remark 4](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSTTCS.2020.11)

## A row distribution with an exact change law

The proof-construction researcher supplied the following distribution. Start with the complete matrix. Row by row, consider its \(r\) currently unreserved columns. Delete a uniformly random one while \(k\ge2\) choices remain, reserve the last one and go on to the next row. Entries of the row in previously reserved columns may stay present. The rows already processed have forced, distinct partners, by induction. The new row must use one of its \(k\) choices. All residual rows still have a complete submatrix on their unreserved columns. Independently shuffling a full column list for each row before starting, and skipping previously reserved columns, realizes this law. Remaining unusable edges can be deleted at the end.

Conditional on the entire past and any independent coins of a causal selector giving a valid answer, the next deletion hits that answer with probability \(1/k\). The ordered hit indicators therefore have the product Bernoulli law with these deterministic probabilities. Every hit forces a change. Any fixed-priority selector, which returns the first present permutation in its own total order, changes exactly on hits. This proves the exact optimal expected cost for this law,

\[
 L_n=\sum_{r=2}^n\sum_{k=2}^r\frac1k=(n+1)H_n-2n.
\]

The lexicographic priority in particular can be evaluated in polynomial time by testing successive choices for a perfect extension. Independence also gives the usual Chernoff lower tail for the number of forced changes on this law.

For a **single** observed graph, sample a predeletion stage with probability \(1/(kL_n)\), generate the random prefix and give only the matrix to the circuit. This has an exact polynomial-bit sampler since \(n!\) clears every denominator \(k\). Inspect a full sampled chain with any fixed circuit, allowing invalid outputs at arbitrary stages. In the direction of increasing inputs its \(q\)-bit NOT signature is lexicographically nonincreasing. During any interval of constant signature the output bits are monotone. The valid named matchings form an antichain, in incidence or in uniform row or column identifier codes. At most one distinct valid matching can appear in such an interval. If a hit removes its edge, that matching remains infeasible for the rest of the interval. Thus at most \(2^q\) hits of valid reports occur along the whole chain. Conditional on a currently valid report, its next-hit probability is \(1/k\). Taking expectations gives the stated single-matrix success bound. The same calculation applies after fixing independent circuit coins. In particular constant worst-input success requires \(q\ge\log_2 n+\log_2\log_2 n-O(1)\) even at unrestricted size. Every graph in this test has a perfect matching. [Formal signature decrease and bound](../lean/MatchingWitnessInversions.lean)

## The upper bound and its implementation cost

Choose one uniformly random priority order of all \(n!\) permutations. On a fixed deletion, suppose the numbers of permitted permutations before and after are \(a\ge b\ge1\). The highest-priority previously available permutation is uniform in its set. The probability of a change is exactly \(1-b/a\), bounded by \(H_a-H_b\). Telescoping proves the upper bound on every fixed chain. Averaging over any given distribution of chains fixes a single deterministic priority attaining that upper bound in expectation. Describing an arbitrary full permutation priority table costs factorial space or more. This argument gives no polynomial-size static implementation of the universal random priority.

A causal algorithm with memory attains the same transition costs efficiently. Begin with a uniform perfect matching. Keep it when it survives and otherwise sample an independent uniform matching of the new graph. Conditional on survival the old matching is uniform on the survivors. Induction gives the uniform marginal at each stage of any fixed chain and an expected total of at most \(H_{n!}\) samples including the first one. Göbel, Liu, Manurangsi and Pappik give an exact uniform sampler for general feasible bipartite graphs in expected \(O(n^{15}(\ln n)^4)\) time. Invoking it on each refresh and maintaining the current matching gives expected polynomial time for the entire stream. This algorithm receives successive updates and retains its last answer. [Exact bipartite sampler, Theorem 2](https://arxiv.org/html/2410.00882v2#S1)

For \(n=2\) any first effective deletion eliminates one of two matchings, giving value \(1/2\) by symmetry and priority. For \(n=3\) the first deletion from the complete graph takes the count from six to four, so every fixed chain costs random priority at most \(1/3+H_4-1=17/12\). Any shorter chain can be extended upward to the complete matrix. For equality, choose this first edge uniformly. In the resulting three-dimensional face the four remaining vertices form a simplex. Each has a private edge, since the opposite facet is specified by setting a coordinate to zero. Repeatedly choose one remaining permutation uniformly and delete one of its private edges, through the last pair. This can be precomputed without seeing any answer. The successive hit probabilities are \(1/3,1/4,1/3,1/2\) for every valid selector.

## Fully shuffled edges around a hidden perfect matching

Choose a uniform permutation \(P\) and delete **every** edge outside \(P\) in a uniformly shuffled order, starting at the complete graph. Given any observed order prefix, \(P\) is uniform over the \(Z(G)\) remaining perfect matchings. Each permissible plant assigns the same probability to that ordered prefix. For \(s\) surviving edges, the planted measure on graphs is the uniform \(s\)-edge measure tilted by \(Z(G)\). Under the uniform measure its mean is

\[
 \bar Z_s=n!\,\frac{(s)_n}{(n^2)_n}.
\]

Consequently \(\Pr_{\rm planted}[Z(G)<e^{-n}\bar Z_s]\le e^{-n}\) even where the uniform measure may put substantial mass on infeasible graphs. For \(s\ge2n\),
\(\log\bar Z_s\ge n\log(s/n)-n(1+\log2)\), using \(n!\ge(n/e)^n\) and \(s-n+1\ge s/2\). All logarithms in this section are natural.

Fix a reported legal permutation \(M\) based on the past. Set \(p_i=\Pr[P(i)\ne M(i)\mid G,\text{past}]\), \(D=\sum_i p_i\), and let \(d_i\) be row \(i\)'s degree. Entropy subadditivity, the bit specifying a disagreement, and the possible partners on disagreement give

\[
 \log Z(G)\le n\log2+\sum_i p_i\log d_i
 \le n\log2+D\log(s/D)
 \le n(\log2+1/e)+D\log(s/n).
\]

The middle inequality uses Jensen with weights \(p_i/D\) and \(\sum_i p_i d_i\le s\). The zero case follows directly. The last inequality uses \(D\log(n/D)\le n/e\). On the good event above this yields \(D\ge n(1-4/\log(s/n))\). Conditional on the plant, the next deletion is uniform on the \(s-n\) removable edges. Its probability of forcing a change, conditional on the public past, is \(D/(s-n)\).

Summing from \(s=4096n\) to \(s=n^2\) now gives an expected \(n\log n-O(n\log\log n)\) forced changes for **every** causal selector. More explicitly, for \(n\ge4096\) a lower bound is

\[
 (1-e^{-n})n\left[\log(n/4096)-4\log\!\left(\frac{\log n}{\log 4096}\right)\right].
\]

Here \((1-4/\log(s/n))/s\) decreases on the integration range. For an upper on this same law use any fixed priority. It changes only on a hit and the conditional hit chance is at most \(\min(1,n/(s-n))\). The sum is at most \(n+n(H_{n^2-n}-H_n)=n\log n+O(n)\). Even a polynomial-time lexicographic selector thus has the same leading rate on this symmetric law.

For each fixed \(0<\epsilon<1\) the lower also holds with at least \((1-\epsilon)n\log n\) hits except with probability \(\exp(-\Omega_\epsilon(n\log n))\) at sufficiently large \(n\). Restrict to \(s\ge n^{1+\epsilon/8}\), and mark a graph bad when \(Z(G)<e^{-\epsilon^2 n\log n/128}\bar Z_s\). A union bound over the visited sizes prices all bad graphs by \(n^2 e^{-\epsilon^2 n\log n/128}\). On good graphs the same entropy inequality gives \(D\ge (1-\epsilon/4)n\) for sufficiently large \(n\). The deterministic lower hit probabilities then sum to at least \((1-\epsilon/2)n\log n\). After the first bad graph one may use independent dummy Bernoulli hits at their lower rates to retain a conditional lower bound through every stage. The conditional exponential-moment Chernoff argument for these indicators gives the claimed tail, adding the probability of encountering a bad graph. This is a bound for each selector whose choices use the revealed past.

## Finite checks

All 288 side-four row streams give mean \(29/12\) changes and the complete hit histogram \(12,52,91,82,40,10,1\). On its single-matrix law, actual zero-, one- and two-NOT circuits choosing from up to four named permutations respectively achieved \(23/58,17/29,23/29\) success. At side three the same circuit budgets gave \(5/8,7/8,1\). The checker also verifies the single-hit cap separately on each encountered NOT signature. The native proof-construction researcher independently sharpened the zero-inversion price on the row law and studied original proof templates.

The global shuffle check enumerated all 4,320 side-three streams and 11,134 distinct ordered prefixes. It checked the entire conditional plant law at every prefix. The exact mean for lexicographic priority was \(493/360\). Across all 37,823 feasible side-four graphs, the lower sum of the smallest available conditional hit risks was \(16787/6930\), the lexicographic sum was \(25373/10080\) and the largest-risk sum was \(2986/1155\). The two extremal risk sums price forced changes at each stage. Optional changes can add further cost. The sharp side-three minimax distribution was checked on all 216 of its trajectories. All 720 priorities were compared to uniform resampling on each of 24 literal chains, and 36 larger shuffled streams verified their final hidden permutations through side 32. [Sampling and exact checks](../experiments/oblivious_deletions_of_complete_bipartite_matching_inputs.py)
