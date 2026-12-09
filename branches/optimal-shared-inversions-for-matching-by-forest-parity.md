# Optimal shared inversions for matching by forest parity

**Theorem.** On the ordinary positive adjacency bits of an \(n\times n\) bipartite graph, a uniform circuit of size \(O(n^5)\) returns a named perfect matching on every feasible input with exactly

\[
q(n)=\left\lceil\log_2\big((n-1)^2+1\big)\right\rceil
\]

shared NOT gates. It writes all \(n^2\) incidence bits. Binary row and column identifiers can be added with OR gates. The bound is optimal even with unrestricted circuit size, arbitrary fanout and free behavior on infeasible graphs. The compiler uses binary AND and OR gates, constants and the stated NOTs. On side 12 it emits 1,981,737 gate entries including two constants and seven NOTs. The earlier edge-count upper bound used eight, and the first seven-gate construction used bounded-size Hall tests on its sparse branch. [Previous lower and edge-count upper](the-inversion-cost-of-returning-a-perfect-matching.md) · [Side‑12 bounded-Hall construction](graphic-nullity-gates-for-bipartite-matching-witnesses.md)

## Recover a spanning forest and the cycle edges

Fix a public edge order. Let \(s_e\) be true if edge \(e\) is present and its endpoints are joined by earlier present edges. These are monotone predicates computable by positive reachability circuits. Write \(m\) for the number of edges and \(c\) for the component count including isolates. The edges accepted by the greedy spanning forest number \(2n-c\), so

\[
\sum_e s_e=d=m-2n+c\le D=(n-1)^2.
\]

The upper bound follows by monotonicity of graphic nullity and equality on the complete graph. Sort the \(s_e\)'s with AND/OR comparators, obtaining all thresholds of \(d\). Bisect the \(D+1\) possible values. At each level OR the midpoint tests from the currently active intervals and invert that single value. The two rails extend the corresponding interval flags. After \(q(n)\) levels exactly one singleton is flagged. Its ORs give every negative sorted output. For a comparator with descending outputs \(u=a\lor b,v=a\land b\), recover \(\bar a=\bar u\lor(b\land\bar v)\) and \(\bar b=\bar u\lor(a\land\bar v)\). Reverse all comparators to obtain every \(\bar s_e\). The forest edge bit is now \(F_e=x_e\land\bar s_e\). This step works on every graph, including inputs with odd components. [Shared decoder and comparator proof](graphic-nullity-gates-for-bipartite-matching-witnesses.md#a-count-that-can-be-decoded-with-shared-gates)

Obtain both rails of \(C_e\), the indicator that \(e\) lies on an undirected cycle. Each skipped chord is cyclic. For a forest edge \(ab\), it is cyclic exactly when some skipped chord joins the two parts of the tree cut by \(ab\). Test this by positive reachability in \(F-e\) from both endpoints, gating the positive result by \(x_e\). Its negative rail requires \(\bar s_e\) and requires for **every** candidate chord \(ij\) that either \(\bar s_{ij}\) holds or \(i,j\) remain connected in \(F-e\). This is true on absent edges as well as bridges. A second characterization is \(\bar C_e=[d(G-e)=d(G)]\), whose right side is positive after the global level is decoded because deletion cannot increase nullity.

## A positive circuit finds both values on an unknown forest

Suppose all components of \(G\) have even order. They have the same vertex sets in \(F\). There is a unique edge subset \(Y\subseteq F\) of odd degree at every vertex. Root each tree for this existence argument and use the edge to each child precisely when its subtree has odd size. This satisfies the vertex equations, including the root because the tree is even. Two such subsets would differ by a nonempty even subgraph of a forest. Equivalently, summing the vertex equations over either side of a tree edge determines its value. The circuit receives only the positive \(F_e\) and the original vertex names.

Give each possible edge the domain \((1,F_e)\), a pair of bits recording whether zero and one are permitted. Each vertex enforces XOR one on its incident edge values. For pairs of possible parities \(a,b\) from independent branches the possible sum is

\[
a*b=\big((a_0\land b_0)\lor(a_1\land b_1),\ (a_0\land b_1)\lor(a_1\land b_0)\big).
\]

Initialize both endpoint messages to the edge domain. At a vertex \(v\) take the product of incoming messages on all edges except the recipient \(e\), with empty product \((1,0)\). If the product is \((P_0,P_1)\), send \((P_1,F_e\land P_0)\) on \(e\). Both shores update from the previous round. The formula implements Boolean support propagation on a parity factor using only positive gates. Prefixes and suffixes of the products share work across recipients. Exact message passing on trees is classical. [Kschischang, Frey and Loeliger, §§II–III](https://www.isiweb.ee.ethz.ch/papers/arch/aloe-2001-1.pdf)

The fixed complete bipartite wiring includes every absent edge. To justify the tree computation in this wiring, induct on rounds that both endpoint messages still allow \(Y_e\) on every edge. Initialization allows the full global assignment. In every update the other edges' assigned values have parity \(1\mathbin\oplus Y_e\), so that product entry survives, and the receiving edge's domain contains \(Y_e\). Each absent edge therefore sends exactly \((1,0)\) at every round. Its one bit is killed by \(F_e=0\), and the witnessed zero bit stays true. These messages are neutral in every product. The circuit consequently agrees with propagation on the actual forest throughout.

On a present edge oriented out of a tree side of height \(t\) from the sending vertex, after \(t+1\) rounds the message is the exact set of values extendable on that side. A leaf sends the odd requirement. At the next level the child sides are disjoint, and taking their parity product enumerates all choices independently. The recurrence then imposes the sender's equation. Exact messages stay exact. At \(2n\) rounds both sides are exact on every tree edge. Their coordinatewise intersection gives the two rails of \(Y_e\). For an absent edge it gives the witnessed zero. The proof covers graphs without perfect matchings whenever all components are even. [Formal message soundness, absent-edge neutrality and exact subtree parity](../lean/PositiveForestParityMessages.lean)

## Return the matching

Every feasible graph has even components. For any perfect matching \(M\), both \(M\) and \(Y\) have odd degree at every vertex. Their symmetric difference has even degree everywhere, so it contains no bridge of \(G\). This also follows by summing incidences on one side of each bridge. For every edge, use the two rails

\[
(C_e\lor Y_e,\quad \bar C_e\land\bar Y_e).
\]

They describe a subgraph of the input. Every nonbridge edge on a cycle is retained, and each bridge is retained precisely when the matching uses it. Thus the new graph has **exactly the same set of perfect matchings** as the original. The auxiliary forest word itself can have degree three or more. For example, the lexicographic forest of \(K_{3,3}\) has two degree-three centers and its all-odd word uses all five tree edges. Feed the two graph rails into a deterministic augmenting-path matching circuit. Push both truth values through its gates by the two De Morgan formulas, exchanging rails for its internal negations. The resulting circuit uses only the \(q(n)\) NOTs in the level decoder and its output satisfies the original edge permissions. [Uniform gate emitter](../experiments/optimal_shared_inversions_for_matching_by_forest_parity.py)

With \(n^2\) edges, incremental prefix reachability and insertion sorting each need \(O(n^4)\) binary gates. A Floyd–Warshall reachability computation for each possible deleted forest edge takes \(O(n^5)\) in total. In each of \(2n\) parity rounds, prefix and suffix products need \(O(n^2)\) gates. The final matcher uses \(n\) augmentations, each with \(O(n)\) steps of breadth-first search and path recovery on \(O(n^2)\) arcs, then a constant number of gates per original gate for the two rails. The loops generate the netlist in polynomial time even on sizes where the bounded-Hall cutoff grows.

For the lower bound, each face-chain step deletes an edge in the reported matching while preserving feasibility and dropping the corresponding Birkhoff face dimension by one. From the complete graph there are \(D\) such steps. The output words of distinct permutations are incomparable, including the row or column encodings since their total bit weights are constant. With \(k\) shared NOTs the topologically ordered bits at those gates have at most \(2^k\) successive signatures along a descending input chain, and a forced change between incomparable outputs requires a change of signature. Thus \(2^k\ge D+1\). This proof allows arbitrary positive-gate size. [Full deletion proof and checked signature lemma](the-inversion-cost-of-returning-a-perfect-matching.md#a-chain-for-every-possible-choice-of-witness) · [Markov's inversion theorem for systems](https://www.mathnet.ru/eng/dan22436)

## Literal checks

The checker compares both cycle rails with a low-link DFS and both forest-word rails with independent subtree-size arithmetic. It runs on **every graph through side four**, including odd-component inputs for the cycle rails and all even-component inputs for the forest word. On side four it checked 40,447 even-component graphs and 37,823 feasible graphs. In 14,084 of the former the odd word has more than four edges. It also checks the selected edges against enumerated permutations on every feasible small graph. At sides seven and twelve it exercises every feasible edge count plus two joined imbalanced bicliques carrying a compulsory bridge and a second, unusable bridge. Six emitted permutations were lifted and checked on their original 58,968- or 178,848-clause prints. [Reproducible gate and complete-word tests](../experiments/check_optimal_shared_inversions_for_matching_by_forest_parity.py)

On the side‑12 adaptive face chain, each deletion was selected **after** reading the actual 144 circuit outputs. All 121 deleted edges were used by the preceding output. The 122 feasible inputs have distinct seven-bit NOT signatures and the last graph has 23 edges. Lean 4.19 independently checks the positive parity convolution's soundness, the outgoing message, the absent-edge case and induction on a rooted tree. `tree_exact` uses `propext` and `Quot.sound`. The circuit count and graph reduction above are paper proofs with executable checks. The result settles the sustained matching-search inversion question. Perfect matching is in P; the project's unconditional and conditional P versus NP objectives remain open.
