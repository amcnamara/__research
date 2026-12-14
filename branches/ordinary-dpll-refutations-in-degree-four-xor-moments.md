# Ordinary DPLL refutations in degree-four XOR moments

The 651-clause ordinary NO on the 63 nonzero binary six-vectors has a degree-three moment solution after *every* acyclic XOR extension. On the same formula a circuit of **5,264 binary XOR gates of depth five** rules out *every* degree-four solution. It uses the original forbidden corner of each clause. The same circuit on an equal-syndrome satisfiable signing has two explicit satisfying assignments. The construction applies to any supplied finite DPLL refutation. Its size is polynomial in the refutation, which can itself be exponential in the input. [Degree-three result and signed input generator](three-moment-extensions-through-arbitrary-reused-xor-gates.md) · [Canonical XOR product identity](fourier-moment-tests-for-all-constant-degree-xor-extensions.md)

## Positive local distributions from actual gates

Let $V$ be a subspace of the space of input parity masks. Name one canonical XOR wire $`W_a`$ for each $`a\in V`$, using the raw sites at leaves of the fixed balanced tree. Zero denotes the scalar one. Under an arbitrary feasible degree-four functional, write $`m_a=M(W_a)`$. For $`u,v\in V`$, the canonical product identity implies $`M(W_uW_v)=m_{u+v}`$. Thus the ordinary singleton Gram matrix on $V$ is the positive semidefinite group matrix $`[m_{u+v}]`$. It gives a genuine probability law on the dual $`V^*`$:

```math
       p_V(z)=|V|^{-1}\sum_{a\in V}(-1)^{z(a)}m_a .
```

These are its nonnegative eigenvalues divided by $`|V|`$. They sum to one. Any common subspace of two named bags has the same marginal from both, since marginalization discards precisely the characters outside that subspace. When a bag contains the three units of an ordinary clause, its literal three-site marginal has zero mass at the excluded corner. Indeed a moment of three original units can be regrouped as a singleton against a pair, then reduced using the canonical identity inside this bag. The unshifted original failed-row constraint now gives the assertion. All these conclusions hold for **every** choice of raw marginals.

## Compiling a supplied DPLL tree

A supplied full refutation branches on single unfixed bits. Within a node it may propagate an original row with precisely one remaining literal; every leaf reaches a falsified original row. Let $L$ be the leaf count and $U$ the total number of propagated rows, counted at the nodes where they are used. At each split process the child with fewer leaves first, breaking ties either way. Call this a light edge. Store in $J$ just the decisions on the light edges of the current path. Along such an edge the remaining leaf count at least halves, so $`|J|\le\lfloor\log_2 L\rfloor`$. Use coordinate bags on the following sets:

- For every propagated or conflicting row $C$, name every character supported on $`J\cup C`$.
- At a split on $v$, include the characters on $`J\cup\{v\}`$.

There are at most $U+2L-1$ bags, each of width at most $`\lfloor\log_2 L\rfloor+3`$. If a mask has $w$ occupied sites its fixed tree needs at most $w-1$ new binary gates. After sharing canonical wires, a bound on the total added gates is

```math
 (U+2L-1)\,8L\,(\lfloor\log_2 L\rfloor+2).
```

This counts genuine single-definition gates. The formula can keep **all** its original rows, even when some of them are absent from the proof.

To prove the root contradiction, record a forced bit $v=b$ under the current context $J=j$ by proving that the marginal atom $(J=j,v=1-b)$ has probability zero. A previously proved force under an earlier context $`J_0\subseteq J`$ remains usable in any current bag containing $J$ and $v$. The new local law has the same marginal on $`J_0\cup\{v\}`$, and all its probabilities are nonnegative. Light decisions are already coordinates of $J$. For a unit row, every assignment in the bag inconsistent with its forced value either violates an earlier force or equals the row's forbidden corner on its three sites. This proves the required new zero atom. A conflicting row proves that the entire current context has probability zero.

At a split, the light child proves that its extended context has probability zero. This forces the opposite bit in the original context. Process the heavy child with that force and with the same $J$. Induction on the supplied tree proves that the empty context has probability zero. Its mass equals one by normalization. Only the local laws of the displayed bags were used; a global joint law was never required. The compiler takes polynomial time in the input and the supplied tree. Finding such a tree on an arbitrary NO is a separate computational obligation. [Tree compiler and zero-atom verifier](../experiments/xor_character_bags_for_dpll_refutations.py)

This argument also explains a limitation on the growing hard source. A normalized Boolean degree-$`2k`$ functional with zero expected ordinary loss already yields compatible probability tables on every coordinate bag of size at most $k$. A complete atom is an idempotent indicator of degree at most $k$, hence has nonnegative expectation by positivity on squares, and the atoms sum to one. Thus if $`k\ge3`$ any such DPLL refutation must have $`L\ge2^{k-2}`$. Otherwise every bag of the compilation has size at most $k$, contradicting the preceding local argument. The connected ordinary high-girth gap-NO has $`k=\Omega(q)`$, so the construction using a supplied short DPLL tree cannot by itself deliver a polynomial dictionary on those inputs. Character dictionaries can use dense masks whose support is unrestricted. [Full hard-source moment theorem](linear-degree-zero-loss-on-the-printed-five-row-gap.md)

## Which linear bags can be glued?

Consider a rooted tree of subspaces $`V_i`$ ordered with parents first. Suppose each original clause's three singleton masks lie in one bag. For each nonroot bag require

```math
         V_i\cap\sum_{j\lt i}V_j = V_i\cap V_{\mathop{\mathrm{parent}}\nolimits(i)} .
```

Sample the root's dual law. At bag $i$, draw a dual functional with its displayed distribution conditional on the already sampled overlap value. A positive-probability history has a positive-probability overlap. The two partial linear functionals agree on their full intersection, so extend uniquely to a functional on their sum. Induction preserves every bag marginal. At the end extend arbitrarily, or uniformly, on a complementary subspace. The resulting raw law satisfies all ordinary clauses almost surely. Consequently these named bags give an exact SAT test. With a supplied tree the tables can also be processed directly by ordinary conditional counting in time polynomial in the input and $`2^{\max_i\dim V_i}`$. For example, count satisfying extensions up the tree by matching overlap functionals, then draw downward with those exact counts.

For this test its minimum largest bag dimension equals one plus the treewidth of the ordinary primal graph on the used variables. In fact, $`B_i=\{v:e_v\in V_i\}`$ has size at most $`\dim V_i`$, and every clause scope lies in one $`B_i`$. If a previously seen singleton occurs again, the span condition puts it in its current parent. Iterating gives the running-intersection condition for the coordinate sets. Conversely an ordinary tree decomposition gives subspaces spanned by the corresponding singleton sets with exactly the required intersections. A triangle clique is contained in a bag by the subtree Helly property. Even if a requirement is phrased as exact measurability of the forbidden-corner indicator in a *single* linear bag, the same three units are necessary. Its eight nonzero Fourier coefficients include every singleton, whereas a function of $`V_i^*`$ has Fourier support contained in $`V_i`$. Factoring a constraint into several new predicates or using non-tree arrangements falls outside this width equality.

Pairwise consistency alone fails. In two raw dimensions, the singleton-direction bags spanned by $`e_1,e_2,e_1+e_2`$ have trivial pairwise overlaps. Prescribing their dual bits as $0,0,1$ passes every such overlap and contradicts linearity. The third bag violates the displayed span condition.

## Finite source and refutation checks

For the 63-site signing, the exact DPLL replay used 28 splits, 465 propagated rows and 29 conflicting leaves. The compiler produced 522 distinct bags, largest width six, and 5,328 character masks including zero and the raw units. Its 494 zero-atom implications passed 1,788 complete local-cover tests. Every one of the 231,138 upper-triangular bag entries passed the actual product proof with 263,280 degree-four transfers. The two constant raw words satisfied all 651 equal-syndrome positive rows and their 10,656 combined wire values passed literal evaluation. This negative example has a short complete refutation. No assertion concerning the constant gap on the growing negative family is needed for this finite test.

Twelve independently rotated systems of linear bags recovered all 336 local atoms after gluing, over 3,072 complete words and 12,288 exact inverse-transform entries. For genuine signed three-literal rows, padded implication paths with two endpoint pins have width three. For lengths through 128 the count was zero for opposed endpoints and $`2^{\ell+4}`$ for two pins to one. Exhaustive evaluation at the four smaller lengths covered 21,760 original assignments. [Reproduce the circuit, refutation and gluing checks](../experiments/check_xor_character_bags_for_dpll_refutations.py)
