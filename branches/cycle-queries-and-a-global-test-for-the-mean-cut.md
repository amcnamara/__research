# Incidence cycle queries and a polynomial test on independent signs

The [unmarked cut reduction](mean-cut-of-uniform-perfect-words.md) has a precise sign-oracle limitation on a known incidence graph. It also admits a polynomial NO filter that succeeds with exponentially high probability on dense scaffolds with independent signs, even though their short-query statistics match a planted satisfiable model. A [complete structured source](contextual-path-laws-for-the-unmarked-cut.md) defeats the same filter. These comparisons distinguish which sign distributions are suitable for testing an inference algorithm.

## Two known signings

Fix a proper signed NAE incidence graph with variable and clause vertices. Give signs $`\epsilon_e=\pm1`$ to its incidence edges. Independently choose fair signs at all its vertices and multiply every edge sign by the signs at its endpoints. Variable switches permute the two rails. A clause switch exchanges the two copies in the complement-doubled construction. Every gauged input has the same physical mean as its underlying signing. This can be made a deterministic complete reduction with the gauge as an arbitrary auxiliary input, retaining the [paired YES/NO comparison on the same scaffold](mean-cut-of-uniform-perfect-words.md#identical-neighborhoods-around-every-edge).

Compare two public underlying signings on this graph, each with its own fresh hidden gauge. Their products on a cycle are invariants. If all cycle products agree they are gauge-equivalent by solving switches outward on a spanning forest. Otherwise let $D$ be the length of the shortest cycle with different products. For any subset $F$ of queried incidences, its parity moment is zero whenever a vertex has odd degree in $F$, by averaging just that vertex sign. For an even subgraph the product equals the underlying product. Every even subgraph is a union of edge-disjoint simple cycles, so all moments of degree less than $D$ agree between these two laws. Walsh inversion gives identical response laws on any fewer than $D$ queried incidences. An adaptive deterministic decision tree has identical probabilities for each transcript, since each leaf fixes the responses on just its queried set. Randomization preserves equality.

A $T$-query quantum algorithm on these sign bits has acceptance probability a real multilinear polynomial of degree at most $2T$. Thus its averaged acceptance probabilities agree whenever $`2T\lt D`$. This uses the black-box sign-query model, with arbitrary access to the public scaffold and computation between queries. A shortest distinguishing cycle gives a matching exact procedure for **this known pair**: read its parity in $D$ classical queries, or pair off bits and use one quantum parity query per pair and one for a leftover bit. The latter takes $`\lceil D/2\rceil`$ calls. To find a cycle take shortest paths from $(v,+)$ to $(v,-)$ in the two-sheeted cover with edge transport $`\epsilon_e\epsilon'_e`$, minimizing over $v$. An unbalanced closed walk contains an unbalanced simple cycle. The known-pair algorithm may use information about both alternatives not present in an arbitrary formula. [Beals et al., quantum query polynomials](https://arxiv.org/abs/quant-ph/9802049)

## A planted distribution and its cycle moments

On the same known scaffold, draw a fair variable word $w$. Independently at each clause $c$, choose its three evaluated literal signs $`y_c`$ uniformly from the six nonmonochromatic triples. Set $`\epsilon_{ci}=w_i y_{ci}`$. Every signing drawn this way is satisfiable. For uniform independent signs $U$ and this planted law $P$, all incidence characters satisfy
```math
 \mathbb E_P\chi_F =
 \begin{cases}
   (-1/3)^{|F|/2}, & F\text{ is even at every incidence vertex},\\[0pt]
   0, & \text{otherwise}.
 \end{cases}
```
Odd variable degrees vanish by the fair $w$. A single clause has zero odd moments by complement symmetry and pair moment $-1/3$ by counting its six legal words. Independence across clauses proves the claim, including for overlapping cycles. Below incidence girth all nonconstant coefficients vanish. Accordingly even fully adaptive incidence queries below that girth, or quantum queries below half of it, have identical acceptance under $P$ and $U$. For a known fixed queried subgraph $S$, Parseval gives the exact second moment
```math
 \chi^2(P_S\|U_S)=
  \sum_{\varnothing\ne F\subseteq S\, :\, F\ {\rm even}}3^{-|F|}.
```
For a cactus this is $`\prod_C (1+3^{-|C|})-1`$ over its simple cycles. Thus any test on those observations has advantage in event probability at most half the square root of that expression. Individual unbalanced loop products in the two-known-signing comparison can distinguish its promise exactly. For an unrestricted satisfying input either cycle sign is possible: on one cycle choose the two ports in each clause with the desired pair sign, complete the third port so the clause passes, and plant all variable values positive. [Related planted-CSP Fourier framework, Feldman, Perkins and Vempala](https://arxiv.org/abs/1311.4821)

## The global quadratic test and its exact limit

For a Boolean word $x$ the signed NAE energy is $`W(x)=4V(x)-m=\sum_c\sum_{i\lt j\in c}\epsilon_{ci}\epsilon_{cj}x_ix_j=x^\top Jx`$ with $J$ symmetric and zero-diagonal. Define $`S=\max_G-\langle J,G\rangle`$ over positive semidefinite real Gram matrices with diagonal one. Every perfect classical word gives $`S\ge m`$. A verified dual upper bound $B$ certifies $`V(x)\ge(m-B)/4`$ for all $x$. The dual is a vector $t$ with $`\mathop{\mathrm{diag}}\nolimits(t)+J\succeq0`$ and $`B=\sum_i t_i`$. The existing [Grothendieck certificate construction](certifying-clause-parity-discrepancy.md) computes rational upper bounds to any inverse-polynomial additive precision. Its polarization gives $`S\le2K_G\max_x|W(x)|`$, with real $`K_G<2`$. This is an instance of standard semidefinite cut-norm approximation. [Alon and Naor](https://web.math.princeton.edu/~nalon/PDFS/cutnorm3.pdf)

Under $U$ and fixed $x$, the $m$ independent contributions to $W(x)$ have mean zero and lie in $`[-1,3]`$. Hoeffding and a union bound give
```math
     \Pr_U[\max_x|W(x)|>m/8]\le 2^{n+1}e^{-m/512}.
```
Choose the permitted density $`n/m<1/(1024\log 2)`$ before signing. Except with exponentially small probability the SDP has $`S\lt m/2`$. It provides a sound polynomial refutation (and, for example, a $`V\ge m/9`$ lower bound using additive $m/20$ optimization accuracy). Thus a planted YES and an independent high-density NO can have the same acceptance law for small-query methods while a single global SDP separates the two experiments with exponentially small error. One may condition $U$ on the certified gap event at an exponentially small change in every acceptance probability. These randomly reassigned signs provide a controlled source calibration on the high-girth scaffolds. They need not be the signs returned by the complete gap frontend.

On the guarded complete source, its four-dimensional test-wise perfect matrix model gives a feasible Gram with $`-\langle J,G\rangle=m`$ on every input. It passes even if every clause is required to present a distribution on its six satisfying patterns with those shared pair moments. The inexpensive refutation is therefore worth running before a global estimator, and independent random signs give it an unrealistically favorable NO control. The decision left over includes the complete guarded family, where globally consistent sign choices around many cycles are necessary. [Physical path test on the guarded family](contextual-path-laws-for-the-unmarked-cut.md) · [Exact finite checks](../experiments/cycle_queries_and_a_global_test_for_the_mean_cut.py)
