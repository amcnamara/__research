# An exact full sampler from a source Laplacian certificate

A fixed positive Laplacian gap on the **signed source quadratic** gives an exact expected-polynomial sampler for the [regular graph's uniform perfect-word law](decoding-regular-cuts-from-private-leaves.md). The reference source word can be found deterministically by semidefinite programming on this family. It may have positive optimal loss. The polynomial sampler includes all source majority sectors, even exponentially unlikely ones. This is a sufficient condition for a restricted source family.

## Recovering the reference from the printed rows

Write $`J_{ij}=\sum_{c\supset i,j}\epsilon_{ci}\epsilon_{cj}`$ for the signed pair coefficients and $`W(x)=\sum_{i\lt j}J_{ij}x_ix_j=4V(x)-m`$. For a sign word $w$ form the row-sum-zero Laplacian $L^w$ with edge weights $`-J_{ij}w_iw_j`$, allowing negative individual weights. Assume some $w$ satisfies
```math
                L^w \succeq a (I-{\bf1}{\bf1}^{\mathsf T}/n)
```
at a fixed known $`a>0`$. For unit vectors $`v_i`$, put $`u_i=w_iv_i`$. Direct expansion and the displayed bound give
```math
 W(v)-W(w)=\tfrac12\sum_{i\lt j}(-J_{ij}w_iw_j)\|u_i-u_j\|^2
     \ge \tfrac a2\sum_i\|u_i-\bar u\|^2 .
```
The rank-one Gram of $w$ therefore attains the minimum of $W$ on the elliptope. Compute a feasible Gram within $a/100$ of the minimum in absolute objective using polynomial-precision SDP. For instance an interior feasible approximation can be obtained by rounding and mixing toward the identity while keeping the diagonal exact. Each $`\|u_i-\bar u\|^2`$ is at most $1/50$, so all the gauged pair inner products are positive with constant margin. Rounding the signs of the first Gram row recovers $w$ up to complement. The signed Laplacian condition at a promised rational $a$ is then verifiable by exact rational positive-semidefiniteness. The [literal reconstruction](recovering-literal-fibers-from-the-regular-graph.md) allows the same calculation from the bare physical graph for its indicated fixed choice of $W$ in the compiler.

In particular, if $j$ is the Hamming distance of any word $s$ to $`\{w,-w\}`$, then $`\sum_i|w_i s_i-\overline{ws}|^2=4j(1-j/n)`$. Thus $`V(s)-V(w)\ge aj/4`$. Everything that follows also applies if $w$ is supplied or found by another method, and this linear source loss bound holds with any fixed positive coefficient.

## From source stiffness to the full uniform perfect word

Let $`t_w`$ be the synchronized physical word. Use the notation and the energy inequality from the [two-leaf proof](decoding-regular-cuts-from-private-leaves.md#two-leaves-around-a-uniformly-chosen-vertex-distinguish-the-gap). For physical data $x$, let $`\sigma`$ be its vector of majority signs and $h$ its number of minority data sites. Since each variable has at most $`D_0`$ occurrences, choosing the closer source orientation yields
```math
 \mathop{\mathrm{dist}}\nolimits(x,\{t_w,-t_w\})\le h+2D_0K\,\mathop{\mathrm{dist}}\nolimits(\sigma,\{w,-w\}).
```
Consequently
```math
      k(t_w)-k(x)\ \ge\ \mathcal B h+4TK(V(\sigma)-V(w))
       \ \ge\ c_*\,\mathop{\mathrm{dist}}\nolimits(x,\{t_w,-t_w\}),\qquad
       c_*=\min\{\mathcal B,Ta/(2D_0)\}.
```
This is an energy bound on every physical data word, including words with arbitrary partial fiber changes.

Choose a reference uniformly from $`t_w`$ and $`-t_w`$. For a connected defect set $C$ of at most $N/2$ sites relative to that reference, use its exact local weight $`2^{k(t_w^C)-k(t_w)}\le 2^{-c_* |C|}`$, identical under simultaneous reference reversal. Nonadjacent component weights multiply. Increasing the fixed $T$ makes the decay sufficient for the [exact polymer sampler and aggregate cap estimate](majority-sectors-of-the-regular-perfect-word-law.md#exact-sampling-inside-a-prescribed-phase) at degree $(W+2)T$. Here there is a single cap over all $N$ data sites. Reject if the union has more than $N/2$ sites. At equality assign the word to the reference agreeing at a distinguished data site. Every physical word is then represented in exactly one chart, and chart masses are identical by global sign reversal. The probability of rejection is $`\exp(-\Omega(N))`$ by the same exponential moment estimate. Refreshing each private leaf conditional on the accepted data gives the desired full sample. All compiler constants here depend only on the occurrence and gap promises, and the same constants work on the frustrated examples below.

For an explicit family take a bounded-occurrence collection of proper triples whose ordinary pair graph has Laplacian gap bounded below. Such scaffolds can be made from a bounded-degree expander by assigning its edges distinct or bounded-load third sites different from their endpoints. For example, on a regular expander with $n$ sites, bipartite matching the edges to $O(1)$ copies of each eligible site gives bounded load: any collection incident to at least one eligible site set has a union of at least $n-2$ choices before replication. On each chosen scope fix desired relative signs from a word $w$ and print three signed clauses, one forbidding each complementary pair of sign patterns other than the pair containing the desired restriction. Their aggregate pair weight $`-J_{ij}w_iw_j`$ is exactly one on every local pair: the four possible forbidden classes sum to zero pair coefficient, and the omitted class contributes $`w_iw_j`$. This gives a satisfiable source with the required gap. Adding all four forbidden classes on every scope leaves that Laplacian unchanged and gives one unavoidable failure per block of seven on the same connected source sites. The exact sampling conclusion applies to both. The adjustable planting assumptions for [recovering a high cut](constructing-regular-cuts-from-biased-planted-signs.md) give another class of algorithms with their own hypotheses. They alone do not certify this Laplacian gap. [Finite spectral and energy controls](../experiments/regular_sector_spectral_sampler.py)
