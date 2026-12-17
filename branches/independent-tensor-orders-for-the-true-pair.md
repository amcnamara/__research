# Independent tensor orders for the true pair

December 17, 2026. BIAS, family 947, r1880.

**Each summand can choose its own order.** On some genuine signed inputs, clause multipliers with this freedom still cannot certify the sufficient separation constant by the method below. The bound charges the sum of the maximum absolute values of the summands on violations. It tolerates arbitrary cancellation inside each summand. It also applies to constructing an old address score with small counting error. It leaves the unrestricted computation question open.

The test is motivated by a way of attempting the [signed gap](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress). If one can approximate one by assigning every wrong old word to a violated clause using simple functions, subtract those assignments from one and take its Walsh transform. Polynomial counting norm squared of the residual gives an inverse-polynomial signed score by [clipping](charging-several-tensor-orders-for-one-genuine-cut.md#the-step-toward-search). A different order of processing the bits might help each clause select its own share. Even disjoint Boolean shares fall under the test when there are polynomially many. Another possibility is to establish the advantage of a proposed sampler directly using the clause constraints.

## Guarantee

Use the [previous coefficient-free bound](charging-several-tensor-orders-for-one-genuine-cut.md) for logarithmically many trees as a comparison. Keep its three conclusions for
```math
  p-\beta=\sum_i V_i h_i+\sum_j F_j^2+R,\qquad
  \deg F_j\le n^{1-\xi},\qquad \|R\|_2\le 2^{n^{1-\xi}},
```
on the Boolean cube, with counting norm and $`V_i`$ the indicator of violating one physical clause. Repeat clauses as desired. Here $`0\lt\xi\lt1`$ is fixed, the correction cap $`h`$ is fixed and $`n`$ is the whole arity of the particular assertion. At $`c=1`$ there are arbitrarily large proper prints on which all the following hold.

* On the old formula, the full print, or two copies with inequality, $`p=0`$ rules out $`\beta=1`$. In particular, $`1-\sum_i V_i h_i`$ cannot have small counting norm, by using the negatives of the multipliers and the negative of this residual.
* On the old formula, for any public address score bounded by one in magnitude, let $`p`$ be its mean signed difference, the negative of that difference, or its square, as a function of the potential old word. Use the [full random measurements](charging-several-tensor-orders-for-one-genuine-cut.md#old-measurements). This rules out any fixed inverse-polynomial positive $`\beta`$ for sufficiently large sizes.
* On two copies with inequality, let $`p`$ be the separation probability of any distribution of allowed corrected parity cuts for the particular input. Then
```math
                   \beta\le 1/2+C_h\sqrt{k}/m+n^{-2}.
```
As before the genuine print uses legal filler-only early measurements here. The sufficient constant may be increased past this bound. Every physical bit is in scope.

The squares have no cost besides degree. Each $`h_i`$ is a real tree tensor network, of degree at most three in the underlying tree and width at most $`2^{n^{1-\xi}}`$. A leaf reads one physical bit. Allow even a fixed constant number $`b`$ of leaves per bit in each tree. Unused inputs are permitted. Charge
```math
                  \sum_i\|V_i h_i\|_\infty\le 2^{n^{1-\xi}}.             \qquad (1)
```
There is no limit on the number of distinct trees or on the individual tensor entries. Read-once trees allow the efficient contraction used in the proposed Walsh method at polynomial sizes with appropriate bit costs. We do not assume that contraction remains efficient with repetitions. Allowing repetitions also allows pointwise products of constantly many trees, by joining their outputs.

Grant the rank comparison of [Pitassi and Robere](https://www.ias.edu/sites/default/files/math/csdm/2017-2018/PitassiRo.pdf#page=3), the [2026 CNF lower bound of Hakoniemi, Limaye and Tzameret](https://eccc.weizmann.ac.il/report/2026/070/download/#page=5) and the earlier comparison with sums on subset sum. A single matrix rank argument needs a common placement across the terms. The modification below uses a signed functional valid in expectation over a **single random placement law**. For each term we have many overlapping sets of coordinates where its rank is low with respect to a different partition. The [three-lines theorem](https://webusers.imj-prg.fr/~nicolas.lerner/m2intro.pdf#page=55) combines those bounds without paying for the number of sets. No priority claim is made.

## A small signed mass on inconsistent words

Use the [same lifted graph](charging-several-tensor-orders-for-one-genuine-cut.md#two-private-circuits-and-binary-tests) on even $`N`$ vertices, $`E=65N`$ edges. Require the stronger expansion $`|\partial S|\ge |S|`$ for every set of size at most $`N/2`$. The construction there works. For $`s=|S|\ge1`$ the larger part sends $`a\ge64s`$ edges through the independent matchings. The allowed target fraction for internal edges is at most $`s/N`$. If fewer than $`s`$ leave, at most $`a/64`$ exceptions suffice. A union bound over those exceptions and sampling without replacement give at most
```math
                2^{a/8}(s/N)^{63a/64}\le(s/N)^{a/2}
```
since binary entropy at $`1/64`$ is less than $`1/8`$. Summing over sets costs at most $`\sum_{s\le N/2}(e(s/N)^{31})^s\lt1`$ with the sum starting at one.

Let $`z`$ be the logical edge vector, $`B_v`$ the bit that the vertex equation with charge $`b_v`$ fails. The total charge is odd. Uniform $`z`$ gives uniform $`B`$ on odd vectors by connectivity. Edge $`e`$ uses independent left and right symbols $`X_e=(a,s),Y_e=(b',t)`$ with
```math
 z_e=a\cdot b'+s+t\pmod 2,\qquad
 H_e=(-1)^{z_e},\qquad a,b'\in\mathbb F_2^{16},\qquad D=2^{16}.
```
All averages below start from uniform symbols. On each edge $`z_e`$ and the remaining bits $`(a,b',s)`$ are independent uniform.

Choose a sufficiently small constant $`\delta\gt0`$ later and put $`d=\lfloor\delta N\rfloor`$. We need a signed law of total mass one on odd vectors matching the all-zero vector through degree $`d`$, of total absolute mass
```math
              U\le\exp\big(O(\delta\log(1/\delta))d+O(\log N)\big).     \qquad (2)
```
Here and below constants in (2) are absolute. A direct interpolation suffices. Use the odd counts
```math
       l=\lceil4\delta d\rceil,\qquad
       x_j=1+2\lfloor j(j+l)/l\rfloor,\qquad 0\le j\le d.
```
They are distinct and below $`N`$ for small fixed $`\delta`$ and large $`N`$. Give count $`x_i`$ its Lagrange weight for evaluation at zero and distribute the weight uniformly at that count. The conditional mean of a squarefree monomial of degree $`r`$ is the ratio of falling factorials of the count and $`N`$ of order $`r`$. This proves the moment claim.

For the mass estimate the factor with $`j=0`$ in a weight with $`i\ne0`$ is at most one in magnitude. For $`j\ge1`$, scale all nodes by $`l/2`$, so the numerator is at most $`(j+l+1)^2`$. The unrounded denominator is $`|j-i|(j+i+l)`$. Rounding decreases it by at most $`l`$, and the rounded denominator is at least $`l|j-i|`$. Thus using the unrounded denominator costs a factor at most $`1+1/|j-i|`$. Over all factors this costs at most $`(d+1)^2`$. Use $`|j^2-i^2|`$ as the remaining lower bound on the unrounded denominator. Now
```math
       \prod_{1\le j\le d,\ j\ne i}\frac{j^2}{|j^2-i^2|}
        = \frac{2(d!)^2}{(d-i)!(d+i)!}\le2\quad (i\ge1),
```
and the product is one for $`i=0`$. The numerator increases by at most $`\binom{d+l+1}{l+1}^2`$ in total. This gives (2).

Let $`L`$ be the density with respect to uniform $`z`$ obtained by drawing $`B`$ by this signed law and then drawing $`z`$ uniformly given $`B`$. Thus $`\mathbb E L=1`$, $`\mathbb E|L|=U`$ and $`\|L\|_\infty\le 2^N U`$. The Fourier expansion of
```math
                             F=L B_v
```
for any one vertex has **no terms of degree below $`d`$**. Characters outside the cut space have mean zero on each fibre by linear algebra. A cut of fewer than $`d`$ edges is $`\partial S`$ with $`|S|\lt d`$ by expansion. Its character equals a fixed sign times $`\prod_{w\in S}(1-2B_w)`$. Multiplying by $`B_v`$ gives degree at most $`d`$ and value zero on the zero vector.

Without $`B_v`$, all characters on $`o(N)`$ edges have exactly the [locally positive moments](charging-several-tensor-orders-for-one-genuine-cut.md#retain-complete-positivity-on-small-edge-sets) used earlier. Nonzero moments correspond to small vertex cuts, their signs fixed by the charges, and no residual bits. Thus every such marginal is a probability law. The same character grouping by the moments of pairs gives nonnegative expectation to every square with roots supported in the span of characters of edge degree $`o(N)`$. Only unions of three such supports are needed. There is no claim that the whole signed law is positive.

## From many overlapping splits to one exponential estimate

Write $`q(X,Y)`$ for one violation times one network on the embedded sector, at one fixed address. In this section its magnitude is at most one. Let $`G`$ be a set of good edges, missing at most $`d/2`$ edges. Suppose there is a finite distribution on subsets $`J\subseteq G`$ with the following properties.

1. Each good edge belongs to $`J`$ with probability at least a constant $`p_0\gt0`$.
2. With **all symbols outside $`J`$ fixed**, the matrix of $`q`$ in $`X_J,Y_J`$ has rank at most $`r`$ for each possible $`J`$.

There is a constant $`c_0\gt0`$ depending only on $`p_0`$ and the alphabet for which
```math
                   |\mathbb E F q|\le U\sqrt r\,e^{-c_0 d}.            \qquad (3)
```
In particular, no single split needs to work on most edges.

For complex numbers $`w_e`$ on $`G`$ let $`T_w`$ multiply a character of $`z`$ on $`S`$ by $`\prod_{e\in S\cap G}w_e`$. Form the polynomial
```math
                          A(w)=\mathbb E q\,T_w F .
```
For a fixed split $`J`$, allow $`|w_e|\le\sqrt D`$ on $`J`$ and **real** $`w_e\in[-1,1]`$ on $`G\setminus J`$. Then
```math
                             |A(w)|\le U\sqrt r.                        \qquad (4)
```
First apply the real parameters alone to get $`F'`$. These are independent random bit flips, so $`\mathbb E|F'|\le U`$. Fix the outside symbols. In the matrix on $`J`$, the character on $`S\subseteq J`$ has factors $`H_e`$ on $`S`$ and all-ones matrices elsewhere. Normalize by dividing by the matrix side length $`(2D)^{|J|}`$. Each normalized character has operator norm $`D^{-|S|/2}`$ and two different ones have orthogonal row spaces **and** orthogonal column spaces. This follows on the first differing edge from the zero row and column sums of $`H_e`$. Its operator norm before normalization is $`2\sqrt D`$ by the Walsh matrix calculation.

Consequently the operator norm after adding the normalized character matrices with coefficients $`\widehat{F'}(S)\prod_{e\in S}w_e`$ is at most the **maximum** of $`|\widehat{F'}(S)|`$, bounded by $`\mathbb E_{z_J}|F'|`$. The normalized matrix of $`q`$ has Frobenius norm at most one and nuclear norm at most $`\sqrt r`$. Pair them, then average over the outside symbols to get (4). The real parameters on the complement are what permit an absolute-mass estimate independent of its dimension.

### Combining the bounds

Put $`w_e=\cos(\theta_e+i u_e)`$ for real angles and heights. For each $`J`$, (4) holds for every real phase vector $`\theta`$ and every height vector supported on $`J`$ with $`|u_e|\le1`$, since $`\cosh(1)\le\sqrt D`$. The set of heights where this uniform bound holds is convex. For two such vectors $`u,v`$ apply the Hadamard three-lines theorem on $`0\le\Re z\le1`$ to
```math
          z\longmapsto A\big(\cos(\theta+i((1-z)u+zv))\big).
```
Cosine acts coordinatewise. This function is entire and bounded on the strip because the imaginary parts of the angles stay bounded. On each boundary the varying imaginary part of $`z`$ merely changes real phases. Taking any real interpolation parameter proves convexity. The [Lean calculation](../lean/AveragingTheSplitNoiseWidths.lean) proves this step for general strip functions and the following weighted average of boxes in `convex_band` and `simultaneous`, using Lean 4.19 at trust zero. The polynomial instantiation, matrices and bounds are written here.

Thus (4) holds on the entire box $`|u_e|\le p_0`$. Indeed for each requested vector in that box, use height $`u_e/\Pr[e\in J]`$ when $`e\in J`$ and zero otherwise. Average these vectors. This argument allows arbitrary overlaps and imposes no cost per split.

The one-variable polynomial $`a(t)=A((t)_{e\in G})`$ is therefore bounded by $`U\sqrt r`$ on a fixed complex neighborhood of $`[-1,1]`$. The open strip $`|\Im z|\lt p_0`$ has open image under cosine containing this segment. Take $`b_0\gt0`$ so the closed rectangle $`|\Re t|\le1+b_0,\ |\Im t|\le b_0`$ lies in that image. Since $`F`$ has no terms below degree $`d`$, the diagonal polynomial vanishes to order at least $`d/2`$ at zero. Apply the maximum modulus bound after dividing $`a(b_0\,\mathop{\mathrm{arctanh}} z)`$ by $`z^{\lceil d/2\rceil}`$ on the disk of radius $`R_1=\tanh((1+b_0)/b_0)`$. This map into the rectangle uses the series bound on the real part and the bound $`\pi/4`$ on the imaginary part of the inverse hyperbolic tangent in the unit disk. At $`R_0=\tanh(1/b_0)`$ the argument of $`a`$ is one. This proves (3) with $`c_0=\tfrac12\log(R_1/R_0)`$, using natural logs. The constant can be extremely small. It is independent of $`\delta`$, the number of trees and the number of components we cut.

## One distribution of placements works term by term

Use the [movable role implementation](charging-several-tensor-orders-for-one-genuine-cut.md#a-proper-ternary-implementation-with-movable-slots) with $`\eta=\xi/20`$, $`P=\lceil N^{1+\eta}\rceil`$ shared blocks, up to $`u=\lceil N^{2\eta}\rceil`$ candidates per role besides its private fallback, and $`O(N^{1+4\eta})`$ old bits. The choice of candidate lists below suffices here. Every role consists of one ternary OR on slots from a single side. Each block in use carries its three values, and unused blocks carry ones. Only binary tests between literal slots use both sides, guarded by selectors depending on the placement alone. The only possible violations on the active sector are forbidden tuples at vertices. Each such violation implies $`B_v=1`$ for its particular vertex. At the inactive setting these controls implement a unique old word.

Use the same old length padding, full measurements, aliases and two-copy inequality gates as in [the input construction](charging-several-tensor-orders-for-one-genuine-cut.md#actual-clauses-copies-and-inequality-gates). At a fixed proposed address every input to a tree is constant except for slots and their direct readings. Each shared block has at most $`12b`$ marked leaves. For every edge, the two symbols influence slots in disjoint sets of roles, one per side, since all computations of flags are separate. Choose an absolute constant $`C\ge1`$ bounding the number of roles using any one edge, the number of edges used by one role and the ratio of roles to $`N`$. Each incidence includes every possible dependency, even indirect through an entire flag circuit.

Take $`p_0=2^{-12bC}`$ and obtain $`c_0`$ in (3). Choose $`\delta`$ small enough that $`U\le e^{c_0 d/4}`$ by (2). Fix a large integer $`K`$, depending only on these constants and chosen below. It is fixed before $`N`$ grows.

### Candidate lists

Independently for each role take $`u`$ uniform shared blocks with replacement. Keep multiplicities as sampling weights but use a single selector for duplicates. Require the following two properties.

* For every set of at most $`2P/K`$ shared blocks, all but $`\lceil N^{1-\eta/2}\rceil`$ roles give it probability at most $`4/K`$. For a fixed set one role exceeds this with probability at most $`\exp(-\Omega_K(u))`$ by the binomial tail bound. A union over exceptional roles and all block sets costs $`\exp(O(N+P))`$, absorbed by $`\exp(-\Omega_K(N^{1+3\eta/2}))`$.
* On choosing one shared candidate independently per role with these weights, the expected number of colliding pairs is at most $`N^{1-\eta/2}`$. Before fixing the lists this expectation averages at most $`C^2N^2/P`$. Markov's inequality gives the property with high probability.

Fix suitable lists. If desired the [earlier hitting property](charging-several-tensor-orders-for-one-genuine-cut.md#a-proper-ternary-implementation-with-movable-slots) holds simultaneously by its same probability estimate. Use the independent draw conditioned on at most $`2N^{1-\eta/2}`$ collisions, an event of probability at least one half. For every colliding role use its own fallback, so there is an injection. Take this **same law** for every term and address. Fallback roles touch only $`o(N)`$ edges.

### Splitting the symbols

For any one term cut its tree into $`O_b(K)`$ components, each with marks from at most $`2P/K`$ blocks. As before remove a bottommost subtree reaching $`\lfloor P/K\rfloor`$ marks, repeating until the remaining tree is smaller. For each component the first list property applies to the blocks it touches. Exempt roles exceptional on any of these components and edges using such roles. There are $`o(N)`$ exempt edges for this tree.

For an edge still under consideration, call it a collision across sides if any left role and right role at this edge use shared blocks touching a common component before fallback. Under the independent draw, this has probability at most
```math
                               48b C^2/K .
```
Indeed condition on one role's block. There are at most $`12b`$ components to check, and the other role is nonexceptional and independent. Events on edges with disjoint role sets are independent. If more than $`d/2`$ edges altogether are exempt, touch fallbacks or have a collision across sides, at least $`d/3`$ must have the last kind on nonexempt edges. Greedily take $`j=\lfloor d/(4C^2)\rfloor`$ of these with disjoint role sets. Each choice spoils at most $`C^2`$ edges. Thus the conditional probability is bounded by
```math
                   2\binom{65N}{j}(48b C^2/K)^j\le e^{-c_0 d}
```
for sufficiently large constant $`K`$. The factor two pays for conditioning. No probability estimate here needs to hold simultaneously on every tree.

Remove the three kinds of bad edges. Color the components independently red or blue with equal probabilities. Take $`J`$ to consist of good edges whose left occurrences are all red and right occurrences all blue. The required colors are consistent on each edge individually. Each is selected with probability at least $`p_0`$. At any fixed coloring and fixed symbols off $`J`$, red components now depend only on the left symbols on $`J`$, blue only on the right. This holds even if one slot uses many symbols. The violation indicator is a product of unary literal requirements on the physical names, which therefore also separates. Summing over cut indices costs rank
```math
                 r\le (2^{n^{1-\xi}})^{O_b(K)}=\exp(o(N)).
```
For the last step the full arity including both copies is $`N^{1+4\eta+o(1)}`$ after padding. This is the split condition for (3).

## Applying the bound to the genuine input

Use the linear functional that averages the placement law, the proposed addresses where applicable, and the signed law $`L`$ on edge symbols. The placement is independent of these symbols. At any fixed placement and address the embedding of the symbol pairs in the physical assignments is injective. It retains every old symbol via its literal slots, even when an alias is complemented.

Consider a nonzero term $`V_i h_i`$ and normalize by its physical maximum absolute value. On the embedded assignments call the result $`q`$. It vanishes unless its specified vertex fails, so $`Lq=Fq`$. Terms identically zero on these assignments require no estimate. Except with probability $`e^{-c_0d}`$ over placements, (3) bounds the absolute signed average by $`U\sqrt r\,e^{-c_0d}`$. On exceptional placements it is at most $`U`$. Thus the functional charges at most $`e^{-\Omega(N)}`$ altogether after (1). We used linearity of the average on a single identity and charged each normalized summand separately. No assignment of different physical controls in different terms is needed.

The counting error has negligible effect. By (2), injectivity and Cauchy–Schwarz its absolute signed average is at most
```math
                 \frac{2^N U}{(2D)^E}\|R\|_2 .
```
The same estimate applies to any of the old signed scores by the [Parseval calculation](charging-several-tensor-orders-for-one-genuine-cut.md#old-measurements). Each physical bit at fixed placement and address depends on at most $`130`$ edges. Each root of a square thus expands in characters of edge degree $`o(N)`$, giving a nonnegative contribution to the functional.

Finally, in the two-word case the [uniform proposed-pair bound](charging-several-tensor-orders-for-one-genuine-cut.md#actual-clauses-copies-and-inequality-gates) holds at fixed values of the common old correction inputs. The ordinary parity change is constant in these inputs. Each cut uses at most $`130h`$ variable edges for the correction and the same local probability law on them throughout the address average. The functional thus evaluates $`p`$ to at most $`1/2+C_h\sqrt{k}/m`$. Applying it to the identity gives all three conclusions.

## Boundary of the test

A common order is no longer necessary. A large cancellation between summands can still invalidate (1). Arbitrary shared circuits can also read a symbol through too many branches for the split probability estimate. The adverse instances still have an easy inactive solution for someone knowing the generator. An unrestricted procedure that finds and verifies the two real words can choose a differing coordinate without producing any such identity. The missing implication to a lower bound against all samplers remains open.
