# How much a joint affine cover costs in a reused binary proof

On the [even matching graphs](why-an-even-matching-graph-can-require-exponential-binary-proofs.md), adding any sublinear number of ANDs among arbitrarily many affine gates still leaves a linear ordinary refutation degree over $`\mathbb F_2`$. Depth and sharing can be arbitrary. The same conclusion holds with arbitrarily many ANDs if the **whole** gate list has an affine cover of sublinear codimension. On [both signed choices and the open parent](the-degree-of-both-choices-on-the-hidden-pigeonhole-guards.md), the relevant linear scale is the number of holes.

The cover need not be disjoint. For positive codimension $c$, converting a joint affine cover into weights for line-by-line substitution costs at most $`2c-1`$ degrees. That number is sharp even on covers by coordinate subcubes. Sharpness concerns the substitution method. It leaves open a smaller loss for shortest refutations.

## What a wire can cost

Work on the whole cube of old variables, including assignments violating any or all old equations. Add a feed-forward list of affine gates and binary ANDs on old and earlier names. Allow signed inputs. Add equations valid for the intended values on **every** old input. This includes ternary definitions using a pad in a shortened clause, since the intended gate makes the shorter clause true regardless of the pad. Count all new variables, Boolean axioms and intermediate wires.

Let $D$ be the ordinary dynamic polynomial calculus degree to derive a fixed old polynomial, including the option of deriving one. Count the old field equations explicitly. Suppose an extended proof has degree $d$ and there are $g$ binary products. A joint affine cover consists of affine subspaces covering the old cube on each of which every wire is affine. Measure $c$ by the maximum codimension. There is no limit on the number of pieces. Then

```math
D\le \max\{2,d+\min(g,\max(0,2c-1))\}.
\qquad (1)
```

Compare [Impagliazzo, Mouli and Pitassi, Theorems 1 and 2 and the following remark](https://drops.dagstuhl.de/storage/00lipics/lipics-vol264-ccc2023/LIPIcs.CCC.2023.7/LIPIcs.CCC.2023.7.pdf#page=2). Their extensions depend locally on original variables on a different family. Here even a single gate can read an affine function of the entire original input through prior wires. The earlier [piecewise substitution](guarded-syntactic-proofs-for-piecewise-polynomial-gate-names.md) bounds size for syntactic polynomial resolution under a supplied tree. Here ordinary PC can reuse a canceled linear row in multiplication. The number of leaves may be exponential.

## One weight per copy of the proof

Take any list of Boolean polynomials $`w_j`$ on old names of degree at most $t$ whose sum is identically one on that cube. For each choose one affine substitution $`\sigma_j`$ fixing the old names. On the support of its weight the substitution must satisfy every additional equation. Outside the support its values do not matter. The list can overlap if the superposition has odd parity everywhere.

For each fixed weight $w$ and substitution $`\sigma`$, reproduce every line $p$ as $`w p(\sigma)`$ in the old ring. Use multilinear representatives for the weights and affine representatives for the maps. Reproduce old axioms by ordinary multiplication. A weighted new axiom vanishes on the entire old cube. Reduce each power by a monomial multiple of a field equation without increasing degree. The multilinear remainder vanishes because squarefree monomials are independent as Boolean functions. Run this reduction in reverse from zero. This also covers field equations of new names.

Linear combinations commute with the weighting. For a step $`p\mapsto xp`$ the old copy of $p$ is already present. Multiply it just by the affine form $`\sigma(x)`$, distributing over its terms. Unless $p$ is zero the **actual formal** parent degree is at most $`d-1`$. Thus every intermediate product costs at most $`d+t`$, even after cancellations from a prior use of the entire allowance. A zero parent needs no step. Arbitrary reuses pay the weight once each, without ever multiplying two copies of it. Sum the final copies. The sum of the multilinear weights is formally one. This proves the additive transfer.

[Lean](../lean/AffineCellProofTransport.lean) checks the dynamic induction and gluing for Boolean functions. This quotient variant allows multiplication of a parent of degree $d$ if Boolean simplification brings the result within the cap. It pays $`d+t+1`$ to distribute the affine multiplier. The declared cell hypotheses include the substituted inputs. The formal ring calculation above, the geometric conversion below and the graph bounds are separate.

## Turning overlapping cells into a partition

Grant the [one-input rule](a-balanced-decision-of-large-rank-in-every-affine-basis.md). In gate order query one affine operand of each AND when needed. That gives joint affine leaves in depth at most $g$. A leaf of any parity tree has a weight equal to the product of the indicators of its answers, of degree at most the path length. This gives the first estimate in (1).

For the cover estimate compare the [scalar parity certificates of O'Donnell, Sun, Tan, Wright and Zhao, Definition 9](https://people.eecs.berkeley.edu/~jswright/papers/paritykill.pdf#page=7). Our cells permit varying affine values of a whole ordered circuit. Work relative to the current affine space. Intersect the original cells with it and discard empty intersections. Stop when all wires are affine, in particular when relative codimension is zero throughout.

Otherwise the first nonaffine wire multiplies affine forms $a$ and $b$ with independent linear parts. On every surviving cell these parts become dependent. Indeed, if the two outputs attained all four pairs, their product could not be affine on a two-dimensional section. Thus the cell fixes one of $`a,b,a+b`$. Query both operands. If a cell had normal space $U$ and the two slopes span $L$, its residual codimension in any nonempty answer space is

```math
\dim(U+L)-2=\dim U-\dim(U\cap L)\le\dim U-1.
```

This is a drop on **every** surviving cell. With one remaining unit, save a test. All proper cells are now hyperplanes fixing one of the three forms. If two parallel hyperplanes occur, they partition the space. Otherwise the cover uses three distinct directions. In coordinates $`(a,b,z)`$ each hyperplane projects onto a line in the two-bit plane, with all remaining coordinates $z$ free. Each two such lines meet. For each wire its affine restrictions therefore have the same slope on $z$ across all covering lines. The wire is one common linear function of $z$ plus a function of $`(a,b)`$. Fixing $a$ makes every such wire affine. One can test the three candidate questions by propagating affine forms on both children. No cover is needed to check a proposed tree. This proves (1). It gives an existence bound on cost even if listing the leaves is expensive.

## Exact obstruction for the weights

Use $`2c`$ independent old coordinates $`x_i,y_i`$ in pairs. Starting with $`F_0=1`$, expose all wires of

```math
G_i=F_{i-1} x_i,\qquad F_i=1+G_i y_i,\qquad 1\le i\le c.
```

The first $G$ is a copy. There are $`2c-1`$ products. For every point construct a subcube fixing one more coordinate at each pair. After step $i$ all wires so far are affine and either $`F_i=1`$ throughout or $`F_i=1+y_i`$ with $`y_i`$ free and equal to one at the point.

- When $`x_i=0`$ at the point, fix it to zero.
- Otherwise, if $`F_{i-1}=0`$ at the point, fix the free preceding $`y_{i-1}`$ to one. In both cases $`G_i=0`$.
- Otherwise $`F_{i-1}=1`$ throughout and $`G_i=x_i`$. If $`y_i=0`$ at the point, fix that bit. If $`y_i=1`$, fix $`x_i=1`$.

These subcubes cover with codimension $c$. The final wire has multilinear degree $`2c`$ since the product of every coordinate survives exactly once. For any weighting reproducing the actual wire values, its restriction on each support is affine. Multiplying each such affine representative by the corresponding weight and adding recovers the final wire as a function. Hence $`t+1\ge 2c`$. This rules out cheaper affine weights even with nonlinear supports. It also proves optimality for parity decision trees producing joint affine leaves.

## Total relations are different

On a false signed file let $`f_i`$ denote the violation polynomial of printed clause $i$. Offer extra selector bits $`s_i`$ with

```math
1+\sum_i s_i=0,\qquad s_i(1+f_i)=0.
```

At every old input, choosing any violated clause and setting exactly its selector gives a section constant on its entire codimension-three violation subcube. One can even require at most one selector by adding pair exclusions. Yet multiply each old $`f_i`$ by $`s_i`$ and add the corresponding new axiom to get $`s_i`$. Sum to obtain a contradiction at degree four. Many sections may be legal on the same input. This is an example about a total relation, outside the deterministic circuit hypothesis. It also fails totality on the true sibling. It cannot serve as a uniform sound rule for adding those axioms to arbitrary clause files.

## The matching costs and the literal replay

On the even graphs with $N$ vertices, $`D=\Omega(N)`$ for the actual exact-one violations and explicit complement equations, counting bars as independent old names when supplied. Thus $`g=o(N)`$ or $`c=o(N)`$ preserves linear degree. With $M$ new names and bounded input degree, [Mikša and Nordström, Theorem 2.3](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf) then gives size at least $`\exp(\Omega(N^2/(N+M)))`$ on the augmented Boolean equations. The exponential conclusion in $N$ follows for $`M=O(N)`$. Arbitrarily many XORs are free for the degree estimate alone.

For $k$ holes the original signed targets are the contradiction on the wrong pin, the last label bit in hole zero on the true pin, and the mark on the open print. Each costs $`\Omega(k)`$ before extensions. Any bounded-degree proof in this model therefore needs both $`\Omega(k)`$ products and $`\Omega(k)`$ joint cover codimension. The [product-depth estimate](how-deep-binary-counters-must-be-on-the-signed-choice-pins.md) charges $`\log_2 k-O(1)`$ layers. A growing number of sequential multiplications can exhaust that estimate while still being sublinear in $k$. Neither test bounds the cost of deciding the pin by matching.

[Replay](../experiments/weighting_the_reused_products_of_a_signed_hall_proof.py) starts from the [public Hall compiler](compiling-the-failed-matching-from-the-numbered-clauses-alone.md). On both 460-clause wrong signings at two holes, replace every product $`ab`$ by $`(Ca)b+((1+C)a)b`$ for the same control $C$ on further old names. First cancel the two quadratic definitions to derive $`Ca+(1+C)a=a`$ in the named coordinates, then multiply the resulting linear equation by $b$. The verifier checks each original formal proof before transfer.

| Control | Added clauses | ANDs | Product depth | Largest wire degree | One-input leaves | Largest replay degree |
|---|---:|---:|---:|---:|---:|---:|
| Five-bit conjunction | 448 | 84 | 6 | 7 | 48 | 11 |
| Six-bit recurrence above | 451 | 85 | 7 | 8 | 136 | 12 |

For each control the two signings cost 610 and 609 derived lines. Every replay uses the one-input tree and checks old multiples, vanishing of new clauses and field equations, multiplication budgets before cancellation, every weighted line after Boolean reductions, and the sum of final weights. On the second control substituting the degree-eight wire bound uniformly into a cubic proof would budget 24 degrees. Splitting both operands to the end, the two-input tree alone has 2,752 leaves, of depths ten and twelve. On the relational control the all-zero old word has 57 legal singleton selections per signing. A verified true sibling word has none. The independent cover enumeration through six pairs gives 448 overlapping coordinate cells on 4,096 inputs at the last size, with 3,277 final ones. The odd weight certifies the top coefficient there.

All statements concern transfer of proof resources. No complexity class implication is claimed.
