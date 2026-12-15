# When two moments force every choice in a girth replacement

December 15, 2026 · Family 947 · Independent check of [the planting and port transfer](preserving-every-cover-at-each-prescribed-even-girth.md) at `894a7a933`.

The two finite replacements, of incidence girths eight and ten, have a stronger property than unique Boolean extension. Their internal values follow in polynomial calculus of degree two over **every field**. At all orders from two up, each feasible nonnegative array of moments on the original variables has a **unique** extension, and the same holds for any given pair consisting of such an array and a signed integer array supported on its positive entries. A signed array alone can change on mixed products at its top order.

At arbitrary fixed girth the transfer preserves feasibility, including positive semidefiniteness and conditional signed witnesses. In particular an impossible pin that passes [both pair tests and the individual probes on their rows](a-false-colour-with-signed-and-nonnegative-pair-weights.md) still passes them. I have no corresponding general rank assertion.

The exact-girth classification in [Question 9.1](https://arxiv.org/pdf/2611.31145v1#page=35) already has a [public proof dated November 28, sections 1–4](https://github.com/kolinhuang0427/open-math-results/blob/4b2f97a9d9ae2fe971a91fdbc8f9bf414ed4acff/targets/docker-2611.31145-cubic-3con-3dm-girth/PROOF.md). Grant that result. Its constrained permutations tying two odd cycles together differ from the three independent socket orders below. See also [the comparison on signed prints](which-prescribed-girth-covers-survive-in-the-signed-print.md). This check concerns positive exact-one rows. A sign on a moment here refers to its integer value.

## Which tests survive at arbitrary fixed girth

Use one Boolean variable per triple. Each exact-one row has three entries and each variable belongs to one row of each colour. In the [replacement](preserving-every-cover-at-each-prescribed-even-girth.md#what-to-put-in-place-of-one-variable) a piece for $x$ has three ports, one missing each colour. It has $`a+d`$ internal rows in each colour. Every internal row is either $`A+B+C=1`$ on a subdivided edge or $`D+C+C'=1`$ in the core. Keep the external rows with the appropriate ports in place of the original entries.

The sum of all variables in a piece minus the port missing colour $i$ equals $`a+d`$, by summing the internal rows of that colour. Thus the three ports are interchangeable against any allowed multiplier, including when some original choices are pinned to zero or one. Restrict to a representative port per piece. In the other direction substitute

```math
 A=x,\qquad B=1-x,\qquad C=0,\qquad D=1.
```

This is a section of the restriction. For ordinary polynomial calculus at cap at least two, each old exclusion on representatives follows from its external exclusion by changing one factor at a time using a port equality. Old row, pin and Boolean axioms transfer directly. Conversely substitution gives old axioms or zero, including a possible sign on a Boolean axiom. Multiplication by a complement is subtraction of a variable multiple. Thus the two derivability tests agree on old polynomials without a degree loss. This does not bound expansion in monomials.

For an order $`t\ge1`$ array $L$, use squarefree monomials through degree $t$, mass one, and all row and pin equations against every monomial of degree at most $`t-1`$. Reduce squares throughout. Include same-row pair exclusions against monomials of degree at most $`t-2`$ when available. Take nonnegative rational entries and optionally a signed integer array $Z$ with the same equations, mass one, and zero wherever $L$ is zero. These exclusions already follow for $L$ from row sums and nonnegativity. They transfer to $Z$ by support.

Both restriction and the displayed substitution preserve the conditions. For a product with complements replace each $`1-x`$ by the sum of the two other entries in a row containing $x$. Each replacement has a multiplier of degree at most $`t-1`$, and the result is a sum of positive monomials, meaning monomials without negations. All their masses are nonnegative. If the sum vanishes, each term vanishes in both arrays. This also handles a fixed value of one by expanding the complement. An optional positive semidefinite moment matrix indexed through degree $`\lfloor t/2\rfloor`$ is preserved by congruence. Its rank is unchanged by this particular lift since the original is a principal submatrix.

The comparison in constraint satisfaction is [Ciardo and Živný, Algorithm 1 and Remark 19](https://arxiv.org/pdf/2107.05018#page=14). Their repeated linear and affine feasibility test checks support after fixing an individual local assignment. A common symmetric table at all those conditionings is an extra requirement here. Two conditions stronger than mere existence of one array are useful.

* For $`1\le k\le t`$ consider a nonempty family of feasible arrays or pairs. Require a probe for each product of at most $k$ choices positive somewhere in the family, meaning a member of the family giving the whole product mass one. A positive new product expands as above. Select **one jointly positive term** and its old probe. It forces each selected literal, including every complemented one because its chosen alternative has mass one. They then hold together by the nonnegative distribution on the at most $k$ involved bits, obtained by expanding their literal products. Lift that probe. Restriction works by representative products. Allowing negated probes on either side gives the same condition by this argument.
* At order two one can require, for each positive diagonal, a signed integer row solution supported on its conditional rational row and agreeing at every zero or one of that row. This can use a different integer vector for each diagonal. The new conditional for $`1-x`$ is a convex mixture of the old conditionals on the two alternatives at a row through $x$, dropping zero-weight terms. Every zero or one in the mixture occurs on each remaining component. Choose one such component and lift its integer vector. For the constant one use the mass row of $Z$ or any positive component of a complete row. For copies use the corresponding old conditional. Restriction to representatives gives the converse, including all pins.

## Why the two finite extensions are rigid

[Integer calculation](../experiments/check_when_two_moments_force_every_internal_entry.py) · [Matrix implication in Lean](../lean/FreezingSymmetricPairTables.lean).

Use only the socket orders of [the two Heawood pieces](../experiments/testing_unique_matching_extensions_at_girth_eight_and_ten.py), with $a=6$ and $d$ equal to 10 or 31. Write $c$ for the vector of $`2d+6`$ entries of type $C$. For each $D$ subtract its second and third equations from its first. This gives $`Mc=0`$ with $`2d`$ rows. The checker finds a unimodular integer matrix $`[U\ V]`$ such that

```math
 MU=0,\qquad MV=I,\qquad U\in\mathbb Z^{(2d+6)\times 6}.
```

The top six rows $H$ of the inverse satisfy $`UH+VM=I`$. Write $P$ for the symmetric matrix of second moments of $c$. Multiplying the equations by each coordinate gives $`MP=0`$, hence

```math
 P=U Z_0 U^{\mathsf T},\qquad Z_0=H P H^{\mathsf T}.
```

For every pair $i,j$ in one core row the corresponding entry is zero. On the 21 independent entries of the symmetric matrix $`Z_0`$ this gives a matrix $Q$ with $`3d`$ rows. Its coefficient at a diagonal $b$ is $`U_{ib}U_{jb}`$. At $`b\lt e`$ it is $`U_{ib}U_{je}+U_{ie}U_{jb}`$. No division by two occurs.

| Girth | Rows of the difference matrix | Rows of the pair matrix | Maximal minors tried until their gcd equals one |
| --- | ---: | ---: | ---: |
| 8 | 20 | 30 | 13 |
| 10 | 62 | 93 | 52 |

The transpose of $Q$ has column Hermite form the identity, independently confirmed by the indicated minors. Thus these equations separate all symmetric matrices over any field, even in characteristic two. It follows that $P=0$. In degree-two polynomial calculus, take the entries of $P$ to be formal products modulo degree-two derivable lines. The same linear combinations kill all these products and Booleanity kills $c$. Core rows force $D=1$, then connectivity gives all $A$ equal to the representative and $B$ its complement. These consequences hold at either port pin.

`FrozenPairTable.compress` and `FrozenPairTable.freeze` check the matrix deduction over a commutative ring assuming the split and separation. The finite integer calculations are Python certificates. From the sibling math checkout run `~/.elan/bin/lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/FreezingSymmetricPairTables.lean`. Lean 4.19.0 reports only `propext`, `Classical.choice` and `Quot.sound` on both declarations.

### Signed entries at the last order

For nonnegative moments any product containing an entry of type $C$ has zero mass. Indeed its mass is at most that of $C$ by successive use of row sums. Every corresponding signed entry respecting support vanishes too. Internal equations against all remaining multipliers now replace each factor by its indicated constant or literal. This proves uniqueness from order two on.

For a signed array with explicit exclusions but without that support condition, multiply each degree-two derivation by any fixed monomial of degree at most $`t-2`$. Here the derivation uses only linear combinations of equations and their first multiples, so this is valid even for a static moment array. All products containing $C$ still vanish through order $`t-1`$. At even order $`t=2s`$ a positive semidefinite moment matrix alone also settles the top order. Each index of size at most $s$ containing $C$ has zero diagonal by square reduction. Its whole row vanishes. Every top product containing $C$ splits across such a row and another column.

There really is an exception in the signed-only case. On either piece, imposing the 18 scaffold equations on the six core parameters and thirteen scaffold sites has rational rank 17. Fixing any one port increases the rank to 18. The complete first-order solutions over the rationals are

```math
 A=x,\quad B=1-x-u,\quad C=u,\quad D=1-2u.
```

These two independent parameters solve the rows, so the ranks prove exhaustiveness. With nonnegativity the port $x=1$ forces $u=0$ while $x=0$ permits $`0\le u\le1/2`$. With only signed equations the direction in $u$ stays free at both pins.

For $`t\ge2`$ use $t$ distinct pieces, starting with any signed lift on an input with that many pieces. Add a signed increment only on products taking one variable from each designated piece. Its value is the product of the $u$ coefficients above. Every internal row sums to zero in that direction and every port coefficient vanishes. In a row test a nonzero increment requires a multiplier meeting all but one piece exactly once, and then the sum vanishes. Repeated factors and same-row exclusions give no contribution. This preserves all representative moments and pins but changes the joint moment of the $t$ chosen core variables of type $C$ by one. At odd order the usual moment matrix ends at degree $`t-1`$ and cannot see it. This last positive semidefinite countertest can start from a genuine cover.

### An impossible choice survives

[Direct replay](../experiments/lifting_a_false_pin_with_signed_pairs_through_both_girth_caps.py) of the [39-edge control](a-false-colour-with-signed-and-nonnegative-pair-weights.md) from `5c82bb92b` gave the original three counts 6, 0 and 6. At the middle choice I lifted its symmetric pair arrays, of rational denominator 65,529 and signed mass one. I checked every physical row after grouping by literal type, including all literal products, the pin, the support implication and both port values as local tests. The lifted conditional witnesses follow from the mixture argument above and the original individual checks.

| Girth | Expanded variables | Positive ordered entries | Nonzero signed ordered entries |
| --- | ---: | ---: | ---: |
| 8 | 5,733 | 6,927,997 | 3,811,501 |
| 10 | 13,104 | 25,952,548 | 19,317,628 |

These counts omit the mass coordinate. The replay also checks the nonzero signed perturbation on two pieces directly. It removes each of the 147 and 336 cap edges in turn and checks a connected bridgeless remainder, and measures the girth with and without the cap vertex.

## Checking the random construction separately

[Exhaustive test and cycle coefficients](../experiments/condition_on_each_colour_of_the_frozen_matching_core.py). Keep $a$ and $`g=2r`$ fixed. Write $d$ for the number of $D$ variables. There are $`2d-2a`$ ordinary $C$ variables and three sets of $a$ special ones, each set missing its own colour. Independently in each colour assign the available $2d$ variables to two sockets at each $D$. All orders are uniform.

### Competing covers

If $k$ of the $D$ variables turn off, each colour needs $k$ selected sockets. Thus the selected special counts are the same $j$ in each of the three sets. The ordinary count is $`k-2j`$. Each colour allows exactly one occupied socket on each of the $k$ turned-off rows. The exact expected count at these indices is

```math
 \binom dk\binom aj^3\binom{2d-2a}{k-2j}
 \left(\frac{2^k}{\binom{2d}{k}}\right)^3.
```

Use zero for infeasible binomial indices. For $`k\ge3`$ this sums to $`O_a(d^{-3})`$ by [the geometric and telescoping bounds](preserving-every-cover-at-each-prescribed-even-girth.md#the-part-with-one-solution) starting at the third term. Indeed the ordinary binomial is at most $`\binom{2d}{k}`$ by padding with $2j$ specified positions. Evaluating $k=1,2$ gives total expected alternatives $`2/d+(8-2a)/d^2+O_a(d^{-3})`$.

### Girth probability

Contract each star of one $D$ and its three rows. A fixed bounded pattern with $v$ vertices, $s$ specials and $e$ socket edges contributes $`O(d^{v-s-e})`$ expected occurrences by counting injections, then inverse falling factorials of $2d$ per colour. This excludes bounded connected patterns with two independent cycles, a cycle and a special, or two distinct specials, with probability tending to one. Complete touched stars before contracting. A short cycle using two separate segments of a star would create a second cycle on completion.

Count simple cycles in the contracted multigraph with ordinary sites only, including two parallel edges. Mark half the original length by $z$. With $m$ stars, label one starting ordinary vertex and orient the cycle, giving $2m$ representations even for parallel edges with distinct sockets. The leading placement and probability factor is $`2^{-m}`$ from $`(d)_m(2d-2a)_m`$ placements and inverse falling factorials on $2m$ edges. At each ordinary vertex adjacent colours must differ, represented by $`R=J-I`$ of order three. At a star the colours can agree, giving two ordered sockets in the same row, or differ, giving four choices and two extra path edges. Absorb the factor $1/2$ per star. The transition there is $`W=zI+2z^2R`$. Thus the limiting means satisfy

```math
 \sum_{k\ge2}\lambda_{2k} z^k
 =\sum_{m\ge1}\frac{\mathrm{tr}((RW)^m)}{2m}
 =-\frac12\log\!\left((1-4z)(1+2z)^3(1-z)^2\right),
 \qquad
 \lambda_{2k}=\frac{4^k+3(-2)^k+2}{2k}.
```

Here $R$ has eigenvalues $`2,-1,-1`$. Disjoint cycles give products in each fixed factorial moment, and an overlapping pair costs $`O(1/d)`$ by the excess-edge count. Distinct socket cycles have distinct lifts. Finite inclusion-exclusion bounds followed by increasing the truncation give limiting probability of exact girth

```math
 \exp\left(-\sum_{2\le k\lt r}\lambda_{2k}\right)
 \left(1-\exp(-\lambda_{2r})\right).
```

The means at lengths four, six and eight are $`15/2`$, $7$ and $`153/4`$. Even at girth eight the displayed probability is only about $`5.04\cdot10^{-7}`$. This explains the distinction between fixed-parameter existence and an efficient random search as the girth grows. The limit was taken separately at each fixed girth.

### Small cuts

Choose a side with $`k\le d/2`$ selected centres. A row whose three variables are split across the sides costs at least one cut edge, whichever side its row vertex takes. Let $`s_i`$ count such rows of colour $i$ and $`b_i`$ the selected available $C$ variables there. For cost at most two we have $`\sum_i s_i\le2`$ and $`|b_i-2k|\le2s_i`$. For fixed variable sets, in colour $i$ at most $`O(d^{s_i})`$ socket subsets work because only split rows can deviate from the centre. Divide by $`\binom{2d}{b_i}`$.

Choose a colour with maximal $`s_i`$. For fixed counts its denominator cancels the number of choices of the $C$ set up to a factor $`2^a`$ for the unavailable variables. The two other colours together have at most one split, so replacing their denominators by $`\binom{2d}{2k}`$ costs at most $`(2d)^2`$ in all. There are boundedly many counts. The union estimate for $`k\ge2`$ is therefore

```math
 O_a(d^4)\binom dk\binom{2d}{2k}^{-2}
 \le O_a(d^4)\binom dk^{-3}.
```

Summing from two to half costs $`O_a(1/d)`$ by monotonicity. At zero or one selected centre the chosen side is bounded, since any row vertex opposite its centre spends one deletion. The excluded patterns leave only trees with at most one special or unicyclic components with none. A tree on $v$ vertices has boundary at least $`v+1`$, and a unicyclic component has boundary $v$ with $`v\ge4`$. Only a single special can be cut away.

All these failures have vanishing probability without conditioning on a selected girth. Therefore the same positive limiting probability gives all required events jointly. In the capped piece, detaching an internal subdivision vertex or a special spends both edge deletions, leaving its link into the other part intact. The scaffold stays connected on its original vertices. At least one other link survives. The resulting cubic graph has no edge cut of size one or two, hence is three-vertex-connected by the [cubic cut argument](preserving-every-cover-at-each-prescribed-even-girth.md#connectivity-and-girth-after-attachment). After splicing, two vertex losses on one side leave each component attached to a surviving splice neighbour, while one loss on either side leaves a surviving join. A path between ports has length at least $`g-2`$ by closing through the cap. A shortest core cycle survives the splice.

At $`d=2,a=1`$ the direct test checked all 13,824 wirings and 128 assignments per wiring. Exactly 4,992 wirings were unique. At $`(k,j)=(1,0),(2,0),(2,1)`$ the alternative totals were 6,912, 4,096 and 4,096. Side counts for cut costs zero through two were $`(0,0,41472)`$ for zero centres and $`(256,4608,19968)`$ for one. The tie counts both orientations. Rooted socket enumeration after symmetry division matched all 43,776, 6,912 and 23,040 simple ordinary lifts at lengths four, six and eight respectively.

The surviving three-edge boundaries are visible. Neither the pair separation nor the probability calculation supplies an unrestricted witness reader or changes the class objective.
