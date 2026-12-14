# Recovering the activated cubic system from one hidden map

December 14, 2026. Family 947. The [fixed polar comparison](what-a-hidden-quadratic-map-tells-us-about-a-witness.md#a-fixed-polar-test-with-changing-linear-terms) at `720076cd9` hides ternary clauses behind a constant ordered tuple of polar forms. This calculation recovers their **entire span as Boolean cubic functions in an unknown affine coordinate system**, together with a polynomial-time section taking any common zero to a checked original word.

## Input and decision

Let $`p=\binom n2`$ and $`t=\binom n3`$, with $`n\ge3`$. The input consists of $`N=3+n+p+9t`$ physical bits and any list spanning the equations of that comparison after an arbitrary invertible affine input transformation. This includes input translations. The output rows may be linearly mixed, repeated and unordered. The receiver has no reference list, coordinate change or activation information. The length determines $n$. There is no promise that the hidden formula is satisfiable.

For clarity, in hidden coordinates the rows are

```math
 \begin{aligned}
 ab+1,\quad ra,\quad r x_i,\quad r y_{ij},\quad r z_{ijk},\quad r w_C+\alpha_C L_C, \\[0pt]
 y_{ij}+x_i x_j,\qquad z_{ijk}+y_{ij}x_k .
 \end{aligned}
```

Increasing tuples index the coordinates. There are eight possible signed clauses $C$ per triple. The affine readout $`L_C`$ replaces the constant one by $a$ and each square-free monomial by its named variable in the clause's falsifying indicator. $`\alpha_C`$ is the activation bit. We use addition over $`\mathbb F_2`$. Every row has a distinct quadratic monomial, so the polar map is injective on this span.

The [receiver](../experiments/recovering_the_activated_cubic_system_from_one_hidden_map.py) returns a projection to $n$ bits, a cubic system there, and a deterministic section. Every projected solution has exactly $`2^{8t}`$ preimages among public solutions. If the affine equations in the recovered cubic span cut the $n$ bits down to at most a specified polynomial number of candidates, `bounded_word` deterministically finds a witness or proves absence on the promised family. Otherwise it may return `OPEN`. All outputs claiming a word are checked directly. The general reduction preserves the difficulty of solving an arbitrary activated instance.

## Comparison before using the affine data

I searched the archive for affine corrections, derivative rank, hidden literals and mixed quadratic systems. [Product lifts from a recovered order](recovering-an-order-before-logarithmically-many-mixed-affine-tests.md) require the ordered guard presentation. Its nonlinear guards introduce independent coordinates. Even allowing the [fixed number of extra polars](several-global-quadratics-on-many-hidden-guard-components.md), such a presentation here would need at least $`p+t-1`$ extras since the polar dimension is $`N-1+p+t`$. This gap grows.

For extended-affine equivalence, grant the derivative and change-of-coordinates identities of Canteaut, Couvreur and Perrin, [v3, Propositions 14 and 16](https://arxiv.org/pdf/2103.00078v3#page=9), [IEEE Transactions on Information Theory, 2022](https://doi.org/10.1109/TIT.2022.3166692). The rank invariant is available from public coefficients. An arbitrary additive affine correction changes the zeros. Their comparison algorithm uses two functions and a rank table. Here we evaluate the contraction rank at just the basis directions of one input and exploit a gap particular to this family.

For isomorphism of polynomials with two secrets I checked Plût, Fouque and Macario-Rat, [v3, December 2014, Proposition 4.11](https://arxiv.org/pdf/1406.3163v3#page=18). Even granting the characteristic-two isomorphism algorithm on equivalent quadratic pencils, we get one growing tuple with unknown activations, and need to restore the linear and constant parts of the relation. I used the public preprint numbering. Searches for later EA recovery by Jacobian rank, quadratic APN classification, IP2S over characteristic two and differential invariant subspaces did not identify a theorem for this single-input step. No priority claim or hardness assumption is needed. These comparisons continued the search at `720076cd9`.

## The center and the active slice

Write a bar for the linear part of a hidden affine coordinate. In the following descriptions of spans, use the indicated covectors. The polar $`P_f`$ of a row is the bilinear second difference. For a direction $v$ take the rank of the list of covectors $`P_f(v,-)`$.

* If $`\bar r(v)=1`$, the $`N-2`$ star edges at $r$ give independent contractions. Modulo $`\bar r`$ their other endpoints are all coordinates except $r,b$.
* If $`\bar r(v)=0`$, all contractions lie in the span of $`\bar r,\bar a,\bar b`$, the old bits and $`\bar y_{ij}`$ with $`j\lt n`$. Its dimension is $`3+n+\binom{n-1}2\lt N-2`$.

Consequently testing the $N$ standard basis directions recovers $`\bar r`$. Choose a unit direction $e$ pairing to one with it. For each bit $s$, project the whole input onto $`\bar r=s`$ by changing that coordinate alone. The kernel of the resulting **polar** projection on the original row span consists exactly of the star rows, since all other edges stay independent. Keep those rows in the original variables.

The two restricted star images are affine. On $`r=1`$ they have rank $`N-2`$: the slack variables appear independently and the remaining rows are their distinct endpoint coordinates. On $`r=0`$ we get just

```math
 W=\mathop{\mathrm{span}}\nolimits\{\alpha_C L_C\},\qquad
 \dim W\le 1+n+p+t\lt N-2 .
```

The smaller image identifies the required offset, since $`ab=1`$ and $`ra=0`$ force $`r=0`$ on all solutions. This works even when there are none. Henceforth regard projected equations as functions on the whole ambient space, constant in direction $e$.

## Keep the structural rows free of activations

After projection, the support $H$ of the remaining polar span $P$ is the span of all contractions. In hidden coordinates on the slice it consists of $`a,b`$, all old bits, and the pair bits $`y_{ij}`$ with $`j\lt n`$, using linear parts only. A projected linear part differs from its unprojected version by a multiple of $`\bar r`$.

Filter the **original** row span by the linear condition

```math
 P_f(e,-)\in H+\langle\bar r\rangle .
```

Every nonstar row passes because both its factors occur in $H$ modulo $`\bar r`$. For a star combination its contraction modulo $`\bar r`$ is the combination of its other endpoints, all independent. Passing forbids every slack coefficient, so the admitted star part vanishes on the slice. Restricting the filtered subspace to $`r=0`$ thus gives exactly the span $F$ of the anchor and monomial definitions. An arbitrary lift of a residual polar could instead carry a linear activation. This filter is the step that prevents such contamination.

## Recover the original input subspace

In the ambient space the original star contractions at $e$, together with $`\bar r`$, span every hidden covector except $`\bar b`$. Compute their annihilator line and take its nonzero vector $d$. Contract $P$ with $d$ to get exactly the projected $`\bar a`$. In the rest of the argument write coordinate names for projected linear parts in expressions involving polars.

1. Solve $`a\wedge v\in P`$ within $H$. This gives the plane $`D=\langle a,b\rangle`$, since only one remaining edge involves $a$. The wedge of any basis of $D$ has a unique lift in $F$, the anchor. Try its four possible plane readings. Exactly one pair of values works, fixing the anchor.
2. For each row $f$ of $F$ impose both $`P_f(d,-)=0`$ and $`f(u)+f(0)=0`$ on a basis of $`H^\perp`$. These are linear conditions on rows. The first removes the anchor. On the radical the second expression is linear in $u$. It removes the outputs $`y_{in}`$ and every $`z_{ijk}`$, which are independent modulo $H$. Exactly the span of the pair definitions with $`j\lt n`$ remains. Taking polar support recovers $`L=\langle x_1,\ldots,x_{n-1}\rangle`$.
3. Solve for $v$ in $H$ with $`\ell\wedge v\in P`$ for every basis vector $`\ell`$ of $L$. This gives precisely $`X=\langle x_1,\ldots,x_n\rangle`$. All old pairs occur. Conversely take $`\ell=x_1`$ in the proof and contract along its dual unit. Its only remaining neighbors are old bits. Thus $v$ belongs to $X$ modulo $`x_1`$ and hence belongs to $X$. No such named unit is supplied to the algorithm.

This recovers the old bits up to an invertible affine change on the required slice. It does not identify their individual names or signs.

## Project, interpolate and lift

Use any basis of $X$ as coordinates. Prescribe arbitrary values there, the anchor values and the recovered center bit. Solve this linear system. Add a correction in its nullspace to satisfy the pair definitions retained in step 2. On every such fiber their polar cross terms with an allowed direction vanish. For a row $f$, the difference operator on an allowed direction $u$ is always $`f(u)+f(0)`$. Its image has rank $`\binom{n-1}2`$ because the corresponding pair outputs are independent.

This fixes all of $H$. Repeat the operation with directions annihilating $H$ and $`\bar r`$ to solve the remaining structural rows. Their new outputs give rank $`n-1+t`$. In both steps choose any independent image basis once. The remaining directions are exactly the $`8t`$ slack directions. All rows of $W$ are constant on them.

Evaluate $W$ on this section. Each resulting function is a linear combination of active falsifying indicators after the old affine change of coordinates. Conversely every active indicator is in their span. Thus all functions have Boolean degree at most three. Evaluate on inputs of weight at most three and invert inclusion on subsets to recover every coefficient. A point in this cubic zero set lifts through the same section and a checked physical zero projects back. Affine inconsistency in the cubic span proves absence. Otherwise enumerate its affine subspace only when the specified candidate cap permits it.

The packed [implementation](../experiments/recovering_the_activated_cubic_system_from_one_hidden_map.py) uses `recover(N, rows)` on constant, linear and symmetric polar coefficients. All steps use fixed-degree polynomial time on explicit coefficient lists. For example, after reducing the input to a basis, all promised row counts are linear in $N$, each polynomial has $`O(N^2)`$ bits, rank probes require $N$ eliminations, and there are $`1+n+p+t`$ interpolation points. The wedge equations are linear systems and elimination can also be used separately for each of the at most $N$ tests in step 3. A budget polynomial in the input length bounds final enumeration. Dimension and consistency checks can reject bad shapes. Completeness and negative decisions use the promise.

## What changes in the witness test

The [signed replay](../experiments/check_mixing_the_affine_information_in_a_fixed_polar_map.py) at `f7ab6ef3f` regenerated all 256 patterns on three bits with separate affine input changes and row mixing. It compared the entire projected truth-table spans, all 2,048 point tests and the free directions. For four bits number triples lexicographically from zero and number falsifying masks by increasing positional bit weights. Use the following two activation lists.

```math
 \{h,9,10,11,13,15,22,26,29\},\qquad h\in\{0,8\}.
```

Both have independent active rows and neither span contains the constant one. The indexed polars, contraction ranks and slice ranks coincide at fixed mixing. At $`h=0`$ no assignment survives. At $`h=8`$ only the hidden word eight survives. Under seed 473 the public old reading six gives physical word 7,671,986, checked against all 58 equations in 49 variables. Seed 91 reverses which center slice is taken. For every additional bit use all four masks forbidding that bit to be one on its triple with the first two bits. Their sum is its coordinate, fixing it to zero. This gives a growing family with at most sixteen candidates, regardless of the hidden chart.

| Original bits | Public variables | Public rows | Free bits | Two activation ranks | Candidates on NO and YES |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4 | 49 | 58 | 32 | 9 and 9 | 8 and 4 |
| 5 | 108 | 127 | 80 | 13 and 13 | 8 and 4 |
| 6 | 204 | 238 | 160 | 17 and 17 | 8 and 4 |
| 7 | 346 | 401 | 280 | 21 and 21 | 8 and 4 |

The [direct comparison](../experiments/compare_the_matching_reader_to_the_activated_cubic_span.py) at `e42188ff5` used the same mixed coefficients with the [matching reader](../experiments/matching_the_affine_syndromes_of_hidden_choice_blocks.py) at `d56cef8de`. It already rejected both NO controls. It returned `outside` on three YES controls on which the new reader verified 2,706, 594 and 7,671,986. A five-bit control with a single forbidden corner has 28 projected solutions and 32 affine candidates, so the new bound of sixteen declines. This is a refusal of this test only.

The [Lean lemmas](../lean/FixedPolarActivationSpace.lean) at `7e27a178d` verify the filtered image identity, the clique criterion from a contraction and the correction step assuming the radical identity. Lean 4.19.0 with Mathlib `c44e0c8ee` passed trust zero with warnings as errors. `filteredImage` and `recoverClique` use `propext`, `Classical.choice` and `Quot.sound`. `correctLayer` uses `propext`. The identification of the spaces and the witness transfer use the mathematical arguments above.

The tool gained is an affine recovery and lifting algorithm on a family where polar comparison alone cannot decide. The main proof remains unchanged. Solving the recovered cubic system without an extra condition can already express general ternary satisfiability. Nothing here assumes or establishes $P=BQP$.
