# When dense quadratic interactions avoid one colour at a time

December 17, 2026. BIAS, family 947, r1879.

There is a superpolynomial obstruction to proving an inverse polynomial advantage with **arbitrary dense bipartite interactions** in each quadratic list. More generally the number of colours can grow. In [the local test](a-local-commuting-test-for-the-planted-address.md) of `8fc71e25b` the proof uses a small joint space of all nearby derivatives. On a complete bipartite graph even a single slot can have linearly many independent neighbors. Instead we use different radii at different terms and measure one colour at a time. The larger later radii must pay for the changed linear terms from the earlier tests.

## The claim

Use the two actual signed comparisons, lifts and identity from [the preceding statement](a-local-commuting-test-for-the-planted-address.md#statement-on-the-two-genuine-tests), at $`c=1`$, $`n=\lfloor 2^k/k^3\rfloor`$. For the pair let $p$ be the mean separation indicator of the sampler on that print with $`b=1/2+C_h\sqrt k/2^k`$. For the planted comparison use $`p=D,-D`$ or $`D^2`$ with $`b=0`$, for [the signed gap against an independent address](when-an-average-address-gain-is-hard-to-certify.md#the-statistic-and-the-charge). Write the whole-cube identity and the resulting bound as

```math
 \begin{aligned}
    p-\beta &= E+\sum_i V_i u_i+\sum_j F_j^2,\\[0pt]
    \beta-b &\le e^{-a n}\left(1+\|E\|_2+\sum_i A_2(u_i)\right)
      + O(1)\exp\left(-a\frac{\log^2 n}{r^2}\right)\sum_j A_2(F_j)^2 .
 \end{aligned}
 \qquad (1)
```

Here $`a\gt0`$ is constant. The terms $`V_i`$ are the actual clause violations on the respective cubes. The error $E$ uses counting norm. The cost $`A_2`$ is the absolute coefficient mass of the supplied binary quadratic signs, with arbitrary affine restrictions.

For each individual root $`F_j`$, after the usual affine pullback, require that all monomials changing between its quadratic exponents are on pairs of **different** colours in some colouring of the raw positions with $`r=o(\sqrt{\log n})`$ colours. Use a uniform bound on $r$, but the colouring can vary across roots and proposed parameters. Constant and linear terms are arbitrary. A common quadratic cancels from the square. Affine restrictions can be expanded at no additional cost.

In particular for arbitrary real weights on the subsets of a complete bipartite graph the loss on each normalized square is $`n^{-\Omega(\log n)}`$. A changing edge count alone can be quadratic here. For example, take a side of size $`s=\Theta(n)`$ and the same on the other side. Toggling individual edges gives $`s^2`$ different changing monomials even within polar distance two of the empty phase. Arbitrary subsets include full-rank cross matrices on these sides. The hypothesis also does not require the uniform coefficients of a [single conjunction](one-ball-of-quadratic-signs-until-the-first-failed-check.md). No bound on executions that need no such identity follows from (1).

## The common comparisons

Use the [outer and local estimates](a-local-commuting-test-for-the-planted-address.md#local-signed-tests-and-the-sampling-price) with the same constants, distance $d$ on raw polar matrices, and $`R=N/128=\Theta(n)`$. At fixed proposed parameters normalize a root to mass one. Set

```math
              B=n^{1/(16r)},\qquad K=\lfloor\exp(\kappa\log^2 B)\rfloor
```

for small constant $`\kappa\gt0`$. Sample $K$ terms by absolute mass as in the earlier argument. This costs $`O(1/K)`$ in expected squared norm. The base indices below refer to this list, even when some quadratic exponents coincide.

Expose the outer substitution. Write $x$ for its private coins including free fillers, $z$ for the raw arguments below, collapsing copies and constants. The remaining signed expectation is $`\ell`$, with the unnormalized good-event indicator. We retain three properties.

* The coin polar rank of each difference with $`d\ge R`$ is at least $`\gamma R`$. The exceptions are exponentially cheap even times the absolute bound for $`\ell`$. For such pairs, inner products of the signs with any affine twists have signed means $`e^{-\Omega(n)}`$. Inner products use uniform coin averages.
* Squared sums on a ball of radius $`3R`$ have signed mean at least $`-e^{-\Omega(n)}`$ at total absolute mass $`e^{o(n)}`$. This allows multiplication by any predicate on $`o(n)`$ affine bits of $`x,z`$. Indeed the predicate expands with mass $`e^{o(n)}`$ in affine characters. In particular an event $A$ of that kind has nonnegative signed mean up to this error. For two phase signs $`v,w`$ on such a ball, possibly twisted, the tests of $`A(v\pm w)`$ give

```math
              |\ell\mathbb E_x A v w|\le \ell\mathbb E_x A+e^{-\Omega(n)} .
 \qquad (2)
```

* For any affine word $`g(x,z)`$ of rank $`d_0`$ in its linear part, and any output $u$, some constant $`b_0\lt1`$ gives

```math
                 \left|\ell\mathbb E_x {\bf1}_{g=u}\right|\le b_0^{d_0}.
 \qquad (3)
```

To prove (3) expand the affine equations in characters with the uniform coefficient on all mask choices. A mask involving a private coin averages to zero. A mask on the lower raw positions alone survives the next layer with probability at most $`e^{-c_0 m_0}`$ for its weight $`m_0`$, by the [independent-neighborhood estimate](approximating-the-real-pair-with-quadratic-signs.md#two-consequences-for-any-fixed-questions). This estimate uses independent substitution choices before the good-event indicator, which only deletes terms and does not depend on the values of coins or logical bits. On survival the absolute value of the logical character mean is at most one. A uniform output mask gives a uniform linear mask in the row span of dimension $`d_0`$. Read just $`d_0`$ independent pivot coordinates in that span. Their weight lower bounds the number of positions charged whenever the coin part vanishes. Thus take $`b_0=(1+e^{-c_0})/2`$.

## A rank metric for each colour

Remove the common phase. Let $`q_i`$ be the resulting exponents after the outer substitution. On the coins belonging to any one colour the exponents are affine when other arguments are fixed. Each coin comes from just one raw position. For colour $j$, $`1\le j\le r`$, take

```math
                            t_j=\lfloor B^{8j}\rfloor
```

uniform independent draws of shift vectors supported in its coins. Define $`f_i`$ to be the $`t_j`$-bit word of the derivatives of $`q_i`$ along these shifts. Its bits are affine functions in all variables, invariant under every shift in this colour. Set $`\rho_j(i,p)`$ equal to the rank of the linear part of $`f_i+f_p`$ on $`x,z`$. This is a pseudometric independent of all added linear twists.

Choose the shifts simultaneously so that

```math
          d(i,p)\ge R\quad\Longrightarrow\quad
                 \rho_j(i,p)=t_j\quad\text{for some }j .
 \qquad (4)
```

Indeed the rows of the coin polar are partitioned by colour. Some colour block has rank at least $`\gamma R/r`$ for each such difference. The corresponding uniform row combinations are linearly independent except with probability at most $`2^{t_j-\gamma R/r}`$, by testing all nonzero sums. The union bound over $`K^2`$ pairs works since $`t_j\le \sqrt n`$. Nonindependence of some shifts in other colours causes no problem. All choices are made before the lower substitutions.

## Covering the labels

Fix a colour and write $`\rho=\rho_j`$, $`t=t_j`$. Use a constant integer $C$ with $`2 b_0^C\lt1/2`$. For this metric we want centres $p$ and radii $`s_p`$ such that

1. Every base index is in some closed ball of radius $`s_p`$ about $p$.
2. Each index is in at most $`B^2`$ of the balls with the radii **enlarged** to $`C s_p`$.
3. All radii lie in $`[B^{8j-4},B^{8j-3}]`$.

Compare [Awerbuch and Peleg, Theorem 3.1](https://courses.csail.mit.edu/6.852/08/papers/AwerbuchPeleg-focs.pdf#page=5) on sparse coarsening of a graph cover. We need a bound for metric balls after a further multiplication of each radius. Here we can choose the original radius separately for each centre. A direct volume argument suffices.

Use a geometric sequence of radii in this interval with ratio $`12C`$, beginning at the lower endpoint. Every index $p$ has some radius $s$ on the sequence with

```math
                     |B_\rho(p,3Cs)|\le B |B_\rho(p,s/3)|.
 \qquad (5)
```

Indeed consecutive comparisons nest, so failure everywhere would give more than $K$ points for sufficiently small $`\kappa`$, by the $`\Omega(\log B)`$ levels. Choose one such radius per index. Among indices with that choice take a maximal subset at pairwise distance greater than $s$, using these as the centres for the level. For each index $i$, the selected centres at distance at most $`Cs`$ from it have disjoint balls of radius $`s/3`$ contained in $`B_\rho(i,(C+1)s)`$. This reference ball is contained in each corresponding ball of radius $`3Cs`$. Thus each of the disjoint balls has at least $`1/B`$ of the reference volume. Summing over the levels gives the required $`O(B\log B)\le B^2`$ overlap.

## An assignment with all earlier changes included

At a node before colour $j$ the root is a sum of terms

```math
                 v_{i,a}=(-1)^{q_i+a}
```

with real coefficients, where $a$ is affine in $`x,z`$. Denote its derivative offset in the current shifts by $`h_a`$, a constant word. Use the just constructed cover of the original $K$ base indices. For every centre $p$ form the set of possible offsets

```math
 D_p=\bigcup_{(i,a):\ \rho(i,p)\le s_p}
             \mathrm{image}(f_i+f_p+h_a).
```

This test uses all current terms at that node, including **all** earlier affine changes, with no preference for large coefficients. If there are $J$ current terms then $`|D_p|\le J 2^{s_p}`$. A centre accepts the term if $`f_i+h_a+f_p\in D_p`$. For each term check just the list with $`\rho(i,p)\le C s_p`$, in a common fixed order. Its list includes at least one surely accepting centre. Assign the term to its first accepting centre. This is a pointwise prescription in $`x,z`$. The decision for one term depends on at most $`t B^2`$ affine bits, because all images are fixed sets. It is invariant under all the current shifts.

Make one child sum per centre by masking each term by the indicator of its assignment there. Compare the parent squared norm with the sum of the child squared norms. For a pair of terms $`v_{i,a},v_{h,c}`$, the discrepancy omits their product precisely where the assignments differ. Average over the group of current shifts. The discrepancy vanishes unless

```math
                       f_i+h_a=f_h+h_c .
 \qquad (6)
```

Indeed at unequal labels a shift negates the product while fixing the predicate, and the labels themselves are invariant. This argument works even with dependent shifts.

On (6) the two terms would agree on acceptance for every centre. Thus if their assignments differ, the earlier chosen centre $p$ is outside the other list and would accept that other term. Suppose the latter has base $h$. Then $`\rho(h,p)\gt C s_p`$, and by (3) the absolute signed mean of its acceptance event at $p$ is bounded by

```math
                      J 2^{s_p} b_0^{C s_p}\le J 2^{-s_p}.
 \qquad (7)
```

Use the union of the two lists to bound the discrepancy. For $`d(i,h)\lt R`$ apply (2) to the omitted event including (6). Its signed mean is at most the sum of (7) over both lists plus exponentially small error. This union bound is legitimate for the signed law here. Allocate the event to the first index witnessing the discrepancy, and use positivity on the difference from the corresponding acceptance indicator. All these events involve $`O(tB^2)`$ affine bits. For $`d(i,h)\ge R`$ expand the omitted event into linear twists and use the original distant estimate. In either case the absolute error per pair is at most

```math
                 2B^2 J\,2^{-B^{8j-4}}+e^{-\Omega(n)}.
 \qquad (8)
```

Now expand each child indicator in Walsh characters of its at most $`tB^2`$ affine bits. This increases the absolute mass and count by at most $`K2^{tB^2}`$, even summing over all children. Every resulting term has its original quadratic and an affine change, as required at the next level. The argument does not need commuting tests between colours.

## Costs and termination

Through colour $`j-1`$ the logarithms of the total term count and of the upper bound on total absolute mass, across the tree, are at most

```math
    O\left(j\log K+\sum_{u=1}^{j-1} B^{8u+2}\right)
                         =O(B^{8j-6}).
```

Here $`r=o(\sqrt{\log n})`$ gives $`r=o(\log B)`$ and $`B\to\infty`$. This bound pays for $J$ and twice the coefficient mass exponent in (8), still leaving total error $`e^{-\Omega(B^4)}`$ after all levels. The final exponent $`O(B^{8r+2})`$ is $`o(n)`$, even for one colour. Thus all uses of the original local and far estimates have the required slack. In particular this accounts for the coefficient expansion **before** it is used at the next level.

Two base indices in one terminal sum must have belonged to the same enlarged ball at every step. Consequently for every $j$ their distance $`\rho_j`$ is at most $`2C B^{8j-3}\lt t_j`$. By (4) they are at raw distance less than $R$. All terms in the terminal sum therefore lie in one raw ball, including their affine shifts. Apply local positivity. Undo the comparisons and the exceptional outer choices. The diagonal cost $`O(1/K)`$ dominates the remaining losses. Normalize the good-event weight as in the original proof, at cost at most two. Applying the inherited estimates to the violations, residual and proposed score proves (1).

The colour assumption is only a means to get (4) with a simple action on the terms. The argument also works with other lists of coin directions, provided after removing a common quadratic the polar of **every** remaining phase vanishes on pairs of directions in each individual list, and (4) holds for the indicated list lengths. A direction may be a sum of coin coordinates. Pairwise vanishing is what keeps the affine labels invariant under the shifts. An unrestricted dense dictionary need not admit such directions.

## Checks and limits

[Lean 4.19](../lean/BallsOfAffineAddressLabels.lean) at `e8e1bac10` checks the pivot-weight sum for (3), the disjoint-volume estimate following (5), and the two-radius inequality used at termination. Trust zero reported standard axioms only. The analytical transfer is separate.

[The three-colour calculation](../experiments/assigning_unequal_label_balls_across_the_planted_colours.py) at the same revision uses the first nine new private coins of [the 41-name control](a-local-commuting-test-for-the-planted-address.md#checks-on-a-reduced-genuine-print) and the honest marginal on two latent bits under its signed law. The same old clauses, five real measurements and signed pair were checked at `9e251eeeb`. The new calculation is on the other branch conditional on each proposal. There are 16 phases using a complete three-partite graph. The two latent variables share a colour with the first two coins. Each of the three small tests uses its coordinate shifts and a two-scale cover. The numerical sizes are for checking the assignment, without the large separation in (8).

The partial Walsh transforms, projection onto first matches and recovery by summing children use integer arithmetic with the displayed transform denominators. Widths two, three and four produced ten, twenty and twenty-four nonzero children respectively. Omitting earlier offsets from $`D_p`$ missed twenty of fifty components at the second stage and thirty-seven of seventy-five at the third. The summed energy moved from $`123/8`$ to $`255/16`$, then to $`257/16`$ and stayed there. This tests the loss and rules out exact preservation in general. The signed archive reproduced the calculation.

There is still no proof that a successful planted test supplies an identity of this type with small coefficients. A search that verifies the two actual assignments can bypass these comparisons entirely. The class question remains open.
