# Hidden coordinates for the first public choice at any margin

A fixed linear feasibility test can charge **the wrong output requirement**. On one cube of public clause activations the following two costs differ even with completely unbounded real precision. Each test has to work for every activation in the cube, with no supplied site values.

Take $`t\ge2`$, $`n=7t-4`$ public Boolean names, $`R=t^3`$, and $`2R+2`$ independently changing clause owners. Fix the first queried bit and one trial value. Call its branch the target. With $h$ hidden real variables, put $`g=h+1`$. For each requirement below let $p$ be the least number of linear inequalities.

| Required decision on the cube | Exponent $d$ |
| --- | --- |
| Is the target feasible, allowing arbitrary signs? | $`R-1`$ |
| Must return a viable trial when exactly one works, acceptance upward closed in permissions | $`R-1`$ |
| Same forced choice, allowing arbitrary signs | $t$ |

For $`1\le g\le d`$ the bounds are

```math
 \sum_{i=1}^g\binom{p}{i}\ \ge\ 2^d,
 \qquad
 \frac{g}{\mathrm e}\,2^{d/g}\ \le\ p\ \le\ g\,2^{\lceil d/g\rceil}.
```

In particular **the zero-hidden cost is exactly** $`2^d`$. For a polynomial inequality budget the least number of hidden variables has order $`n^3/\log n`$ in the first two rows and $`n/\log n`$ in the third. Any extra unused dimensions may be discarded. This complements the [tiny-shift result](tiny-shifts-on-the-planted-public-activation-rows.md), which bounds size independently of dimension under a quantitative margin condition. Here the margin may be arbitrarily small, and the upper bounds apply to this cube.

## What the test receives

Let $y$ be the binary vector of permissions. A clause is active when its permission is zero. Fix $y$ to the supplied input. The test accepts if some $`w\in\mathbb R^h`$ satisfies

```math
 A w\le b+B y,\qquad C w=f+E y .
```

Equations are free. All coefficients are fixed in advance. The projected acceptance set is convex, including at fractional inputs. In the monotone case upward closure **on binary inputs** suffices. Nonnegative $B$ with $E=0$ is one sufficient condition. Acceptance means choose the target, rejection means choose the sibling. The forced requirement leaves both-feasible and neither-feasible inputs free.

The [ordered fixed-matrix receiver](reading-one-forced-bit-through-private-demand-blocks.md) uses exactly one ternary offset per owner. Each entry takes one of two public values and hence is affine in that owner's permission. The other prime is constant. The trial pins the first name, with empty history. This gives the same lower bounds on affine tests reading those offsets. The tests never receive the projected Boolean assignments.

A [common body with activated zero faces](decision-faces-for-the-public-clause-activations.md) gives the second model when every freely chosen body coordinate is counted as hidden. Impose the fixed activations first. For each varying face with nonnegative slack $`\ell_i(w)`$ add $`\ell_i(w)\le M y_i`$. A finite $M$ suffices by choosing one point on each nonempty intersection, of which there are finitely many. This costs at most $`2R+2`$ extra inequalities and gives the same decisions. One may count just the dimension after parameterizing the affine hull. In particular a variable permission vector $u$ that is only constrained by $`0\le u\le y`$ counts as hidden. The table counts $y$ for free **only because it is fixed**. It gives no lower bound for the remaining coordinates after making a freely chosen $u$ free of charge.

## Two sibling controls on the same support

Use literal $z$ false at the target value of the first name, a second bit $r$, and four disjoint lists $`A,D,B,C`$ of length $t$. Uppercase letters here denote lists, independent of the coefficient notation above. Lowercase subscripts identify members. Give each of $`A,B,C`$ one clause consisting of $z$ and its entire list. Split a long clause by taking two literals with a fresh positive bit and putting the negative bit at the front of the remainder. This preserves existence for every fixed old word, uses $`t-2`$ fresh bits per list and makes every clause proper ternary.

Include the following fixed clauses for all relevant indices. Both signs on $r$ in the last pair are required for each $v$.

```math
 \begin{aligned}
 &(z\lor\neg a_i\lor d_i),\quad (z\lor a_i\lor\neg d_i),\\[0pt]
 &(\neg r\lor a_i\lor d_i),\quad (\neg r\lor\neg a_i\lor\neg d_i),\\[0pt]
 &(\neg z\lor v\lor r),\quad (\neg z\lor v\lor\neg r)
     \qquad (v\in B\cup C).
 \end{aligned}
```

For every cell $`l=(i,j,k)`$ the independent owner pair is

```math
  (\neg a_i\lor\neg b_j\lor\neg c_k),
   \qquad (\neg d_i\lor\neg b_j\lor\neg c_k).
```

The last two **activation** bits $e$ and $s$ enable, respectively,

```math
 (\neg z\lor\neg b_1\lor\neg c_1),\qquad
 (\neg z\lor r\lor\neg b_1).
```

These are all distinct signed clauses. The cell permissions are $`y_{l0},y_{l1}`$. On the target, $A$ and $D$ agree, and each of the three lists must have a true element. Choosing one true entry from each gives a cell where **both permissions are one**. Conversely just such a cell supplies the singleton choices with $r=0$. Neither extra activation matters.

On the sibling, all of $B$ and $C$ must be true. When $e=1$ this is impossible. When $e=s=0$ take $r=0$ and both first lists all zero. When $e=0$ and $s=1$ we have $r=1$, so exactly one of $`a_i,d_i`$ holds for each $i$. Write $`U_{iu}`$ for the number of active cell clauses of variant $u$ with first index $i$. The sibling exists precisely when each such bank has a completely inactive variant. These claims give words as well as nonexistence tests.

The three-list step uses the partition behind [Choongbum Lee, Claim 3](https://arxiv.org/pdf/0811.0427v1#page=3). The exact disjoint-pair threshold without hidden variables is known from simple games, for example [Kurz, Molinero, Olsen and Serna, Example 1](https://arxiv.org/pdf/1602.04328v1#page=3). Those steps alone leave the sibling behavior unspecified. We use the two further activations to compare the three requirements on the same received coordinates.

## Why projected tests need that many cuts

Use the midpoint form of the hiding-set argument of [Kaibel and Weltge, Proposition 7](https://arxiv.org/pdf/1311.3255v2#page=9). Its application here is to ordinary **real** feasibility, with auxiliary variables eliminated first. We only need the following binary inputs.

1. Set $e=s=0$. Activate exactly one variant per cell, keeping the strings of even parity on the variant choices. All $`2^{R-1}`$ masks require rejection. For any two such masks choose two differing cells. In the first, transfer the unique activation of the first mask to the second. In the second, transfer the unique activation of the second mask to the first. Each new mask now has a blank pair and a doubly active pair. The two permission vectors have exactly the same coordinatewise sum as the original two. Each new target is feasible. In the monotone forced model, first set $e=1$ on either new mask, which forces the target. Releasing $e$ preserves acceptance by monotonicity. This is where the output condition matters.
2. For unrestricted forced choice set $e=0$ and $s=1$. Keep all $`2^t`$ masks that activate one variant throughout each bank, independently by bank. All require rejection. Two masks differ throughout at least one bank, so exchange two of its cells as above. Each new target is feasible, and its double activation destroys the sibling. Both new masks force acceptance. No unpromised answer was used.

Thus every pair of the $`2^d`$ rejected points has feasible midpoint. Project the affine equations alone. All rejected points lie in this projected affine space, since for any three distinct such points the first is the sum of its two pairwise midpoints minus the midpoint of the other two. We have at least four points. On that affine space write the solutions of the equations as $`w=w_0(y)+T v`$, with an affine particular solution and $`k\le h`$ free directions. This follows by taking a linear right inverse on the image of $C$.

Let $`A'=AT`$ and denote the new affine right side by $`b'(y)`$. By Farkas's lemma infeasibility requires a negative value of $`\lambda^\top b'(y)`$ for a vertex of

```math
 \left\{ \lambda\ge0:\ \lambda^\top A'=0,\quad
           \sum_j\lambda_j=1 \right\}.
```

The certificate can be normalized since it is nonzero. Minimization occurs at a vertex by compactness. Each vertex uses at most $`k+1`$ rows. In fact the corresponding augmented row vectors $`(A'_j,1)`$ must be independent or a small perturbation in both directions preserves feasibility. This also gives at most one vertex per support. No vertex can separate two of the rejected points because the affine slack must be nonnegative at their midpoint. Counting supports proves the binomial bound, including cases with arbitrarily many equations.

When $`g\le d`$ the count forces $`p\ge d`$. Applying the binomial theorem with parameter $`g/p`$ bounds the sum by $`(\mathrm e p/g)^g`$. For polynomial $p$ this implies the stated logarithmic lower denominator. The proof has not charged a bit length or required an exposed gap.

## Matching groups

For exact target feasibility, leave the last cell out and require

```math
 2\sum_{l=1}^{R-1}\min(y_{l0},y_{l1})+y_{R0}+y_{R1}\ge 2 .
```

This works on all binary permissions, monotonically. For signed forced choice accept exactly when the sibling is infeasible. The single test is

```math
 (R+2)e+(R+1)s+\sum_{i=1}^t \min(U_{i0},U_{i1})\ge R+2 .
```

The sum is at most $R$. Thus $e$ suffices by itself, and in its absence $s$ and a mixed bank are both necessary and sufficient. Both controls here are affine complements of their permissions.

In either case partition the $d$ minima into $g$ nearly equal groups. Each group sum is the minimum over all affine sums choosing one variant per term. For each of the first $`g-1`$ groups bound a fresh real variable above by every such sum. In the threshold replace these groups by their variables and write one inequality per choice in the last group. Maximizing each variable up to its group minimum is feasible and helps every threshold. This proves both directions and the upper bound with small integer coefficients. Choosing group sizes of order $`\log n`$ gives explicit uniform polynomial descriptions at the claimed hidden cost. With $g=1$ this meets the binomial lower bound exactly.

On the unrestricted first-query alphabet a signed forced-only test with zero hidden variables always has an upper bound of $`2^{n-1}`$ inequalities. For each assignment of the sibling require an activation among the clauses it violates. This budget already rules out carrying the cubic exponent to that model. Conversely the cube lower bounds restrict every full-alphabet test of the indicated form. The matching polynomial upper bounds above are specific to the cube.

## Checks and scope

The [constructor](../experiments/two_controls_on_a_dense_permission_cube.py) and [checker](../experiments/check_hidden_variables_on_public_permission_trials.py) use independent truth bitsets on all $`2^{10}`$ assignments. For each trial sign all $`2^{18}`$ activation masks give 19,679 neither, 6,565 sibling alone, 175,968 target alone and 59,932 both. All 8,128 dense and six bank exchanges preserve the exact owner sum. Every activation also passed the grouped linear tests with 128, 24 and 14 inequalities at zero, one and six hidden variables for exact feasibility, and four inequalities at zero and one for signed choice.

Each sign checked all 18 individual changes of the public offsets, 16 joint activations at both pins and 83 projections on the two ordered matrices. A separate three-entry list control checks 54 singleton witnesses across the two signs, then kills each by either of its own clauses. These checks use the systematic public pair. The larger deterministic support construction is granted through its established equivalence.

[Lean](../lean/HidingTwoDifferentForcedTrials.lean) checks the equation and distinct-cut step given the midpoint inequalities and the finite injection bound. It leaves Farkas elimination, construction of the activation family and the grouping argument to the proof above. The signed archive passed the following commands, with the adjacent Mathlib checkout pinned by the project.

```sh
python3 -B experiments/check_hidden_variables_on_public_permission_trials.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/HidingTwoDifferentForcedTrials.lean)
```

Both Boolean decisions on the cube take linear time in its owner count. Supplying a separate bit for the conjunction of the two permissions at each cell would even turn the exact threshold into one affine row. This points to the missing restriction on nonlinear input processing. Nothing here obstructs unrestricted computation or establishes a class implication.
