# Which affine folds survive dependent flag conditions?

December 14, 2026. Independent check of the [public retraction argument](choosing-affine-retractions-from-mixed-public-equations.md) at `78f1956a2`. I grant its arbitrary-set exchange law, [three Lean steps](../lean/ChoosingAffineRetractions.lean) at `262dd1eea`, public direction finder at `97a65952e`, and the positive input and clock assumptions there. Here I determine **every** legal move on the flag example directly, including the tests and directions which the public list omits. Then I check the signed clauses after deliberately reversing the public choices.

## Complete list in the original coordinates

Work over the binary field. Let $Q$ be a quadratic on $s$ old bits $x$ with nonsingular polar $B$ and $`s\ge6`$. Let $`\ell_j=L_j+c_j`$ be distinct nonconstant affine forms, with $`L_j`$ linear. A word has additional flags $`y_j`$ and must satisfy

```math
 Q(x)=1,\qquad y_j\ell_j(x)=0,\qquad y_j y_k=0\quad (jk\in E).
```

Here $E$ is any simple graph. Remove edges joining complementary conditions since these pairs can never activate together. Use the reduced graph throughout. This is a geometric question even when the chart or these tests cannot be recovered publicly.

A fold adds $`h(x,y)(u,w)`$ with $h$ affine, $`h'(u,w)=1`$ for its linear part, and must preserve the word set. Choose one flag $j$. All the choices below combine independently.

* Set $`w=e_j`$. Use $`h=y_j`$ or, only at an isolated flag, $`h=y_j+1+\ell_j`$.
* Use $u=0$ or the unique polar dual $`B(u,\cdot)=L_j`$. The latter is allowed precisely when

```math
 Q(u)+Q(0)=c_j,\qquad L_k(u)=0\quad(k\ne j,\ jk\notin E).
```

In particular the full derivative $`D_u(x)=Q(x+u)+Q(x)`$ for the nonzero alternative must equal $`\ell_j(x)`$, with its constant intact. There are between one and four moves per surviving flag. Each child, after dropping that flag, is exactly the corresponding induced system. A known chart suffices to count these moves by linear algebra and comparisons of the forms.

### Necessity

Imposing two independent affine conditions on $x$ costs at most four in polar rank, by restriction of both matrix indices to the direction subspace. Thus $Q$ is nonconstant on each such flat. Every independent pair of forms realizes all four joint values on $Q=1$. In particular an affine function vanishing on that quadric with one additional nonconstant affine condition zero is either zero or that condition.

Write $`h=h_0(x)+\sum_k b_k y_k`$. On the all-clear words $`h_0 D_u=0`$. If $`u\ne0`$, the derivative is nonconstant, so $`h_0=0`$ or $`1+D_u`$. In either case $`h_0'(u)=0`$ by alternation. The same conclusion holds for $u=0$. Transversality therefore gives some $j$ with $`b_j=w_j=1`$.

Whenever $`Q=1`$ and $`\ell_j=0`$, compare the all-clear word with the singleton at $j$. Exactly one moves, so $`D_u=0`$ there. For nonzero $u$ this forces $`D_u=\ell_j`$. In all cases $`L_j(u)=0`$. At $`\ell_j=1`$ the all-clear word cannot move because the move turns on $j$. Thus $`h_0=0`$ or $`1+\ell_j`$, including when $u=0$.

For each $`k\ne j`$, realize $`\ell_j=1,\ell_k=0`$, possible even for complements. The singleton at $k$ cannot move for the same reason, so $`b_k=0`$. If $`w_k=1`$, our comparison of the two words at $`\ell_j=0`$ would force $`\ell_k(x+u)=0`$ throughout that slice. For independent forms it takes both values there. For complements it is always one. Hence $`w=e_j`$.

If $`h_0=1+\ell_j`$ and $`jk\in E`$, at a common zero the singleton at $k$ would turn on $j$ in violation of that edge. Hence the second test needs an isolated flag. Finally for a nonneighbor $k$ with independent condition, at a common zero compare the singleton at $k$ with the pair $`\{j,k\}`$. One moves with $k$ still on, forcing $`L_k(u)=0`$. Complementary conditions already have this property.

### Sufficiency and rank boundary

Every moved point has $`\ell_j=0`$, so $Q$ and $`\ell_j`$ are unchanged. The first test clears $j$ and any other active flags must be nonneighbors. The second can also set $j$ but requires it to be isolated. All remaining active conditions are preserved. The transverse coefficient is one. The child has $`y_j=0`$ or $`y_j=1+\ell_j`$ respectively, so either graph deletion has an affine inverse on the child. This argument iterates to the old quadric, which admits no further move by necessity with no flags.

At rank four take $`Q=x_0x_1+x_2x_3`$, $`\ell_0=x_0`$, $`\ell_1=x_1+1`$, no edges. Of the 13 words, those with $`x_3=0`$ have $`x_0=x_1=1`$. Thus flipping just $`y_1`$ under $`h=1+y_1+x_3`$ is legal, although absent from the list. This is why the two-condition rank margin matters.

## Truth tables before any public choices

The [independent comparison](../experiments/check_all_affine_moves_against_the_public_directions.py) at `99c82ca05` calculates the point set $Y$ by literal evaluation. For each nonzero direction $v$, it computes all affine tests vanishing at the points $`z\in Y`$ where $`z+v\notin Y`$. It then requires transversality. These nullspaces use no information from the public finder. At rank six the list above agreed in all 128 tests varying the signs, graph and dependence of three forms, plus 16 with a complementary pair.

For the mixed control use the sum of four disjoint pair products, three forms $`x_0,x_1,x_0+x_1`$, and seed 37 from the signed tests. At every node take **all** legal steps, check the returned slice against the image pointwise and drop the predicted flag in the original coordinates. The implemented list consists of successful directions with their actual returned test. Each node here is counted once per path.

| Flag edges | Words | First moves | Public first moves | All arcs | Public arcs | Terminal paths |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| None | 408 | 6 | 3 | 110 | 47 | 80 |
| First two flags joined | 352 | 4 | 3 | 76 | 39 | 56 |
| Triangle | 296 | 5 | 4 | 69 | 42 | 48 |

In the triangle the mixed pair $`(v,h)=(479,53)`$ is legal but absent from the offered list. Directions use the low eleven bits and tests have one further constant bit. Four ordered pairs of distinct directions with their tests have both cross coefficients one at this root. At every nonterminal child, including those reached via missing proposals, some public step succeeded. All 184 paths led to the same 120-word old set in the recovered chart.

## Lifting the actual signed inputs

The [reverse-order test](../experiments/verify_dependent_product_words_after_reversing_fold_choices.py) at `7337a0405` uses the two signed dependent inputs of `0e99c1bcd` with eight old bits and twelve flags. The actual reader runs with the candidate stream reversed. A second descent takes the last certified direction at each stage and keeps the inverse charts. The numbers of available choices were $`12,11,10,9,8,8,6,5,5,4,2,1`$ on both signs. Every one of the 120 terminal words lifted through the stack to a satisfying assignment of all 5,701 signed clauses on 1,480 names. The reversed reader returned a member of this list on both signs. Adding the rows $`1+Q+x_i=0`$ for all old bits forces them to zero, contradicting $Q=1$. Both 8,709-clause prints returned `empty` at dimension 20.

The source name 931 was one in 64 and 56 lifts respectively, and zero in both reader returns. For each print take that return and another word with the opposite value. For each word try **both** externally prescribed bits of the [paired print](../experiments/compressed_public_address_on_a_verified_sat_assignment.py). These bits are independent of the value at 931. The test rebuilds each chosen literal and each split-clause record directly. At field size $`2^{38}`$ it sums the implicit periodic prefix coefficients geometrically and the suffix coefficients one at a time at field element 2. With 19 front arguments $`(0,1)`$, final argument 2, zero slopes and hash zero, the guard coefficient at zero makes every front bit one. In all eight calls the independent binary dot products on a nonzero rotation orbit agreed with the lead and stitch rows.

These probes do not enumerate the full paired layout. On the separate shortened control with 3,144,952 rows, the test XORs the three numbered positions on both proposed words, then requires both field checks to return `verified`. The weight pairs were $`(270336,306240)`$ and $`(270336,306242)`$, with the prescribed opposite bits recovered. This is a check of the two shortened settings. It supplies no reduction of an arbitrary input to that print.

Both scripts ran again from signed archives. The second requires NumPy and NetworkX. The exhaustive geometric checks are finite comparisons. The positive public algorithm keeps its original assumptions. This result neither recognizes every hidden flag chart nor decides unrestricted satisfiability.
