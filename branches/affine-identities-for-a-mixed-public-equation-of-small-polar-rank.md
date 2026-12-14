# Affine identities for a mixed public equation of small polar rank

**The lower terms can separate a hidden binary base even when the exceptional coset contains an equation of polar rank two.** Two polynomial-time tests use linear dependencies among affine multiples of the full Boolean polynomials. The first works if the rejected base assignments span affinely. The second allows one missing dimension.

On a growing comparison, all single-row omissions restore the full obstruction, and no linear functional vanishing on the combinations of polar rank at most two can recover the base. On the signed controls the first test recovered a word through 13,575 clauses. Two more controls with 2,035 and 2,039 clauses required the second test. These are sufficient conditions for the first verified pair on the public construction in family 947. There is no guarantee on arbitrary SAT.

## Input and procedure

Start from the [signed gate parser](one-public-selector-before-completing-the-multiplication-table.md#signed-acquisition-and-the-address-tests) and grant the [filter on a recovered binary base](one-more-quadratic-on-the-hidden-binary-public-input.md). It solves any fixed number of extra equations once the base is separated, without knowing the original input coordinates. The [polar minor test](separating-mixed-quadratic-conditions-on-public-binary-clauses.md) already supplies this division on other inputs. Grant also its separate test for a purely affine extra. Here all the displayed quadratic terms can be independent.

Write $`F(v)=\sum_{i=1}^m v_i F_i`$ for a combination of the recovered Boolean quadratics on $n$ bits. Suppose the output span is a binary base $T$ and one independent direction $q$. The base is spanned by forbidden-corner indicators in an unknown common affine chart. The desired functional $b$ on the coefficient space is defined by $`F(v)\in T+b(v)q`$. Let $X$ denote the solutions of the base, $R$ those in $X$ with $q=1$ and $Y$ those with $q=0$. None of $T,q,b,X,R,Y$ is given. Every point $x$ of $R$ satisfies $F(v)(x)=b(v)$ for every $v$.

Compute the full space $K$ of linear syzygies with affine multipliers. These are tuples $s$ of $n+1$ coefficient vectors satisfying

```math
 F(s_0)+\sum_{j=1}^n x_j F(s_j)=0
```

as a polynomial modulo the Boolean squares. Use elimination on $m(n+1)$ columns and at most $`\sum_{j=0}^3\binom nj`$ rows. For any trial functional $u$ let

```math
 A_u(s)=u(s_0)+\sum_{j=1}^n x_j u(s_j).
```

This is a linear map from $K$ to affine polynomials. In particular every member of the image of $`A_b`$ vanishes on $R$. Its rank is at most the affine codimension of $R$ when $R$ is nonempty.

**Full affine span.** Form $W$, the span of all the coefficient vectors $`s_j`$ of a basis of $K$. Equivalently the annihilator of $W$ consists of the $u$ with $`A_u=0`$. When $R$ spans, $W$ lies in the kernel of $b$. Conversely, for any coefficient vector $g$ giving a nonconstant corner $F(g)=LM$, the relation $(1+L)F(g)=0$ puts $g$ in $W$. At least one multiplier coefficient is one. The same argument works for unary rows. Dependencies enter via multiplier one. These vectors span the kernel of $b$, so $W$ is exactly the hyperplane sought.

The [coefficient implementation](../experiments/recovering_a_binary_base_by_contracting_affine_identities.py) takes an echelon basis of $W$ and complements it by the nonpivots. This works also for a fixed number of extra directions if their only affine combination vanishing on $X$ is the one with all multipliers zero. Indeed the outside coefficients of each identity are such a combination. It suffices that affinely spanning sets occur on fibers of independent residual values. This last condition need not hold on the two-filter test below.

**One missing dimension.** Require that the base be spanned by genuine binary products, with independent linear parts of the two factors of each product. Form the matrix of $`A_u`$ on a basis of $K$. Its entries are linear in the unknown bits of $u$. Multilinearize all two-by-two minors in those bits. Eliminate quadratic monomials first and take the linear rows. If $R$ has affine codimension at most one, every such row vanishes at $b$.

For each lifted generator $g$ above, the identities with multipliers $1+L$ and $1+M$ give columns $u(g)(1+L)$ and $u(g)(1+M)$. Some two coordinates see their determinant as $u(g)^2=u(g)$. A minor on any pair of identities is a linear combination of the minors on the computed basis by bilinearity. Thus the linear consequences include $u(g)$ for every base generator. For a dependency, use the two multipliers one and $`x_1`$ with the same argument. Therefore the linear system has just one nonzero candidate, $b$. With fewer than two variables the original problem is constant size on primary assignments.

This [second procedure](../experiments/two_by_two_minors_of_the_affine_identity_map.py) uses at most $`\binom{n+1}{2}\binom{m(n+1)}2`$ minors on at most $`m+\binom m2`$ columns after multilinearization. These are minors of the identity map on multipliers. The [cubic polar comparison](../experiments/separating_a_public_filter_by_cubic_pfaffian_consequences.py) uses different minors, on the polar of a candidate equation.

**Exact rank under an additional hypothesis.** Suppose $T$ already contains all low identities on $X$ through degree two and no nonzero affine row. Then the image of $`A_b`$ is precisely the affine polynomials vanishing on $R$. For such a polynomial $p$, the product $p q$ vanishes on $X$. By the [degree-bounded vanishing argument](one-more-quadratic-on-the-hidden-binary-public-input.md#decide-nonvanishing-without-the-chart) at degree three it is a sum of affine multiples of members of $T$. Here the absence of affine rows matters for the multiplier degree. Lifting the equality gives an identity with $`A_b(s)=p`$. Thus if $R$ misses two or more dimensions the true functional no longer has rank at most one. Every other nonzero functional also has rank at least two under the binary-product hypothesis, by the two indicated columns for a generator or dependency outside its kernel.

[CoefficientsOfAffineIdentities](../lean/CoefficientsOfAffineIdentities.lean) verifies the two inclusions and equality for the first test, and necessity given the lifting hypothesis. In `generators` the annihilating multiplier is supplied. In `rejected` the hypothesis is precisely that affine functions are determined by the points evaluating to $b$. The computation of the identity space, the polynomial lifting proof and the second test are separate. At Lean 4.19 with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, `lake env lean --trust=0 -DwarningAsError=true` on that file checks `generators`, `rejected`, `recovered` and `necessary` using `propext`, `Classical.choice` and `Quot.sound`.

On any candidate division, apply the earlier filtered reader to the actual rows. Verify the primary result, expand it and test every original clause. The algorithms have polynomial clocks including failed tests, with a fixed cap on residual count. No tested rejection outside the promise is an unconditional NO.

## A family defeating every indexed omission

Use $k$ even, $`k\ge4`$. Take shores $U,V$ of $k$ variables each. Use $a,b,c$ for the first three on the left and $d,e,f$ on the right. Let $T$ consist of all cross products. The legal words are the two cubes meeting at the origin. Take

```math
 q=1+ab+c+de+f.
```

The rejected points on each shore are the graph of $c=ab$ or $f=de$, with the other variables of that shore free. Each graph affinely spans its cube, since the quadratic product is not an affine function. The first test therefore recovers $T$. The $2^k$ survivors have one active shore and the third bit there equal to one plus its pair product.

Adding $ae+bd$ to the polar part gives $(a+d)(b+e)$. Thus even the set of all combinations of polar rank at most two spans the whole output space. No linear test vanishing on all of them can identify the hyperplane. This remains true for consequences of arbitrarily high degree of the polar rank conditions.

### Mix the output equations

Write $`P_{ij}=x_i y_j`$ for the cross products with indices starting at zero. Let $`D_{ij}=P_{ij}`$ on the diagonal, and $`D_{ij}=P_{ij}+P_{00}`$ elsewhere. Output every $`q+D_{ij}`$ and the one further row $`q+\sum D_{ij}`$. This is invertible because $k^2$ is even. Every displayed polar has rank at least four. In fact a rank-two completion would need a cross matrix supported on the first two coordinates on both sides with invertible two-by-two restriction. Neither a single entry, a pair consisting of the origin and one off-diagonal entry, nor the all-ones matrix can have that property.

Deleting any row leaves a space meeting $T$ in the kernel of a matrix functional of rank at least two on the cross coefficients. To see this, express a base element as $`\sum H_{ij}P_{ij}`$. Its coefficients on the displayed rows are

```math
 v_*=\mathop{\mathrm{tr}}\nolimits H,\qquad
 v_{ij}=H_{ij}+\mathop{\mathrm{tr}}\nolimits H\quad((i,j)\ne(0,0)),\qquad
 v_{00}=\sum_{(i,j)\ne(0,0)}H_{ij}.
```

Indeed its coefficients on the $D$ basis outside the origin are unchanged, and at the origin one adds all off-diagonal coefficients. Their total is the trace. The trace has rank $k$ as a pairing on the shores, a one-entry change has rank at least $k-1$, and all ones except the origin has rank two.

For any such deletion functional choose left forms $`l_1,l_2`$ and right forms $`r_1,r_2`$ pairing to the identity matrix of size two. The retained span contains $`l_1r_1+l_2r_2`$ and $`l_1r_2`$. Degree-three closure recovers

```math
 l_1(l_1r_1+l_2r_2)+l_2(l_1r_2)=l_1r_1.
```

This fills the missing base direction. A remaining displayed row then restores $q$. Every omission therefore gives the same low closure as the whole input.

### Why the earlier class search declines

Use linear coordinates $t=a+b+c$ and $s=d+e+f$ in place of the two third bits. At each stage below either of $t,s$ may already be set to zero. In addition to all cross terms the saturated rows are generated by

```math
 ta,\ tb,\ sd,\ se,\qquad 1+a+b+t+ab+d+e+s+de,
```

omitting terms involving a removed coordinate. Multiplying the last equation by $a$ and reducing cross terms gives $ta$, and likewise for the other three. These are all low identities. On an active left shore the triples $(a,b,t)$ are $100,010,110,001$, or the first three when $t$ has been removed. They span affinely, so terms involving arbitrary tail variables add no identities. On this shore the low identities are generated by $ta,tb,1+a+b+t+ab$ or just $1+a+b+ab$ after removal, by dimension on the three or four points. The right side is the same. The constant terms must agree across shores, leaving exactly the displayed common equation. In particular no affine pin has appeared.

For the [polar preserver](finding-binary-clauses-in-a-mixed-public-quadratic-system.md#read-one-class-of-variables) split each shore into its optional one-dimensional block $t$ or $s$, its two-dimensional pair block, and its nonempty remaining tail. The preserver is block diagonal between shores. Indeed, for fixed opposite input $v$ its image component $w$ on this shore must have $`u\wedge w`$ in the exterior square of the first two blocks for every $u$ here, by differentiating the cross terms. Two distinct vectors outside those blocks force $w=0$.

Within either shore the maps are upper block triangular in the stated order, with equal traces on the two pair blocks. For detail, differentiating $ab+de$ modulo lower terms forces the two pair vectors to stay in their first two blocks, by the coefficients involving the tail. Their pair coefficients are the two traces. Differentiating $ta,tb$ forces the $t$ line to stay in itself, since neither a tail term nor a lone $ab$ is allowed. The same holds for $s$. These restrictions suffice by direct substitution.

The radical of the trace pairing consists of all strict upper blocks and one more direction, the simultaneous identity on both pair blocks. On the pair diagonals this follows because their equal-trace hyperplane has orthogonal complement spanned by this direction, which is itself in the hyperplane in characteristic two. The common kernel is therefore exactly the remaining $t,s$ lines together. The two lines, when present, are distinguished by their independent diagonal scalars. The earlier reader chooses one singleton and tries zero first. It is feasible, including the omitted equation, so the filtered version keeps that branch too. After both lines vanish the common kernel is zero and the old readers decline.

This last comparison uses a linear input disguise or an affine one whose translation leaves $t=s=0$ at the displayed origin. A different translation or deliberately trying a second value after a later failure can bypass it. The new separating calculation itself is affine invariant. The comparison also permits a growing signed encoding. For example the involution adding the sum of all bits to each bit preserves zero. Each displayed row then has at least four quadratic terms. For a short row, the polar changes by the wedge of the all-ones vector with its degree parity vector. That vector has even weight from two through six, so the change has at least $2(2k-2)$ entries on unordered pairs before cancellation against at most four original terms. For the long row, within-shore pairs alone give at least $4(k-2)$ changed entries. Thus one may use the signed gate encoder with one private parity chain per row, permute names and choose signs preserving the indicated origin. Eliminating the private wires restores the individual equations up to order.

## One and two extra bits

Adjoin $h$ otherwise independent bits $`z_i`$. Each, when one, forces $a=b=0,c=1$, the fourth variable of the first shore zero and all of the second shore zero. Use exactly those binary rows. Mix the enlarged base as before by adding $q$ to each row and to their sum. The number of added rows is $h(k+4)$, even. The rejected points have all $`z_i`$ zero and their affine hull is exactly that slice. There are

```math
 2^k+(2^h-1)2^{k-4}
```

accepted points. With at least one added bit active the second term counts the choices of the remaining first-shore variables.

For each $i$, $`z_i q`$ is a linear combination of affine multiples of the displayed base constraints. The constant cancels against $`z_i c`$ by the implication to $c$. The pair products are killed by the forced zeros. Thus the image of $`A_b`$ contains all $h$ independent forms $`z_i`$ and has rank exactly $h$. Simple contraction now loses the hyperplane. The two-minor procedure has the guarantee at $h=1$, and there is no nonzero rank-one-or-less candidate at $h=2$. The separate fixed-rank transfer proposes compressing the affine output by polynomial evaluation over a larger binary field. A projection avoiding collisions between a rank-$`h`$ image and the outside annihilators of the binary generators exists by the root bound. At fixed $h$ only polynomially many projected images need to be tried. This is a route to the two-bit case. The separate implementation check was pending at this handback.

The [checks of the one-dimension test](../experiments/testing_two_minors_on_mixed_public_equations.py) give the following results. The class and indexed readers and the first contraction all decline on these instances. For this enlarged family those particular refusals were checked at the displayed sizes.

| Shore size | Added bits | Base words | Surviving words | Rank-one test |
| ---: | ---: | ---: | ---: | --- |
| 4 | 1 | 32 | 17 | mask 33554431, word 4 |
| 6 | 1 | 131 | 68 | mask 140737488355327, word 4 |
| 4 | 2 | 34 | 19 | no mask |

On the first row two signed, independently mixed controls of lengths 2,035 and 2,039 gave the same mask and both expanded words passed. Their original order-20 probes used 1,953,704,997 and 1,953,705,063 labels. The last row is the challenge for the fixed higher rank comparison.

## Comparisons and original checks

In the [main controls](../experiments/testing_affine_identities_when_the_mixed_polar_has_rank_two.py), begin with two variables on each shore and the two internal products. Varying all 32 affine tails, linear polar separation always fails. Individual omissions actually get a word in every case, and the direct reader gets 31 of 32. The first contraction separates ten cases, precisely those with full affine span among rejected words. This is why the growing comparison needs an input change.

For the growing example with no added bits the exact tests were as follows.

| Shore size | Indexed omissions all declined | Survivors | Independent affine identities | Clauses for the two signs |
| ---: | ---: | ---: | ---: | --- |
| 4 | 17 | 16 | 80 | 1,183 and 1,187 |
| 6 | 37 | 64 | 252 | 5,133 and 5,097 |
| 8 | 65 | 256 | 576 | 13,363 and 13,575 |

All six signed controls passed from the shuffled triples. On the first two, original field order $`2^{38}`$ probes used 1,953,690,949 and 1,953,691,015 labels and gave the same lead and stitch pair, respectively $(0,1)$ and $(1,0)$. On the separate shortened layout both $3,144,952$-row calls were checked per sign. Their costs were 270336 and 306240 or 306242, all within 393119. At full size apply the [known selector split](verifying-a-public-pair-without-a-supplied-lift.md) to the validated assignment. It supplies both verified endpoints analytically. The direct probes cover selected rows only.

An additional true and false comparison uses disjoint three-name paths. The positive base consists of repeated $`a\Rightarrow b`$ and $`c\Rightarrow b`$, and the negative uses $`a\Rightarrow b\Rightarrow c`$. Require $a=1,c=0$ on the first path by adding the equation $1+a(1+c)=0$. On positives the four rejected first-path states span its three bits. On negatives every state is rejected and the base still spans. The 234 and 1,518 clause positives yield five and 125 words. The 222 and 1,502 clause negatives yield none, rejected at the initial filter. For two extra equations take disjoint positive copies. Simultaneous rejection spans everything, forcing any two affine coefficients of a vanishing combination to agree. Rejecting exactly one of the two then forces that shared coefficient to vanish on both product slices. It must be constant in each copy because the rejected points span each copy. Hence it is zero. The recovered codimension is two, giving 25 true words in the test.

The [cubic polar transfer](when-a-public-polar-completion-requires-many-degrees.md) handles a different gap. Its five-variable example has nine solutions on 131 clauses. Contraction gives 13 identities but no proper output subspace. The cubic test instead supplies mask 31 and a verified word. On its 155-clause negative both procedures identify the filter and fail to find a word, confirmed by direct enumeration. On our four-per-shore comparison even cubic polar closure gives no mask. These bypasses concern distinct inputs.

Clean signed archives `12170929` and `4d567ed0` reproduced the controls, with the first also checked in Lean as specified above. The unbounded case where the rejected assignments miss many affine dimensions remains open for this approach.
