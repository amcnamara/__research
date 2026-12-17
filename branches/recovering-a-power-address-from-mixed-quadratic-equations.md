# Recovering a power address from mixed quadratic equations

**The comparison.** Work on the generating side of the [genuine address test](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress). Can low-degree calculations with the old clauses supply the measured value? There is a positive case with no given hidden flat, product factors, bases, affine origin or matrix rank. A simultaneous image calculation finds new linear equations, and in the saturation case below it recovers exactly the row and column restrictions of a concealed product. The signed control uses all old output wires in the measurement. The procedure needs structure on the original constraints. There is no proof that a general unique source, before or after isolation, supplies it.

## Extract a common image

Let $`y\in\mathbb F_2^n`$ be the unknown input to an old system. Use explicit quadratic equations $`f_i(y)=0`$ for $`1\le i\le a`$ that follow from it. Additional equations, including a proposed measurement, may be used as well. The generating side can include all pair product names to write a ternary violation $`uvw=0`$ as $`z+uv=zw=0`$ with $`z=uv`$, where $`u,v,w`$ are the three false indicators. Count every new old name and wire if making this change on the actual print.

Take the matrix $`J(y)`$ with columns $`H_i y`$ for the polar matrices $`H_i`$. First remove linear dependencies among these matrices, retaining the resulting affine equations separately. This avoids choosing formal derivatives of a representative modulo Boolean squares. Work in the Boolean ring with squarefree monomials throughout the equation tests.

1. Find the entire binary space of matrices $L$ for which **every** entry of $`J(y)^\top L J(y)`$ has polar in $`\mathrm{span}\{H_i\}`$. These are linear equations in $L$. For a basis compute the unique linear combination of $`f_i`$ with each of these polars.
2. Look for a common binary shift $t$ for which every entry of $`J(y+t)^\top L J(y+t)`$ differs from the corresponding combination only by a constant. This is linear in $t$ since translation changes the linear coefficients by the polar applied to $t$. Retain any solution. Decline on failure. Write $`D_L`$ for the constant matrix left after subtraction.
3. Compute $W$, the sum of the column spaces of the $`D_L`$ and their transposes. For **every** satisfying $y$,

```math
 W\subseteq\mathrm{im}\ J(y+t)^\top,\qquad
 \dim W\le R=\mathrm{rank}_{\mathbb F_2(Y)}J(Y).
```

Only the last rank is symbolic. No generic assignment is presumed to satisfy the formula. If $`\dim W\gt R`$, the current constraints are impossible. If $`\dim W=R`$, then for every $`v\in W^\perp`$ add the linear equations

```math
                       J(y+t)v=0.                                      \qquad (1)
```

Indeed the containment must be equality at every solution. This works even when no single product matrix has image $W$. Larger fixed families of affine columns in place of the polars, or arbitrary known quadratic consequences to price the products in the second step, give the same image inclusion. With the latter option choose the shift by solving simultaneously for the linear combination and shift, ignoring the constants until the end. Costs are polynomial for explicitly listed constraints and fixed degree bounds.

For randomized rank evaluation, an independent assignment from a field of order at least $`n/\epsilon`$ gives the true $R$ except with probability at most $`\epsilon`$, since a nonzero maximal minor has degree at most $n$. A field of order a power of two within a factor of two exists and one can find an irreducible polynomial by monic trial division in time polynomial in $n$ and $`1/\epsilon`$. An underestimate can exclude a solution. Spend the error **before** selecting favorable answers, for example divide an overall error of $`1/8`$ among all calls including adaptive ones, and verify every candidate on the original formula. When trying only the saturation prediction one can skip the rank test, solve (1) and return only a verified unique candidate. In that version a failed solve gives no sound conclusion of impossibility.

The image comparison can thus be applied to each proposed reading $`QX`$ of a bit on the [measured old source](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), or to recover the old word in one calculation. In the first case exclude proposed values only by sound inferences with charged error. If exactly one survives, use its equality sign against the proposed bit, otherwise use zero. The independent uniform mean is zero. An exclusion probability $p$ for the wrong bit and error budget $`\eta`$ on either step together give true mean at least $`p-2\eta`$. An inverse-polynomial positive mean would suffice by the [signed transfer](recovering-the-old-word-from-shifted-address-pairs.md). The word calculation can instead verify, evaluate **all** old wires and predict every measurement bit. Return zero on failed verification.

## Why look for all matrices at once?

The [hidden affine calculation](reading-a-genuine-address-bit-on-a-hidden-affine-subspace.md) recovers a constant under polar rank equality. One possible way to generate the hidden set uses a one-sided matrix inverse. Suppose square binary matrices $A,B$ in old variables satisfy $`AB=I`$. Put $`H(p,q)=p^\top q`$ and $`T=\mathrm{diag}(B,A^\top)`$. Its adjoint for the polar of $H$ is $`T^\sharp=\mathrm{diag}(A,B^\top)`$. On the affine graph

```math
 (z+T^\sharp w,Tz+w)
```

the nonsingular quadratic $`H\oplus H`$ is constant. The terms in $z$ cancel by $`AB=I`$ and adjointness, using identities of degree at most two in the matrix entries. Take $`w=(e_j,e_i)`$. The value is $`\delta_{ij}+(BA)_{ij}`$, necessarily zero by the positive sign of the full quadratic. [Galesi, Grochow, Pitassi and She, Theorem 1.6](https://arxiv.org/pdf/2305.19320#page=4) show that deriving the reverse identity by ordinary polynomial calculus on those binary matrices needs degree at least $`n/2+1`$ for side $n$. This explains why looking for a low-degree *description* of the affine graph can be different from trying to prove the returned value in low degree.

On the other hand, supplying a factorization as input already permits direct rank reasoning. In particular [Garlik, Gryaznov, Ren and Tzameret, Theorem 2.4](https://arxiv.org/pdf/2608.08760#page=8) give an exponential lower bound for polynomial calculus resolution over the two-element field on a specific sequential encoding of the weak rank principle. A right side with rank larger than the internal dimension immediately fails a rank check given that layout. The present question is whether the power-address calculation can find the relevant restriction **without** a supplied factorization and can use equality on a satisfiable system. No proof lower bound for the controls here is inferred from either paper.

## What the public calculation discovers

Consider a list of equations obtained from

```math
          X Y^\top=C,\qquad X,Y\in\mathbb F_2^{m\times s},
          \qquad m\ge2,\quad 1\le s\lt m.
```

Here $m$ is local to this calculation. Start with the $`2ms`$ independent entries, make an arbitrary invertible affine change of the inputs and an arbitrary invertible linear mixing of the $`m^2`$ equations written with zero right sides. Allow additional **separate** linear constraints. The caller knows which list to test and sees the explicit transformed Boolean quadratics. This can be the old public system before ternary encoding. No procedure is assumed for identifying such a list in an arbitrary shuffled circuit.

Write $`r=\mathrm{rank}\ C`$. The simultaneous image has

```math
                   \dim W=2mr-r^2,\qquad R=2ms-s^2.                \qquad (2)
```

Thus a right side with $`r\gt s`$ is detected. At $`r=s`$, (1) recovers the full restrictions of the two column spaces, even when the transformed names and the factors have no coordinate alignment.

To see this, work first in the original homogeneous coordinates. Write $`X_i,Y_j`$ for row vectors regarded as columns when forming gradients. The column for equation $`ij`$ of $J$ is $`(e_i\otimes Y_j,e_j\otimes X_i)`$. The polar matrices are independent because the displayed products have disjoint monomials. Take $L$ in blocks indexed by these two sides and then in blocks of side $s$. Both diagonal sides of $L$ must vanish. In entry $`ij,kl`$ the first gives $`Y_j^\top L_{XX}[i,k]Y_l`$, which for $`j\ne l`$ cannot appear in any allowed polar. Similarly use $`i\ne k`$ for the second. The remaining two terms are

```math
 Y_j^\top L_{XY}[i,l]X_k + X_i^\top L_{YX}[j,k]Y_l.
```

By choosing $`(k,j)\ne(i,l)`$ one sees that each off-diagonal block must be a scalar multiple of the identity. Conversely all such $L$ work. Write these scalars as $`A_{il},B_{jk}`$. Since the canonical forms have no linear parts the shift zero solves the affine equations, and

```math
                   D_L[ij,kl]=A_{il}C_{kj}+B_{jk}C_{il}.           \qquad (3)
```

This also proves uniqueness of the shift. The products with just one nonzero entry of $A$ select all the original quadratic polars as the indices vary. Their common radical is zero.

The calculation survives both changes of coordinates. In the new variable $y$ write the original input as $`T(y+t)`$. The polars transform by congruence with $T$ and by the output mixing. The matrix of columns thus acquires an invertible factor $`T^\top`$ on the left and the transpose of the output change on the right when evaluated at corresponding directions. Allowing every $L$ absorbs the left factor by a bijective congruence. Entrywise membership of a polar in the required span is unchanged under the two invertible changes. With the correct shift, the **functions** in the second step give exactly the transformed identities including all linear terms arising from Boolean squares. Two good shifts would differ by a common radical direction as before. The image space transforms by the output change and the formal rank is unchanged.

In (3), vary $A$ alone and take the span of columns. This gives all matrices whose rows are in the row space of $C$. Varying $B$ alone gives all matrices whose columns are in the column space of $C$. Their intersection has dimension $`r^2`$, proving the first identity in (2). For the second, $`\mathrm{im}\ J^\top`$ consists of

```math
                     \dot X Y^\top + X\dot Y^\top.
```

This is the same sum of spaces using the columns of $X$ and the rows of $`Y^\top`$. At generic inputs both have dimension $s$, proving the identity. When $`r=s`$ the test (1) requires this whole image to lie in $W$. Taking a basis in which $C$ is supported in its leading $r$ rows and columns shows that this is equivalent to confining $X$ to the corresponding rows and $Y$ to the corresponding columns of $C$. Indeed the bottom-right block of the displayed derivative must vanish for **every** pair of variations, and $`r\lt m`$. Thus (1) leaves exactly $`2s^2`$ unknown coordinates. Further public restrictions that fix the remaining coordinates give verified search. One such choice is any set of affine equations injective on those directions and consistent with a solution. This is an extra condition. At $`r\lt s`$ no use of the saturation step is justified by (2).

## Signed check

Run `python3 -B experiments/pricing_a_genuine_address_by_public_quadratic_derivatives.py`. The [implementation](../experiments/pricing_a_genuine_address_by_public_quadratic_derivatives.py) solves binary linear systems for all $L$ and a common shift. At $`(m,s)=(2,1),(3,2),(4,2)`$ it checks every right-side rank after mixing. The three series of image dimensions are $`0,3,4`$, $`0,5,8,9`$ and $`0,7,12,15,16`$. In the equality cases the transformed equations and additional public linear tests give a unique validated candidate without knowing the hidden coefficients.

The actual reduced source uses $`(m,s)=(3,2)`$ with twelve initial bits. All 4,096 words are checked independently. The winning word is 1009, in low-bit order. It is recovered from the nine mixed quadratics and eight linear checks alone. Compile the equations by one shared AND for each used pair, XOR chains, and pins on the results. Completing the recovered word gives 457 old names. All 25 affine shares use that entire length. The [protected reduced print](../experiments/checking_eight_equal_gains_on_the_signed_public_diagonal.py) has 2,412,444 names and 9,820,969 signed proper clauses. Both completed words pass the permuted clauses. The prediction is address seven. Uniform parity on the eight loop names, conditioned to have odd inner product with the predicted difference, separates with probability one on this actual pair. On the same print with a fresh uniform address the probability is $`9/16`$ by all 32 trials. The latter cost includes addresses with the same three-bit root.

This example demonstrates the signed transfer from a public generating system. It does not require the solver to discover the original equations or the loop names from anonymous clauses and makes no claim for such discovery. For a general old input the image can be too small to give any implication. In particular an obstruction to taking only degree-two consequences in the **original** names must be distinguished from what is possible after adjoining product variables.
