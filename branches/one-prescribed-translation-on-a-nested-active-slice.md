# One prescribed translation on a nested active slice

Family 947. Research synthesis for [the public flag search](finding-an-affine-retraction-when-the-active-forms-mix.md), moving from simultaneous to ordered clearance. Given the active affine hull and the normal, finding a common shift can already encode positive one-in-three SAT. This holds with zero static degree slack at every stage of the intended clearance. A witness for the full system can nevertheless be cheap. The [executable comparison](../experiments/solving_one_prescribed_translation_on_nested_public_flags.py) at `540a3cab5` also recovers three specific shifts missed by the original bounded translation test.

## Remove the linear directions

Work over $`\mathbb F_2`$ with a vector $F$ of multilinear Boolean quadratics on $V$. Write $B$ for the vector of alternating polars, $g$ for a nonconstant affine flag and $l$ for its linear part. The additional input is the normal and the affine equations of the nonempty flat $`H=a+D`$, promised to be the affine hull of the solutions with $g=1$. Obtain $a$ by solving the affine equations. It need not solve $F=0$.

A translation $v$ carries all active solutions to inactive solutions precisely when

```math
 l(v)=1,\qquad v\in T=\{v:B(v,D)=0\},\qquad F(a+v)=F(a).
```

Indeed the difference of outputs is affine in the point and must vanish on its hull. Checking the difference at an affine basis is sufficient. This remains a polynomial test as a syntactic condition on any supplied flat. For the promised hull the map $`x\mapsto x+g(x)v`$ is an affine retraction onto the inactive solutions. It carries each polynomial vanishing on the target back without increasing degree. Restrict a parent static proof to the inactive hyperplane to prove the target with the same degree allowance. Iterate by composition. This is the [affine case of degree transport](choosing-affine-retractions-from-mixed-public-equations.md) and requires neither multiplication of successive test degrees nor a separately supplied witness.

Choose $`p\in T`$ with $l(p)=1$ or reject. Put $`N=T\cap D`$ and choose $E$ so that $`T\cap\ker l=E\oplus N`$. For $`e\in E`$ and $`u\in N`$,

```math
 F(a+p+e+u)+F(a)
   = F(a+p+e)+F(a)+L(u),\qquad L(u)=F(a+u)+F(a).
```

The mixed polar vanishes and $L$ is linear on $N$. Reduce the first difference modulo the image of $L$. Each zero of the resulting system $G$ lifts by linear solution to $`2^{\dim\ker L}`$ shifts. The number of variables left is $`\dim E\le\mathop{\mathrm{codim}} H-1`$, since $`T/N`$ embeds in $`V/D`$ and the flag removes one direction. All elimination to this point has polynomial cost. Bounded codimension or a bounded number of independent nonlinear rows after affine elimination suffices by enumeration or by the receiver's product of zero indicators. For growing dimensions, solving $G$ needs an argument.

## A second polynomial test

Apply the [Boolean Pfaffian split](../experiments/separating_one_mixed_quadratic_by_polar_minors.py) to $G$. Require a single linear separating mask, giving lower rows $A$ and one distinguished row $f$. Let $K$ be the common polar radical of $A$. Form

```math
 U=B_f(K,-),\qquad J=U^\perp .
```

This construction is independent of the representative of $f$ modulo $A$. It seeks a whole solution flat parallel to $J$. Check that $J$ is isotropic for each row, then solve the affine conditions $`G(x+d)=G(x)`$ for a basis of $`d\in J`$. The polar condition gives all directions in $J$. Test the returned anchor directly against $G$. A sufficient guarantee of success is that the affine system is consistent, its direction space equals $J$ and some coset of $J$ consists of zeros. The implemented rule accepts any verified anchor. Every step uses only polynomially many field operations, including the four-index Pfaffians on the remaining variables. Failure has no general negative implication.

For example, suppose $A$ consists of products of homogeneous linear forms after translation, all using only two groups of forms $u,c$, whose joint coordinates span the polar support of $A$. Suppose $f$ modulo $A$ pairs all the independent $u$ with fresh independent partners $v$. Each lower row is a product, so the separating mask vanishes on it. Two matched pairs give the square of the exception coefficient as a four-index Pfaffian, equal to that coefficient on bits. This remains a linear consequence under invertible mixing by multilinearity of the polar four-form. Here $U$ is exactly the $u$ space. If each product has a $u$ factor, then the affine equations force the translated $u$ coordinates to zero by the partner directions. Their entire zero flat works. The example requires at least two independent pairs and homogeneous products in the same translated chart.

## A prescribed shift can encode SAT

Use the established NP-completeness of positive one-in-three SAT on distinct triples, even in the planar cubic case [Moore and Robson, section 3.1, version 1 of March 6, 2000](https://arxiv.org/pdf/math/0003039v1#page=7). Take at least two clauses, discarding variables with no occurrence. Give each occurrence a separate bit $`x_i`$. Put all negative products $`x_i x_k`$ within each triple in a set $X$. Take a list of affine checks $`L_j`$ consisting of one plus the sum on each triple, and pairwise sums along a chain equating copies of each variable. Thus satisfying $X$ and all checks means selecting exactly one true occurrence per clause consistently.

Introduce a flag $z$ and one bit $`c_j`$ per check. The public rows are the following, optionally after invertible affine input and linear output changes.

```math
 X,\qquad z x_i,\qquad c_j c_k\ (j\lt k),\qquad
 c_j\big(L_j(x)+zL_j(0)\big).
```

Supply the flag and the affine equations $`z=1,\ x=0`$, transformed in the same input chart. The active solutions have $c$ of weight at most one, so this is exactly their affine hull. The full solution set affinely spans the ambient cube, as witnessed by zero and all singletons.

A shift flips $z$, adds $v$ to $x$ and adds $w$ to $c$. The clique on the checks forces $w=0$. Otherwise translating zero forces a singleton, and translating a different singleton gives a forbidden pair. Now each active unit requires its own $`L_j(v)=0`$, and $X$ is also necessary. These conditions suffice. The [Lean check](../lean/TranslatingAnActiveClique.lean) formalizes exactly the common shift and all-tests implication. Without the check clique the same simultaneous checks are forced by varying every bit freely, with $w$ then arbitrary.

On a YES instance choose one such $v$ in the proof only. In coordinates $`x'=x+zv`$ the gates become $`c_j L_j(x')`$ because $`L_j(v)=0`$. The flag pins are $`z(x'_i+v_i)`$. Each negative pair becomes the corresponding negative pair in $`x'`$ modulo these pins since $`v_i v_k=0`$ within each triple. This gives a nested presentation with a genuine first clearable $z$, followed by the check bits and then the occurrence bits. There is no hard terminal system. Conversely a clearing translation for this prescribed active side on a negative instance is impossible. No access to the proving chart is required by the reduction.

Consequently existence under the affine-basis test is NP-complete, even with genuine hulls and the degree guarantee below on both signs. Even a deterministic solver promised only on genuine first moves with a polynomial YES clock gives a polynomial decision algorithm for SAT. Truncate at that polynomial and check the proposed shift on the supplied basis. Every NO transcript fails verification. With inverse-polynomial success and a polynomial cutoff on correct outputs the same argument gives one-sided randomized decision after repetition. This is a reduction to the prescribed operation. It supplies no such solver. For context [Bordeaux, Cadoli and Mancini, Theorem 4, version 1 of January 15, 2014](https://arxiv.org/pdf/1401.3430#page=12) concerns checking specified structural properties on general constraints. Here verifying the shift is linear algebra on a supplied hull. The search for a shared shift carries the hard decision.

## Exact static degree on both signs

For the clique construction, every polynomial of degree at most $d$ vanishing on solutions is a sum of row multiples with multiplier degree plus row degree at most $d$. Work in the Boolean multilinear ring. Reduce monomials divisible by displayed negative products, including $`zx_i`$. Each such removal costs at most the monomial degree. For $d=0$ nonemptiness suffices. Otherwise the part involving only $x$ vanishes at $`z=c=0`$ on the product of the zero and singleton choices in each triple. The surviving monomials form a basis there by the triangular subset evaluation matrix. The pure $z$ coefficient vanishes at the corresponding active zero. What remains has form

```math
 \sum_j c_j p_j(x)+\sum_j b_j z c_j,\qquad
 \deg p_j\le d-1,\qquad b_j=p_j(0).
```

The last equality follows at the active units. At inactive unit $j$, the polynomial $`p_j`$ vanishes wherever $X$ and $`L_j=0`$ hold. Expand in surviving monomials from the triples outside that check. Each local coefficient vanishes on the local allowed choices by the same basis argument.

For a triple-sum check the local polynomial is affine. Vanishing on the three singleton choices makes it a scalar multiple of the check. For agreement of distinguished bits $u,v$ from different triples, the allowed local choices number ten out of sixteen. Both distinguished bits can be zero in nine ways or both one in a single way. Write $a,b$ and $s,t$ for their respective other bits. The kernel in the reduced local space has dimension six and basis

```math
 (u+v)\cdot\{1,u,a,b,s,t\}.
```

Indeed the five nonconstant multipliers give distinct highest quadratic terms $`uv,av,bv,su,tu`$ after removing forbidden products. Hence the basis represents each coefficient within its degree budget, including affine coefficients. A removed product can also be charged within the same degree. Multiplying back by the outside monomial and $`c_j`$ stays within $d$. Use the actual gate instead of $`c_j L_j`$. Every added term involving $z$ and a nonconstant multiplier is removed by a flag pin within this budget. The constant part contributes exactly $`b_j z c_j`$ by evaluation at $x=0$. This proves static completeness with zero extra degree, without dynamic reuse.

At $z=0$ omit the flag terms and use the same proof with any subset of checks retained. After removing all checks only negative products remain. The argument survives every subsequent occurrence deletion. Affine substitution preserves the bounds, and invertible combinations are harmless because the input rows have independent quadratic parts. After restriction replace each used row by its combination of restricted rows of degree at most two, omitting zeros. The proof also works with no occurrence assignment satisfying all checks. The degree guarantee therefore does not distinguish the two signs.

## Which choice changes

On either sign the inactive all-zero word in the construction is immediate. In an arbitrary hidden chart even solving the active side is easy. Restrict to the given hull and solve the resulting affine-hidden negative clique by [the earlier binary solver](finding-binary-clauses-in-a-mixed-public-quadratic-system.md). Arbitrary anchors of the hull need not work. Individual checks can also be cleared first. This makes selection of an alternative normal a meaningful separate task. It does not show hardness of finding any word, or of finding any available fold.

The mixed comparisons from 13ec use seed 37. Each additional hull is printed from the flag rows, and the active words span all six free directions. The experiment supplies those equations to the shift routine. It uses exhaustive enumeration only for independent scoring of these bounded examples. Both the original row lists and their low spaces at static budget four gave the same verified shifts.

| Constructor | Active words | Dimensions of $T$ and $N$ | Quotient variables | All shifts | Returned shift |
|---|---:|---:|---:|---:|---:|
| `sixteen` | 9 | 6, 0 | 5 | 14 | 25104 |
| `twenty` | 14 | 12, 0 | 11 | 464 | 944651 |
| `other_twenty` | 10 | 10, 0 | 9 | 144 | 1018052 |

The earlier single-quadratic cutoff declines all three quotients. Applying the flag solver again or using Pfaffian separation followed by [the indexed filter](one-more-quadratic-on-the-hidden-binary-public-input.md) already solves the first. Both decline on the other two. The flat computation handles both. On the first twenty-bit parent [private-pair repair](../experiments/repairing_private_pairs_on_a_common_quadratic_space.py) also gives a direct active word. The receiving search for a first normal, `choosing-a-first-restriction-when-the-hidden-flags-clear-in-order`, grants these shift tests and separately treats a parity constraint across active checks. None of these comparisons requires the next restriction to be prescribed when only a witness is wanted.

The positive source with triples 123 and 234 has three shifts, or 48 with free check bits. The clique version has 65 parent words. All static degrees on the parent and eleven successive restrictions matched independent truth-table ranks. The negative source with all four triples on four letters has zero shifts. In [signed primary coordinates](../experiments/testing_public_signed_triples_without_a_complete_border.py) the optional name map prints the extra affine input. No assignment is passed to the reader. Both signs at 3,036 clauses and both at 62,411 clauses passed the original clause checks with shift counts three and zero respectively. The smaller case also gave direct words 586 and 584 by the earlier flag solver.

A clean replay used `scores` and `controls`, [all 2,048 fixed-host assignments](../experiments/check_a_fixed_prime_host_on_both_public_signs.py), and [the original sampled address calls](../experiments/obtaining_public_pins_for_linked_six_bit_quadrics.py) on the smaller signed examples. The separate shortened 3,144,952-row checks returned costs 270336 and 306240 or 306242 with the forced parity. They check the endpoint interface only. No traversal of the full address set or general public witness algorithm follows.
