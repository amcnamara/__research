# Counting after every closed evaluation fails

**A failed public search can impose equations that turn a large quadratic count into a small one.** On 20,986 signed clauses the sole eight candidate assignments all fail. The resulting necessary equations reduce the exponent in the [quadratic counter](quadratic-carry-rank-through-the-original-boolean-verifier.md) from 149 to 9. Two shuffled inputs have the same eight failed candidates, then give 84 solutions and zero solutions respectively. We can return a full checked assignment on the first and certify impossibility on the second. This suffices for a first verified address pair on the covered positive inputs.

## The information retained on failure

Grant the [closed-space reader](one-public-selector-before-completing-the-multiplication-table.md) at `d178cefa`. Work in the binary Boolean ring, represented by squarefree monomials. Write $`P_d`$ for degree at most $d$. With a space of sound equations $`R\subseteq P_d`$, the prior space is the image of $`P_{d-1}`$ in $`P_d/R`$. The equations are closed under multiplication from degree below $d$, so products by the coordinates are well defined from the prior into the quotient. The [algorithm](../experiments/closed_public_products_below_the_last_degree.py) at `1c1d2959` computes the largest subspace $W$ in the prior which they preserve. Let $`A_i`$ denote their restrictions.

A true solution $z$ evaluates linearly on this quotient. On $W$ it satisfies $`F_z A_i=z_iF_z`$. The reader exhausts labels having some **nonzero** such functional. Distinct surviving prefixes are linearly independent when represented by one dual vector each, as in [the width check](../lean/IndependentBooleanBorderLeaves.lean) at `8135df68`. If none of these labels satisfies the equations, **every true solution vanishes on every member of $`W`$**. This needs neither commutation nor a nonzero constant class in $W$.

Deleting $W$ and repeating the same restricted multiplication search cannot help. Its inverse image in $`P_d`$ is already closed under low-degree multiplication by the definition of stability. A stable subspace in the quotient by $W$ would pull back to a stable subspace containing $W$ in the prior. Maximality leaves only zero after deletion. This argument is for the low-degree rule. Other preprocessing, including counting on the restriction, can exploit the new equations.

At degree two all the forced equations are affine. Pass them as the linear plane of [QuadraticFiber](../experiments/quadratic_root_rank_for_closed_additions.py) at `e5313c1f` and pass the original parsed equations as the quadratic plane. This performs affine elimination, extraction of affine combinations and elimination of common radical directions before counting. If $M$ is the number of printed rows, the [new reader](../experiments/counting_after_an_invisible_public_space.py) at `5cefb19f` allows residual rank at most $`\lfloor\log_2 M\rfloor+1`$. Thus at most $2M$ signed quadratic Gauss sums suffice per prefix. The archive supplies exact counts and unranking. We use index zero when nonempty, restore the gates and check every original row. A failed chart, an unverified expansion or excess rank can decline. Within the exact [signed parser](../experiments/acquiring_a_partial_multiplication_space_from_signed_triples.py) at `ae9ec42b` each remaining free auxiliary bit contributes a factor of two to the count. Only a complete empty count certifies impossibility here. The clock is polynomial on both signs.

## Strengthening the products

Compare [Huang, Kosters, Yang and Yeo, v2, Definition 2.1 and Proposition 2.3](https://arxiv.org/pdf/1505.02532v2#page=3). Their degree check is on the product in an ordinary polynomial ring. The [archived calculus](a-hard-observation-cell-for-witness-dependent-proof-names.md) at `788fb14d` likewise permits reduction after admissible products. Here test a stronger rule. For an affine $`\ell`$ and any $`f\in R`$, add $`\ell f`$ when the **multilinearized** result has degree at most $d$, even from the top row.

For each chosen linear direction take the kernel of the map from $R$ to the degree-$`(d+1)`$ part of its product. Add the products of a kernel basis and repeat until the span stops increasing. Adding a constant to the multiplier gives no further rows. A polynomial set of directions costs polynomial time at fixed degree. The exhaustive direction test below is a small diagnostic. We prove the growing obstruction for all directions without enumerating them.

Coordinates and their pair sums already suffice for the commutation observation of `d178cefa`. For $`w\in W`$ represent $`A_\ell w`$ in the prior by $v$. Then $`\ell w+v\in R`$ and its product by $`\ell`$ reduces to $`\ell w+\ell v`$ of degree at most $d$. This gives $`A_\ell^2=A_\ell`$. Apply this to both coordinates and their sum to deduce $`A_iA_j=A_jA_i`$. This removes the left-right distinction. It does not validate the labels.

The [direction test](../experiments/affine_products_on_an_invisible_public_space.py) at `77b3058a` separates these conclusions. On four variables use $`tx_i=0`$ for $i=1,2,3$ and $`1+x_1x_2=0`$. The old search sees just the false mask 1 with $t$ the low bit. Multiplying the last equation by $`x_1`$ gives a relation yielding $`1+x_1`$, and similarly for $`x_2`$. This forces $t=0$ and the stronger search gives both actual masks 6 and 14. Omitting the third variable makes the ordinary prior already stable in full.

Instead use $`tx_i=0`$ on six variables besides $t$, and $`1+x_1x_2+x_3x_4+x_5x_6=0`$. All 127 nonconstant directions modulo constants leave the relation space unchanged. One admits six independent input combinations, each other direction admits one. Both signed encodings at `b0d0bf1d` give exactly 28 valid assignments, all checked after expansion. The recovered equations have polar rank six individually. The only leaf in each case fails, mask 75 on 262 clauses and mask 110 on 194 clauses.

## False labels after every affine product

Use $k$ bits $`t_i`$ and $m$ bits $u$. Require every $`t_i t_j`$ for distinct indices and every $`t_i u_j`$ to be zero. Add $a$ quadratic equations $g(u)=0$ whose nonzero combinations have polar rank at least four. Assume $`g(0)\ne0`$. The polar form of a binary quadratic $f$ is $f(x+y)+f(x)+f(y)+f(0)$.

A product by a nonconstant affine form can stay quadratic only if the quadratic part is divisible by its linear direction in the exterior algebra. Indeed, pass to highest homogeneous pieces. A repeated variable lowers the degree in the Boolean ring, so the associated graded multiplication is exterior multiplication in characteristic two. In coordinates with the multiplier as first variable, every quadratic term must contain that variable. Its polar rank is therefore at most two. Any equation combination involving a nonzero residual combination already has rank at least four on $t=0$.

The remaining equations span **all** quadratics vanishing both on $t=0$ and on every point $`(e_i,0)`$. The first test leaves only terms involving $t$, and the second removes the linear terms in $t$. Hence every admitted product of these rows stays in their span. The full space is unchanged even by all top-row affine products. This property is invariant under invertible affine coordinate changes.

The stable space is precisely the span of the $`t_i`$. No affine polynomial with a nonzero $u$ part belongs. Multiplying by an independent linear form in $u$ would give a polar rank-two product on $t=0$, which cannot reduce to the prior. The constant also cannot belong since it would produce every coordinate. The $`t_i`$ themselves are stable with distinct labels $`(e_i,0)`$, all failing $g$. If $u$ is nonzero, as every genuine solution requires, the equations indeed force $t=0$.

Before adding these necessary affine equations the independent polar rank is

```math
 k m+\binom{k}{2}+a.
```

The polar forms involving $t$ have trivial common radical, so the archived eliminator alone cannot shorten this step. After imposing $t=0$ the rank is $a$. Common radical directions of the residual may then reduce it further. Thus the combination works even when $a$ grows logarithmically. Guessing the hidden $t$-space or finding it by another method would also suffice. The comparator measures this specific count and search.

### A growing signed instance

For even $`r\ge8`$, let $u$ consist of $X$ in a binary basis of the field of order $2^r$ and $2s$ further bits $Y$, with $`s\ge3`$. Take $a=r+1$ and require

```math
 X^3=c,\qquad q(Y)=\sum_{j=1}^s Y_{2j-1}Y_{2j}=1.
```

Use $c=1$ or a noncube. The cube coordinates are quadratic since squaring is linear. A nonzero combination of them is a trace with coefficient $`b\ne0`$. Its polar radical satisfies $`bX^2+(bX)^{2^{r-1}}=0`$ by the nondegenerate trace pairing. Squaring leaves $b^2X^4+bX=0$, with at most four roots. Thus the polar rank is at least $r-2$. Their common radical is zero since $X^2Z+XZ^2$ is nonzero for some $Z$ at every nonzero $X$. The last equation uses disjoint variables and has full polar rank $2s$. All residual combinations therefore have rank at least six. There are $3(4^s-2^s)/2$ true words on the cube side and none on the noncube side, by the cyclic multiplicative group and the signed sum $2^s$ over the independent bit pairs. With the field coordinates provided these equations are easy directly.

Here is one explicit change of basis hiding the $t$ coordinates. Use a power of two $`k\ge4`$. Let $H$ sum the even-indexed $t$ coordinates, indexing from zero, and let $B$ be the circulant with $k/2-1$ consecutive ones per row. Its polynomial has odd weight and is a unit modulo $x^k+1=(x+1)^k$. Use the $m$ coordinates $`y_j=u_j+H`$ followed by $`(Bt)_i+y_0`$ for all $i$. Inverting this change, adding equations to one another invertibly and then using [the signed gate encoder](../experiments/testing_public_signed_triples_without_a_complete_border.py) gives the input. For growing cases one may take $`r\ge10`$ and $`s\ge4`$ and add the first field equation to each row involving $t$. Each resulting polar rank is at least eight, so at least four quadratic terms remain. The signed AND and parity wiring can then be built directly as in `d178cefa` without searching for mixed rows. The reader gets only shuffled triples. The useful rank condition is $`r+1\le\lfloor\log_2 M\rfloor+1`$, for example on the sequence $k=2^r$.

Each public **primary** coordinate takes either value at least $k/2-1$ times on the false labels. This follows from the alternating mask $H$ and the odd consecutive window. Literal complements and permutations preserve the bound. Pinning one such coordinate to either value solves for one $`u_j`$ as $b+L(t)$. Multiplication by $`t_i`$ and the cross equations now give $`(b+L(e_i))t_i=0`$. Exactly the incompatible labels disappear. Indeed one may remove those variables, retain all pair products and cross products on the survivors, and substitute into $g$. Each surviving point still gives $g(0)$ and the restriction on $t=0$ still has minimum nonzero polar rank at least four, since a hyperplane costs at most two. The previous proof applies even with extra $t$ terms in $g$, using only these two properties. With $k'$ surviving labels the archived rank before using invisibility is then $`k'(m-1)+\binom{k'}2+a`$. This comparison concerns one primary coordinate at a time. A targeted linear restriction or a different auxiliary test is outside it.

For [the signed run](../experiments/shuffled_quadratic_rows_behind_false_eigenwords.py) at `638c711f` take $r=8$ and $s=3$. The paired entries in each row below have identical failed eigenwords before counting.

| Printed clauses per sign | Primary bits | False labels | Single bit trials per sign | Ranks after one pin | Rank before and after forced equations | Counts |
|---:|---:|---:|---:|---:|---:|---:|
| 4,848 | 18 | 4 | 36 | 22–51 | 71 to 9 | 84 and 0 |
| 20,986 | 22 | 8 | 44 | 51–84 | 149 to 9 | 84 and 0 |

No single-bit case returned a word by the original closed search. The residual count returned a full checked assignment on each positive input. The [genuine-selector split](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) at `3743784e` applies to both, with $`s_0=M_{\rm print}x`$ and $`s_0+\sigma`$ on the public shift. Both representatives have cost at most $`k_{\rm chain}\,649B/2^{21}+3000B^2`$ with $`k_{\rm chain}=B^2`$. Both endpoint verifications follow from that bound and the zero cut on the true support. The finite test used [the original-row probe](../experiments/reading_projected_matching_chains_on_the_original_selector_rows.py) with field order $`2^{38}`$, obtaining nonzero dense symbols 257079798618 and 150320249134 and active triple $(0,1,1)$ on 1,953,751,369 and 1,954,017,537 labels respectively. The full arrays are handled by the split theorem.

### Separation from the hidden binary-clause test

Even after an invertible affine coordinate change, no conjunction of binary clauses on the primary space defines the positive set. Restrict to $t=0$ and a single genuine root $X$. Each clause forbids an intersection of at most two affine hyperplanes in $Y$. A nonempty such flat contained in $q=0$ would have direction totally isotropic for the nondegenerate polar form of $q$. Its dimension would be at least $`2s-2>s`$, impossible since a totally isotropic space lies in its orthogonal complement. Thus no clause could exclude anything on the slice, contradicting the rejection of $Y=0$. Eliminating ordinary auxiliary 2-SAT variables before the coordinate change still gives binary clauses by resolution. Arbitrary affine images with existential auxiliaries are a different question.

## Failure of visibility at every higher fixed degree

The following comparison uses public polynomial equations of degree $`d\ge3`$. We make no claim that the degree-two gate parser leaves these higher-degree polynomials intact. Take three disjoint blocks of $d-1$ variables, let $w$ be the sum of the three block monomials, and take $d$ fresh variables indexed by $J$. Impose

```math
 x_i w=0\quad\text{for every }i,\qquad h=\prod_{j\in J}(1+x_j)=0.
```

All true words have $w=0$ and some nonzero coordinate on $J$. Such words exist. There is a unique stable line, spanned by $w$, with only the invalid zero label. This holds under all admissible affine products.

To see this, let $`\omega`$ be the top exterior symbol of $w$ and $`E_J`$ the full exterior monomial on $J$. A decomposable two-form annihilating $`\omega`$ must be zero. For $`d>3`$, each pair misses a whole block, and the union with that block contains no other full block. The coefficient of that union in the product reads the pair coefficient. For $d=3$ this still works for any pair which is not a whole block. On the remaining three block coefficients, each union of two blocks reads their sum. The only possible nonzero annihilator left is $`\omega`$ itself, of polar rank six, hence not decomposable.

Now every input combination has shape $bw+ch$ with $b$ linear homogeneous and $c$ a bit. Their top symbols $`b\wedge\omega+c E_J`$ are independent as functions of the coefficients. Indeed the two parts have disjoint support, and a nonzero $b$ annihilating $`\omega`$ would give a decomposable annihilating pair by adjoining an independent direction. For multiplication by a nonzero linear form $a$ to stay in range we need

```math
 a\wedge b\wedge\omega+c\,a\wedge E_J=0.
```

The first part has a full block in every term and the second has none. Hence $b$ is zero or $a$. If $c=1$, then $a$ is supported on $J$. Since $a^2=a$ and in the second case $ah=0$, all admitted products are already present.

For a member of $W$ write $v$ for its degree-$`(d-1)`$ symbol. For a coordinate $a$ outside $J$, stability requires $`a\wedge v=b\wedge\omega+c E_J`$. Wedging by $a$ gives the same test, so $c=0$ and $`a\wedge v`$ is either zero or $`a\wedge\omega`$. The choice agrees for every two distinct such coordinates since their product does not annihilate $`\omega`$. Thus $v$ is zero or $`\omega`$, as no degree-$`(d-1)`$ monomial contains all those coordinates. A nonzero member of smaller degree could be multiplied up to degree $d-1$ by a nonempty monomial disjoint from one leading term. Its resulting symbol would be nonzero and divisible by a coordinate, unlike $`\omega`$. The contradiction proves uniqueness.

At degree three the 511-direction check at `77b3058a` found 504 directions admitting one independent input combination and seven admitting two. The reader saw just zero among the candidate labels, despite 252 true points.

## Verification and handoff

[InvisibleBooleanActions](../lean/InvisibleBooleanActions.lean) at `b869565a` imports [the binary maps](../lean/QuadraticJoinCentroid.lean) at `eba57c9e`. In Lean 4.19, `commute` proves commutation from the three idempotence assumptions. `force` proves vanishing given the linear evaluation law and failure on every eligible label. `delete` proves maximality passes to the zero quotient space in the sense used above, assuming the prior pulls back and every stable set in the prior lies in the maximum. The latter follows from the decreasing preimage construction, which contains every such set at every stage. The last two declarations have no axioms. Commutation uses `propext` and `Quot.sound`. The polynomial computations, rank arguments, acquisition and cost bounds are separate mathematical or executable checks.

From an archive at `b869565a` build the imported file before the importing one, and run both scripts with the repository's experiment dependencies.

```sh
(cd lean && lean --trust=0 -DwarningAsError=true -o QuadraticJoinCentroid.olean QuadraticJoinCentroid.lean &&
 LEAN_PATH=. lean --trust=0 -DwarningAsError=true InvisibleBooleanActions.lean)
python3 -B experiments/affine_products_on_an_invisible_public_space.py
python3 -B experiments/shuffled_quadratic_rows_behind_false_eigenwords.py
```

Both scripts and the Lean build passed from that archive. For `recovering-a-public-selector-from-a-closed-subspace-before-the-full-border` the recipient accepted the 511 directions and the mixed signed example as visibility limits and granted the simpler single-equation residual. The logarithmic-rank count uses the stronger archive transfer. The successor on hidden binary literals can bypass these examples only with a representation beyond an affine change on the same primary space. A general public algorithm still needs to recover a witness when the remaining quadratic rank is large.
