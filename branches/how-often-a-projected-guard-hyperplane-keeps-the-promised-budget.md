# How often a projected guard hyperplane keeps the promised budget

The [fixed-count search](one-word-under-a-fixed-number-of-fully-mixed-quadratic-conditions.md) at `900c3de7e` passes this independent check. **Every** hyperplane trial preserves the words when its discarded equation goes into the current test. Only **some** trials preserve the smaller promise. The projection used in the existence proof has sharp maximum dimension $`h2^{r-1}+1`$ under the stated rank-one exclusion, with $h$ remaining extra equations and difference rank $r$. In one family, uniformly drawing a nonzero mask from that projection gives a usable hyperplane with probability at most $`2^{-h2^h+O(h^2)}`$. Choosing the mask using the equations can be easy on these same inputs.

## Two checks on the same trial

Write $F$ for the binary span of the current quadratic rows wanted zero. An ordered guard has the form $`x_i L_i`$ with $`L_i`$ affine on later variables. Let $`\delta(F)`$ be the codimension of a largest subspace spanned by such guards in any affine coordinates. For a hyperplane $K$ and any complementary row $p$, keep the condition $`w=1`$ by replacing $w$ with $`w(1+p)`$ on $K$. Pointwise,

```math
 \{x:F(x)=0,\ w(x)=1\}
 =\{x:K(x)=0,\ w(x)(1+p(x))=1\}.
```

The degree increases by at most two, paying exactly from the allowance for one fewer unknown condition. This identity also holds if $`\delta(K)\gt h-1`$. Such a trial may miss a solution in the recursive search. The parent checks the restored word and continues after a miss.

For the independent check compute every truth table in $F$, including the signs and affine offsets. A nonconstant product of two affine forms has a support that is an affine flat of codimension one or two, and conversely. Translate its support through zero and test closure under binary sum. The translated flat is precisely the set of translations preserving the product. For each trial retain the products belonging to $K$ by direct coefficient parity. Starting with all translations, find a longest chain of strict intersections with these sets. By the [normal space characterization](the-same-remaining-equations-after-every-rank-one-guard-choice.md#count-how-many-guards-can-be-kept) its length is $`\dim K-\delta(K)`$. This tests the promise without reconstructing an order. It also works when the live condition singles out one word or none.

## The distinguished projection

Grant the parent's selector and rank-one steps. At the projection step an independent product basis is available, and no translation gives a difference space of dimension one. Write $`D_v f(x)=f(x+v)+f(x)`$. Extend a hidden guard basis to $F$ by at most $h$ products from the public basis. For an extra product use the factorization $`M_\ell B_\ell`$ with $`M_\ell`$ beginning at its first variable and $`B_\ell`$ affine on later variables. Affine rows can use second factor one. A constant contradiction has no live point.

Let $j$ be the first variable index occurring in any second factor, guard or extra. As in the parent choose a flip $`u=e_i`$ for $`i\lt j`$ at the head of a row with second factor using $`x_j`$. Set $`P=D_uF`$, $`r=\dim P`$ and let $`\pi`$ read the coefficient of $`x_j`$. No member of $P$ uses an earlier variable, and $`2\le r\le h+1`$. The projection space is

```math
 X=\{\pi\circ D_v|_F:v\in V\},\qquad
 V=\{v:D_vF\subseteq P,\ L'(v)=0\ \text{for all }L\in P\}.
```

Here $`L'`$ denotes the linear part. Differences on $V$ add because all the resulting forms are fixed by every shift in $V$. The enumeration must reach $`\pi\circ D_u`$. Its kernel contains every guard except possibly the one at $i$. Those retained guards all ignore $`x_i`$. If a product in the kernel moves under $u$, use a transverse factor as new first variable, keeping the remaining variables in their order. The invariant factor is independent of the new first variable. The new guard adds a dimension, sufficient for the reduced budget.

Otherwise every unhit public product is fixed by $u$. On each hit exactly one factor label belongs to $P$, since the transverse factors change under $u$ and all of $P$ is fixed. A moving affine row gives label one. Thus assigning zero to unhit rows recovers the entire column in this case. Its rank is at least two. Some coordinate of the column selects a nonempty proper subset of the hits and leaves a moving product in its kernel. This explains why the extra masks in [the search](../experiments/keeping_an_extra_test_live_on_mixed_quadratic_rows.py) suffice even after changing the public product basis.

### A shared allowance per label

Call the $`2^{r-1}`$ elements of $P$ with projected bit one active labels. Only one guard at or after $j$ can contribute a projected bit, namely the guard at $j$. In a product with first variable before $j$, a shift in $V$ cannot change the second factor. Otherwise the difference still uses the first variable, which is impossible in $P$. Its only possible nonzero difference is the second factor itself.

Let $e$ be the number of extras starting before $j$. For an active label $L$, let $`n_L`$ count prefix guards with that activation and $`a_L`$ count those $e$ extras with second factor $L$. Then

```math
 n_L+a_L\le e,\qquad
 \dim X\le\sum_L(n_L+a_L)+(h-e)+1
 \le h2^{r-1}+1 .
```

Indeed flip any subset of those $`n_L`$ flags. The flips leave every second factor fixed, and leave all extra heads at or after $j$ fixed. Unless the subset is empty, some earlier extra with a different second factor must change. Otherwise the image of the difference map on the rows is exactly the line of $L$. Thus the bits of the other $`e-a_L`$ early heads injectively record these flips. This argument uses the exclusion of rank one on **all** displacements. The flips used for counting need not belong to $V$.

[Lean](../lean/PackingGuardLabels.lean) at `a4fcb81d0` verifies the equivalent encoding. At each label the vector of all early head flips is combined by XOR with the extra bits of that label, padded by zeros. Equal encodings force equal prefix bits by the line exclusion, then equal marked extra bits. One separate pivot bit is carried unchanged. `PackingGuardLabels.early` and `PackingGuardLabels.recover` assume additivity and the exclusion just proved. The application to products and the finite count are mathematical arguments here. Running `lean +leanprover/lean4:v4.19.0 --trust=0 -DwarningAsError=true lean/PackingGuardLabels.lean` on the signed source reported only `propext` and `Quot.sound`.

If all nonperiods have rank at least three, the nonzero images in the $e$ head bits from different active labels are disjoint. A collision would leave two guard labels and kill every extra. Singletons in the head bits are also impossible, since the difference would use at most two labels. Consequently

```math
 \sum_L n_L\le\sum_L (2^{n_L}-1)\le 2^e-1-e,\qquad
 \dim X\le 2^e+h-e\le 2^h .
```

This recovers four bits at two extras under that stronger hypothesis. [The full-rank case](four-bits-when-the-first-nonzero-derivative-has-rank-three.md) at `13f81028d` also controls the unprojected directions.

## Attaining the bound

Fix $`h\ge1`$ and $`2\le r\le h+1`$. Use $`N=h2^{r-1}`$ earlier bits in blocks $`x_a\in\mathbb F_2^h`$ indexed by $`a\in\mathbb F_2^{r-1}`$. Order them before $`y_0,z,y_1,\ldots,y_{r-1}`$ in that order. Write $`y=(y_1,\ldots,y_{r-1})`$. Take an invertible $`h\times h`$ binary matrix $G$ with first column all ones and the remaining columns the last $`h-1`$ unit vectors. Put

```math
 L_a=y_0+a\cdot y,\qquad M=\sum_a G x_a.
```

Take the guards $`x_{a,i} L_a`$ for all blocks and all $h$ coordinates, followed by $`y_0 z`$ and $`z y_1`$. Add the $h$ products $`M_i y_{1+((i-1)\bmod (r-1))}`$ with $`1\le i\le h`$. The rows are independent. First compare the terms containing $z$, then the terms containing $`y_0`$, then use independence of the $`M_i`$ at each remaining label.

A shift changing $`y_0`$ or $y$ changes at least one whole block of guards with independent linear parts on $x$. For $`h\ge2`$ this suffices for rank at least two. For $`h=1`$ there are two blocks. A change of just one label also changes $`y_1`$, so the extra contributes the sum of both earlier bits. When the shift fixes all the $y$ variables, a change of $z$ gives the two independent labels $`y_0,y_1`$. Changes confined to $x$ hit either two distinct labels or one label and at least one extra, by invertibility of $G$. Thus there is no rank-one displacement.

Take $u$ flipping the first bit of block zero. Its image spans all $r$ forms on the $y$ variables with zero constant. Thus $V$ permits precisely the $x$ and $z$ shifts. Projection onto $`y_0`$ records all the $x$ shifts separately and one more bit for $z$. This attains the bound at every indicated pair. At one extra the example specializes to the [three-bit obstruction](seven-directions-per-plane-for-one-hidden-quadratic-test.md) up to order.

## When a random trial almost always loses the promise

Now take $`r=h+1`$, $`h\ge2`$, and omit $z$ and both its guards. The projection onto $`y_0`$ still has every one of its $`N=h2^h`$ prefix bits free, with the extra entries zero.

**Products.** A binary sum of rows is bilinear between the $x$ and $y$ variables. It is a nonzero product exactly when its matrix has rank one. Indeed rank $s$ gives density $`(1-2^{-s})/2`$ by conditioning on the left variables. For positive $s$ only rank one can have the density of a product, and rank one factors directly. Let $`c_a`$ be the vector of guard coefficients in block $a$ and $b$ the vector on the extras. On that block the coefficient column at $`y_0`$ is $`c_a`$, and at $`y_i`$ it is

```math
 a_i c_a + b_i G_{i,*}^{\mathsf T}.
```

If any $`c_a`$ is nonzero, the global $`y_0`$ column is nonzero. Every other column must be a scalar multiple of it. For a nonzero $`b_i`$, choose a block with $`a_i`$ equal to that scalar, contradicting the nonzero row of $G$. Thus $b$ vanishes and all nonzero $`c_a`$ must come from the same block. With all $`c_a`$ zero, the rank is the weight of $b$. So the only products are nonzero combinations in one block and the individual extras.

**Order.** For any subspace of these equations the largest ordered dimension equals the rank of the left factors of the products present. Independent left factors always work. Conversely, take a sequence of products with strictly increasing normal span. A left factor dependent on earlier ones would have to introduce a new right factor. If its dependence uses no extras, some other product already used that block. If any extras participate in the dependence, their sum has a nonzero left component on every block, by invertibility of $G$. Thus preceding products include representatives of every block except possibly the current block. Even after one omission their $`L_a`$ span the entire right space, since an affine hyperplane in $`\mathbb F_2^h`$ has size only $`2^{h-1}`$. No new right factor is possible. In particular the parent has exact deficit $h$.

**All masks.** Write a nonzero projected mask as blocks $`s_a`$. Let $t$ count its nonzero blocks. In the kernel the available left factors in block $a$ span $`s_a^\perp`$ and all extras remain. Modulo these block spaces, the left factors of the extras have rank equal to the rank of the vectors $`G s_a`$. Therefore

```math
 \delta(K)=h-1+t-\mathop{\mathrm{rank}}\nolimits\{s_a:s_a\ne 0\}.
```

Thus precisely the masks with linearly independent nonzero blocks meet the lower budget. The number among $`2^N-1`$ possibilities is

```math
 \sum_{t=1}^h \binom{2^h}{t}\prod_{i=0}^{t-1}(2^h-2^i).
```

These statements survive arbitrary affine changes of the input and row mixing. A product basis chooses a basis separately within each block and retains every extra. Convert the mask back to its original block coordinates before testing the rank. The uniform law is invariant under that conversion.

**Trying every coordinate once.** If $`t\gt h`$, even the span of all available products falls short. It has dimension $`N-t+h`$ in a kernel of dimension $`N+h-1`$. Thus the lower-budget product step must decline. A nonempty submask from any single coordinate of the assigned labels retains either all blocks or one affine half, as its decision on block $a$ is a linear functional evaluated at $`L_a`$. Even allowing an arbitrary choice of coordinates after seeing the mask gives at most $`2^{h+1}-1`$ such restrictions. For a uniformly drawn nonzero mask the probability of passing the product dimension test with any of these is at most

```math
 (2^{h+1}-1)\,
 \frac{\sum_{t=1}^h\binom{2^{h-1}}{t}(2^h-1)^t}
      {2^{h2^{h-1}}-1}
 =2^{-h2^{h-1}+O(h^2)} .
```

A whole mask hitting at most $h$ blocks hits between one and $h$ on some half containing a hit. Thus it suffices to count halves. For any fixed half, conditional on its restriction being nonzero, that restriction is uniform on nonzero masks there. The estimate follows by a union bound. This concerns a uniform choice on this particular projection followed by one level of coordinate submasks. A single-block choice is always enough here. The fixed-count search enumerates candidates and retains its stated polynomial guarantee for fixed $h$.

## Reproducible checks

Run `python3 -B experiments/checking_every_projected_guard_hyperplane_on_live_word_sets.py` at `802df4dca`. The [test](../experiments/checking_every_projected_guard_hyperplane_on_live_word_sets.py) checks both the kernel span and the new live set from complete truth tables.

* Five edge products on the complete four-vertex graph missing one edge have six words. All 25 masks keep the reduced promise. With and without dependent rows, all 250 recursive trials agree for tests leaving 6, 2, 1, 4 and 0 words.
* On the ten-bit comparison from `3dd7c8962` the 122 words remain unchanged after transfer. Of 86 masks, the counts at deficits zero through three are 4, 42, 36 and 4. In particular masks 2, 4 and 7 leave deficits 0, 1 and 2.
* On the eleven-bit example at $`h=2`$, 14 products occur among the 1,024 row combinations. The 255 masks from the designated projection give 48, 114, 90 and 3 children at deficits one through four. The live monomial on physical bits zero and two leaves 66 of 297 words. Mask 5 loses the budget and the recursive call indeed misses. Mask 6 returns word 5. Over all proposed projections and submasks, 67 of 384 meet the reduced promise.
* Redundant and dependent rows followed by an affine change and output mixing give two signed inputs of 1,285 clauses each. The acquired tests of degrees zero through two retain 297, 150 and 73 words. Every transfer preserved those sets. Enumerating and lifting all 297 primary words on each sign verified every original clause. The public search returned primary words 1339 and 1083 respectively.
* Four primary evaluations per entry give the projected derivative matrices on all 15 pairs through $`h=5`$. They agree with the public plane calculation, reaching dimension 161 on 167 variables. The number of masks passing the relaxed product dimension test with at least one coordinate choice is 279,013,110,574,785,990 of $`2^{64}-1`$ at four extras.
