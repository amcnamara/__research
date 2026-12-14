# Testing public filter masks on evaluation tensors

This is an independent check of [the list of bounded-rank masks](short-lists-of-hidden-equations-from-affine-identities.md) at `fde2c3f9`. Two consequences follow.

* The linear space enumerated at a successful projection needs dimension at most $`2+\binom t2`$. This is sharp for the given promise, which includes inconsistent systems.
* The same affine identities can strengthen the sufficient condition for [the public cubic calculation](reading-a-mixed-public-equation-from-affine-support-identities.md) at `da4767e8`. A four-bit example separates the two conditions. Adding more variables makes the desired mask's rank grow without losing the separation.

The algorithms take only the public equations after signed parsing. The extra descriptions below serve to prove coverage. This check grants the existing filter once a valid binary base has been separated.

## A dual check of the rank

Work over the binary field. The output vector $F(x)$ consists of the $m$ public Boolean quadratics evaluated on $n$ input bits. A mask $`\mu`$ is a linear functional on their span when it kills the row dependencies, equivalently when it belongs to the span of the output vectors $F(x)$. Let $K$ be the space of affine multiplier tuples $p$ with $`\sum_i p_i F_i=0`$, and put $`A_\mu(p)=\sum_i\mu_i p_i`$ on $K$. Write $`\widehat x=(1,x)`$. Form

```math
 W=\mathop{\mathrm{span}}\nolimits_x F(x)\otimes\widehat x,\qquad
 D_\mu=\{v:\mu\otimes v\in W\}.
```

Every row defining $K$ by evaluation is an indicated tensor. Thus $`W=K^\perp`$ and $`D_\mu=(\mathop{\mathrm{im}}\nolimits A_\mu)^\perp`$. In particular the rank is the dimension spanned by the $n+1$ remainders of $`\mu\otimes e_i`$ modulo $W$. This is a truth-table test independent of the monomial multiplication code. For an implementation without enumerating the cube, the rows of weight at most three in $x$ span the same $W$. Each entry has degree at most three, so a linear form on the tensors vanishing on these rows vanishes identically by Boolean interpolation.

## A smaller dimension limit for a successful guess

Grant the product-basis promise of the parent. Choose an independent basis of products $g=LM$ for the base $T$, with at most one extra independent equation in the public span. Enlarge the target image to a $t$-space $U$ in the affine forms, capping $t$ by $n+1$. A product is internal when $1+L,1+M$ are both in $U$. From every other product select one such factor outside $U$. As in the parent, a separating evaluation $`\pi`$ is injective on $U$ and keeps each selected factor outside $`\pi(U)`$.

If $`1\notin U`$, also separate the constant one from $U$. The same field size suffices. In the one-extra case there are at most $m-1$ external factors, so including the constant and the injectivity tests gives fewer than $(m+1)2^t$ nonzero polynomials of degree at most $n$. When all rows are products, designate one independent row as the extra first. The zero span has no nonzero masks. The identity projection also suffices when used in place of a field evaluation.

Let $C$ be the space of dependency-respecting functionals $`\nu`$ for which $`\pi A_\nu(K)\subseteq\pi(U)`$. As in the parent, every member of $C$ vanishes on all external generators. Indeed multiplying a row expression for $g$ by its selected factor gives a relation. A functional taking value one on $g$ would put that factor into its image.

Let $H$ be the span of the internal generators. The following bounds count the dimensions available to the restriction of $C$ to $H$.

* If $`1\in U`$, take a basis of $U$ starting with one. The internal products belong to the span of the constant, the remaining $t-1$ forms and their distinct pair products. This gives $`1+\binom t2`$ dimensions.
* If $`1\notin U`$, the internal products lie in the span of one, $U$ and the $`\binom t2`$ pair products of basis elements of $U$. Every $`\nu`$ kills $`H\cap U`$. For any $g$ in that intersection, the relation $(1+g)g=0$ would otherwise put $1+g$ in the image, impossible because $`\pi(1)\notin\pi(U)`$. The dimension of $H$ modulo $`H\cap U`$ is at most $`1+\binom t2`$.

Allowing one extra coordinate gives **$`\dim C\le 2+\binom t2`$**. Therefore one may skip larger spaces in the projection algorithm. As before, skipping an oversized guess never certifies completeness at that projection. The published program uses its original larger bound.

### A sharp family

For $`t\ge1`$ use all squarefree monomials of degree at most two on $t-1$ coordinates, including the constant, and add $`q=y_1y_2+y_3y_4`$ on four fresh coordinates. The monomials are products. Take $U$ to consist of all affine functions of the first coordinates.

In any affine identity the multiplier of $q$ is zero. Cubics with three fresh variables first force all its fresh linear coefficients to vanish, since multiplying by each $`y_i`$ produces a distinct triple from the opposite pair. Cubics containing a fresh pair and an old coordinate then force its old linear coefficients to vanish. The fresh pair terms force its constant to vanish. By independence of the old monomials, no remaining multiplier can involve any fresh variable. Thus every mask has image in the same $U$, and all $`2+\binom t2`$ coordinates are free at this guess. At $t=0$ the rows $1,q$ have no affine relation, giving dimension two again. This proves sharpness for this projection-space bound. The constant equation prevents a solution. Removing the constant for $`t\ge1`$ gives a consistent example one dimension smaller.

## Using the annihilator to recover a mixed equation

Let $`\mu`$ now be the true mask and define $R$ by $`F(x)=\mu`$. Every point of $R$ has $`\widehat x\in D_\mu`$. Call any $x$ with $`\widehat x\in D_\mu`$ a formal point for this test. It need not be a rejected word.

For a coefficient selector $c$ write $`f_c=c\cdot F`$ and $`\lambda=c\cdot\mu`$. Write $`B_F(u,w)=F(0)+F(u)+F(w)+F(u+w)`$ for the polar vector. The cubic calculation of `13ec` spans the Boolean functions

```math
 P_{x,y,w}(c)=f_c(x) f_c(y)\,c\cdot B_F(x+y,w).
```

Suppose $z,z'$ are formal points. Pick sets of inputs $S,S'$ expressing $`\mu\otimes\widehat z`$ and $`\mu\otimes\widehat {z'}`$ as sums of evaluation tensors. Contraction gives $`\sum_{x\in S} f_c(x)=\lambda`$ and $`\sum_{x\in S} f_c(x)x=\lambda z`$, and likewise for $S'$. By bilinearity,

```math
 \sum_{x\in S,\ y\in S'}P_{x,y,w}(c)
       =\lambda^2\,c\cdot B_F(z+z',w).
```

Consequently **it suffices that $`\mu`$ lie in the span of these polar vectors for formal pairs**. Adding the corresponding functions gives $`\lambda^3=\lambda`$. This recovers the mask by the same public cubic calculation. Its uniqueness follows because each such function vanishes on every selector defining an affine product, whose preimages span the kernel of $`\lambda`$ under the stated promise. No mask or formal point is given to the algorithm. The use of all inputs here is an identity in the public span. The bounded-weight evaluation argument of the [cubic reader](reading-a-mixed-public-equation-from-affine-support-identities.md) still applies since $P$ has separate degrees at most three and combined degree at most five in $x,y$.

### The two criteria differ even at growing rank

Index words by $a+2b+4c+8d$. Start with

```math
 T_1=bc,\quad T_2=a(1+b),\quad T_3=(1+a)(1+c),
 \qquad q=b+ac+d+ad+bd .
```

Use these three base equations and one filter $q$. The base forces $a=b=1+c$ and $q$ there equals $a+d$. The rejected words are 3 and 12. The accepted words are 4 and 11. Set $`\mu=(0,0,0,1)`$. For the only nonzero rejected difference, 15, the first three polar entries on $w$ are $`w_b+w_c,w_a+w_b,w_a+w_c`$. If they vanish then $`w_a=w_b=w_c`$, making the last entry zero too. Thus the span from actual pairs misses $`\mu`$.

For the formal comparison the following rows give the required sums of tensors.

| Formal point | Inputs summed |
| ---: | --- |
| 0 | 0, 2, 8, 10 |
| 11 | 1, 3, 5, 9, 13 |

For instance the second list has output vectors encoded as $2,8,10,2,10$. Their sum is eight and the sums over each input bit equal eight times the corresponding bit of 11. Now 3 is an actual rejected point and $`B_F(3+11,1)=B_F(8,1)=\mu`$, using bitwise addition. The formal comparison succeeds.

For each of $k$ extra bits $`z_i`$ add $`az_i,bz_i,dz_i`$ to the base. Rejected words have all the new bits zero. The accepted core 4 has them free, and core 11 has them zero. The actual polar test still fails on projection to the original outputs. The formal certificates extend with zero new inputs, and the same single polar column works. The desired rank is exactly $k+1$. Indeed the four formal points $0,3,12,11$ with zero suffix are affinely independent, so the annihilator has dimension at least four. In the other direction the following identities put $a+b$ and every $`z_i`$ into the image.

```math
 \begin{aligned}
 (a+b)q &= bT_3+(1+a)T_1+cT_2,\\[0pt]
 z_i q &= (1+d)bz_i+(1+a)dz_i+caz_i.
 \end{aligned}
```

These forms are independent. No fixed rank cap therefore lists the desired mask throughout this family. Another mask could still yield a solution. No lower bound on general assignment search follows.

## Verification

For the formal-point calculation, [PairPolarsFromEvaluationTensors](../lean/PairPolarsFromEvaluationTensors.lean) checks the double sum at a fixed selector. In `contraction`, $f$ is $`f_c`$, $l$ is the linear form $`x\mapsto c\cdot B_F(x,w)`$ and the two list summaries are exactly the constant and $l$ coordinates of the tensor equations. The proof allows arbitrary lists and repeated points. `recovery` combines any list of polar contributions summing to the desired bit. Both declarations passed Lean 4.19.0 with `--trust=0 -DwarningAsError=true` and no axioms. The dimension bound, tensor characterization, existence of the representations and completeness of the cubic calculation remain mathematical arguments. The [captured search](../metrics/lean-search-benchmark/captures/pair-polars-from-affine-evaluation-tensors.json) located a [single-list parity lemma](../lean/SevenCornerDomainTransform.lean). The earlier [pair telescope](../lean/AffineSupportFromPairsOfRejectedWords.lean) assumes individually flat evaluations. Here only the two summaries are fixed.

The [checker](../experiments/check_public_filter_masks_by_truth_table_contractions.py) at `5807a0b0` grants the [stacked rank control](../experiments/checking_projection_collisions_against_an_affine_rank_oracle.py). It independently ran the following tests.

* All 816 multisets of three Boolean quadratics on two bits, including dependencies, unary rows and constants. For each one, enumerate the 512 triples of affine multipliers, retain identities by pointwise evaluation and compare all ranks with the tensor test. The published deterministic list agreed on all 3,264 calls at caps zero through three.
* On the signed 352- and 348-clause product controls of `8c12b067`, all 31 mask ranks were checked from the actual equations, then with one repeated row, one sum and one zero row appended. At rank two each original list had five candidates and only mask 31 yielded a word.
* In the sharp family the ranks of the evaluation rows verify the common image containment through $t=6$. At six the list contains all 131,071 nonzero masks.
* On the growing example replace every base row by its sum with $q$, keep $q$, change the input chart and apply the signed printer. For $k=1,2,3,4$ use seeds 7, 29, 37, 3. Both signings at each size gave exactly eight formal points and two actual rejected words. The desired mask was all ones. Both the full cubic call and the [public reader](../experiments/separating_a_public_equation_by_affine_closure_of_its_support.py) recovered it. All eight original signed words passed on 209, 364, 506 and 856 clauses per sign respectively. This tests the signed witness stage of the public address route. The downstream address transfer remains a separate premise.
