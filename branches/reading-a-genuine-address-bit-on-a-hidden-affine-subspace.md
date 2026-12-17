# Reading a genuine address bit on a hidden affine subspace

**A sufficient score.** Some candidate quadratic tests lose all signal in every ordinary signed count. One can still predict the measured bit if the clauses give a large enough affine set on which all tests take their intended values. The algorithm below does not need that set as input. Getting the tests from arbitrary old clauses is open.

At the [old source of the power address](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), write $`X=(1,x)`$ for the unknown unique padded word and $Q$ for the sum of the public affine shares in one chosen position of the measurement. For this reduction the generator keeps the layout. A procedure that takes just the anonymous ternaries has a different input. Allow the public construction below to use the old formula, all print coins and $Q$. It cannot use $x$.

Suppose the construction returns an explicit list $`F_1,\ldots,F_a`$ of binary quadratic functions on $`V=\mathbb F_2^N`$, including affine terms. Write $`A_i`$ for their alternating polar matrices and let

```math
 \rho=\mathrm{rank}_{\mathbb F_2(S_1,\ldots,S_a)} \sum_i S_i A_i,
 \qquad D=N-\rho/2.
```

Assume there exists an unknown affine subspace $`t+U`$ of dimension $D$ with

```math
 F_i(t+u)=b_i\quad (u\in U,\ 1\le i\le a).
```

Suppose a public computation from $b$ returns $`QX`$. Charge all inputs, computations and random tapes at polynomial cost. A useful special case takes $b$ to be the entire original word. The dimension condition is on the auxiliary variables of the tests. Uniqueness of the old solution by itself gives no such condition.

Then a bounded randomized algorithm given only the forms recovers all $b$ with probability at least $`7/8`$. With a supplied maximizing combination of the polars over a binary field of polynomial order the recovery is deterministic. This holds even if every nonempty binary combination has zero signed count. In particular if the hypotheses hold on every unique source and print, the signed test on proposed address $z$ returning $`(-1)^{z_j+\widehat b}`$ for the prediction $`\widehat b`$ at position $j$ has true mean at least $`3/4`$ and independent uniform mean zero. Restricting to the good core loses at most twice its failure probability in the difference of means. A public coin test for distinctness can also be applied to both sides, multiplying the guaranteed margin by its constant passing rate when the hypotheses apply on the passing draws. This suffices for [one-sided extraction and verification](recovering-the-old-word-from-shifted-address-pairs.md). There is no conditioning on a successful prediction. In particular, if producing the forms is itself unreliable, a guarantee on the probability of a correct output needs to charge all erroneous predictions.

## The two operations on regular forms

Every $`A_i`$ vanishes on $`U\times U`$ by taking two differences. Thus $U$ remains isotropic for every polar combination after any scalar extension. For an alternating matrix of rank $r$, an isotropic subspace has dimension at most $`N-r/2`$, by quotienting its radical. Equality forces inclusion of that radical and equality with the orthogonal space. This proves the upper bound $D$. Only the polar identities will be extended. Constancy of a Boolean quadratic on binary points need not extend as a polynomial identity.

First, for a binary quadratic $G$ with nonsingular polar in even dimension $n$, constant on $`t+U`$ with $`\dim U=n/2`$, its sign recovers the value,

```math
 2^{-n/2}\sum_z(-1)^{G(z)}=(-1)^{G(t)}.
```

Every other coset cancels by the nonzero linear character left on $U$. Compute this sign bit $`\sigma(G)`$ in polynomial time by splitting off paired directions. For an orthogonal pair block written $`xy+ax+by`$ the signed sum is $`2(-1)^{ab}`$. Count the global constant once. This includes dimension zero.

Second, consider binary forms $G,H$ constant on a common affine subspace of half the ambient dimension, with polars $C,B$. Assume $`A=C+sB`$ is nonsingular at some extension scalar $s$. Set $`T=A^{-1}B`$. The extended direction space $U$ is invariant under $T$ since $B$ vanishes on its pairs and $`U=U^{\perp_A}`$. The map $T$ is self-adjoint for $A$. Split into

```math
 K=\ker T^n,\qquad I=\mathrm{im}\ T^n.
```

The kernel chain has stabilized by $n$, so the two spaces are complementary. They are orthogonal for $A$, hence also for $B$ and $C$ by invariance. The restrictions of $A$ to both are nonsingular. The restriction of $C$ to $K$ is nonsingular by $`C=A(1+sT)`$ and nilpotence there. That of $B$ to $I$ is nonsingular by invertibility of $T$ there. The same kernel and image decomposition on the invariant space splits $U$. Both projected spaces have half the corresponding dimension since each is isotropic and the dimensions add up.

Both spaces can be computed over the binary field. Iterate

```math
 K_0=0,\qquad K_{j+1}=\{v:Bv\in C K_j\}.
```

The extension of $`K_j`$ equals $`\ker T^j`$ by induction. Indeed $`1+sT`$ preserves and maps this kernel onto itself, so $`CK_j=AK_j`$ there. Then $I$ is the $C$-orthogonal of $`K_n`$ by the nonsingular restriction and the dimensions. All splittings just proved descend to the binary points by linear algebra. In particular each projection of $`t+U`$ is obtained by freely varying the corresponding part of $U$ with the other part fixed. Orthogonality implies that $G$ and $H$, restricted to either block through zero, are constant on the corresponding projected affine space.

This gives two uses.

* From such a regular pair $`G,H`$ build a known nonsingular form on the same space by adding $`G|_K`$ and $`H|_I`$ in the split coordinates. It is still constant on $`t+U`$.
* Given any such nonsingular $G$ and a target $H$ constant on the same affine space, split again with $`s=0`$. On $K$ both $G$ and $`G+H`$ have nonsingular polar. Read

```math
 H(t)=H(0)+\sigma(H|_I)+\sigma(G|_K)+\sigma((G+H)|_K).
```

The term $`H(0)`$ restores the constant lost when adding two restrictions through zero. The split can be different for every target.

## Reducing a maximizing pair with a radical

Suppose among all the binary forms constant on a common affine set we have two with polars $C,B$ such that $`A=C+sB`$ attains the upper dimension bound with this set, possibly with a radical. Write each element of a basis of the extension radical in field coordinates. Let $E$ be the binary span of all the resulting binary vectors. We have $`E\subseteq U`$ since the extension radical is contained in the extension of $U$. Whenever the radical is nonzero, $E$ is nonzero.

For each $e$ in a basis of $E$ and **every** form $F$ impose the affine equation $`F(z+e)=F(z)`$. The solution set contains $`t+U`$. Its direction space contains $E$ and on it the polars pair $E$ to zero. Consequently the forms factor through the quotient by $E$ on this affine set. Take any affine section of that quotient and substitute in all forms. The new hidden affine set has dimension $`\dim U-\dim E`$. Its direction still attains the upper bound for the new $`C+sB`$. Otherwise, over the extension one could take a larger isotropic space for that one alternating matrix by splitting it into pairs and radical. Its inverse image among the restricted directions would be larger than the original upper bound. No simultaneous search is used in this argument.

Each iteration drops the ambient dimension. At the end the chosen pair is regular, possibly in dimension zero. The first operation after splitting then constructs a nonsingular form and the second reads every target. This step only requires the two forms attaining the dimension bound together over the extension, even when their separate signed counts vanish.

## Obtaining the two forms

Choose a binary field of degree $d$ with $`8(N+1)\le 2^d\lt16(N+1)`$ and represent it on powers of a root $s$ of an irreducible polynomial. The polynomial can be found by exhaustive monic trial division within polynomial time at this degree. Draw independent uniform field elements

```math
 \alpha_i=\sum_{j=0}^L p_{ij}s^j,\qquad L=d-1,\qquad p_{ij}\in\mathbb F_2.
```

With probability at least $`7/8`$ the rank of $`A_*=\sum_i\alpha_i A_i`$ equals $`\rho`$. A nonzero maximal minor has total degree at most $N$. Its vanishing probability is at most $`N/2^d`$ by conditioning on the leading coefficient in the last variable, inducting on the remaining variables and applying the univariate root bound. All larger minors are identically zero.

Introduce $`y,u_0,\ldots,u_L\in V`$ and $`z_1,\ldots,z_L\in V^*`$. Define two **binary** quadratics by the formal identity

```math
 H_0+S H_1 =
 \sum_{i,j}p_{ij}\big(F_i(y+u_j)+F_i(y)\big)
 +\sum_{j=1}^L z_j(u_j+S u_{j-1}).
```

Keep all $`F_i(y)`$ as targets. On the hidden set

```math
 y\in t+U,\quad u_j\in U,\quad z_j\in\mathrm{Ann}(U)
```

the two new functions are zero, and the targets have the desired values. This set has dimension $`2D+LN`$ in ambient dimension $`2(L+1)N`$. Therefore any combination of the two polars has rank at most $`2LN+2\rho`$.

At $`S=s`$ the rank reaches that bound on the good draw. Change variables to $`u_j+s u_{j-1}`$ for $`j\ge1`$, retaining $`u_0`$. These new variables pair nonsingularly with all the dual variables, contributing $`2LN`$. The remaining rank is the rank on $`y,u_0`$ with $`u_j=s^ju_0`$ and dual variables zero. Indeed the dual variables have no couplings to the retained ones, so adding dual directions clears all cross terms to the eliminated pairs without changing the retained block. Its polar is

```math
 \begin{pmatrix}0&A_*\\ A_*&*\end{pmatrix},
```

of rank at least $`2\rho`$ by the off-diagonal minor. This proves the claim using the previous two steps. All calculations take polynomially many operations on polynomially many bits. Use arbitrary fallback bits on inconsistent equations or a failed nonsingularity check. Even a bad draw cannot exceed the time bound. If the expected dimension is supplied, a rank check can also reject samples below the required rank before further work. The conclusion gives a uniform algorithm conditional on constructing the tests.

## What the bound excludes

The value vector is intrinsic even if the affine set is not unique. For two such sets take a maximizing polar over an extension and write $`W=U\cap U'`$. The sum $`U+U'`$ extends to the orthogonal of $W$ for that polar, since both directions contain the radical and equal their own orthogonals. Subtract the two affine difference identities on $W$ for every $`F_i`$. They give $`t+t'\in W^\perp`$ after extension, hence $`t+t'\in U+U'`$ over the binary field. The sets intersect.

There is also a restriction on using independent choices among three different locations to encode successive clauses. Allow three common isotropic spaces $`U_i`$ of dimensions $`D-d_i`$. Put

```math
 P=\sum_{i\lt j}(U_i\cap U_j),\quad
 Q'=\bigcap_{i\lt j}(U_i+U_j),\quad
 S=\sum_i U_i,\quad T=\bigcap_i U_i.
```

Then $`P\subseteq Q'`$ and $P$ is orthogonal to $`Q'`$ for every polar. Hence

```math
 M=P+(U_1\cap Q')
```

is common isotropic and lies between the two. Its dimension is $`\sum_i\dim U_i-\dim S-\dim T`$. Indeed the three pair intersections in $P$ cost two overlaps of dimension $`\dim T`$. Intersecting $P$ with $`U_1`$ leaves exactly the sum of the two pair intersections involving $`U_1`$, and $`U_1\cap Q'=U_1\cap(U_2+U_3)`$. Since $S$ and $T$ are orthogonal for a maximizing polar with radical dimension $`N-\rho`$, their dimensions sum to at most $`2N-\rho=2D`$. Thus $`\dim M\ge D-\sum_i d_i`$. At zero deficit this preserves maximality. Every fixed vector in two choices is still present and every given linear functional vanishing on two choices still vanishes. In particular if each of three linear tests must vanish off its own chosen location, realizing all three choices at maximum dimension also permits all three tests to vanish at the level of directions. This obstructs imposing a nonzero choice by those tests alone. It says nothing about freely chosen affine offsets. The independent check by `306e` reached the nonsingular majority restriction as well.

Relaxing the dimension by one is dangerous even without such encodings. For $`u,v\in\mathbb F_2^n`$ the output $`(u\cdot v,u)`$ has $`D=n`$. Each nonzero $u$ gives two labels with affine sets of dimension $`n-1`$. Yet the signed sums with masks $`(1,p)`$ are all positive and equal, so as a table in $p$ they reveal only the zero word. Knowing typical ranks or abundances cannot justify extending this sufficient score to all those labels. More generally, [Bei, Chen, Guan, Qiao and Sun, Theorem 3](https://arxiv.org/pdf/1904.03950#page=5) encode graph independent sets by the dimension of an isotropic space. That result concerns arbitrary requested dimensions. Here the dimension must attain the upper bound from a single generic polar, and we recover the label without outputting directions.

## Control with no ordinary signed signal

In [the exact test](../experiments/lifting_a_hidden_flat_in_the_address_sign_test.py), choose one pair $`u_l,v_l`$ for each nonzero $a$-bit vector $l$. Let $C$ multiply by a primitive element over the degree $a$ binary field with $`a\ge2`$. Scramble the affine coordinates of

```math
 F=b+\sum_{l\ne0}(l u_l+C l)v_l .
```

The directions with $`v=0`$ give the required dimension since the generic polar has full rank. Every nonzero binary mask $`\lambda`$ has a position with $`\lambda l=0`$ but $`\lambda C l=1`$. Otherwise $`\lambda C=\lambda`$, impossible. The resulting free linear term makes every such signed sum zero, so the complete histogram is uniform. A singular version adds two free coordinates and pairs one of them with $`v_{e_1}`$ in the first output. This preserves the same cancellation since a witness position $`l=e_1`$ for that cancellation requires the first mask coefficient to be zero. The larger set $`v=0`$ still attains the bound, by the original polar minor.

Run directly with `python3 -B experiments/lifting_a_hidden_flat_in_the_address_sign_test.py`. The code uses supplied maximizing coefficients given by the field basis. At $`a=2,3`$ it recovered all 24 labels over the two versions and all requested affine readings, with 136 vanishing nonempty signed counts. The regular splits were $`16+8`$ and $`44+40`$. Sixteen of 28 further affine checks required repeated reductions by radicals. Direct enumeration checked 70 signs, and the deficit-one control at $`n=5`$ gave 62 competing labels of mass $`16/1024`$. These are tests of the conditional score. They do not produce the tests from an arbitrary unique old instance.
