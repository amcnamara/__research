# What a symbolic rank excess costs on the old address clauses

December 17, 2026. BIAS, family 947, r1876. Working proof.

The [common image comparison](recovering-a-power-address-from-mixed-quadratic-equations.md#extract-a-common-image) uses symbolic rank, even if one only wants the answer on the two actual words. There is a limit on the **relative excess** this inference can certify on a family of genuine prints. It allows arbitrary mixed matrices and arbitrarily many auxiliary product names of bounded degree. It avoids assuming a small [pivot](how-many-missing-polar-directions-can-change-the-signed-test.md), a hidden [matrix product](what-a-concealed-product-can-add-to-an-address-trial.md) with independent inputs, or a sparseness bound on the tests.

In particular there are instances where no such calculation on the old clauses, even after adding a false measured address, can give a constant relative excess. The remaining possible excess can still include one whole rank unit at large dimension. Equality also deserves a separate price. Neither limitation constitutes a lower bound for unrestricted signed readers.

## Old clauses and the premise used

Take the [original signed construction](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$. We use a different old contradiction. The external mathematical input is the local evaluation of [Xiao, Definition 3.1](https://arxiv.org/pdf/2612.22450v1#page=4) and [Lemmas 4.1 and 4.2](https://arxiv.org/pdf/2612.22450v1#page=7). We take this result of the preprint as a premise. Its probabilistic proof has not been independently checked here. We do not need a simulation into the Frege system of that work.

Specifically, for $`b=\lfloor\sqrt n/100\rfloor`$ sufficiently large, take the width at most three encoding on Xiao's graph $`G_b`$ of a flow modulo three with total charge one. It is impossible by summation. There are $`b^2`$ vertices and fewer than $`2b^2`$ edges. Three bits per edge specify its value. There are at most four clauses per edge and 27 per vertex. Over an extension field $K$ of characteristic two there are operators $`T_i`$ on a nonzero finite dimensional space $V$, with a subspace $U$ of dimension at least half that of $V$. Put

```math
 L=\lfloor b^{1/100}\rfloor,\qquad u=\dim U,\qquad v=\dim V.
```

Every ordered product of at most $L$ operators, applied to a vector of $U$, depends only on the **set** of indices used. Each clause violation kills $U$. This is the whole premise on the evaluation. It need not hold on all of $V$. We can extend scalars throughout.

Use [one activation, split clauses and spare sites](what-a-concealed-product-can-add-to-an-address-trial.md#a-restriction-on-the-whole-signed-trial). For a shorter old flow clause append the activation directly and use all required sign paddings. This costs fewer than $`42 b^2+1`$ old positions for the block before spare sites. On activation one clamp to zero. Keep an arbitrary disjoint proper unique payload on up to $`n/4`$ sites. Every remaining old position is a clamped spare. The unique old word gives the actual pair. Put the outer guard and markers at zero throughout the trial, or remove that circuitry.


On the same simultaneous event of probability at least $`1-2^{-k^2}`$, every proposed vector of measurements and either late endpoint admit the following substitution. Keep the payload true, put activation zero, undo the split by a literal, solve on spare sites affinely for prescribed raw measurements, and propagate through all prefixes. Later letters are constants. Thus the printed letters, including their signs, become affine in the flow variables. Axiom violations either vanish identically or are original clause violations times padding factors.

Allow additional names even in unbounded number, with substitutions of Boolean degree at most $e$, $`e\ge1`$. Their defining violations must be identities under this substitution or already kill $U$ in the charged degree. This includes all pair names on printed letters at $`e=2`$. Use binary polynomial calculus through cap $`d\ge3`$, $`ed\le L`$. Every line after substitution kills $U$. Indeed, ordered operator products of total degree at most $L$ act there just like multiplication of Boolean polynomials followed by evaluation. To multiply a line, put the multiplier on the **left**, then reorder on the original input vector. A parent in a multiplication has room for one more name. At each step use the current polynomial, so that cancellation can be used repeatedly.

## What the inference must supply

Let $`F(y)`$ be an arbitrary matrix of affine forms, with $c$ columns, over a field contained in $K$ after extension if necessary. Its rank over the rational functions of **formal independent** arguments is $R$. Take $Y$ to be affine expressions in the available names. Let $`Z(Y)`$ denote a matrix of lifts, also affine in available names, with $w$ columns. It can use further names outside $Y$. Suppose that on this address trial the lines

```math
                    F(Y)Z(Y)=D
```

are certified through cap $d$, where $D$ is constant of rank $w$. The symbolic rank here is exact. In particular the hypothesis includes the forced columns of $`J^\top L'J`$ in the common image calculation with $`F=J^\top`$, including any independent set collected across many choices of $`L'`$. The rank of a specialization that happens to be singular gives no upper bound on $R$.

For any positive integer $a$ with $`3ae\le L`$ we have

```math
                   w^a u\ \le\ 2 R^a v.                      \qquad (1)
```

Thus $`w\le 4^{1/a}R`$. In particular, for fixed $e$ the possible relative excess at positive $R$ is at most $`O(n^{-1/200})`$. The inequality is simultaneous in all the matrices and the trial values.

## Coefficients near a generic point

Homogenize $F$ by an extra formal variable set to one in $Y$. This preserves the generic rank, by inverting the extra variable and rescaling. Let $q$ be an independent generic point, used as a scalar in the extended field. In this section $Y$ may first be treated as formal. Set

```math
                   H(t)=F(q+tY).
```

Over formal power series factor $`H(t)=C(t)B(t)`$ through $R$ coordinates. For $`R=0`$ the matrix is identically zero. Otherwise take $R$ columns independent at zero as $C$, select $R$ rows making their submatrix $A$ invertible there, and take $`B=A^{-1}H_{\rm rows}`$. This is exact by the vanishing of the larger minors. Every coefficient of index $j$ in either factor has degree at most $j$ in $Y$. Indeed the constant term of $A$ is invertible and the positive part is linear in $t$ and $Y$, so the usual inverse recursion gives this bound. Tensoring the factorization with itself $a$ times preserves the coefficient bound by addition of indices.

Form the two factors

```math
       Q(t)=C(t)^{\otimes a},\qquad
       P(t)=B(t)^{\otimes a} Z(Y)^{\otimes a}.
```

These are ordinary Kronecker products of polynomial matrices. After substitution the entries of each coefficient are evaluated as operators on the **same** space $V$. There is no tensor power of $V$. Use any fixed monomial order for this evaluation.


Write $`P_j,Q_j`$ for these operator blocks. In coefficient $l$ of the composition, each product has total degree at most $`(l+a)e`$ after substitution. So for $`a\le l\lt 2a`$ we may multiply in this order on the copies of $U$ and the result is the ordinary coefficient of $`H(t)^{\otimes a}Z(Y)^{\otimes a}`$, evaluated there. Consequently

```math
 \sum_{j=0}^l Q_{l-j}P_j\big|_{U^{w^a}}
    =
 \begin{cases}
      D^{\otimes a}\otimes I_U & l=a,\\[0pt]
      0 & l\gt a.
 \end{cases}
```

Here $`I_U`$ is inclusion into $V$. Above $a$ the product has no term. At $a$ take the top term of every factor and use the certified equations. In a product of $a$ entries the difference from the constant product telescopes into terms with a certified zero on the right and other factors on the left, within $`2ae`$. This step uses the final equations with their own degrees even when deriving one of them took the whole proof budget.

Now feed $a$ input slots, numbered from zero, through the coefficients of $P$ by convolution. Keep the first $`2a`$ intermediate slots. Apply the coefficients of $Q$ and read slots $a$ through $`2a-1`$. Input $j$ contributes to selected output $`a+i`$ by the product coefficient at $`a+i-j`$. For $`j\lt i`$ this is zero, and for $`j=i`$ it is injective. Thus the first map is injective, by taking the largest nonzero input index. The intermediate dimension gives

```math
                   a w^a u\le 2a R^a v,
```

as claimed. The proof never composes a vanishing coefficient with a new input operator on its right. [ShortProductsAndSymbolicRank.truncated](../lean/ShortProductsAndSymbolicRank.lean) at `83069f98d` verifies the dimension comparison from the coefficient equations, including the truncated convolution, with `truncatedSpace` allowing an arbitrary input subspace. This is a partial formalization. The construction of the factors, evaluation and use of the preprint are mathematical arguments here.

## A price at equality

Change constant output coordinates so that $`D=(I_w,0)^\top`$ in block notation. Let $`F_0`$ denote $F$ modulo the first $w$ output coordinates and $p$ the remaining number of rows. For positive $w$ define two ranks on arrays of starting vectors

```math
 \rho=\mathrm{rank}\big(F_0(Y):U^c\to V^p\big),\qquad
 \sigma=\mathrm{rank}\big(F_0(Y)^\top:U^p\to V^c\big).
```

Transposition is on the scalar entries **before** evaluation. These ranks need not be identical. Then

```math
   w^a u+a w^{a-1}\max(\rho,\sigma)\ \le\ 2R^a v.            \qquad (2)
```

To prove the first bound allow the lift on the right of $`B(t)^{\otimes a}`$ to have additional columns. Besides the old product use every product with one slot replaced by the identity on the $c$ coordinates. The degree estimates persist. The coefficient at $a$ on the old input gives $`w^a u`$ independent dimensions in the all-first output. With a free slot, project the corresponding output slot onto the remaining coordinates and all others onto the first coordinates. Only that free position contributes. Its projection consists of $`w^{a-1}`$ copies of $`F_0(Y)`$ on starting vectors. The certified identities in the other positions can still be used on the right after reordering. The displayed lower bound on the rank of this coefficient follows. In the time argument restrict each input to a complement of the kernel of that coefficient on the starting space. The injective diagonal conclusion applies without any other change.


For $`\sigma`$, use $`H(t)^\top`$ and multiply on the left in each output slot by the vertical concatenation of $`Z(Y)^\top`$ and $`I_c`$. There is no lift on the right. The intermediate dimension is unchanged. In each position the top term has two parts, $`D^\top`$ and $`F(Y)^\top`$, on starting vectors. Take as inputs the products of first coordinates and those with just one remaining coordinate. Project the outputs first to all upper parts, then to one lower part at each possible location. The all-upper projection on the original inputs is the identity inclusion and kills every new input. Each one-lower projection on the new inputs sees only the matching new position, giving $`w^{a-1}`$ copies of $`F_0(Y)^\top`$. Again these identifications are applied to the complete product on starting vectors. They give the second bound.

At $`w=R\gt0`$ the two ranks are at most $`3Ru/a`$. There is also a useful way to charge follow-up deductions. Consider any number of equality tests indexed by $j$ whose lift identities were all established **before** taking their new inferences. For test $j$ use the remaining rows in $`r_j`$ independent combinations, taking every coefficient of each chosen row as a new equation. They can instead be covered by $`c_j`$ combinations of columns, taking every entry of each. Use either description whenever it suffices. On $U$, imposing a whole row costs codimension at most $`\sigma_j`$ in the common kernel, and a whole column costs at most $`\rho_j`$. Intersect the kernels and apply the degree argument on the surviving subspace. Thus no further closure at cap $d$ can refute if, for example,

```math
                   3\sum_j R_j\min(r_j,c_j)\lt a.
```

Use only the available cover in this expression. This last sufficient condition is small enough that the ordinary minor argument can be stronger. Equation (2) also gives a quantitative conclusion for large matrices where it does not force vanishing.

## What is excluded on the signed pair

One can try any number of tests on the old clauses and the rest of the signed formula using the original degree closure. If rejection requires $`w\gt4^{1/a}R`$, all these tests abstain on the simultaneous span event. This also applies if the choice only depends on the failure of such tests, including the limited subsequent closure just priced. For scores in $`[-1,1]`$ using the proposed reading only through those decisions, the absolute difference of the real and independently substituted means is at most $`2^{1-k^2}`$. There is no union cost over proposed readings. This is below the [signed comparison scale](../metrics/2026-12-17-rp-gap.md#the-exact-comparison).

The bound permits a small excess at large rank, unrestricted use of other observables, and new arguments that use the original clauses differently. In particular, recognizing the activated contradiction by its exact flow encoding can invalidate the false branch directly. This family is a limitation of one inference and gives no unrestricted class separation.
