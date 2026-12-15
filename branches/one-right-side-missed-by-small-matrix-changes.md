# A right side that every small change of a binary hash misses

December 15, 2026. Family 947. Scope of [the one-request listing procedure](all-the-survivors-of-one-requested-binary-hash.md).

## What changes when the matrix is fixed

Use $k$ signed one-hot triples, $`M=3^k`$ words, and independent uniform binary matrix entries at the critical width $`B=\lfloor\log_2 M\rfloor`$. Let $`\lambda=M2^{-B}\in[1,2)`$. A decoder receives the full public equations including the right side. Planted success means returning the actual uniform plant, with the right side computed from it. In the uniform request law the right side is drawn independently. Grant the earlier listing bound on these two laws, and the [separate counting comparison](choosing-a-hash-that-preserves-three-way-affine-choices.md) on individually supplied path rows.

**Result.** One can apply a polynomial-time rejection test to the output of any decoder. For any fixed logarithmic edit budget the test decreases planted success by less than every inverse polynomial. Yet with probability tending to one over the matrix, some right side has **exactly one survivor** and the resulting decoder can never return it by the following procedure.

* Change the coefficient matrix by at most the rank budget, guessing any right side. Allow invertible row operations and relabel the triples and their three vertices.
* Call the decoder and invert the relabelling of the candidate. Keep verified survivors of the original request. Repeat or choose later changes adaptively, each within the stated distance of the original matrix up to relabelling.

This includes every guess, even a redundant correct guess, of the earlier procedure. The conclusion is specific to direct inversion of reported words. An algorithm that derives a new word by other computation may succeed. With a polynomial-time weak decoder the rejection test preserves polynomial time. Unconditionally, enumeration followed by choosing the first allowed solution supplies a decoder of constant planted success at exponential cost. No efficient weak decoder or hardness of decoding is assumed as a conclusion.

Here is a quantitative version. Define the symmetric corank tail

```math
 p_H=\sum_{h\ge H}
 \frac{\prod_{j\ge1,\ j\ \mathrm{odd}}(1-2^{-j})}
 {\prod_{j=1}^h(2^j-1)}
 =2^{-H(H+1)/2+O(1)} .
```

Use integers $`1\le H\le\sqrt{k}/10`$. For the test below a fraction $`(1+o(1))p_H`$ of the words of a typical matrix have corank at least $H$. A fraction

```math
 (e^{-\lambda}+o(1))p_H
```

of **all** words have that corank and are alone at their right side. Both relative errors go to zero in probability. In particular these singletons give distinct missed requests under both public polarities. The matrix need not be specially constructed.

The matrix marginal is compared with [Fulman and Goldstein, Section 4, equations (20) and (21), Theorem 4.1](https://arxiv.org/pdf/1211.0504v4#page=13). We use their exponentially small total variation error, including in even characteristic. [Mikhailov, 2003](https://www.mathnet.ru/eng/dm200) treats the joint counts of hits of specified sets by a uniform random subspace. The needed change here is a relative estimate even inside **two rare, word-dependent symmetric rank events** on that same subspace. We give the argument including the collision calculation. Priority is open.

## A test independent of the vertex chart

Undo the sign flips and use the three vertices $`0,e_1,e_2`$ of each binary two-dimensional block. The forbidden vertex is $`e_1+e_2`$. Translate the right side by the constant column contribution. The two differences of columns from the first vertex give the effective matrix $A$ of size $`B\times 2k`$. Its entries are independent fair bits by the surjective linear change per triple. Write $W$ for the product of the three-vertex sets.

For a candidate $`y\in W`$, form a block diagonal matrix $`L_y`$. Its block is the sum $`uu^\top+vv^\top`$ on the two differences $`u,v`$ from the selected vertex to the others. Equivalently, with $`h=u+v`$,

```math
 L_{y,i}=\begin{pmatrix}0&1\\1&0\end{pmatrix}+hh^\top .
```

The three possibilities are invertible. Their inverses are the same three matrices in a different order. The sum of any two distinct members is the third. They have distinct nonzero diagonals. Reject a candidate when

```math
 R_y(A)=B-\mathrm{rank}(A L_y A^\top)\ge t.
```

This works even on rank-deficient inputs. It uses the actual candidate and the matrix alone. The contribution of a triple is the sum of outer products of the two corresponding column differences. Thus permuting blocks and vertices or changing the common column does not change the test. Invertible row operations give a congruence. Under a perturbation $D$ of rank at most $l$, the Gram difference is

```math
 D L_y (A+D)^\top + A L_y D^\top ,
```

of rank at most $`2l`$. Eliminating the common columns also cannot increase the edit rank. A candidate starting at $`R_y\ge H=t+2l`$ is therefore always rejected after any allowed change that preserves it. A change that loses it cannot give it back by direct inversion either.

For a full-row-rank $A$ let $K$ have rows a basis of its kernel and put $`s=2k-B`$, $`G_y=L_y^{-1}`$. Then

```math
 R_y(A)=s-\mathrm{rank}(K G_y K^\top).
```

Indeed the vectors $a$ in the left radical of the first Gram matrix correspond bijectively to the kernel vectors $`a A L_y`$ orthogonal under $`G_y`$ to the kernel. For the inverse, multiply the latter vector by $`G_y`$ to get a row in the row span of $A$. Full row rank makes the coefficients unique.

## Two rare Gram conditions in the presence of prescribed collisions

Take $`a=1`$ word or $`a=2`$ words in $W$. In the latter case suppose they differ on at least $`k/2`$ triples. Write $`G_1,\ldots,G_a`$ for their inverse forms and $E$ for the event that $A$ has full row rank and all the corresponding coranks are at least $H$. Every nonempty sum of the forms is invertible on each differing triple, hence has rank at least $k$. For one word use all triples. Their diagonal vectors $`\ell_i`$ are linearly independent. All vector spaces here are binary.

Fix a space $V$ of dimension $r$ bounded independently of $k$. Put

```math
 U=\sum_i G_i V .
```

Assume the $`\ell_i`$ are still independent modulo $U$. Then, uniformly over these data,

```math
 \Pr[E\mid AV=0]=p_H^a+o(p_H^a).
 \qquad (1)
```

**Conditioning.** Given $`AV=0`$, full row rank fails with probability at most $`2^{r-s}`$, by a union bound on nonzero row combinations. On full rank the kernel is a uniform $s$-space containing $V$. Generate it using a fixed basis of $V$ followed by $`s-r`$ independent uniform vectors. Forgetting the condition that these rows be independent costs at most $`2^{s-2k}`$ in total variation.

**The lower blocks.** First expose the cross products of each new vector against the basis of $V$ for every form. Given the cross products each new vector is independently uniform in a specified coset of $`U^\perp`$. Reveal them in order. Within the new rows we want every off-diagonal entry of each Gram matrix and its diagonal. At a new vector $z$ these are linear measurements by $`G_i z_j`$ for earlier new vectors $`z_j`$, and by $`\ell_i`$ since $`z^\top G_i z=\ell_i^\top z`$.

They give uniform independent bits unless those linear forms are dependent modulo $U$. A dependence among diagonal measurements alone was excluded. In any other proposed dependence, fix all the earlier vectors except one whose coefficient is a nonempty sum of the $`G_i`$. That sum has rank at least $k$. Restricting the source to $`U^\perp`$ then passing to the quotient by $U$ costs at most $`2\dim U\le4r`$ in rank. The probability of the proposed relation is at most $`2^{-k+4r}`$. At every stage there are at most $`2^{2s+2}`$ proposed coefficient vectors. Thus with total variation error at most

```math
 s\,2^{2s+2-k+4r}=2^{-0.1699\ldots k+O_r(\log k)}
```

the lower blocks can be replaced by independent uniform symmetric matrices, including independent fair diagonals. This is sequential coupling up to the first dependence. The bound on a bad earlier sample is under the original conditional law given the cross products, with no conditioning on previously passing.

**The leading rows.** The exposed $`r\times(s-r)`$ cross matrix is individually uniform for each form before the cosets are fixed because the form is nonsingular. Except with probability at most $`a2^{2r-s}`$, every cross matrix has full row rank. For each form, split its fixed leading Gram block by congruence into an invertible part and a radical of dimension $u$. Pivot the invertible part, translating the uniform lower block by a fixed matrix. Take a basis of the lower coordinates in which the radical cross rows begin with the identity and otherwise vanish. These $u$ rows and their $u$ partners form the invertible block

```math
 \begin{pmatrix}0&I\\I&D\end{pmatrix}.
```

Eliminating it leaves a uniform symmetric matrix of size $`s-r-u`$. In fact the inverse pivot has lower-right block zero, and the remaining coordinates had no direct pairing with the radical. All these changes operate on the two independent lower blocks separately. They preserve independence conditional on the earlier data.

The Fulman–Goldstein total variation bound is $`O(2^{-(s-2r)})`$ at these sizes. Since $`p_H^a\ge 2^{-k/100-O(\sqrt{k})}`$, all the errors are relatively negligible. This proves (1), including the case $`V=0`$.

## The factor for a singleton

Let $`\mathcal D`$ be the union of the sets $`(W+y)\setminus\{0\}`$ over the one or two chosen words $y$. Write $X$ for the number of vectors in $`\mathcal D`$ killed by $A$. The requested words are each alone precisely when $`X=0`$. With two words, the two difference sets overlap in at most $`M(2/3)^{k/2}`$ elements, since on a differing block just two of the three translated vertices are common. For fixed $r$ the falling factorial moment satisfies

```math
 \mathbb E[\mathbf1_E (X)_r]=
 p_H^a\big((a\lambda)^r+o(1)\big).
 \qquad (2)
```

To see this, count ordered tuples of distinct nonzero differences. The number is $`(aM)^r(1+o(1))`$. For independent tuples the probability of being killed is $`2^{-Br}`$. Apply (1) to their span, with the following two exceptions accounted for.

* **Diagonal relations.** Choose each difference from one prescribed translate, allowing zero for this overcount. A relation modulo $U$ writes a nonempty sum of diagonals as a sum of nonempty form combinations applied to some of the differences. An empty right side is impossible. Fix all difference vectors except one with a nonzero coefficient. On at least $`k/2`$ blocks that coefficient is invertible, so the proportion satisfying the relation is at most $`3^{-k/2}`$. All choices of translates and coefficients cost a constant depending on $r$. Thus the contribution, even ignoring $E$, is $`O_r(\lambda^r 3^{-k/2})`$.
* **Dependent tuples.** At rank $`b\lt r`$ choose a basis from the tuple and write the remaining vectors as sums of basis words. At least one such sum uses two or more distinct vectors. For any fixed translates of the basis vectors and the target, in one block the sum of two independent three-point variables has all four points in its support, each with probability at least $`1/9`$. Freeze all other summands. The chance the sum belongs to the target translate on every block is at most $`(8/9)^k`$. This overcounts by allowing unrestricted choices for basis words, and by allowing zero. The contribution at rank $b$ is at most $`O_r(M^b(8/9)^k2^{-Bb})`$. Ranks zero and one cannot give a dependent tuple of distinct nonzero vectors.

Both errors are $`o(p_H^a)`$, proving (2). Bonferroni bounds of consecutive orders now give

```math
 \Pr[E,\ X=0]=p_H^a\left(e^{-a\lambda}+o(1)\right).
```

Indeed for any target accuracy choose the orders first, since $`a\lambda\le4`$, then let $k$ grow. No uniform control of growing factorial moments is needed.

For two independent uniform words the distance condition fails with probability at most $`\exp(-k/18)`$ by the bounded sum inequality. This is $`o(p_H^2)`$. Average the one-word and two-word formulas to get first and second moments of the fraction of high-corank singleton words over matrices, imposing full row rank. Their ratio to $`p_H e^{-\lambda}`$ and its square tends to one. Relative concentration follows by the second moment inequality. Using (1) with $`V=0`$ alone gives the same concentration without the singleton condition, around $`p_H`$. Removing the full rank condition changes neither conclusion since rank fails with vanishing probability.

## Costs and controls

Take $`t=\lceil\log_2 k\rceil`$ and $`l=O(\log k)`$. Then $`H=t+2l`$ fits the proven range eventually. The rejection test can lose an actual plant only when its corank is at least $t$. By (1) this costs at most $`(1+o(1))p_t+2^{-s}`$ in average success. Even an inverse-polynomial guarantee can absorb this by halving it for large $k$. This includes the rank budget chosen in the earlier listing guarantee with inverse-polynomial error. Unfiltered exhaustive search has planted success at least $`1/(1+\lambda)`$ by the second moment of occupancy. So filtering an exhaustive search is an unconditional example with large average success.

**Choosing the right side.** Given a typical matrix, sample a uniform word until its corank reaches $H$. The mean number of such trials is $`(1+o(1))/p_H`$, hence $`2^{O(\log^2 k)}`$ here, with polynomial work per trial. A cap of order $`1/p_H`$ gives constant success. Set the right side by this word, translating back to the signed source. Its absence from every direct inverse list is guaranteed. Conditional on this sampling succeeding, it is the unique survivor with probability $`e^{-\lambda}+o(1)`$. Certifying uniqueness by direct enumeration costs up to $M$ word tests, separately. The construction proves existence even on the simultaneous request, without requiring a polynomial-time adversary to find the exceptional right side. It does not lower-bound the cost of finding one. Each missing singleton forces opposite answers at the two offsets of any fixed public mask.

**Finite full-rank control.** At $`k=5`$, $`B=7`$, $`s=3`$, choose the signed translation 285 in low-bit order. Use the seven rows with right side in the low bit

```math
 (2,16,129,2048,4096,16384,32768).
```

The only word is $4948$. The effective matrix fixes the first vertex indicator on three triples and the two remaining coordinates on each of the last two. Its kernel consists of independent differences of the two unused vertices in the first three triples. The restricted form vanishes, so $`R_y=3`$. Use $`t=1`$ and $`l=1`$ on this finite control.

The decoder searches in numerical order for the first solution passing the test. At this size a uniform matrix has full row rank with probability at least $`1-127/1024`$. For a fixed word on this event, sampling three independent uniform kernel generators with the conditioning on independence removed costs at most $`7/1024`$. Sequential exposure of their Gram matrix costs at most $`14/1024`$ by summing the one-form dependence bounds for the three rows. A uniform binary symmetric matrix of size three is nonsingular with probability $`7/16`$. Thus the chance $b$ of an allowed plant is at least

```math
 (1-127/1024)(7/16-21/1024).
```

For uniform independent right side let $Y$ count allowed solutions and $Z$ all solutions. Then $`\mathbb E Y=\lambda b`$ and $`\mathbb E Y^2\le\mathbb E Z^2\le\lambda+\lambda^2`$, by pairwise independence with the random offset. Planted success of selecting one allowed solution is exactly $`\Pr[Y\gt0]/\lambda`$ under this uniform request notation, hence at least $`b^2/(1+\lambda)\gt1/32`$.

[The screen](../experiments/a_rank_gate_for_postselected_binary_requests.py) and [the signed replay](../experiments/testing_the_gate_on_singleton_public_hashes.py) check all 1,152 one-block covariance cases. The 131,072 effective rank-one choices including repetitions give coranks one through five with counts $`86016,14336,29760,512,448`$. Each raw added row is represented, since changes of common columns affect only the translated right side. The control runs the earlier public listing procedure with 48 passes of two guesses per sign, on 19,197 names and 73,792 active clauses. The first old bit is the mask reading. Both signed completions and both wrong contradictions were checked.

| Offset | Filter | True guesses | Redundant guesses | Guesses losing the word | Declines | Rejected on original rows | Verified hits |
|---|---|---|---|---|---|---|---|
| 0 | off | 48 | 0 | 48 | 27 | 31 | 38 |
| 0 | on | 48 | 0 | 48 | 89 | 7 | 0 |
| 1 | off | 48 | 1 | 47 | 23 | 37 | 36 |
| 1 | on | 48 | 1 | 47 | 86 | 10 | 0 |

Each line accounts for all 96 decoder calls, once by guess and once by return. The rank-one override tests the obstruction. The full one-request budget at success $`1/32`$ and error $`1/8`$ here would allow rank eight and 294,912 calls. The five-triple example makes **no** assertion of failure at that rank. The growing argument puts the full logarithmic budget below the screen.

The same replay independently compared the two Gram calculations on every word for 18 full-rank seven-triple matrices and eight nine-triple matrices. Two further seven-triple draws failed full rank and were skipped in that comparison. It found 267 and 681 singleton words of corank three respectively, plus 49 of corank four at nine triples. These counts do not estimate the asymptotic error.

```sh
OPENBLAS_NUM_THREADS=1 python3.14 -B experiments/testing_the_gate_on_singleton_public_hashes.py
```

[Lean 4.19](../lean/PostselectedBinaryRequests.lean) checks the scalar relative variance, conditional fraction and edit-budget inequalities at trust zero with standard axioms. The random forms, moment comparison and asymptotic interpretation are mathematical arguments. The program checks the active sparse rows with the established disabled offsets. There is no conclusion about arbitrary search or the comparison of complexity classes.
