# When a determinant has the right signed mean at the true address

December 17, 2026. BIAS, family 947, r1882.

One can combine exponentially many row choices in a polynomial-time integer determinant. Given a uniform measured parity of the unique old word, the determinant has conditional mean exactly the target sign up to a fixed orientation. A bounded reader would be useful on the [genuine pairs](the-price-of-improving-a-prescribed-public-advantage.md). The raw integer is unbounded. Its mean square is at least exponential in the number of old clauses, regardless of how the occurrences are ordered. Even arbitrary bounded functions of polynomially many of these integers fail on a connected family for two natural order rules.

This tests the way the score is computed. Neither result bounds a reader that can inspect the same old clauses and use a different algorithm.

## The observable and the hidden word

Use a proper signed ternary formula $H$ with $m$ clauses, $`N=3m`$ literal occurrences, all names used and a unique solution $X$. The choice of $m$ in this note counts the old clauses only. Use the source and address generator at $`c=1`$ in the [power construction](a-prescribed-public-advantage-without-a-known-word-or-address.md). In the comparison reduction one can work with the old description and a single uniform payload row $P$. Remove its known affine offset in a prediction and add it back for the measured bit. Additional forced constants can be treated in the same way. An inverse-polynomial absolute signed correlation for all isolated payloads would give verified recovery by [the Walsh argument](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word).

In each clause cycle the three sites. Write $`i^+`$ for a site following $i$ and $`e_i`$ for its unit row in the full occurrence space. Put
```math
 R_i(b)=
 \begin{cases}
 e_i & \text{if its literal passes on bit } b,\\[0pt]
 e_i-e_{i^+} & \text{if its literal fails}.
 \end{cases}
```
A clause determinant is one at every passing local word and zero on the single failing word. This uses the clause part of the [private rank-two encoding](isolated-words-from-private-linear-fibers.md#a-parsimonious-rank-two-boundary), here over the integers.

Cycle the occurrences of each old name separately by a permutation $`\tau`$. Split $P$ into uniform signs $`s_i`$ on the occurrences. For each name $j$ independently require
```math
              \prod_{i\text{ using } j}s_i=(-1)^{P_j}.
```
All but the last sign of each name can be fair and independent. As $P$ itself is uniform, the joint signs are independent fair signs without conditioning. Compute
```math
        D(s)=\det\left[R_i(0)+s_i R_{\tau i}(1)\right]_{i=1}^N.
```
The bit length is polynomial by the row norm bound. A coefficient in the sign expansion chooses one of two rows at every occurrence. Conditional on $P$ the only surviving choices take a whole name cycle or leave it. The corresponding row list has been permuted on the chosen cycles. Undoing that permutation gives the literal rows at one ordinary word. Thus
```math
     \mathbb E[D\mid P]=
        \eta_X\,(-1)^{P\cdot X},
     \qquad
     \eta_X=\prod_{j:X_j=1}(-1)^{d_j-1},
                    \qquad (1)
```
where $`d_j`$ is the occurrence count. The sign is fixed across probes. It can also be removed by multiplying one sign per even cycle by minus one inside the determinant, with no change of the unconditional distribution. The derivation sums all old words. Without the unique solution promise it gives the corresponding sum over the solutions.

For any **bounded** sign predictor this comparison has a physical realization when the reduction knows the layout. In the [loop correction](when-two-affine-tags-omit-opposite-parts-of-the-measurement.md#a-physical-correction) take the two extra hidden signs to be constant. Choose an independent target high image, group mask $B$ and diagonal $i$. Correct the group parity by the diagonal times the XOR of the mask on the target and the agreement of the prediction with the actual measured bit. For a mean-zero abstention use just the group parity. On two retained readings the real separation excess over a fair substitute is the signed agreement times
```math
                 \frac{r}{2d\,2^b},
```
with the hit count, diagonal count and high width of that construction. The uniform mask cancels all nontarget contributions, also at the changed high image. Retain the original public gates and both endpoint and distance checks. Neither the layout dictionary nor unbounded score values are assumed available to an anonymous reader.

## Why linear normalization loses

Allow a nonzero scale $`w_e`$ on each candidate row $e$, complex if desired. Keep the modulus of the product of the scales on every coherent word equal to one. Equivalently the two absolute products per name agree and multiplying the common products gives one. In particular
```math
                  \prod_e |w_e|=1.
```
Write $`D_w`$ for this determinant. Then
```math
           \mathbb E|D_w|^2\ \ge\ 2^{m+1}.                    \qquad (2)
```
The bound does not require isolation. Every clause order and every fixed occurrence order is allowed.

Indeed, let $`v_e`$ be an unscaled candidate row. Give the two alternatives in row $i$ the same color $i$. Form
```math
       p(z)=\det\left(\sum_e z_{\mathrm{color}(e)}
                       |w_e|^2 v_e^*v_e\right).
```
By Cauchy–Binet the coefficient of the product of all colors is the sum of squared absolute determinants over choices of one row per color. This equals the mean square by sign orthogonality. The polynomial is homogeneous of degree $N$, with nonnegative coefficients and degree at most two in each color. It has no zero when all arguments have positive real part, since the Hermitian part of the matrix is then positive definite. The candidates include a basis.

For positive $z$, the determinant is a product over the clauses. In each clause the six vectors represent the edges of the complete graph on four vertices with the hub coordinate removed. The three spokes and three rim edges give 16 trees with minor of absolute value one. The other four triples are triangles with zero minor. Each edge occurs in eight trees. The arithmetic-geometric mean bound gives a factor at least
```math
      16\prod_{e\ \mathrm{in\ clause}} |w_e|\sqrt{z_{\mathrm{color}(e)}}.
```
Thus the capacity, the infimum of $`p(z)/\prod_i z_i`$ over positive arguments, is at least $`16^m`$. Apply [Gurvits, Theorem 2.4](https://arxiv.org/pdf/0711.3496#page=8). The squarefree coefficient is at least the capacity times $`2^{1-N}`$, since the first factor costs one and each of the rest costs at most a factor two. This proves (2). In particular the maximum absolute determinant is at least the square root of (2). One global scalar dividing every output into the unit disk therefore makes the signed coefficient exponentially small.

### Even changing all six vectors has a cost

Allow any three-dimensional complex rows per clause on its own coordinates. Require a local determinant of modulus one at every passing word and zero at the failing word. Then
```math
                  \mathbb E|D_w|^2\ \ge\ 2(3/2)^m .             \qquad (3)
```
Multiply on the right to make the three passing vectors the identity. This preserves all absolute minors of order three, since the passing determinant has modulus one. Write $T$ for the matrix of the three failing vectors. The determinant of $T$ is zero while every proper principal minor has modulus one.

The local factor contains nine pairs of complementary triples formed by using one failing vector with two passing vectors and vice versa. For a failing row $i$ replacing passing row $j$, the two minors have absolute values $`|T_{ij}|`$ and $`|\mathrm{cof}_{ij}(T)|`$. After the positive scalings the arithmetic-geometric mean bound for their two squared magnitudes contributes at least
```math
       2|T_{ij}\mathrm{cof}_{ij}(T)|
          \prod_{e\ \mathrm{in\ clause}} |w_e|\sqrt{z_{\mathrm{color}(e)}}.
```
In each row the diagonal product has absolute value one. The other two products have sum of absolute values at least one by Laplace expansion of the zero determinant. This gives 12 in place of 16 per clause. The [Lean check](../lean/ChargingPairedClauseMinors.lean) proves this step for the scaled complex entries and scaled complementary cofactors, placing each diagonal first. All three products in a row include the same positive scale, so their sum is still zero. Apply the same capacity bound.

## A way around the scale would have to find a short list

For the incidence vectors, drop the requirement that the two products of scales agree. Take positive rational scales of polynomial bit size fixed before $P$. A choice $S$ of one element per color that forms a tree in every clause contributes a coefficient with absolute value $`W_S=\prod_{e\in S}w_e`$. All other choices give zero. Let $`S_X`$ be the choice from the unique solution. If
```math
       W_{S_X} \ \ge\ \delta\left(\mathbb E|D_w|^2\right)^{1/2},
                  \qquad (4)
```
then there are at most $`\delta^{-2}`$ choices at least as heavy as $`S_X`$, including ties. An inverse-polynomial lower bound on $`\delta`$ gives direct verified recovery without estimating (1).

Use the partition matroid of the colors and the direct sum of the clause graphic matroids. A heaviest common base with a prescribed prefix is a weighted matroid intersection problem. Delete the excluded alternatives and require the full common size. [Schrijver, Theorems 41.7 and 41.8](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/Schrijver-41%3AMatIntersection.pdf#page=11) give polynomial time. For additive weights one may round the logarithms to polynomially many bits. Distinct products of $N$ positive rationals with numerators and denominators of at most $L$ bits differ in log by at least $`2^{-2NL-1}`$, by cross multiplication and $`\log(1+t)\ge t/2`$ for $`0\le t\le1`$. Powers of two reduce the individual logs to a constant plus a multiple of $`\log 2`$ and a geometrically convergent series on $`[1,2]`$. Enough precision to keep total error below a quarter of that gap preserves every strict comparison.

After reporting the optimum, partition the remaining choices by the first place they depart from it beyond the prescribed prefix. Store their optimal completions, omitting infeasible prefixes. Repeat on a heaviest stored completion. Each output needs at most $N$ new optimizations. Check consistency of the bits around the name cycles and verify the old formula. This proves the claim under (4). It supplies no scales making (4) true.

## When arbitrary postprocessing of these numbers loses

A large second moment alone says little about clipping. For the unweighted incidence determinant there is a separate obstruction. For $`h\ge1`$ put in two clauses per index
```math
           (x_i,\ z_i,\ y_i),\qquad
           (\neg x_i,\ z_i,\ \neg y_i).
```
On $`(y_i,z_i,z_{i+1})`$ impose all seven proper clauses that pass at zero. Use distinct names except for the specified coincidences. There are $`9h`$ clauses on $`3h+1`$ names. The instance is connected with at most 16 occurrences per name. The unique solution has $`x_i=1`$ and all remaining bits zero. The chain variables are $`z_1,\ldots,z_{h+1}`$. The construction can also be attached to a separate unique formula with a redundant clause on two already forced $z$ names and one of its literals.

Use the displayed clause cycles and let the first occurrence of $`y_i`$ point to the second in its name cycle. Every ordering of the other seven occurrences after these two works. For the corresponding three determinant rows indexed by the two $`x_i`$ occurrences and the first $`y_i`$, suppose the signs all equal $s$. Give the two $`x_i`$ columns the potentials $`1,-s`$ in that order. Set all other columns to zero. Only these three rows can have a nonzero value on the potential. At $`x_i`$ they read $`1-s^2`$ and $`-s+s`$. The two rims entering these columns from $`y_i`$ give $`-1+s^2`$. Hence the determinant vanishes. With fair independent signs these events have probability $`1/4`$ independently over the indices. We obtain
```math
                    \Pr[D\ne0]\ \le\ (3/4)^h.                \qquad (5)
```
Even independently uniform name cycles and independently uniform directions on the clause triples have such an obstruction. Both incoming rims are in the displayed direction with probability $`1/4`$, and the required successor in a nine-cycle has probability $`1/8`$. Including the signs gives $`1/128`$ per index. These events are independent across indices, since the orders and signs needed at the $z$ names are irrelevant. The upper bound becomes $`(127/128)^h`$.

With a fixed old formula from this family let a bounded score in $`[-1,1]`$ use $k$ such determinants on the **same** uniform $P$. For each call use one of the two order rules with a correct marginal sign split. Independence between calls is unnecessary. Replace all $k$ results by zero. The change in signed correlation is at most $`2k(127/128)^h`$ by the union bound. In particular any bounded function of the results alone, even chosen for this specific old input, has at most that absolute correlation since the zero transcript is constant and the nonzero solution makes its parity fair. With additional information the bound is relative to its own zero-transcript score. It still holds with fixed sign changes in the random signs before evaluation.

This is compatible with (1). The mean comes from a small set of draws. A reader may reorder to remove the indicated local configurations, condition its splits differently, rescale its rows, contract the forced pins, or read the solution directly on this example. The estimate leaves those options open.

## Direct numerical and signed checks

The [integer test](../experiments/testing_a_signed_determinant_at_the_true_address.py) first takes the seven proper clauses on three bits passing at word 1, in the order specified there. It enumerates all nonzero incidence minors by binary independence and computes their integer signs. The complete Walsh transform covers $`2^{21}`$ splits. The signed coefficient is 1, the mean square is 916 and the largest absolute value is 510. The determinant vanishes on a fraction $`2413/8192`$. Clipping to its sign with abstention at zero gives correlation $`217/8192`$. The best bounded function of the determinant alone gives $`433/8192`$, by summing the absolute count difference between the two hidden parities in each integer bin and dividing by the sample count.

The second test uses the first displayed pair, with the seven pinning clauses on the remaining three bits. First they pin these bits to zero. Then they change just the value of $`y_1`$ to one, exchanging one clause. Both formulas are unique. The test checks the local kernel signs and the same obstruction at two and five blocks. At one block use the [reduced signed layout](../experiments/checking_eight_equal_gains_on_the_signed_public_diagonal.py) with its fixed sign dictionary. The first aggregate is the parity on $`y_1`$ alone. After the shuffle the routine reads the nine old triples and the actual coefficients of the five XOR shares using that dictionary. It recovers the legal high images and loops from the clauses. In each print the aggregate column is 422125, with 1,110,940 variables and 4,614,860 signed clauses. Both actual words pass every original clause.

Three splits with this same parity mask give the following results. These splits were selected to show the different outcomes. The rule uses the literal sign of the determinant without the optional cycle sign adjustment.

| Occurrence mask | First determinant | Second determinant | Real separation on either | Matched |
| --- | ---: | ---: | ---: | ---: |
| 4570998 | −8 | 16 | $`15/32`$ | $`1/2`$ |
| 55963805 | 0 | 0 | $`1/2`$ | $`1/2`$ |
| 88017499 | 16 | −44 | $`17/32`$ | $`1/2`$ |

At zero the rule takes a fair group parity. In the matched calculation it keeps the same predictor and averages both readings with the changed share and downstream values recomputed. This is a finite mechanism check. The complete split law above uses a different, seven-clause instance. No unrestricted bounded score, lower bound against full source access, or complexity-class implication has been established here.
