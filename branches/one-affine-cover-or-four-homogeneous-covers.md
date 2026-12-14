# One affine cover or four homogeneous covers

**The deterministic expansion can be parsimonious.** Given old affine systems on $d$ common coordinates, the [new checks](../experiments/a_unique_cover_after_deterministic_expansion.py) give exactly one cover above every old cover. A cover means a pair of field words with no simultaneous zero. With homogeneous input and output they give exactly four. Four is the minimum possible universal factor for separate linear projections of the two enlarged kernels when the quinary projection has positive nullity.

The [earlier equal counts](counting-every-cover-of-the-same-demand-pair.md) can be exponentially large. Here the length, the two nullities $`N/100`$ and the public support lower bound $`N^{c/(4c+2)}/64`$ are all unchanged. For the [fixed public affine matrices](one-uniform-pair-for-all-clause-activations.md) the resulting count of **field pairs** equals exactly the number of named Boolean assignments that agree with the formula and retained answers. This does not yet count physical SAT words.

## Buy all extra positions with one tag

Use [the same quadratic table](deterministic-common-zeros-with-polynomial-check-support.md#coordinates-and-generators), with $`Q\ge2^{20}`$, $`m=Q/32`$ addresses in $A$, width $`B=Q(Q-1)/2`$ and $`N=dB`$. Use the full log of the additional evaluation $`f(x_*)`$ modulo fifteen at one address outside $A$. Write $T$ for this tag. It is exactly uniform on the columns. For each nonzero norm value there are $`Q+1`$ preimages in the quadratic extension and one is in the base field by bijectivity of squaring. Pairing the remaining $Q$ by conjugation gives the same count for every norm value.

Let $`(x,y)`$ be the old pair in a given block and $`(s,t)`$ a single global pair of scalars. Fix both scalars to one for affine output. Leave both free for homogeneous output. Add the independent norm row messages $`aG,bG`$ to these prescribed offsets.

| Condition on the tag | Number of residues | Offset pair |
| --- | ---: | --- |
| $`T\not\equiv 2\bmod3`$ | 10 | $`(x,y)`$ |
| $`T\equiv 2\bmod3`$ and $`T\equiv0\bmod5`$ | 1 | $`(s,0)`$ |
| $`T\equiv 2\bmod3`$ and $`T\bmod5\in\{1,2,3\}`$ | 3 | $`(0,t)`$ |
| $`T\equiv 2\bmod3`$ and $`T\equiv4\bmod5`$ | 1 | reserved |

## Every active message loses outside the reserve

By the [conjugate-root estimate](conjugate-root-checks-on-the-two-demand-kernels.md) each nonconstant character involving a nonzero old address exponent and any extra tag exponent has absolute average at most $`\rho=(m+1)/Q`$. Multiplication by the tag cannot cancel that old exponent. For each sector $S$, expand its indicator on the cyclic group of fifteen tags using coefficients normalized by fifteen. Denote the sum of their magnitudes by $`L(S)`$. For any output frequency active on the old rows, its expectation against that indicator has magnitude at most $`\rho L(S)`$.

The first indicator lives on the ternary quotient. Its Fourier magnitudes are $`2/3,1/3,1/3`$. The second is a singleton with norm one. The third is a product of a ternary singleton and three consecutive quinary residues. At the four nontrivial quinary frequencies take the complementary two points, consecutive on the circle. Their unnormalized magnitudes are twice each of $`2\cos(\pi/5)`$ and $`2\cos(2\pi/5)`$. Including the trivial coefficient gives $`(3+2\sqrt5)/5\lt3/2`$.

With both messages active use the first sector, requiring the opposite of the old pair. All fourteen nontrivial output frequencies are active on the norm rows. With only one active message use its own scalar sector and ask for the negative scalar, leaving the opposite arm zero. Orthogonality and the three indicator bounds give the following lower fractions of **all** columns that vanish together.

```math
 \frac{2/3-(56/3)\rho}{15},\qquad
 \frac{1/15-2\rho}{3},\qquad
 \frac{1/5-6\rho}{5}.
```

Each is positive since $`30\rho\lt1`$ and $`28\rho\lt1`$. Thus every cover has zero row messages in both fields on every block. With only the offsets left, the first three sectors require every old pair to cover and both scalars to be nonzero. The single-field argument also excludes dependence of a nonzero row combination on the old and scalar indicators alone. It hits every value on the corresponding scalar sector.

## Force the extra digits instead of sampling them

At prime $q$ let $`h_q`$ be the old nullity. Set $`W=B/100`$ and $`\lambda=1`$ for the homogeneous version, zero otherwise. At block $j$ counted from zero use

```math
 r_{q,j}=W-m-[j\lt h_q]-\lambda[j=0]
```

extra digits. For each ternary digit $u$ use two private reserved positions with offsets $`(s+iu,0)`$ for $`i=1,2`$. For each quinary digit $v$ use four disjoint positions with offsets $`(0,t+iv)`$ for $`1\le i\le4`$. The rows of $G$ are still present everywhere. Once their message is zero, any nonzero digit loses exactly one of its positions. Conversely, deleting one multiplier from a digit, retaining just the scalar at that position, admits a nonzero choice of that digit. It cancels the scalar only at the deleted multiplier.

In the first block of the homogeneous version put three more offsets in the reserve.

```math
 (0,t-y),\qquad (0,t-2y),\qquad(s-x,y).
```

With $`y\ne0`$, two of the four possible nonzero $t$ are excluded and both nonzero $s$ remain. With $`y=0`$, the old cover has $`x\ne0`$. Then one nonzero $s$ remains and all four nonzero $t$ work. Exactly four scalar pairs survive. The affine version needs none of these three tests. Set unused reserve offsets to $`(s,0)`$. The total used per block is at most $`6W+3\le B/15`$.

## Matrices and optimality

On each block, pivot the data and scalar indicators and the norm rows on unreserved positions. This recovers all three types of coefficients linearly. Subtract their prescribed contributions at every position. Each extra digit equals the residual at its first private position. Check all other multipliers and require the other residuals to vanish. Transport the old equations on recovered data. Fix the scalars to one, or impose equality across blocks. These are all the requirements. Independence follows by recovery on the untouched sectors and the first private positions, giving

```math
 h_q+\lambda+dm+\sum_{j=0}^{d-1}r_{q,j}=dW .
```

Because the full linear space still permits every norm generator independently, the old [support proof and recognition test](deterministic-common-zeros-with-polynomial-check-support.md#recognition-hardness-and-cost) apply. Affine activations, retained answers and either trial still change only the earlier right sides. In the affine case write the sole lift by setting all additional messages and digits to zero with both scalars one. Homogeneous lifts use the four scalar choices in lexicographic order. All costs are polynomial at fixed $c$.

For the lower bound take an old system allowing the ternary all-ones word and the quinary zero word as a pair. One free coordinate suffices. Assume each arm has a separate linear projection, every old cover has at least one lifted cover, and the quinary projection has positive nullity. If a lift of that pair has a nonzero quinary word, its four nonzero rescalings keep the same projected zero and the same covered positions. Otherwise the ternary word covers alone, so the whole quinary projection kernel supplies at least five choices. This proves the claimed minimum universal factor. The argument allows arbitrary homogeneous matrices under those hypotheses, regardless of the chosen width or the construction above.

## Checks

```sh
python3 -B experiments/check_unique_affine_and_four_homogeneous_covers.py
lean --trust=0 -DwarningAsError=true lean/ForcedDemandScalars.lean
```

The [test](../experiments/check_unique_affine_and_four_homogeneous_covers.py) uses the first 500 quadratic columns at $`Q=256`$, row addresses zero and one, tag address two. The sectors have 328, 37, 97 and 38 positions. The 224 nonzero combined row messages hit every required target at least seven, four and eleven times in the three respective cases. Enumerating the remaining 3,375 assignments in each system yields 14 and 56 covers. The fourteen old covers have one or four lifts each. Removing any one of the three extra scalar tests raises a fiber to six, six or eight, respectively.

For the 32,600-column control take row addresses zero through six and tag address seven. Compared with the full table of 32,640 columns, drop the last forty. Move the 35 zero-column exceptions of the ternary row matrix into the reserve. This costs at most 32, one and one additional positions in the three tested sectors. At $`\rho=8/256`$ the respective lower counts before deletions are greater than 181, 45 and 81, so all remain nonempty for every target. The reserve contains 2,207 positions and every moved exception carries a nonzero multiplier of a ternary digit. The quinary row table has no zero column. Repeated unaffected columns in a common sector witness minimum support two in these finite tests.

All 1,908 private coefficient losses of the one-block affine test admit the predicted extra choice. For both orders of unequal nullity, all four homogeneous lifts passed the 64,548 actual rows per prime on two blocks. Masks 251 and 223 of the [public affine family](one-uniform-pair-for-all-clause-activations.md#tests-and-a-rejected-replacement) gave exactly one lifted pair per old assignment on 1,630,000 coordinates. This uses the sector proof, checking each literal vector by projection and all 47 transported equations. No complete SAT count is inferred.

[Lean](../lean/ForcedDemandScalars.lean) checks the arithmetic margins and reserve capacity, the exact one-position loss and its converse, all fourteen nonzero scalar cases and the final four-element injection given either of the two lower-bound witnesses. The checks at trust zero use at most propositional extensionality, classical choice and quotient soundness. Fourier estimates, the matrix proof and the linear-algebra hypotheses for the lower bound remain mathematical.
