# Selecting the field modulus from a numbered charge diagonal

**The repeated diagonal suffices on all sufficiently large growing charge inputs, under every permutation of the labels before coding and every permitted irreducible.** A single affine coefficient at two field points certifies the modulus. On the actual 13-, 14- and 43-site systems a separate finite test guarantees this for the first irreducible and all label orders. At 43 it also certifies a second irreducible. No one supplies the field graph, conflict edges or token positions.

The [receiver](../experiments/one_diagonal_for_a_hidden_binary_modulus.py) also returns the correct marked-bit set on the remaining inputs by a bounded-size alternative if necessary. That alternative is exponential in the coefficient length and the bound defining its domain can be extremely large. It settles the marker, leaving open equality of the different proposals for the individual label numbers in that exceptional range.

## Exact promise and comparators

Take the families of [the normalized diagonal test](testing-what-normalized-diagonals-preserve-with-all-conflict-edges-erased.md). Keep the original ordered assembly of the [regular file](../experiments/regular_three_check_amplification_of_binary_tensor_triples.py), including the pinned zero coordinate and cyclic final pad in [the scale reader](searching-for-a-shared-signed-row-can-be-harder-than-reading-the-marker.md). Keep the polynomial basis and the binary numbering of the evaluation points and masks. Permit an arbitrary simultaneous permutation of the $L$ input labels in all three slots **before** field encoding. The marker still evaluates the designated label. The monic binary irreducible $f$ of degree $m$ is now unknown and arbitrary. Put $Q=2^m$, the least power of four at least $64L$.

The earlier [same-size argument](a-moving-charge-survives-every-numbered-cubic-layout.md#the-same-size-fixes-the-arithmetic) already settles the ordered labels. It uses the swapped positions in a segment to span all output bits at evaluation two, as applied to the [fixed](thirteen-shared-demands-survive-every-single-record.md#actual-matrix-rejections-and-the-numbered-layouts) and [growing](an-adaptive-record-reader-can-keep-missing-the-common-integer.md) charge systems. The order allowed here can make all those particular directions vanish at two. The [previous full trial](one-bounded-integer-from-the-numbered-cubic-syndrome.md) remains a sound comparator on other accepted layouts. On the genuine tensor the [permuted label proposal](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md) and that trial suffice. The present test avoids the product-conflict and real-moment calculations. It does not handle an arbitrary shuffle of the final physical checks.

## Only a single scalar code is needed

The input is the written ordered binary checks, syndrome, marker index and budget. Use [`dimensions`](../experiments/named_direction_check_on_the_prescribed_matrix.py) at `d2cb4ac1` to obtain $Q$, the chain length and the beginning of the repeated section. This step sees the prescribed first source chain and trailing pad. The source coordinate at mask zero is zero for every coefficient order and modulus. Use elimination to express the solution space in shared affine bits.

For every binary row $u$, symmetry and $`T_{iij}=T_{ijj}`$ imply

```math
                     T(u,u,u)=\sum_i u_i T_{iii}.
```

The six permutations of a distinct triple cancel. For a repeated pair the two groups of three cancel as well. Thus a dense diagonal cell with the same evaluation and mask in all three slots sees the scalar code of the normalized diagonals $`d_i=T_{iii}`$. Read the $m$ unit masks at each field point. For the scalar coordinate $t=zQ+h$ the first-mode mask $h$ lies in one triple at orbit number $r$ and port $j$, both zero based. The triple number is

```math
                    (rQ+z)Q^4+tQ^2+t .
```

This gives the actual addresses and all copies at spacing three. The receiver checks common linear parts and takes majority constants. The ordinary file has identical copies. A marker-independent change of syndrome also works if it leaves that decoded affine diagonal and the marker unchanged.

Consequently the available data are the bit coefficients of

```math
               P(z)=\sum_{i\lt L}d_i z^i
```

as affine functions with the same parameters everywhere. One may take the constant coefficient or any one parameter throughout. Each such extraction is a binary-coefficient polynomial evaluated in the unknown field.

## A single nonzero polynomial pins the modulus

Identify a field value $w$ with its binary representative $`\rho_w(X)`$ of degree below $m$. For every $z$ of representative degree below $m/2$, its square as a bit string is independent of the modulus. Read $w=P(z)$ and $u=P(z^2)$ in one coefficient. The ordinary polynomial

```math
                     \rho_w(X)^2+\rho_u(X)
```

is divisible by the true $f$. If $`\rho_w`$ has any term at degree at least $m/2$, the polynomial is nonzero of degree at most $2m-2$. Hence only one monic irreducible of degree $m$ divides it. Trial division over the binary polynomials finds it in polynomial time in $Q$. This requires no knowledge of a particular changing assignment. A nonzero affine output bit has a nonzero **coefficient**.

At this modulus use the actual unit-mask left inverse at width $Q/64$ and verify all scalar coefficients. Every extra label is now the identically zero form by injectivity. No zero form enters the multiplicity or component tests. Apply [the earlier normalized reader](../experiments/reading_both_charges_from_normalized_diagonals_alone.py) directly. The signed tuple, two fields and real interval all refer to the same received labels. In particular, zero padding cannot add an endpoint or change the marker.

Suppose no such high bit is ever seen on the affine diagonal. This hypothesis holds on the whole affine span, including all differences. If a nonzero input has degree $r$ with $`0\lt r\lt m`$, let $a$ be the largest nonnegative integer with $`2^a r\lt m`$. Throughout $a$ squarings of this input, every step starts below degree $m/2$. Thus the output also squares without reduction at every step. Its bit length at the original input is at most

```math
        B_m(r)=1+\left\lfloor\frac{m-1}{2^a}\right\rfloor\le 2r . \qquad (1)
```

Bit length zero is allowed. This necessary bound is the key to a test uniform over the permutation and all competing moduli.

## A uniform large-input bound

Write $N=Q-1$, let $`\omega(N)`$ count distinct prime divisors, and put

```math
                  d=2(\omega(N)+\lceil\log_2 m\rceil).
```

When $`d\lt m`$ there is a primitive element represented at degree $d$. Here is the external input. [Shoup, Proposition 5, page 7](https://shoup.net/papers/primroots.pdf#page=7) bounds the sum of a nontrivial multiplicative character against polynomial von Mangoldt weights on monic binary polynomials of degree $d$ by $`(m-1)2^{d/2}`$ in absolute value, for the irreducible modulus $f$. The principal sum is $2^d$ by the logarithmic derivative of the monic-polynomial Euler product $1/(1-2t)$, since $`d\lt m`$. In the cyclic multiplicative group, the indicator of generators divided by $`\varphi(N)/N`$ equals

```math
              \prod_{p\mid N}
              \left(1-\frac1{p-1}
                    \sum_{\mathop{\mathrm{ord}}\nolimits\chi=p}\chi\right)
```

over the distinct prime divisors. Indeed the inner sum is $p-1$ at a $p$-th power and $-1$ elsewhere. On expanding, the only trivial character term is the constant. The absolute coefficient sum is $`2^{\omega(N)}`$. The weighted generator sum is positive since $`2^{d/2}\ge 2^{\omega(N)}m`$. This proves existence without needing the receiver to know a generator.

For a primitive $z$ and a polynomial with exactly four monomials at distinct positions below $L$, the four values

```math
                     P(z),\ P(z^3),\ P(z^5),\ P(z^7)
```

determine the support uniquely. Indeed they also give $P(z^j)$ for every $`0\le j\le7`$ by squaring and $P(1)=0$. Two differing supports give a nonempty difference of at most eight distinct powers of $z$ whose first eight power sums starting with exponent zero vanish. This contradicts the invertible Vandermonde matrix on those powers.

Each free variable in the printed segments gives just such a direction. Take an honest selector with that variable off and another with it on. The toggled labels are its two variable labels and two records of its own clause. The other records stay fixed. These directions are distinct under **any** permutation. For $`7d\lt m`$, (1) gives at most $`2^{32d}`$ possible four-tuples of values, since $2d(1+3+5+7)=32d$.

The growing family has at least $k$ of these directions. The [size bounds](an-adaptive-record-reader-can-keep-missing-the-common-integer.md) give $`L<2^{18}k^3`$ and hence $`2^m<2^{26}k^3`$. Thus

```math
                           m>96d+26 \qquad (2)
```

forces a high bit, independently of the modulus. Condition (2) holds eventually. If $`s=\omega(N)`$ then $`(s+1)!\le N`$, so $s=o(m)$. In particular a failure of (2) bounds $m$ absolutely. The explicit sufficient threshold is very conservative.

## The actual 13-, 14- and 43-site sizes

At degrees 24 and 26 the following finite computation avoids the large threshold. In the field being certified take a primitive element $z$ represented by $X$ or $X+1$. Translation of the polynomial variable preserves degrees, so both choices have the same bounds (1). In this calculation only, use the translated modulus if needed, with $z$ its polynomial indeterminate. Primitivity is checked by the order tests for every prime divisor of $Q-1$.

Let $`r_i=z^{a_i}`$ for the four positions of a change. Let $`s_j=\sum_i r_i^j`$ and let $`e_i`$ be the elementary symmetric functions. Write $`x=s_1`$, $`y=s_3`$, $`v=s_5`$ and $`t=s_7`$. Enumerate the first three in their bit boxes of widths $`B_m(1), B_m(3), B_m(5)`$. The root polynomial gives $`e_1=x`$ and $`e_3=A+xe_2`$ with $A=y+x^3$. The recurrences at five and seven give

```math
 \begin{pmatrix} A&x\\ v+x^5&y\end{pmatrix}
 \binom{e_2}{e_4}
 =
 \binom{v+yx^2}{t+xy^2+Ax^4}.
```

The determinant is the product of the six differences of the four roots. It cannot vanish. Thus $`e_2,e_3,e_4`$ are affine in $t$. In the ninth sum

```math
                   s_9=x^9+e_2t+e_3 y^2+e_4 v
```

only the square of $t$, its first power and a constant occur. [Lean](../lean/TwoModuliDegree.lean) checks the determinant identity in characteristic two and the ninth expansion. Squaring is binary linear. Impose the high-bit zeros of $`s_9`$ by binary elimination within the allowed bits of $t$, retaining every solution. Use the fourth-order recurrence to check all remaining bounds through index $m/2-1$. The fourth coefficient must be a power of $z$ with exponent below $4(Q/64)$, since it is the product of the four roots. Finally require that the quartic divide $W^Q-W$ by repeated polynomial squaring. Each retained quartic can account for at most one support, even without checking the individual exponent bounds.

[Exact run](../experiments/four_changed_labels_in_two_binary_field_charts.py) at full padded width:

| $m$ | True irreducible in binary coefficient numbering | Quartics after bounds | After product | After splitting | Required distinct changes |
|---:|---:|---:|---:|---:|---:|
| 24 | 16777243 | 23861 | 3731 | 351 | 480 |
| 26 | 67108891 | 38965 | 11390 | 853 | 1344 |
| 26 | 67108935 | 38965 | 6394 | 358 | 1344 |

The first two are the first irreducibles in the encoder convention at the respective sizes. The middle row uses translation. Each row excludes **all** competing moduli for the stated true one. The counts give necessary conditions only. No claim is made that any surviving quartic actually yields two layouts.

## Handling any remaining ambiguity

If the high-bit test fails, try every irreducible of the inferred degree and require exact re-encoding on all unit-mask cells. This lists all possible scalar layouts, using the single padded length. Compare the marker sets from all recognized normalized projections. The true projection is present and recognized. Thus agreement suffices even if another chart is unrelated to the grammar. A malformed proposal has no authority to veto the true result.

There is a direct universal tie break limited by the failure of (2). The [older full field and real certificate](one-bounded-integer-from-the-numbered-cubic-syndrome.md) with the shuffled support remains available. The implemented alternative avoids conflict acquisition even internally. Enumerate the $`2^{Q/64}`$ scalar vectors of any one retained padded encoder. For each encoded vector $a$, impose the entire binary cube $`a^{\otimes3}`$ on the repeated cells, with the omitted zeros, and test each marked value by affine elimination. This finds every true answer since all diagonals of the received affine solution space belong to the chosen scalar image. Conversely a surviving cube in the **true** layout must decode to the cube of its scalar diagonal by a left inverse. A normalized pure tensor selects exactly one label in every block by contraction and the within-block exclusions. Its labels agree across blocks by the other exclusions. It therefore gives the actual marker of a satisfying word. Keep exactly the resulting values.

This is a uniform polynomial clock in written length. The ordinary steps are polynomial since $Q^6$ is below the file size, the label tests have fixed arity, and even trial division of $Q-1$ and enumeration of all monic degree-$`m`$ polynomials are polynomial in $Q$. The exponential tie break is allowed only in an explicitly testable finite set of field sizes. It is a poor general implementation bound. It is unnecessary in every case covered by (2), the finite quartic test or the original ordered segment argument. The more expensive full trial bound is polynomial even without this finite-set argument. The output at any unresolved tie is the marked-bit set, with the individual sum proposals retained separately.

## Controls and limits

The [entrance checker](../experiments/check_the_charge_modulus_after_an_arbitrary_label_permutation.py) exercises the following interfaces.

* At $Q=16$, moduli 19 and 25 and the third legal choice, all 1008 binary inputs of lengths 4, 6 and 8 have a second representation exactly for coefficient words $0,1,X,1+X$. Their coefficients agree. The lengths are algebraic tests outside the production rate. Two 262144-cell unit-mask tensor controls at 19 and 25 include the mixed entries. Direct inversion agrees with diagonal selection, and extending width three to seven adds four zero axes.
* At 13, 14 and 43 sites, for both signs, send the four affected labels of each free change to disjoint translates of the following position sets in the corresponding row of the finite table. Use $(0,1,37,90151)$, $(0,1,115,861403)$ and $(0,1,10,106)$. Complete the bijection on other labels in order. Each set has polynomial value zero at index two, as do all its translates. On the first change, index three gives 5308245, 62815511 or 39572791 respectively. Together with index five, its unreduced square input, these give the certifying polynomial. This is a failure of the old free-change span test at **that index**. Other directions may still expose the field there.
* In the earlier $Q=4$ miniature, the two lifts span its actual solution line on the source. The prescribed scale and the unit-mask reads were checked through 69427256 ordered rows, repetition 15953 and start 510471. Both marker trials extend to cubes. Damaging one dense coefficient in the test leaves only zero. This miniature exercises the finite alternative outside the charge grammar.

Run `python3 -B experiments/four_changed_labels_in_two_binary_field_charts.py` and `python3 -B experiments/check_the_charge_modulus_after_an_arbitrary_label_permutation.py`. The production-size tests here used the actual direction positions and finite-field arithmetic. The [six diagonal replays](testing-what-normalized-diagonals-preserve-with-all-conflict-edges-erased.md#verification-and-scope) separately test the downstream operation. The enormous complete 13-, 14- and 43-site regular files were not expanded. The result concerns a common integer on this promised input family. It does not supply a public address pair for an arbitrary satisfiable formula.
