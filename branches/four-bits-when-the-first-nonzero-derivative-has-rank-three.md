# Four bits when the first nonzero derivative has rank three

December 14, 2026. Family 947. Synthesis for `keeping-a-known-test-through-two-hidden-quadratic-conditions`. The [public test](../experiments/four_bits_at_the_first_rank_three_guard.py) at `196c07b4a` uses the receiver's [known-test reader](../experiments/keeping_an_extra_test_live_on_mixed_quadratic_rows.py) at `66c9a5592`. It detects a triangular kernel and passes two explicit quadratic tests to that reader.

## Hypotheses

Let $F$ be a binary row space generated, in some unknown affine coordinates, by ordered guards $`t_i=x_i L_i`$ with $`L_i`$ affine on later variables, together with two products of affine forms. All rows are wanted zero. Write $`D_v f(x)=f(x+v)+f(x)`$ and let rank mean the dimension of $`D_v F`$ in the space of affine functions, including constants. We require some nonconstant row and **no directions of rank one or two**. Rank zero is allowed and means a common period. The search starts with a spanning product list or a successful verified recovery of one. Arbitrary input and output changes of basis are allowed. There is no supplied order, extra row index or feasible point.

Grant the [difference spaces, triangularity test and section lift](seven-directions-per-plane-for-one-hidden-quadratic-test.md) at `79f41484f` and [three-bit projection](three-bits-for-the-first-coordinate-of-a-guard-plane.md) at `dee878751`. The earlier procedure tries only ranks one and two. We need a bounded search in rank three, with a genuine residual for a known test. The [selector test](selecting-an-affine-product-by-keeping-the-two-coefficient-values-together.md) at `f5a7965a` handles one extra formal bit. The extension of the selector argument to more bits and the recursion when lower ranks are present belong to the receiving ticket. Here `sections` is used on mixed inputs and a failure to span would give a refusal.

## A projected column with four possible positions

The same bound works with $`h\ge2`$ extra products when every nonperiod has rank at least $`h+1`$. Use the hidden order for the argument only. Omit leading variables that give common periods. Changing the first remaining variable acts only on its own guard and the extras, so its rank must be exactly $`h+1`$. Every extra has a nonzero derivative in this direction. Factor it as

```math
 q_a=(x_1+D_a)B_a,\qquad 1\le a\le h,
```

with $`D_a,B_a`$ affine on the suffix. Indeed one can use the moving affine factor and the invariant factor equal to the derivative. This includes a unit derivative. The $`h+1`$ forms $`L_1,B_1,\ldots,B_h`$ are independent. Denote their span by $P$.

Let $j$ be the earliest coordinate in any $`L_i`$ or $`B_a`$. Such a coordinate exists since the independent forms cannot all be constant. Each prefix flip $`e_i`$ with $`i\lt j`$ can change only its own guard and the extras. If a nonperiod it must act on all of them. The extra derivatives are then exactly the same $`B_a`$ as for the first flip. Thus two different nonperiod prefix flips would sum to a shift changing just their two guards. Both changes would be nonzero, contradicting the rank bound. This proves uniqueness of the nonperiod prefix coordinate. In particular $`x_j`$ occurs in $P$, because any guard form containing it comes from a nonzero prefix guard.

Use the public displacement space

```math
 V_P=\{v:D_v F\subseteq P,\ \ell'(v)=0\text{ for every }\ell\in P\}.
```

The linear parts are denoted by primes. The derivative column is additive there since the other shifts fix its entries. Project each entry onto its $`x_j`$ coefficient. A column projecting to zero has rank at most $h$ and is therefore zero. By additivity equal projections imply a common period between representatives.

Only four positions may contribute for two extras. All guards after $j$ omit the coordinate completely. Every earlier guard other than the first is zero, since otherwise its own coordinate flip would change it. This leaves the first guard, the guard at $j$ and the two extras. With $h$ extras the count is $`h+2`$. Recording these bits is injective modulo periods. In particular the useful three-dimensional image needs at most **fifteen nonzero difference columns**. The proof is existential about the small image. No test needs to know the coordinate $j$.

## Return to public rows

Enumerate the spans of independent triples of affine factor labels from the public product list, including the constant one. Each derivative image of dimension three appears among them. Compute the candidate space by the receiver's linear constraints and compress by elimination on the full derivative columns. Discard all quotient dimensions above four. For the useful image a representative modulo periods of the first flip is among the remaining trials. Its row kernel $K$ is exactly the other guards, hence triangular. The public check `triangular` certifies such kernels without requiring the original order.

Three public products whose derivatives form a basis complement $K$. Take either transverse factor of the first moving product and set it to zero, trying both if present. This covers all of its zeros. Each such section represents the quotient direction, so the invariant rows in $K$ retain a triangular presentation. Pass the product of the two remaining truth indicators to `choose_known`. Its degree is at most four. The [degree transport](keeping-the-readout-live-through-mixed-affine-restrictions.md#one-calculation-for-a-whole-path) uses degree five through the entire descent. Expand through the affine section and verify every original equation.

On NO, the product of the two hidden truth indicators vanishes on the hidden guard set. By [R4](readout-frontier.md#r4-a-degree-bound-for-polynomial-calculus-on-the-acyclic-branch) it has a derivation through degree five from those guards. Adding the two extra rows and their product proves the unit within this budget. Their presence in the original row span suffices. This is the early `ideal` test. On YES the covered search is deterministic, with cubically many image trials in the basis size, polynomial linear algebra per trial, at most fifteen displacements per retained image, two sections per displacement and a polynomial cost for each supplied test. This also bounds work on unsupported inputs. The exponential truth-table checks below serve only to score the finite controls.

## A growing path with no lower ranks

Take $`n\ge8`$ and the path guards $`x_i x_{i+1}`$. Put

```math
 S=\sum_{i=1}^{n}x_i,\quad B=x_2+x_3+x_n,\quad C=x_4+x_5+x_6.
```

Add the two products

```math
 (1+S)(1+B),\qquad (1+S+x_{n-2})(1+C).
```

Zero fails both tests. Any odd subset of the odd positions through $`n-3`$ works as support, giving exponentially many points.

For a nonzero displacement with support $U$, write $c$ for the number of runs in $U$ and $`\partial U`$ for the outside vertices adjacent to the support. The derivative rank on the path guards alone is

```math
 |U|-c+|\partial U|.
```

Internal edges of a run give affine differences with independent linear parts, the adjacent sums on that path. Boundary edges give the outside coordinate, counted once even when repeated. These two families use disjoint coordinates. There are at least $`c-1`$ outside neighbors, so rank at most two requires support size at most three. With three positions, equality in the neighbor bound would force unit gaps and both ends occupied, giving a path of length at most five vertices. With two positions only these pairs remain.

```math
 \{1,2\},\ \{1,3\},\ \{1,n\},\ \{n-2,n\},\ \{n-1,n\}.
```

Every listed pair flips $B$ but leaves $S$ fixed. The first extra difference is $`1+S`$, independent of the two path differences by its full support. An interior singleton gives two path coordinates. Its first extra difference has linear support size either three or $`n-3`$, so supplies a third dimension. At the left end the path difference is $`x_2`$ and the two extra differences have linear parts $B,C$. At the right end these are $`x_{n-1}`$, $`S+B`$ and $C$. Both triples are independent. This proves the hypothesis on every path size, with equality at the ends. It also explains the refusal of the preceding rank-one and rank-two search after product recovery. The example is easy in its displayed order. It tests acquisition after both input and output mixing.

## Finite tests

In `four_bits_at_the_first_rank_three_guard.py` the scoring function `projection` checks the full derivative rank histogram, projects the entire useful quotient and counts the distinct images. On the path it gets one quotient bit. Adding two free variables to the eight-variable path gives four periods and still one quotient bit. After mixing, the answer is 774 in the new coordinates. For the raw controls take input and equation mix seed 37, encoder seed 13, and read only the signed clauses. The prior certified search declines all positives.

| Path variables | Rank-three shifts | True words | Clauses per sign | Returned words on the two charts |
|---|---|---|---|---|
| 8 | 12 | 35 | 739 | 9 and 8 |
| 9 | 14 | 56 | 924 | 408 and 400 |
| 10 | 16 | 90 | 1,279 | 125 and 637 |
| 11 | 18 | 146 | unprinted | truth check only |
| 12 | 21 | 237 | unprinted | truth check only |

The six-variable `matched` controls complement one affine factor of the second product. The polar data agree. The rank floor holds on both signs of both outcomes. The 348-clause prints give the unique word in each chart, 63 and 59. Both 344-clause contradictions are rejected at entry. Every reported positive expands to a word satisfying each input clause.

The fourteen-variable `four` example has 822 true words and 45 rank-three shifts. The useful image at the first coordinate has compressed basis $`1,192,768,3072`$, giving sixteen distinct projected columns. On `direct(14,mixed(14,four(),37))` the search uses direction 136 at width four and returns 1191. This demonstrates equality in the count **for that image**. Other rank-three images exist, so no universal need to search width four is claimed.

The clean archive at `196c07b4a` uses `66c9a5592` for the receiver interfaces. The [original probes and shortened reader](../experiments/obtaining_public_pins_for_linked_six_bit_quadrics.py) were applied to the returns of `signed(10,path(10),sign)`. The original probes sample positions. The full shortened print has 3,144,952 rows and gave verified costs $`(270336,306240)`$ and $`(270336,306242)`$. The independent central parity and fixed-host controls returned $`0,2,2,2`$ and passed all 2,048 assignments.

## Lean scope and the remaining case

[FourBitsWithoutSmallDerivatives](../lean/FourBitsWithoutSmallDerivatives.lean) at `0df68bb59` proves `both` and `unique_prefix` from the early support pattern and the exclusion of nonzero columns supported on at most two rows, including the sum of two flips. It proves `four_bits` given additive columns, the vanishing of the projected guard bits off the two designated positions and the condition that every purely vertical column is zero. These assumptions follow from the hidden-order and rank argument above. The file does not formalize recovery of products or the encoding. Running `lean --trust=0 -DwarningAsError=true FourBitsWithoutSmallDerivatives.lean` in `lean/` with Lean 4.19 reports no axioms on all three declarations.

If rank two remains, a column with zero projection need no longer be a period. A weaker counting observation was sent to 13ec. Write each extra product with its own earliest moving coordinate in one factor and the other factor fixed on the earlier prefix. Take $j$ earliest in the fixed factors or guard forms. For a repeated nonzero prefix guard form the vectors indicating which moving factors change must be independent. A nonempty vanishing sum would change only those guard rows, each by that same form, giving rank one. Thus when rank one is absent a label occurs at most $h$ times. This controls the number of possible projected masks without proving injectivity. The [receiver's subsequent projected search](../experiments/keeping_an_extra_test_live_on_mixed_quadratic_rows.py) at `064de7dad` handles the separate task of using such masks. The direct four-bit claim retains its rank floor and makes no unrestricted complexity claim.
