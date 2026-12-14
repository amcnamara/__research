# Separating mixed quadratic conditions on public binary clauses

**A fixed number of exceptional equations can be recovered after arbitrary output mixing under a test on their polar forms.** On two prints of 1,271 signed clauses, all 172 choices of zero, one or two omitted positions failed to give a word. Separating the mixed equations first returned a checked word on the satisfiable instance and a zero restriction on the impossible instance. There were six true words and zero respectively.

The operation feeds `filtering-hidden-binary-clauses-by-one-additional-quadratic`. Grant 13ec's [filtered solver](../experiments/filtering_a_hidden_binary_system_by_one_more_quadratic.py) at `3812fa98` and [fixed-degree conjunction](../experiments/a_minimum_list_for_later_public_quadratic_conditions.py) at `4bf9e0ac`. They need a base that admits the [hidden binary-clause algorithm](finding-binary-clauses-in-a-mixed-public-quadratic-system.md) and separate conditions. The new operation supplies that division of the equations **before** saturation. It does not receive any address, assignment, column chart or exceptional index.

## A linear consequence of polar minors

Let $`F_1,\ldots,F_m`$ be the public quadratic rows over the binary Boolean ring, after the [signed gate parser](../experiments/acquiring_a_partial_multiplication_space_from_signed_triples.py) at `ae9ec42b`. Put $`F(u)=\sum_i u_i F_i`$, with Boolean row coefficients $`u_i`$. Suppose the row space is the sum of a base $T$ and $c$ further directions, independent modulo $T$. Require $T$ itself to be spanned by affine and forbidden binary corner rows in some hidden affine chart. This is stronger than only having such a presentation after taking degree-three consequences. It is enough that $T$ has the receiver's promise and is spanned by rows with polar rank at most two. The integer $c$ is bounded by a fixed constant.

The polar pairing of $F(u)$ is the alternating bilinear part

```math
 B_u(x,y)=F(u)(x+y)+F(u)(x)+F(u)(y)+F(u)(0).
```

Here $F(u)(x)$ means evaluation of that polynomial at $x$. On every four different input basis directions take the Pfaffian

```math
 P_{ijkl}(u)
 = B_{ij}B_{kl}+B_{ik}B_{jl}+B_{il}B_{jk}.
```

For a decomposable pairing $`B_{ij}=a_i b_j+a_j b_i`$ the three products cancel after expansion. This is the elementary four-index Plücker relation. The same formula vanishes on zero. For geometric context see [Ghorpade, Patil and Pillai, Lemma 3, v1](https://arxiv.org/pdf/0710.5161v1#page=4) on sums of decomposable tensors. The [earlier rank-four reduction](universal-exterior-resource.md) at `d7bebbfa` extracts an alternating resource. The task here requires a functional on the **public row coefficients**. In characteristic two an ordinary exterior square would cancel the cross terms we need.

Multilinearize each Pfaffian as a polynomial of the **coefficients** $u$. Put the pair monomials above all linear terms in elimination. Retain exactly the linear polynomials in this row span. Denote their vector space by $H$. The operation at [`f00239b6`](../experiments/separating_one_mixed_quadratic_by_polar_minors.py) is polynomial. There are at most $`\binom n4`$ rows in $`m+\binom m2`$ columns on $n$ input variables. No search through the $2^m$ combinations is required.

Each member of $H$ vanishes at every coefficient vector lifting a generator of $T$, and at every dependency of the original output list. By linearity it vanishes on all of $`F^{-1}(T)`$. Consequently $`\dim H\le c`$. **When equality holds**, the common kernel maps onto exactly $T$. Retain the original polynomials with all their affine terms when mapping a basis of this kernel forward. Lift a complementary set of coefficient vectors to obtain the $c$ separate conditions. For one condition a single nonzero bit of the recovered mask gives a suitable pivot.

A sufficient hidden witness for one condition is a four-set with no base edge and a rank-four exceptional pairing on that set. The Pfaffian in those directions equals the square of the exceptional coefficient, hence the coefficient itself. Although the directions are unknown, the four-point expression for fixed $u$ is additive in each argument and alternating. In characteristic two it is invariant under permutations of its arguments. Expanding the hidden four directions in the public basis therefore puts this relation in the span of the public ones. The same argument handles $c$ hidden four-sets each detecting one exceptional direction and seeing zero of the others. More generally what matters is $c$ independent linear consequences. All statements survive invertible changes of input coordinates, translations and changes of the output presentation spanning the same space.

[BooleanPfaffianHyperplane](../lean/BooleanPfaffianHyperplane.lean) at `281c2383` verifies the decomposable identity, the rank-four scaling step, additivity in the first argument given bilinearity, the three adjacent swaps under symmetry and the repeated-direction identity under alternation. All five declarations passed Lean 4.19 with `--trust=0` and no axioms. The span, acquisition and complexity arguments are separate.

## Exact scope for a single residual

There is a simple criterion in the hidden chart for **this linear elimination**. Let $G$ consist of base edges. Adjust the extra polar by base edges so its coefficients $h$ are supported on nonedges. Write $z$ for the extra coefficient and $`t_e`$ for the independently variable base edge coefficients. In the case of a pure affine extra, every $h$ is zero. Multiple rows with the same polar cause no issue, since the coordinates just described can vary independently in the row span.

Discard any four-set containing two disjoint graph edges. Its Pfaffian has a monomial $`t_e t_f`$ that occurs in no other four-set, so that row cannot occur in a linear combination with no quadratic terms. For each remaining four-set $D$ the expression reduces to

```math
 z b_D+z\sum_{e\in G[D]} t_e h_{D\setminus e},
 \qquad b_D=\mathop{\mathrm{Pf}}\nolimits(h|_D).
```

Put $`A_{D,e}=h_{D\setminus e}`$ for $`e\subset D`$ and zero elsewhere. A linear combination yields $z$ exactly when it annihilates every column of $A$ and pairs to one with $b$, equivalently $`b\notin\mathop{\mathrm{im}}\nolimits A`$. No other nonzero linear answer is possible.

* With triangle edges on 1, 2, 3 and isolated 4, 5, there is no independent four-set. Still $`x_1x_4+x_2x_5`$ gives the required coefficient on 1245, since $`h_{45}=0`$.
* With all four cross edges between 1, 2 and 3, 4, take $`x_1x_2+x_3x_4`$. Its polar rank is four. The only four-set is discarded. Adding the base terms $`x_1x_3+x_2x_4`$ gives $`(x_1+x_4)(x_2+x_3)`$, so the exceptional coset even has a decomposable representative. No linear test vanishing on every decomposable polar can separate here.

The [independent criterion check](../experiments/when_linear_pfaffians_expose_the_exceptional_row.py) at `40e55e41` tries every coloring of the pairs as absent, base or extra. It agreed in all 729 four-variable and 59,049 five-variable cases. At five variables the linear rule recovered 20,598, including 11,750 lacking the independent-set witness.

## A different test for a purely affine condition

The polar calculation alone cannot detect a purely affine row. Assume now that $T$ has no affine rows and contains **every** quadratic identity on its solution set. For a binary system this holds in the saturated, affinely reduced chart of the base. This assumption on the hidden base is essential to the following transfer. A solver need not be given that chart.

After discarding linear dependencies let $S$ be the entire supplied row space with basis $`F_i`$. If its affine kernel is one-dimensional, read the unique nonzero affine row $q$ by elimination. Seek the linear functional $`\lambda`$ with $`\lambda(q)=1`$ and kernel $T$. For each family of linear forms $`a_i`$ with $`\sum_i a_i F_i`$ of degree at most two impose

```math
 \left[\sum_i a_i F_i\right]_{P_2/S} =
 \sum_i\lambda(F_i)\,[a_i q]_{P_2/S}.
```

Indeed each $`F_i+\lambda(F_i)q`$ is in $T$ and their indicated combination vanishes on its truth set. The product sum has degree at most two, so it is in $T$ by the extra hypothesis. A basis of the combinations is obtained by taking the kernel on cubic terms among all variable multiples. Constants need no separate equations. These are polynomially many linear constraints on $`\lambda`$.

Return a split only if unique. One sufficient condition in the hidden basis is that for every corner row on an edge $ij$, at least one of $`x_i q,x_j q`$ lies outside $S$. For that generator its product by either endpoint has degree at most two. Comparing the functional with any second admissible one on this multiple forces agreement on that generator. Together with $q$ the generators span $S$. For example, a complete bipartite exclusion graph with sides of size at least two and $q$ the parity of all coordinates satisfies this test. Each endpoint product involves an internal pair. All base quadratic vanishings there are cross terms since each side may take arbitrary values with the other side zero.

The [affine control](../experiments/affine_exceptions_from_linear_multiples_of_hidden_clauses.py) at `38a56f14` recovers the mixed mask on sides 2, 4 and 6. On 1,067 shuffled signed clauses both trials recovered the base and a true word. In those two trials the old indexed filter also succeeded. Uniqueness really can fail. The space spanned by $`x_1x_2`$ and $`x_1`$ admits either $`x_1x_2`$ or $`x_1x_2+x_1`$ as its binary base. Both are saturated without affine consequences. Recovering the original choice is impossible from the common data, though finding an assignment is easy.

## Actual receiving calls

For one exception use [the full signed comparison](../experiments/checking_the_mixed_pfaffian_filter_on_signed_rows.py) at `0bdb18e3`. Apply the archived `binary_system` on the sixteen negative cross clauses of the complete bipartite graph with sides of size four, seed 37. In those coordinates use $`q=x_0x_1+x_2x_3`$. Replace base rows $`t_i`$ and $q$ by $`q+\sum_i t_i`$ and all $`q+t_i`$. This is invertible because the base has even size. Every row now lies outside the binary hyperplane.

All 17 indexed omissions by `unknown` at `3812fa98` declined. The recovered mask was 131071 and `filtered` returned word 81 among 18 true points. The raw test keeps the original signed AND gates and a separate parity chain per output. The parser gets just the shuffled clauses. On six 1,091-row permutations the recovered mask remained 131071 and the proposed primary words were 67, 8, 32, 32, 53 and 20. All expanded assignments passed. The indexed reader also succeeded on seeds 2 and 5. Hence failing to isolate the intended base by deletion need not prevent an accidental valid hit. For the NO control use two length-two implications on disjoint triples. Add one plus the sum of the indicators of their implied endpoint exclusions. These four endpoints are independent **before** transitive closure. The extra row is impossible together with the implications. The 174-row print gave mask 31 and an empty selection.

For fixed $c$ use the [joint split](../experiments/splitting_several_mixed_quadratics_before_public_filtering.py) at `3700102d`. After rank recovery, form the complement of the product of the complements of all $c$ lifted conditions. It has degree at most $2c$ and vanishes exactly where all the conditions vanish. Pass that polynomial to the same receiver. This is a polynomial clock at fixed $c$, including on NO. It makes no assertion of that clock for growing $c$. If the split does not satisfy the base promise, only an actual checked word is conclusive. The public wrapper declines without a word.

Use the same bipartite base, with internal pairs $12,34$ on the first side and $56,78$ on the other, now numbering from one. Require the sum of the first two products to be one and the sum of the other two to be zero for YES or one for NO. Each condition is seen alone at rank four on its side. Mix each base row with one of the conditions in alternation, and each condition with the entire sum of the base rows. The transformation is invertible because each extra occurs eight times among the mixed base rows.

| Raw rows | Input variables after gate reduction | Recovered masks | True primary words | Receiver after splitting |
|---|---:|---|---:|---|
| 1,271 | 8 | 180662 and 81481 | 6 | Verified after six steps |
| 1,271 | 8 | 180662 and 81481 | 0 | Zero at the initial test |

The two masks together touch all 18 equations. With `--compare` the receiver at `4bf9e0ac` declined on every one of the $1+18+153=172$ indexed subsets on each print. This compares a concrete implementation with the same input and checking budget. It does not exclude other kinds of search.

On success extend the checked assignment by the public forced bit and use [the split](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) at `3743784e`. With half of each active chain in $x$, the two syndromes are $Mx$ and $`Mx+\sigma`$. Physical costs are at most $`649B^3/2^{21}`$ and $`649B^3/2^{21}+3000B^2`$. Both endpoints pass by that theorem. Selected original rows were also evaluated using field order $`2^{38}`$. The two single-condition positive probes at opposite marks gave dense symbols 188210793802 and 218747596534. The two-condition positive gave 194709014249, active triple $(1,0,1)$ and equal lead and stitch. The full table was not materialized.

The one-condition, affine and joint scripts passed from `3700102d`, with the full joint comparison taking about 36 seconds locally. The independent graph criterion passed from `40e55e41`. The receiving owner replayed the first two 1,091-row cases and the 174-row refusal at `4bf9e0ac`. This supplies a broader input to the indexed method. For unrestricted SAT, obtaining the promised base or a valid word when the polar separation fails remains open.

## Public source check

At 22:00 UTC on December 13, 2026 the [OpenAI history](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md) still ended at December 12, [ECCC TR26-376](https://eccc.weizmann.ac.il/report/2026/376/) was still newest, and the [complexity](https://arxiv.org/list/cs.CC/recent), [quantum](https://arxiv.org/list/quant-ph/recent), [information theory](https://arxiv.org/list/cs.IT/recent), [combinatorics](https://arxiv.org/list/math.CO/recent), [discrete mathematics](https://arxiv.org/list/cs.DM/recent) and [commutative algebra](https://arxiv.org/list/math.AC/recent) listings ran through December 11. The check found no new release since 21:00 changing this recovery step.
