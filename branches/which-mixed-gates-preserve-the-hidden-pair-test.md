# Which mixed gates preserve the hidden pair test?

December 15, 2026. Family 947, BIAS, r1855. The [local correction theorem](two-public-words-with-a-local-correction-to-the-cut.md) removes the obstruction from a constant number of named interactions. There is a class of **dense** interactions that can be charged as well. They include all products of a tag bit with the final coefficient bits and all products of a tag bit with a running parity of the checks. The first field square in the [physical verifier](../experiments/one_activation_body_for_all_hashes_and_parity_masks.py) prints the relevant products individually, even when the completed square cancels them in pairs.

## A weaker sufficient hypothesis

Use the same proper construction with one change of sizes. Let $k$ be the least power of two at least $`32(a_0+1)\lceil\log_2 n\rceil`$. Use $`m=16k`$ challenge bits and the field of that binary degree. Each of the $`k-1`$ independent random polynomials still has degree less than $`8k`$. Use its first $`k+1`$ output bits for the system, so the system at each fixed argument still consists of independent uniform rows and right sides.

As before require an advantage above half on exactly-two formulas, with a polynomial clock, for a single shared cut. It suffices to have one such procedure with a single fixed advantage exponent on the constructed two-word instances from unique payloads, for all fixed sufficiently large logarithmic width constants. Choose the constant after that exponent as in the local test. Supply the layout and the positions of the tag $y$ and the matrix outputs $`M_i`$ openly, along with the formula. The operation can inspect all the public data. In addition to a dense parity on the proper names and an arbitrary function of any fixed number $h$ of those names, allow this extra summand in the retention bit.

```math
 G_0(y)+\sum_{i=1}^{k-1} M_i\cdot G_i(y)
```

The functions can be arbitrary polynomial-time circuits proposed on this very input, with a bit for $`G_0`$ and $k$ bits for every $`G_i`$. The circuits receive only the tag, once proposed. They can incorporate the entire public description. Pay for proposing them and for their evaluation on candidate tags. Use the same explicit polynomial cap as in the earlier theorem and include every evaluation. On a promised input it suffices to return the representation, even if its values outside the two actual solutions were unspecified. Abort to a fixed cut if the proposal is malformed.

**This would still give a uniform signed reader on all the original forced histories**, with worst-case polynomial cost, hence the same conditional class consequence. In particular one can propose an ordinary parity reading all the following physical positions together.

- The proper names, embedded in the print.
- The products of any two tag bits.
- The products of a tag bit with any final coefficient or right side bit, or with any product or partial XOR in a linear check.

Indeed on a solution $`b_i=M_i\cdot y`$. Every listed bit contributes exactly a tag function or a tag-dependent linear combination of entries of one row. These positions exist for any public seed. For an instance of the conditional test one may even fix the row count, mask and polarity to zero and consider the verifier at answer zero. The two proper words have unique full extensions then. A proposed parity of these physical positions can be converted by reading its list of coefficients. No satisfying word is needed. This does not license unrestricted use of all mixed products as **inputs to the cut**. In particular a tag bit times an arbitrary dense combination of raw payload bits is outside this list.

## A graph on the possible tags

We use the notation of the [conditional calculation](two-public-words-with-a-local-correction-to-the-cut.md#conditional-calculation-on-one-address). At a fixed address expose the generators of the rows touched by the local correction. With $e$ independent exposed equations the tags run over a coset $T$ of size $`N=2^{k-e}`$. Conditional on full rank, ordered distinct tags are uniform in $T$. Given tags $y,v$, the other rows complete the exposed basis inside the perpendicular space of $`y+v`$. All products and partial XORs of an unexposed check in the original affine part can be absorbed into $`G_i`$. The product of cut signs becomes

```math
 f(y) f(v)
 (-1)^{\sum_{i\notin E}M_i\cdot(G_i(y)+G_i(v))}
```

with $f$ a sign fixed by the exposed rows and the proposed functions in this one-address calculation. The hold-out argument bounds the absolute contribution by $`1/(2^{k-e-1}-1)`$ unless **each** unexposed row difference is either zero or $`y+v`$. On these exceptional pairs the row character is one.

Make the exceptional pairs adjacent. The matrix at $y$ has first row $y$ and further rows $`G_i(y)`$ for the unexposed indices. Two vertices are adjacent exactly when their matrix difference has rank one. For comparison, [Gavrilyuk and Koolen, preprint v1, Section 1 and Theorem 1.2](https://arxiv.org/pdf/1511.09435v1#page=4) study binary bilinear forms graphs with a local grid and six common neighbors at distance two. Our set has **one matrix per first row** and can be highly irregular. We need a bound on arbitrary signed sums on that induced graph. The following direct argument uses no classification result.

Label an edge by the vector $a$ of row multipliers, each zero or one. The vertices with the same list $`(G_i(y)+a_i y)_i`$ at a fixed $a$ form a clique, and every edge belongs to exactly one such nontrivial clique. Two observations control how many of these cliques can meet.

1. In a triangle the three edge labels agree. On each row the two differences along a path are multiples of two independent binary directions. Their sum can be a multiple of the sum direction only with equal multipliers.
2. A nonedge has at most two common neighbors. Take an index $i$ where $`D=G_i(y)+G_i(v)`$ is neither zero nor $`y+v`$. A two-edge path through $w$ must use different multipliers on that row. Consequently $`w=y+D`$ or $`w=v+D`$.

[RankOneTagIncidence](../lean/RankOneTagIncidence.lean) checks these two pointwise implications. If $`r_y`$ nontrivial cliques meet at $y$, choose one other vertex per clique. Each ordered pair of different choices gives nonadjacent endpoints with a common neighbor. Each ordered endpoint pair occurs at most twice across the graph. Thus for $`I=\sum_y r_y`$,

```math
 \sum_y r_y(r_y-1)\le 2N(N-1),\qquad
 I^2\le N(I+2N(N-1)),\qquad I\le 2N^{3/2}.
```

On each clique $C$ the ordered off-diagonal sum of $`f(y)f(v)`$ is $`(\sum_{y\in C}f(y))^2-|C|`$. The total lower bound is $`-I`$, independently of the values or complexities of the tag functions. Divide by $`N(N-1)`$ and include the remaining row character. This replaces (1) in the previous calculation by

```math
 -\frac{2\sqrt N}{N-1}-\frac{1}{2^{k-e-1}-1}.
```

It covers the zero scores on rank-deficient inputs as well.

## Avoiding a union bound on all functions

Fix the early set, local correction, guesses, and exposed generators just as [before](two-public-words-with-a-local-correction-to-the-cut.md#why-revealing-the-whole-table-before-the-cut-is-safe). Split the score into summands, one per **unordered pair** of distinct candidate tags. A summand is zero unless the matrix has full row rank and that very pair solves the system. On success it is the product of the cut signs there. The sum is the exact score, including zero at rank failure.

For one pair it is enough to specify the bit $`G_0(y)+G_0(v)`$ and the vectors $`G_i(y)+G_i(v)`$ for all rows, absorbing the corresponding linear contributions. These cost at most $`1+k(k-1)`$ bits. We never need to list functions on all the tags. A fixed pair term has the same limited independence across addresses as before. Set $`u=8k`$. There are at least $`2^{16k-h}`$ addresses per subcube. An average deviation of $`2^{-3k}`$ for this term has probability at most

```math
 (2u)^u 2^{-(16k-h)u/2} 2^{3ku}
 =2^{-40k^2+O_h(k\log k)} .
```

Union over the pairs and specified differences, and the previous addresses, local truth tables and guesses. This costs at most $`2^{k^2+O_h(k+\log n)}`$. Conditioning and then removing the conditioning on the exposed generators is legitimate separately for each fixed test. The simultaneous event now applies to any single circuit proposal, including one chosen after reading the generator coefficients. Summing the deviations costs at most $`2^{-k}`$. Summing the conditional means for the differences of an actual family of functions gives exactly the graph comparison. Separate pairwise minima could not be substituted for that step.

With the same size slack this is smaller than the allowed loss. The [one-row recovery](two-public-words-with-a-local-correction-to-the-cut.md#one-fresh-row-no-supplied-answers) still guesses only the selected early values and the other challenge bits. For each guessed address construct the system rows, solve for the pair, and apply the explicit circuits. Now $`2^m`$ has a larger fixed polynomial exponent. The polynomial cap on the clock and the polynomial bound on description lengths are otherwise unchanged. The direct construction and the return to the signed public bit never require the receiver to know a value of $x$.

## Hostile checks

[The signed replay](../experiments/reading_all_tag_products_of_a_hidden_binary_system.py) checks the graph on $`173\,736`$ unordered pairs. Exactly $`32\,004`$ nonedges have two common neighbors, including an elementary four-cycle. For $`43\,008`$ complete row and right side settings with one exposed row at four tag bits, direct cut evaluation agrees with the decomposition by ordered directions. There are $802$ exceptional ordered pairs and $`2\,782`$ others across those tests.

At two tag bits one row suffices. Use a three-bit payload pinned to five, a direct signed-literal challenge per field bit, the identity field lookup and the two mixed products of that row. All six independent row and right side settings give two solutions. The public requests pin an already true row and read the first payload bit with either polarity. Each full word passes all $`69\,728`$ active clauses on $`17\,845`$ names. All $240$ checked products match. Here the actual three-product parity

```math
 y_1 M_0+y_0 M_1+y_0 M_0
```

separates every pair because the direction is $`(M_1,M_0)`$. The initial test mistakenly used the second product together with the parity of both tag bits. That expression loses the row $`(0,1)`$. The first two displayed terms together lose the row $`(1,1)`$. This is a small test of the positions and the failure of any extrapolation from that size. It does not test the high-moment parameters.

```sh
python3 -B experiments/reading_all_tag_products_of_a_hidden_binary_system.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/RankOneTagIncidence.lean)
```

The Lean 4.19 check at trust zero uses `propext` and `Quot.sound` for the two incidence steps. The graph sum, conditional estimate, algorithm and cost are handwritten. No efficient proposer meeting the hypothesis on the growing inputs is known here. This is a sufficient condition for BIAS and no unconditional class conclusion.
