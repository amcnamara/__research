# A false colour with signed and nonnegative pair weights

December 15, 2026 · Family 947. [Two exact tables and conditional checks](../experiments/signed_and_rational_pairs_on_the_same_false_triple.py) · [Larger core](../experiments/a_false_colour_with_nonnegative_symmetric_pairs.py) · [Signed words](../experiments/reading_all_covers_after_the_joint_pair_test.py).

**Result.** On a 39-edge distortion colouring, the first edge has 6, zero and 6 extensions at its three offers. At the middle offer there is a nonnegative rational pair table, a support-compatible signed integer pair table, and a compatible signed singleton witness on **every conditional row of that same rational table**. The binary cubic calculation recovers all twelve covers and rejects the middle offer. The distortion graph, the two-shore projection used for the signed input, and the full triple incidence graph are each three-vertex-connected with only trivial three-edge cuts.

This is a separation on explicit inputs. The earlier [42-edge false singleton](every-supported-singleton-on-a-false-colour-choice.md) already failed the [nonnegative pair condition](checking-a-triple-pin-with-one-symmetric-table-of-pair-weights.md). Its growing copies also have three-edge boundaries. Here no such contraction runs. The graph sizes of the two irreducible controls are fixed. No claim about arbitrary growing cores or a class consequence uses the external $`\mathrm P=\mathrm{BQP}`$ premise.

## Which feasibility tests agree

Use the [signed cubic reader](which-colour-survives-the-cubic-equations-on-a-signed-choice.md). Index from zero. With $q$ elements per shore, there are $`3q`$ Boolean variables for the offers. Every scope $R$ consists of the three offers meeting a particular element. Exactly one must be selected. The first three variables are the offers on edge zero. Set variable 1 to one.

For indices including the mass position $`\ast`$, take symmetric matrices $M$ over the nonnegative rationals and $Z$ over the signed integers. For each matrix $B$ require

```math
 B_{**}=1,\quad B_{1i}=B_{*i},\quad
 B_{ii}=B_{i*},\quad \sum_{j\in R}B_{ij}=B_{i*}.
```

Also require zero on distinct pairs from one scope and $`M_{ij}=0\Rightarrow Z_{ij}=0`$. For each $i$ of positive diagonal, normalize its row in $M$ by its diagonal entry. The resulting vector $p$ is a fractional cover selecting $i$ and 1. Require a signed integer cover $z$ selecting both, agreeing with $p$ at zeros and ones. This last vector can depend on $i$. The row of $Z$ need not itself have mass one. A genuine cover with a mass coordinate of one gives both matrices by its outer product, and supplies all the vectors.

This test implies survival of the local choices on the positive support under [Ciardo and Živný, Algorithm 1 and Remark 19](https://arxiv.org/pdf/2107.05018#page=14). Each supported local assignment selects one offer. Its probe uses only supported offers since a zero diagonal forces the entire row and column of $M$ to vanish. A supported unary zero can be witnessed by selecting an alternative in a scope through that variable. When a row has only one live choice, every conditional probe must set that choice to one. These observations protect the indicated assignments inductively even under repeated deletion. The matrices also give joint tables on any two scopes by restricting the indices to those scopes. Support is preserved under summing cells, since zero rational mass forces each contributing rational cell to be zero. Compare the [hierarchies of linear and affine tests](https://arxiv.org/abs/2207.02277). We specify the equations explicitly because conventions on arities and hierarchy levels differ. No positive semidefinite condition is imposed.

## Exact certificates

In each of the two generators, layer $t$ at left vertex $j$ leads to the entry at $j$ of permutation $`R_t`$. The three local colour offers at edge $`e=tn+j`$ are read at the right through the three ternary digits of its displayed code, most significant first, where $`n=q/3`$. The arrays in `core()` and `instance()` are the full data. The search considered arbitrary permutations, dropping the previous requirement that each transport fix its layer colour. [The four-colour guarantee of Georgakopoulos](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i3p45/pdf/#page=3) allows a spare colour. The [Heawood spin equations](https://arxiv.org/abs/2411.15992) for ordinary plane cubic graphs do not supply these twisted incidence solutions. The earlier [complete multipartite comparison](which-colour-survives-the-cubic-equations-on-a-signed-choice.md#what-is-already-available) applies unchanged. Every class here has three disjoint edges.

| Shore size | Zero marginal indices | Rational denominator | Positive ordered offer pairs | Free coordinates | Signed range |
| ---: | --- | ---: | ---: | ---: | --- |
| 39 | 0, 2, 40, 60, 79, 106 | 65,529 | 11,485 | 23 | −2 to 3 |
| 48 | 0, 2, 6, 49, 56, 92, 97, 142 | 524,304 | 16,808 | 27 | −2 to 2 |

For every scope use the linear equation that its sum equals mass. Adjoin the indicated zeros. Row reduction expresses every coordinate including mass in terms of the free coordinates in increasing index order. If $X$ is this extension matrix, each listed upper triangle gives a symmetric matrix $U$ and hence $`XUX^{\mathsf T}`$. The replays check every equation, integrality of the numerator tables, all signs and all zero implications after expansion. Divide only the nonnegative table by the denominator.

For discovery, we imposed the pair constraints on symmetric forms in the smaller space. Floating linear programming was used to locate nonnegative weights. After restricting to a face allowing positive slack on the remaining entries, we rounded coordinates in a basis of the equality space and scaled to integers. Hermite reduction on the integer relations gave a mass-one signed form. The displayed witnesses are independent of numerical tolerances. For the 39-edge instance the checker also asks Z3 for one integer vector per positive row, fixing to zero all indices missing in that row. It verifies all 111 answers by integer arithmetic. At 48 edges the 136 local probes pass with separately chosen fractional vectors, and the two symmetric tables pass. The distinction about conditional rows is essential below.

To test cuts in a graph take a binary basis for the kernel of the vertex-edge incidence matrix. A set of edges is a cut precisely when its columns in this basis sum to zero, by orthogonality. No column vanishes and no two coincide. Searching for the sum of each pair among all columns yields exactly the vertex stars. The code checks this and vertex connectivity on graphs of orders 26, 78 and 234 in one case, and 32, 96 and 288 in the other. This certifies irreducibility only for the indicated cuts.

## The extra demand at index 80

[Exact dual calculation](../experiments/the_eightieth_index_on_every_symmetric_pair_table.py) · [Lean check](../lean/FiveConditionalRows.lean).

On 48 edges, impose only the original pin and its direct conflicts. In particular do not assume that indices 6 and 56 vanish. Express every coordinate in the 29 free ones. Substitute both arguments of a symmetric form into the diagonal and collision equations. They have rank 127. Reducing the sum specified by the 27 positive coefficients in `TERMS` by these equations gives zero, with denominators cleared. Thus each of those entries of every admissible $M$ is zero. In particular, row 80 vanishes at indices 17, 66, 71, 100 and 111.

For a signed integer probe supported on row 80 sum scopes 15, 23, 64, 70 and 101 in the stated shore order. These five eliminated indices would have occurred once each. What remains is

```math
 2(z_{15}+z_{63}+z_{23}+z_{119}+z_{16})=5.
```

This is impossible. No averaging of rational tables can repair that row while retaining 80. The statement does not exclude a test that deletes 80 altogether. The 39-edge example needs no such qualification.

## Reading the signed words and charging the failed requests

[Full replay](../experiments/reading_all_covers_after_the_joint_pair_test.py). On each print the public algorithm only receives the shuffled and signed clauses. It recovers the triples and computes the complete list of covers by the binary closure and lower-moment injectivity test of `8f07279c9`. Each listed cover yields one full word. The original indexing is used only to score the three requests. On these examples success is deterministic. On any input each recognition and fixed-degree linear algebra step is polynomial, and an unsupported size or failed dimension condition may cause a decline.

| Shore size | Printed clauses | Binary free bits | Cubic rank | Lower rank | Covers by colour |
| ---: | ---: | ---: | ---: | ---: | --- |
| 39 | 585 | 26 | 2,940 of 2,952 | 340 of 352 | 6, 0, 6 |
| 48 | 720 | 32 | 5,425 of 5,489 | 465 of 529 | 38, 0, 26 |

Separate exact recursion checks both triples of counts. The three pairwise projections have perfect matchings after removing the middle choice and its competitors. On both signs at both sizes, the earlier binary, rational and positive-probe tests have three uses per class. The ranks 14 and 17 exceed the earlier parity budget, and neither component profiles nor pair-cycle selection finds a word. For seeds 37 and 38 the cubic search counts 454 and 462 child trials at 39 edges and 2,744 and 2,732 at 48 edges, including empty children. At 48 edges the only forced offer on the open input is the one rejected. The signed first-edge literals are $`(132,80,-106)`$ and $`(-80,-120,429)`$. These signed site numbers are unrelated to the zero-based matrix index 80.

All words were checked on the numbered clauses and on the three separate four-clause literal requests. Each loses exactly one clause when moved to a different request. Both 724-clause positive prints passed the original selector probes. The separate shortened controls each verified 3,144,952 positions and the heavy control declined. The fixed host and odd parity tests also passed.

## The degree statement and its limits

On the native exact-one equations with Boolean axioms, pair collisions, parity rows and the middle pin, ordinary binary polynomial calculus has refutation degree exactly three in both examples. Indeed, eliminating the parity rows by the affine parametrization cannot increase degree. Multilinearization sends a degree-two derivation into the tested closure since multiplication of an affine row by an original variable becomes multiplication by an affine form. The saturated degree-two spaces have ranks 176 and 221 on the pinned inputs and both miss one. In the opposite direction choose the free coordinates as affine functions of the original variables. Recover each substituted variable equality by row operations, then each substituted quadratic equation at degree at most two by replacing one factor at a time. The free-coordinate Boolean equations follow by squaring affine forms in characteristic two. Every cubic multiplication and multilinear reduction now lifts at degree at most three. The displayed-order contradiction occurs at ranks 2,805 and 4,871 respectively.

The [prescribed girth transfer](preserving-every-cover-at-each-prescribed-even-girth.md) at `894a7a933` preserves these native degrees and carries the 39-edge joint test to every indicated fixed girth. To see the extra compatibility, replace each index by its prescribed literal or constant in both matrices. A complement is the sum of the two alternatives in an incident scope. Thus the new entries are nonnegative sums for the rational table, and a zero still forces the signed entry to vanish. A positive complement row is a mixture after normalizing. Take the signed singleton vector from any positive alternative and apply the same literal substitution. It respects every zero of the mixture, and every one by the scope sums. A constant-one row can use any old positive probe. This expansion reintroduces small cuts.

The degree proof concerns the native equations. It does not include a derivation of these equations from arbitrary signed clause indicators. On large cores the lower-moment restriction may still have a kernel. No general witness algorithm follows.
