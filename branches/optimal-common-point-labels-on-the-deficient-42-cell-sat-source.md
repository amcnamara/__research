# Optimal common point labels on the deficient 42-cell SAT source

The returned two-loss old word on the signed 42-cell source minimizes the exact optimized complete-tuple price among products of common legal point labels. The labels may vary independently with the repetition tag. This assertion holds for every repetition count and every fixed mean optional-noise rate in the complete-tuple law. The raw optimum of two alone does not certify the assertion, since two faulty occurrences could belong to one site. [Source and receiver](a-passing-compact-sat-word-from-a-deficient-hidden-matching.md) · [Independent numbered replay and single-site relaxation](../experiments/check_two_damaged_sites_on_the_numbered_compact_sat_source.py)

## A finite certificate from the signed clauses

The original 5,670 ternary clauses use 3,402 five-occurrence sites. Every site belongs to exactly one scope of multiplicity three and to two outside rows of singly occurring scope. A common legal label on the repeated scope supplies the majority bit at each of its three sites. Call a site damaged if either outside occurrence disagrees with that majority.

Give every site a Boolean majority variable and a damage flag. Keep each core clause intact. In each outside clause adjoin the three damage flags of its sites as positive literals. Impose at most one flag over the entire input. Any table with at most one damaged site satisfies this relaxation via its actual majority and flags. Conversely a satisfying assignment can keep all core labels and fix each failed outside clause at a flagged site, since each outside scope occurs once. Thus UNSAT certifies at least two distinct damaged sites per common table. The independently generated raw instance returned UNSAT in Z3 on each recovered layout. The returned table attains two sites with just one disagreement each.

The fixture uses the published 42-cell construction, its original signed renaming with seed 26 and a final row shuffle with seed 5331. The reader receives only the numbered microscopic triples. It recovers the old clauses and their signed embedding, obtains a maximum logical matching missing two vertices, and recomputes every occurrence vote directly from each returned label. Every emitted named bit is checked on both original printers. The immovable-packing extension maximizes each of two residual components of 21 triples at eight choices. [Exact repair and comparison](../experiments/check_two_damaged_sites_on_the_numbered_compact_sat_source.py)

| Returned assignment | Old loss | Counts of zero, one, two minority occurrences | Bare loss on 107,730 | Decorated loss on 141,750 |
| --- | ---: | --- | ---: | ---: |
| Repaired overlap | 2 | 3400, 2, 0 | 2 | 2 |
| One layer per cell | 4 | 3400, 0, 2 | 4 | 4 |
| Maximum extension of the retained packing | 4 | 3398, 4, 0 | 4 | 4 |

## Comparing every product on the complete tuple law

Given a common left site tuple, write the conditional right projection probabilities as the product of the coordinate vectors `(1−p,p)`, up to independently complementing their labels, where each `p` is the minority fraction among five occurrences. With independent fair signs at every distinct projected label the bias is their weighted sum. The price at bias (b) is (H_e(b)=\mathbb E\min(X,Y)/30), where the independent binomials have fifteen trials and respective parameters (c(1+b),c(1-b)) with (c=(1-e)/4). [Complete experiment and native transfer](projected-clause-labels-at-the-compact-sat-verifier.md)

The function (H_e) is concave. The expectation of (X+Y) is constant. The variable (X+15-Y) is the sum of thirty independent Bernoulli variables, each with affine slope (c) in (b). For (g(s)=|s-15|), the second derivative of its expectation is the sum over ordered pairs of different trials of (c^2\mathbb E[\Delta^2g(S)]), with those two trials omitted from (S). All terms are nonnegative. The identity (2\min(X,Y)=X+Y-|X-Y|) gives concavity, including by continuity at endpoints.

Holding the other coordinate laws fixed, the bias after a split is ((1-p)A+pB), where (A,B) are independent identically distributed copies of the bias on the other coordinates. For (p\le p'\le1/2), the vector ((1-p',p')) is a convex mixture of ((1-p,p)) and its reversal. Concavity and exchangeability show that increasing (p) weakly increases expected price. This comparison can be applied one coordinate at a time before averaging over old sites. At each tag sort the 3,402 possible minority fractions. Every legal table has at least two positive entries, each at least (1/5). Thus its ordered list dominates the repair list with two entries (1/5) and all others zero. Independent uniform ranks at each tag couple these lists while preserving every table's law. The repaired product attains the minimum claimed above. Compiler perturbations have the signed tolerance in the complete-law transfer. The directly scored files in the table are the two old-clause lifts.
