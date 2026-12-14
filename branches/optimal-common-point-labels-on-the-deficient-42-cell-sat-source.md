# Optimal common point labels on the deficient 42-cell SAT source

The returned two-loss old word on the signed 42-cell source minimizes the exact optimized complete-tuple price among products of common legal point labels. The labels may vary independently with the repetition tag. This assertion holds for every repetition count and every fixed mean optional-noise rate in the complete-tuple law. The raw optimum of two alone does not certify the assertion, since two faulty occurrences could belong to one site. [Source and receiver](a-passing-compact-sat-word-from-a-deficient-hidden-matching.md) · [Independent numbered replay and single-site relaxation](../experiments/check_two_damaged_sites_on_the_numbered_compact_sat_source.py)

## A finite certificate from the signed clauses

The original 5,670 ternary clauses use 3,402 five-occurrence sites. Every site belongs to exactly one scope of multiplicity three and to two outside rows of singly occurring scope. A common legal label on the repeated scope supplies the majority bit at each of its three sites. Call a site damaged if either outside occurrence disagrees with that majority.

Give every site a Boolean majority variable and a damage flag. Keep each core clause intact. In each outside clause adjoin the three damage flags of its sites as positive literals. Impose at most one flag over the entire input. Any table with at most one damaged site satisfies this relaxation via its actual majority and flags. Conversely a satisfying assignment can keep all core labels and fix each failed outside clause at a flagged site, since each outside scope occurs once. Thus UNSAT certifies at least two distinct damaged sites per common table. The independently generated raw instance returned UNSAT in Z3 on each recovered layout. A second encoding gives each active flag a distinct fixed value on the same twelve address bits. On the 46,494 clauses derived from the bare receiver, CaDiCaL proposed 92,786 LRAT additions and the independent checker replayed 4,503,819 positive unit-propagation hints through the empty clause. The returned table attains two sites with just one disagreement each.

The fixture uses the published 42-cell construction, its original signed renaming with seed 26 and a final row shuffle with seed 5331. The reader receives only the numbered microscopic triples. It recovers the old clauses and their signed embedding, obtains a maximum logical matching missing two vertices, and recomputes every occurrence vote directly from each returned label. Every emitted named bit is checked on both original printers. The immovable-packing extension maximizes each of two residual components of 21 triples at eight choices. [Exact repair and comparison](../experiments/check_two_damaged_sites_on_the_numbered_compact_sat_source.py)

| Returned assignment | Old loss | Counts of zero, one, two minority occurrences | Bare loss on 107,730 | Decorated loss on 141,750 |
| --- | ---: | --- | ---: | ---: |
| Repaired overlap | 2 | 3400, 2, 0 | 2 | 2 |
| One layer per cell | 4 | 3400, 0, 2 | 4 | 4 |
| Maximum extension of the retained packing | 4 | 3398, 4, 0 | 4 | 4 |

## Comparing every product on the complete tuple law

Given a common left site tuple, the conditional right projection law is a product of coordinate vectors $(1-p,p)$ up to bit switches. Here $p$ is the minority fraction among five occurrences. With independent fair signs at distinct projected labels, the bias $b$ is their weighted sum. Its price is $`H_e(b)=\mathbb E\min(X,Y)/30`$, where the independent binomials have fifteen trials and respective parameters $c(1+b),c(1-b)$ with $c=(1-e)/4$. [Complete experiment and native transfer](projected-clause-labels-at-the-compact-sat-verifier.md)

The function $`H_e`$ is concave. The expectation of $X+Y$ is constant. The variable $X+15-Y$ is the sum of thirty independent Bernoulli variables, each with affine slope $c$ in $b$. For $`g(s)=|s-15|`$, the second derivative of its expectation is the sum over ordered pairs of different trials of $`c^2\mathbb E[\Delta^2 g(S)]`$, with those two trials omitted from $S$. All terms are nonnegative. The identity $`2\min(X,Y)=X+Y-|X-Y|`$ gives concavity, including by continuity at endpoints.

Holding the other coordinate laws fixed, the bias after a split is $(1-p)A+pB$, where $A,B$ are independent identically distributed copies of the bias on the other coordinates. For $`p\le p'\le1/2`$, the vector $(1-p',p')$ is a convex mixture of $(1-p,p)$ and its reversal. Concavity and exchangeability show that increasing $p$ weakly increases expected price. One can make this comparison one coordinate at a time before averaging over old sites. At each tag sort the 3,402 possible minority fractions. Every legal table has at least two positive entries, each at least $1/5$. Its ordered list therefore dominates the repair list with two entries $1/5$ and all others zero. Independent uniform ranks at each tag couple these lists while preserving every table's law. The repaired product attains the exact minimum on the complete law. The directly scored files in the table are the two old-clause lifts.

## The repetition threshold on the 42-cell source

A right reader can improve on this exact fixed-product optimum by choosing one legal point after reading the entire tuple. Two reconstructed tables from disjoint exposed cells pass at 37,500 repetitions, even though fixed-order causal choices already fail from 36,823. The construction prices both original complete verifiers. [Whole-tuple selector](a-single-sat-point-chosen-after-reading-the-whole-clause-tuple.md)

The number $K$ of nontrivial projections for the optimal table is binomial with parameters $u,2/3402$. At $K=0$ the bias is one fair sign. At $K+1$ it has distribution $(4A+B)/5$ for independent copies of the bias at $K$. If $`M_j(K)=\mathbb E[b^{2j}\mid K]`$, symmetry removes every odd term and gives

```math
M_j(K+1)=5^{-2j}\sum_{i=0}^{j}{2j\choose 2i}4^{2i}M_i(K)M_{j-i}(K).
```

The numerical check expands the bank minimum as a sum of products of binomial survival polynomials. It evaluates fifteen moments by the split recurrence, rounds outwards on an 82-bit grid and includes the entire uncomputed binomial tail. For the layer control it uses weights $3/5,2/5$. For the packing control it uses four damaged sites. The signed transfer to the final print costs at most $`55\eta`$ above the zero-noise price and $`55\eta+\eta^2/(4(1-\eta))`$ below it, at $`\eta=2^{-25}`$. At $`u=30{,}000`$ this gives the following outward enclosures. [Independent exact arithmetic](../experiments/check_independent_binomial_splits_on_the_deficient_sat_source.py) · [Compiler tolerance](projected-clause-labels-at-the-compact-sat-verifier.md)

| Common labels | Normalized final loss | Cutoff $3/32$ |
| --- | --- | --- |
| Repaired overlap | $`[0.0933694064,0.0933726848]`$ | Pass |
| One layer per cell | $`[0.0938703449,0.0938736233]`$ | Fail |
| Maximum extension of the retained packing | $`[0.0939004276,0.0939037065]`$ | Fail |

Adding a repetition can only increase the untrimmed optimized price by the same concavity comparison with a trivial split. The repaired product gives strict passage through $`u=36{,}630`$ whenever the registered transfer applies. From $`u=36{,}745`$ every product of legal common point labels fails on this source, even when each tag chooses its own table and all pivot and private bits are optimized. At these two boundaries the transferred upper and lower respectively are below $0.093749986$ and above $0.093750009$. The tolerance leaves 114 intervening integer values unresolved. These are complete-law estimates conditional on the registered reduction and public inherited-mask convention. The 30,000-coordinate verifier has been priced analytically.

## A stronger discrepancy bound for every cubic host in the family

Let $`d=k-2\nu(H)`$, $`U_{xy}`$ be the total number of empty rare-shore elements, $`U_z`$ the number of empty third elements and $`T_z=\sum_z(m_z-1)_+`$ the total third-shore surplus in the selection of rare sites made by one tag's occurrence-majority word. All its repeated core labels are legal. The parent extracts a logical matching missing at most the number $F$ of elements with counts different from one. Its count $`F\le 3V-U`$ with $`V=U_{xy}+T_z`$ and $`U=U_{xy}+U_z`$ gives $`d+U_z\le 2U_{xy}+3T_z`$. This uses the parent's two distinct third-site charges when a bad cell receives requests from all three good neighbors. [Deficiency extraction](a-passing-compact-sat-word-from-a-deficient-hidden-matching.md#a-converse-for-arbitrary-selected-triples)

Write $`W=8n_1+12n_2`$ for one tag. Every empty rare element forces a discrepancy on at least one outside occurrence. A site has at most two such occurrences and contributes at least six per discrepancy. Thus rare sites contribute at least $`6U_{xy}`$. In the exterior gauge, a selected core has its two majority sites false. When a third element has two selected cores, their signed pair row fails in the majority word. Its common legal label forces a discrepancy costing at least eight in this group. With three selected cores, all four outside rows fail, costing at least twenty-four. Third elements have disjoint majority sites, also disjoint from the rare sites. Therefore
```math
W\ge 6U_{xy}+8T_z\ge 8d/3.
```
Exhausting the legal core words and one possible correction per failed outside row gives minimum local charges $0,0,8,24$ at third counts $0,1,2,3$. Further changes can only increase the charge. The bound tolerates arbitrary labels on all outside rows.

The coordinate collision is $1-W/(2025k)$. Independent tags multiply, including when their label choices differ. Consequently collision is at most $`\exp(-8ud/(6075k))`$. At $`ud/k\ge5261`$ this is strictly below the registered necessary collision threshold $`0.00097999623117\ldots`$. All common point products then fail on both printers with every private completion. The parent proved the same conclusion at 7100. The checker recovers the fifteen Bernstein coefficients from independent binomial tails and encloses the exponential rationally at both adjacent integers 5260 and 5261. Lean 4.19 verifies the two local discrepancy charges, the empty rare charge, their combination with the parent's deficiency inequality and the two-site weight bound at trust zero. The price comparison concerns inherited coherent product exteriors. [Local and numerical checks](../experiments/check_independent_binomial_splits_on_the_deficient_sat_source.py) · [Lean charge inequalities](../lean/CompactMatchingDamage.lean)
