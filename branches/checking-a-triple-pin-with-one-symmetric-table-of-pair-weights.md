# Checking a triple pin with one symmetric table of pair weights

December 15, 2026. Family 947. Comparison for [the cubic reader](which-colour-survives-the-cubic-equations-on-a-signed-choice.md) on the same three-shore input after recovery. [Support checks](../experiments/which_pinned_triples_are_lost_after_fractional_support.py) and [integer certificate](../experiments/excluding_a_forced_triple_by_nonnegative_pair_marginals.py).

The middle colour at the first edge of the [42-element instance](every-supported-singleton-on-a-false-colour-choice.md) cannot occur. Even after pruning to 119 triples, each remaining triple can separately be chosen in a fractional cover with a signed integer solution on its support. Requiring the conditional covers to agree on pair weights rejects the middle colour in polynomial time. The same certificate works at every depth of the indicated expansion. Getting all 35 covers at the base still uses the receiver's separate argument.

## Which weights must agree

There is one variable per triple and a scope $R$ of three variables per shore element. Within each scope exactly one variable must be true. A pin specifies a chosen triple. Delete its competitors in every incident scope. Write $S$ for the remaining indices. All indices start at zero.

The basic linear program asks for nonnegative rational weights $x$ on $S$ summing to one in every scope. The local probability of the tuple choosing $i$ is precisely $`x_i`$. The signed test asks for integer weights on the same equations. In the combined test allow signed weights only on the maximal fractional support. This support is attained by averaging one witness per possible positive entry. A fractionally forced one also has signed value one by any incident scope. These tests are polynomial by rational linear programming and integer linear equation solving. In particular one need not solve an integer program with nonnegative bounds.

The cross-field comparison was with promise constraint satisfaction, block symmetry, singleton consistency and lifted linear programs. [Brakensiek, Guruswami, Wrochna and Živný, Section 3 and Theorem 3.2](https://www.cs.ox.ac.uk/Stanislav.Zivny/publications/bgwz20sicomp-preprint.pdf#page=6) give the support convention and a sufficient symmetry hypothesis. For exact-one as both relations, encode a polymorphism by the Boolean value $F(A)$ on the indicator of a subset of positions. Every ordered partition into three possibly empty parts has

```math
F(A)+F(B)+F(C)=1.
```

Taking two parts empty gives $`F(\varnothing)=0`$ and $F$ of the full set one. Combining the first two parts now gives finite additivity on disjoint sets. Exactly one singleton has value one. Such a projection cannot be symmetric inside every block of a partition of minimum block size two. The general symmetry theorem gives no completeness here.

[Ciardo and Živný, Algorithm 1](https://arxiv.org/pdf/2107.05018v4#page=10) prune local tuples by individually forcing them in the basic program and then check combined feasibility. [Remark 19](https://arxiv.org/pdf/2107.05018v4#page=14) also compares iterating the combined test itself. On these scopes the positive tuple probes suffice. If the zero value at a site is to stay, some other surviving tuple of an incident row must witness it. The receiver's closed set supplies those witnesses whenever there is such an alternative. This changed the first comparison from a single signed check to repeated probes. The [earlier positive probes](positive-triple-probes-on-cyclic-three-shore-sat-matchings.md) use binary implications and the [integer table test](a-first-public-pair-when-every-local-record-admits-integer-weights.md) uses a different choice system. Here each colour class in a projection of the 42-element example is a matching of three disjoint edges. This fails the complete multipartite class condition of [the rainbow matching result, Theorem 4 and Lemma 10](https://arxiv.org/pdf/2604.21025v1#page=5).

## What the support removes

The support replay uses exact rational primal vectors and checked separating vectors. A signed sum of the scope equations giving nonnegative coefficients on the allowed columns and right side minus one rules out the basic program. With right side zero it forces the columns with strictly positive coefficients to vanish. A fractional vector positive on everything else proves maximality. Z3 proposes the vectors. The checks use integers and rational numbers.

* For the shuffled planted instance with 12 elements per shore and seed 289, the false pin at index 0 already fails upon removing competitors. The true pin at 20 retains 12 choices after probing.
* For size 16 and seed 134, pin 7 removes indices 9, 10, 28, 42 and 47. There are 42 other variables besides the chosen one. Both strict fractional and signed feasibility hold. Forcing in parallel each surviving option in the basic program leaves two, then zero. Without the pin, the same rule goes from 48 to 18 to 16. Those 16 hit each scope exactly once and are therefore the unique cover. The other trials at indices 42 and 47 leave respectively 16 and zero.
* Two smaller planted systems switch one third coordinate with a disjoint Latin block of order three. At size six pin 10 and at size eight pin 16, the fractional and signed tests separately pass after eliminating conflicts. Fractional support has sizes 9 and 13 out of 12 and 18 respectively. On those supports three and five indicated scope equations respectively sum to even coefficients and odd right side. The larger source also has a directly checked cover with the pin removed. It exceeds the earlier positive probe's two-use bound.
* For the twisted 42-element source fix indices 1 and 30. Among 114 allowed triples 100 have fractional support. Signed feasibility passes before that restriction. On the 100, rows 0, 31, 46, 57, 98 sum to even coefficients. Thus 30 can itself be deleted by the stronger probe on the false pin. The [119 certificates](every-supported-singleton-on-a-false-colour-choice.md#a-closed-set-for-the-stronger-test) for the remainder are used as given.

## A common table

Index the alternatives together with a mass symbol $`*`$. Take a symmetric entrywise nonnegative table over the rationals with

```math
 X_{**}=1,\qquad X_{ii}=X_{i*},\qquad
 \sum_{i\in R}X_{ij}=X_{*j}\quad\text{for every scope }R\text{ and every }j.
```

Require $`X_{1*}=1`$ for the middle colour. The outer product of a cover extended by mass one meets every condition. Conversely, for any positive marginal, dividing its column by the marginal gives a fractional probe choosing that alternative. Symmetry makes these conditional probes agree on joint mass. We use exactly the displayed linear constraints, a degree-two lift in the sense of Sherali and Adams. The [constraint hierarchy comparison](https://arxiv.org/abs/2203.02478) uses its own level convention. No positive semidefinite constraint is needed here.

In each row containing the chosen index the remaining mass marginals vanish. Nonnegativity and the scope equations at each such zero marginal make its entire column vanish. Thus the pinned column equals the mass column. Also any two distinct indices in one scope have joint weight zero by the diagonal equation.

The integer checker quotients the 127 formal indices by the scope sums equalling mass, index 1 equalling mass, and vanishing of indices 0, 2, 43, 76, 85, 88. These are equalities against every column. There remain 25 free indices. Express each old index in these coordinates and use the same denominator throughout. A symmetric bilinear form on these coordinates has 325 entries. Imposing diagonal and same-scope identities leaves 216 dimensions before mass normalization.

For the 214 triples $`(i,j,c)`$ in `TERMS` the verified identity is

```math
384988884 X_{**}+\sum_{(i,j,c)\in \mathrm{TERMS}}c X_{ij}=0.
```

The checker substitutes both indices in every term, using the common squared denominator, and reduces the resulting row by the diagonal and conflict equations to the zero vector. This uses fraction-free row operations on integers. Every coefficient in the sum is at least 6713784, impossible at nonnegative entries and mass one. The search used a floating linear program for a small set of generators of the negative mass functional. Only the integer identity is needed.

## Expansion and limits

In each replacement by the complete bipartite graph $`K_{3,2}`$, sum the three port equations for a colour and subtract the two inner equations for that colour. Each internal variable cancels exactly once. The boundary is the old colour equation with multiplier $`3-2=1`$ on the right. This holds against each retained column, including mass. Edge choice equations on retained edges stay intact. Taking the principal subtable therefore projects every feasible expanded table to a feasible old one with the same pin. The checker compares all 126 original equations against the expansion with 630 rows. Iteration proves rejection at every depth without needing to recognize the expansion to run the linear program.

The receiving [word calculation](which-colour-survives-the-cubic-equations-on-a-signed-choice.md) at `8f07279c9` accepts this cheaper exclusion. It separately recovers the three counts 13, zero and 22 and lifts actual assignments after contraction. The integer certificate applies to recovered exact-one equations. It gives neither a binary polynomial calculus refutation at degree two nor a general method to find the word. Priority of the particular comparison is open. No complexity class conclusion follows.
