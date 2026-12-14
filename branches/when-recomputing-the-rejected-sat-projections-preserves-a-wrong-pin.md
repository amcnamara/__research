# When recomputing the rejected SAT projections preserves a wrong pin

**Under a wrong marker value, 28,257 individual record choices survive every round of deletion on a uniquely satisfiable input.** Every tentative pin has a supported signed table satisfying the full matrix equation at each recomputed rejection. Under the same test the earlier two-charge example loses its wrong marker. There the tentative switch choice matters.

## Which operation is tested

Use the written proper 3-CNF and its original numbered labels. Retain the canonical reached SAT syndrome in [the three-regular construction](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md), including delay $N/8$. The binary masks $x$ are exactly the $Q^2$ positions of the encoder $E$, with $Q$ the least power of four at least $64L$ for $L$ labels. No coordinate is moved or renumbered during inference.

Fix a trial value of the marked variable. Start with all labels consistent with it. In a current domain $D$, try a surviving label $i$ by temporarily removing all labels that conflict with $i$. Thus every other record of its own block is temporarily unavailable. Apply the following test to the resulting domain $`D_i`$.

1. In the normalized binary cubic space of [72a1eca5](when-local-syndrome-projections-agree-on-the-wrong-sat-tensor.md), set all fibers of unavailable labels to zero. Recompute $`J(D_i)`$, the encoder positions where no such tensor contracts to zero.
2. Seek nonnegative rational and signed integer tables of mass one on triples of blocks, including all repeated labels, with consistency, conflicts and rational support as in [11b127a4](integer-marginals-and-every-rejected-cubic-sat-address.md). Both tables must respect $`D_i`$. For the binary reduction $T$ of the signed table at every $`x\in J(D_i)`$ require

```math
                 T(x,-,-)=T(c,-,-),
```

where $c$ is any one block mask. These are the full matrix equations. Summing over two further blocks gives the previous scalar parity equations.

Delete a label only on failure of its own trial. Iterate through any deletion order until a full pass is stable. One may also run the test without a temporary pin. At most $L$ successful deletions can occur, with at most $O(L^2)$ one-label trials under complete passes. Each trial uses $Q^2$ binary eliminations on $O(L^3)$ coordinates, maximal rational support by polynomial linear programming, and one signed integer feasibility problem with at most $Q^2L^2$ extra binary congruences. Introduce integer quotient variables for those congruences and solve by polynomial Smith reduction, as in 11b127a4. This gives polynomial complexity for the specified test. The finite certificates below avoid materializing the huge systems.

Every genuine word respecting the initial marker survives. Inductively all its records are present. Trying one of them still permits the true selector cube in both systems. Every rejected position evaluates to one on the selector, since otherwise that cube is annihilated. Thus all matrix equations hold.

There is a dual way to prove failure on a wrong marker. Exhibit a nonempty set $C$ meeting every block, contained in the starting domain. Show every label of $C$ passes its trial inside $C$. If $C$ is contained in a larger current domain, the same witness tables remain permitted. Every newly permitted binary contraction witness can only *reduce* the list of rejections, leaving every still required equation satisfied. Hence no deletion order can touch $C$. We exhibit an invariant subset. Its cardinality need not equal the size of the final domain.

## Why the earlier two examples are decided

In the unpadded 899-label case the wrong pin already contradicts conservation in modulus three, by the pair transport of 11b127a4. The extra projection equations are redundant there. In the 1,887-label coprime example the static test passes. Try the value-one label of each of the two activation switches. Each such pin enforces one charge sector and hence contradicts signed conservation in the corresponding modulus. Both labels disappear. Under the wrong marker the common switch must be on, so the clause requiring one active sector has no supported record left. In particular neither test uses a decision tree over complete assignments.

## A fixed point on the opposite marker

Take 24 pigeons and 23 colors. Keep variables 1 to 5 as $b,y,f,g,h$ with $f,g,h$ forced to zero by seven proper exclusions, and use the clause $`b\lor[y=\eta]\lor f`$. At pigeon $i$ use 23 color bits and the threshold equations

```math
U_{i,0}=b,\qquad U_{i,23}=f,\qquad
U_{i,j-1}=X_{i,j}+U_{i,j},\quad 1\le j\le23
```

over the integers. At internal steps use the two implications to the previous flag, mutual exclusion, and the reverse disjunction. At the last step use equivalence. Pad binary clauses by $f$. Prohibit any two pigeons using the same color by one clause with $f$ per pair and color. At $b=1$ this would require an injection from 24 elements to 23, so $b=0$ in the unique solution. All threshold and color bits are then zero, and $`y=\eta`$.

Append two disjoint segments as in [the adjacent-swap construction](integer-marginals-and-every-rejected-cubic-sat-address.md#why-all-the-actual-rejection-equations-hold). In each, append $4m$ consecutive variables $d$ with clauses $`b\lor f\lor\neg d`$, where $`m=\log_2 Q=22`$ on this input. Within each segment the first $2m$ clauses follow the variable order and the other $2m$ are swapped in consecutive pairs. The clauses still force these variables to zero in the unique solution. Duplicate a constant clause before the segments as needed to keep the block count odd.

For the wrong marker take $b=1$. A record depends on at most two pigeons, or on at most one free bit. Include it in $C$ if attained by some assignment of distinct colors to its pigeons and some choice of the relevant free bit. Read $`U_{i,j}`$ as saying the assigned color is greater than $j$.

Choose any one label in $C$ and freeze a witnessing injection and the indicated free bit, if any. At least 21 colors remain available. For the unpinned pigeons, every set of at most six has a consistent uniform distribution on injections into the remaining colors. Take the other free bits independently fair. Every triple of blocks reads at most six pigeons. Pushing forward these laws gives the required rational tables inside $C$. The pin has probability one. No joint distribution on all pigeons is used.

### A signed distribution for the very same pin

We grant [Ciardo and Živný, STOC 2023, Proposition 7](https://www.cs.ox.ac.uk/people/standa.zivny/publications/cz23stoc-preprint.pdf#page=6), with $k(k+1)/2$ colors at level $k$. Here is the explicit signed realization used for the six-pigeon calculation. For each $`1\le j\le6`$ reserve a disjoint set of $j$ colors $`c_{j,1},\ldots,c_{j,j}`$. This uses 21 of the available colors. Always put the chosen unpinned pigeons in their original order. The empty list has mass one. For each nonempty subset $S$ of positions in a $j$-list insert color $`c_{j,i}`$ in each position $`i\in S`$, filling the rest with the previous signed table on $`j-|S|`$ positions in order. Give this contribution sign $`(-1)^{|S|-1}`$.

Each tuple is injective. Deleting any coordinate $r$ gives the table at $j-1$. Indeed for $S$ nonempty avoiding $r$, its projection uses the smaller table's deletion rule. It cancels the projection from $S$ with $r$ added. The singleton at $r$ remains with coefficient one. This proves consistency and total one. Set all unfrozen free bits to zero for the signed tables. Extend by the frozen choices. Every signed tuple lies in the rational support. Evaluating the clause and variable labels therefore gives supported signed tables, including consistency under marginalization after repeated blocks or partially overlapping pigeon sets. A fresh signed table can be used for each tentative pin.

### The same encoder after every tentative pin

One of the two segments has no frozen bit. Use the signed table modulo two in that segment. Initially all its bits are zero. Each bit has four change labels, two at the variable and two at the clause where $b=1,f=0$. All four belong to $C$ and are compatible with the pin. In a conflicting pair with just one change label, the other has zero slice because it prescribes a wrong constant. In a conflicting pair of change labels, their two slices sum to the block total. Unavailable labels already have zero slices. These are exactly the [free direction conditions](what-rejected-cubic-projections-say-about-a-marked-sat-bit.md). Changing any one of these bits through the simultaneous three-slot substitution cannot introduce an unavailable record. The same proof preserves the tentative pin.

Apply the [swapped-position lemma](../lean/SwappingCubicSatLabels.lean) of fdfc85df. For $z$ outside zero and one, any nonzero field row is odd on at least one change in this segment. It admits a normalized binary contraction witness. At zero, the possible nonzero row only sees $b=0$, absent already. At one, only the all-ones row rejects. This is the sum of an odd number of block masks, so **the full matrix equation holds automatically**. The same argument applies before choosing the temporary label. Thus $C$ has the required stability. For this wrong marker, all initial domains after a supported trial have just that one distinct rejected mask, as do all later domains containing the certified subset.

The content of the test is the simultaneous validity of conditional signed tables and of the newly computed global contraction constraints. A trial may use a separate normalized binary witness at each nonrejected row. Requiring a single binary table that contracts to zero on every nonrejected row would change the operation and could reject genuine multi-solution inputs.

## More simultaneous pins, conditional on a published hierarchy theorem

The previous finite example and its one-label fixed point need no external hierarchy lower bound. Here is a separate consequence **using** a stronger result. If a trial pins up to $t$ compatible records simultaneously, one can maintain a nonempty family of partial choices closed under restriction and extension through

```math
                     t=\Omega(L/\log L)
```

on a growing family of uniquely satisfiable signings. For each such partial choice, recompute the same binary tests with those pins. The claim concerns supported local choices and their projection tests. It does not grant a single compatible choice of all labels.

Use [Chan and Ng, *How Random CSPs Fool Hierarchies II*, STOC 2025](https://doi.org/10.1145/3717823.3718301), [full report TR25-026, Theorems 1.4 and 8.8, Remark 1.6, §3.2 and Appendix B](https://eccc.weizmann.ac.il/report/2025/026/download/). Take the stated 3-SAT application of their conditioned hierarchy, with equal templates in Remark 1.6. We use the existence of unsatisfiable signed 3-SAT instances of fixed linear density on $n$ variables with a solution at level $`k=\Omega(n)`$ in the conditioned combination of linear and affine integer programming. The [earlier transfer on projected positions](projected-cohomological-agreement.md#pa-escape-a-single-false-boundary-word-at-linear-level) used the cohomological variant for NAE. Here we need **positive support** as well.

Concretely use consistent probability tables on small sets respecting their clauses. For any supported pin on a small set $I$, there are consistent signed tables extending that pin with support inside the probability support. Only sets up to a small constant fraction of $k$ are needed. To enforce that the pinned variables stay fixed, read the table on $I$ together with the queried set and keep exactly the chosen assignment on $I$. The signed mass is one there. The positive tables can be conditioned by ordinary division. After this restriction, both types marginalize consistently. If a hierarchy is expressed in real probabilities, the same finite support is realized over the rationals by rational linear feasibility on the relative interior. No efficient generation of an unsatisfiable random input with its hierarchy solution is required by this existence result.

Use the same $b,y,f,g,h$ setup. For each source bit $w$ impose $b=0$ implies $w=0$. For each signed clause with literals $a,d,e$ create a separate bit $v$ computing the disjunction of $`\neg b`$ and $a$. Encode the equivalence by the two forward implications with false padding and its ternary reverse clause. Require $`v\lor d\lor e`$. Use the proper three-distinct-variable source. The unique genuine solution has $b=0$, sets every $w$ to zero and every $v$ to one, and forces $`y=\eta`$. At $b=1$ every $v$ reads just one source literal. In that mode any output label is a function of at most three source bits, or of one independent free bit. Every clause check is satisfied on the corresponding source probability support.

Choose $t$ of order $`n/\log n`$ with $`3t+9\le k`$, reducing the constant as needed. Append $t+1$ disjoint segments with at least $4m$ positions per segment and the same order rule. This costs $O(n)$ labels. For example take the segment parameter $`M=\lceil 2\log_2 n\rceil`$ for all large $n$, so $M$ exceeds the final extension degree $`m=\log_2 Q`$. Use the rule with half-length $2M$ as in 11b127a4. With an odd block count this gives $`L=\Theta(n)`$.

At the wrong marker keep a partial choice on at most $t$ records when their joint values have a positive witness on their source variables and independent free bits. Marginalization gives restriction and extension to each additional block up to this limit. At a trial on these records, fix any witnessing source tuple and the indicated free bits. The conditional source supplies tables on the union of its at most $3t$ pinned variables and at most nine more variables for three queried blocks. Push forward on these variables, including the previous independent choices for free bits. This gives supported signed and rational tables within the surviving domains. If tables on all scopes through $t$ blocks are also requested, replace $3t+9$ by $6t+9$ in the size check. This is still within $k$ for sufficiently large $n$. Every pin fixes at most one bit in the free segments, so one entire segment remains available. The binary witnesses and the matrix equation therefore still apply. In particular propagation of label deletions by any of these trials cannot eliminate the wrong marker. The running time for enumerating all scopes of size $t$ is not polynomial at the stated growing level.

## Evidence and limits

The [construction](../experiments/rechecking_the_cubic_encoder_after_a_tentative_sat_pin.py) and [checker](../experiments/check_rechecking_the_cubic_encoder_after_a_tentative_sat_pin.py), signed 7f7b03c0, use the original encoder and both signs. Run `python3 -Bu` on the checker with NumPy available. The three signed-archive runs including the two earlier controls passed.

* The deletion certificates on the two earlier inputs used 36 and 52 literal pair transports per sign. Every activation value one is excluded by the signed mass calculation. For a correct marker trial the genuine choice remains.
* The new instance has 1,261 variables, 8,692 clauses, 63,366 labels and a genuine word selecting 9,953 of them. Direct evaluation of 3,287,325 local settings per sign gave the same 28,257 positive records as the constructive witness search. Of these, 19,044 fix two pigeons, 8,496 one, 704 a single free bit, and 13 only constants. The first segment sufficed on 27,905 trials and the second on the remaining 352.
* The signed tables for zero through six unpinned pigeons have 1, 1, 3, 13, 75, 541, 4,683 entries respectively. Every deletion marginal was checked. On three literal same-color prohibitions for disjoint pairs, signed weights ranged from $-5$ to 1. This held with zero, one and two pigeon colors already frozen.
* The field size was 4,194,304, with binary modulus of integer value 4,194,307. For each of the two segments, the actual free changes attained the full rank at each of 190,744 Frobenius orbits outside zero and one. The ranks 2, 11 and 22 occurred at 2, 2,046 and 4,192,254 points. Thus each trial in the certificate leaves only the 2,097,152 all-ones positions rejected out of 17,592,186,044,416 addresses. Sharing that verified rank test across trials uses the fact that the chosen segment stays untouched. The proof handles the full matrices without enumerating dense cubes or the regular file.

[Lean](../lean/RecheckingCubicSatPins.lean), bac00a59, proves `loosen` and `fewer_rejections` without axioms. The declarations `matrix_eq`, `stable` and `survives` use only `propext` and `Quot.sound`. In a clean directory with the pinned 4.19.0 toolchain file, run `LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean` on `ShortParityBoundary`, `RejectedCubicProjection`, `SwappingCubicSatLabels`, then `RecheckingCubicSatPins`. The proof accepts an explicit signed feasibility predicate and address certificate per surviving label. The field span, the table construction, the original SAT reduction and the growing hierarchy theorem are separate inputs.

The pigeonhole contradiction is directly visible to a stronger ordinary algorithm. These examples price one local inference procedure. They do not bound all possible binary forms, signed tables on the full assignment, adaptive branching to a complete assignment, or general computation of a private phase on arbitrary reached syndromes.
