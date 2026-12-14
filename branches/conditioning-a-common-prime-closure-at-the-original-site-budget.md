# Conditioning a common prime closure at the original site budget

[The joint prime argument](pinning-linear-sized-records-before-the-first-public-pair.md) at `97493aca` supports more sites than its stated sufficient budget. Under its expansion hypothesis, pinning $a$ groups allows simultaneous inspection of $b$ groups whenever

```math
                 a+b\le D=\lfloor h/8\rfloor.
```

In particular both can have size $`\lfloor h/16\rfloor`$, improving $`\lfloor h/64\rfloor`$. One common pinned extension per family is essential to the proof. A separate order-47 check prevents a shortcut requiring every allowed triple to have signed unit weight for an arbitrary prescribed singleton ordering.

## Consistency before conditioning

Grant the [five-plane local weights](pinning-linear-sized-records-before-the-first-public-pair.md#giving-any-one-triple-integer-weight-one). Each rational singleton is uniform. Each signed singleton has values $`\pm1`$ of total one. On a ternary constraint $e$, either edge law $`Q_e`$ has the corresponding pair products as its two-site marginals. The rational law is positive precisely on the allowed records. The signed table vanishes outside them. For any one allowed triple its signed coefficient can be set to one, preserving the prescribed pair products.

For every nonempty collection $F$ of at most $h$ edges suppose $`|V(F)|>7|F|/4`$, with the same $`h\ge64`$ as before. For each $`|A|\le D`$ take the inclusion-maximal minimizer $`F_A`$ of $`2|V(F)\setminus A|-3|F|`$ over at most $h$ edges. Write $`W_A=A\cup V(F_A)`$.

Here are the bounds used. Comparison with the empty collection gives $`|F_A|\le4|A|`$. For $`A\subseteq B`$ the union of their minimizers fits under $h$ since $`8D\le h`$. Comparing the smaller minimizer with the intersection and the larger with the union gives nesting, by the [vertexwise inequality](pinning-linear-sized-records-before-the-first-public-pair.md#making-the-pins-consistent). This includes uniqueness when $A=B$. For nonempty $`J\subseteq F_B\setminus F_A`$, adding $J$ to $`F_A`$ costs strictly more by maximality. Thus $`2|V(J)\setminus W_A|>3|J|`$. A site outside $`W_A`$ lies on exactly one of the remaining edges of $J$.

Choose the edge tables once. On the entire closure $`W_A`$ use the product

```math
        M_A(x)=
        \prod_{i\in W_A} w_i(x_i)
        \prod_{e\in F_A}\frac{Q_e(x_e)}{\prod_{i\in e} w_i(x_i)} .
```

To project $`M_B`$ to $`W_A`$, repeatedly sum a fresh site present in only one remaining extra edge. Its own singleton cancels inside that factor, and summing the edge numerator gives exactly the other two factors in the denominator. Delete that site and edge. Sum isolated extra singletons last. This proves the projection identity and gives mass one by taking $A$ empty. The [Lean calculation](../lean/PinnedPrimeClosure.lean) at `597a2549` checks the incidence step and signed cancellation. The proof uses exactly the same edge law throughout the nested family.

Let $H(A)$ be the support of the rational measure projected onto $A$. These supports restrict onto each other. Every contained relation holds, since an omitted internal edge would strictly improve the minimizer and there is room to add one. A signed term can be nonzero only where the corresponding rational term is positive.

## Charge the union of the requested sets

Pin a supported record on $S$ of size at most $a$. Choose **one** rationally positive extension $d$ on $`W_S`$. For each edge in $`F_S`$ adjust its signed table at its triple of $d$. Fix the other signed tables as well. Then $`M_S(d)`$ is positive for the rational law and a unit for the signed law, including any negative singleton factors.

For each $`|T|\le b`$ take the full law $`M_{S\cup T}`$. The budget charges $`S\cup T`$ once. Already $`W_{S\cup T}`$ contains $`W_S`$. In each law restrict to $`x|_{W_S}=d`$, divide by $`M_S(d)`$ and project onto $T$. The denominator is common to all requests for the respective law. If $`T'\subseteq T`$, first projecting onto $`W_{S\cup T'}`$ leaves the event intact and gives the same answer as using $T'$ directly. This also proves agreement on intersections of incomparable requests. No bound on the size of $`T\cup W_S`$ is needed. In particular one need never compute the closure of that latter set.

This gives total mass one, integer signed weights and the required support containment. Records violating a specified value on the overlap with $S$ have zero mass individually. The systems depend on the pin. The support family $H$ itself was chosen before it.

Every indicator and private disjunction wire in the [proper signed print](pinning-linear-sized-records-before-the-first-public-pair.md#central-equations-on-unlabelled-letters) is a function of one group. The three padding names are constant. Take the group image of a set of raw names and use the pushforward support. Choose one group preimage of a supported raw pin and apply the same argument. Projections commute with the local maps and dropping unused groups. Signed cancellations do not create mass outside positive support. There is no further factor of three for a requested set of individual names.

At fixed prime 29 the parent has $N=55n+3$ sites and $40801n+7$ clauses with $`h=\lfloor n/2^{40}\rfloor`$. The symmetric width on raw sites therefore reaches $`\lfloor(N-3)/(55\cdot 2^{44})\rfloor`$ on the stated expanding hosts. The asymptotic existence and loss claims are granted. The growing-prime bound is in groups and need not be linear in the printed length.

## A tie and negative mass with every test simultaneous

[The independent replay](../experiments/check_all_joint_pins_and_the_cost_of_one_common_signed_table.py) at `ec41a6ef` uses the two intersecting edges of `9cd78696` on sites $(0,1,2)$ and $(2,3,4)$. At order seven, the singleton signs alternate from positive at zero. The finite sign certificate was found by requiring two positive cells for a negative pair product and three for a positive one among each pair's five allowed completions. The checker uses just the supplied bit string and verifies all 147 sums. Every one of the 245 allowed triples has signed unit mass. For this control the same law works at every pin.

Of the 32 requested sets, exactly the four consisting of one site on each outer side tie the empty edge set with both edges. In each case take the larger minimizer. On the pin of zero at sites 0 and 4 the extension $(0,0,1,0,0)$ has signed mass $-1$. The all-zero extension has mass one. If one request used the first choice at site 2 and a larger request used the second choice, their projections to site 2 would disagree. On the single pin of one at site 2 the signed mass is again $-1$, now across 1,225 extensions.

I computed each closure law separately. For every ordered pair $S,T$ compare the mass table on $`W_S\cup T`$ to the projection from all 8,575 allowed words. The signed entries must agree exactly and the positive counts must agree after division by the respective support sizes. This compares every conditional numerator at once. The denominators were checked on $`W_S`$ itself. There were 156,346 closure choices across the pins, 78,157 negative, and 5,926,068 event and observation cells counted across 1,024 ordered set pairs.

## Why allow the signed law to depend on a pin

Use normalized letters $x,y,z$ on the order-47 first edge with sum in the five residues from $-2$ through $2$. Use the same singleton signs for $x,y$, positive on $`0,\ldots,23`$ and negative elsewhere. For $z$ use negative signs when $-z$ lies in $`A=[12,34]`$ and positive signs elsewhere. Each has total one and can be obtained by reordering an alternating singleton. Pull these signs back to the three named groups and use them consistently at all other occurrences within the instance.

For any supported signed law $Q$ with the required marginals the two scores are forced.

```math
  \sum Q(x,y,z)[x+y\in A]=553,\qquad
  \sum Q(x,y,z)[-z\in A]=-23 .
```

The first score sums the convolution $47-4j$ at circular distances $`j\le11`$ from 23, twice at each nonzero distance. The second uses only the singleton. At sum $t$ the tests disagree at exactly $`2|t|\cdot47`$ allowed positions by translating the interval. In total this is 564, less than the score difference 576. Thus some integer coefficient has magnitude at least two. This rules out requiring one fixed table of units for these signs. It leaves other singleton orders and pin-dependent tables available.

To check the latter, sweep forbidden layers upwards in the sum coordinate shifted by two. At each forbidden atom remove its current coefficient with the alternating unit-step cube. Every other corner goes later or wraps to an allowed layer. At $(11,11,24)$ the coefficient $-4266$ could then be brought to one by a cube entirely within the support. All three pair tables stayed fixed.

The checker regenerated both 1,031,825-clause files and used the seed for the validation map only. On the first edge the retained support agrees exactly with the printed exclusions under the target translation. Setting the signed endpoint literal $296$ false gives normalized first digits 29 or 13 with signed mass **zero**. The false literal $-776$ gives digits 2 or 5 with mass **two**. These are the same on both prints. Conditioning on an individual preimage instead recovered every one of the 47 coefficients of the next singleton. This is a literal reason to choose the preimage before dividing.

## The finite circuit fails expansion

The ten groups and eleven edges of this last print are a separate control. Modular elimination gives rank ten after any row omission. The column sums vanish. Thus the attainable row vectors are exactly those with zero sum and each has one preimage. Summing the five possible errors per row by cyclic convolution gives 4,091,495 legal words on the unchanged centers and zero on the shifted centers. Blindly applying the unconditioned full-edge product gives rational masses $`47\cdot4091495/5^{11}`$ and zero, respectively. Neither is one. The expansion-based proof would be invalid here. The parent uses this finite circuit for recovery and rejection only.

```sh
python3 -Bu experiments/check_all_joint_pins_and_the_cost_of_one_common_signed_table.py
```
