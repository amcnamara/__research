# Thirteen shared demands survive every single record

**Recomputing at every single label can leave both protected bits.** The two proper SAT inputs differ in one sign. Each has a forced answer at its prescribed, reachable, regular syndrome. At the wrong answer, all 239,985 individual diagonal labels have at least one surviving choice on the finite control. Of those, 201,026 have both choices. This includes the internal indicators of the five-valued symbols and the records of their clauses.

The comparison concerns the [binary projection and real Gram reader](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md) together with the [untyped modular calculation](recovering-a-modular-charge-without-the-clause-chart.md) at every tentative label. It also covers the exposed [supported integer test with recomputed matrix equations](when-recomputing-the-rejected-sat-projections-preserves-a-wrong-pin.md). The successful split on the preceding two odd tori and the [singleton shift test](one-missing-record-in-the-two-charge-shift.md) on the four-vertex charges are granted.

## One common source for the two moduli

Use the [cubic torus and order](a-moving-charge-survives-every-numbered-cubic-layout.md) at even side $`h\ge10`$. Take two copies with charges in the fields of orders three and five. Use the same Boolean indicators, disjoint running sums and forbidden ternaries as in the [two-torus grammar](recovering-a-modular-charge-without-the-clause-chart.md#why-a-split-can-change-the-answer). Choose fifteen disjoint edges directed from role zero to role one. At the tail of each, replace its color in conservation by that color minus a Boolean demand. The shift gates enforce precisely this permutation for either value of the control. Use **the same** vector of demands on both tori, in order

```math
                 b,\quad x_1,\ldots,x_{13},\quad k .
```

Here $b$ is the first SAT variable, the marked variable $y$ satisfies $y=b$ by two padded implications, and a single clause with two false padding literals fixes the last variable in the display to the public constant $k=0$ or $1$. The thirteen middle variables are free. The three padding bits are fixed zero by seven proper exclusions.

Append five disjoint [swapped free segments](integer-marginals-and-every-rejected-cubic-sat-address.md#why-all-the-actual-rejection-equations-hold), each of $4M$ fresh bits. Use the clause $`\neg f\lor g\lor\neg d`$ at a bit $d$, where $f,g$ are padding. Hence these bits are free in both orientations. Duplicate a constant exclusion before the segments if needed for an odd number of blocks. Increase $M$ until $`M\ge\log_2 Q`$ as in the earlier construction. Keep the original variable order, clause order and lexicographic records. The [constructor](../experiments/shared_demand_sites_in_two_cubic_charge_graphs.py) uses $M=24$ at side ten.

Any actual assignment satisfies

```math
           0\le b+k+\sum_i x_i\le15,\qquad b+k+\sum_i x_i\equiv0\pmod{15}.
```

Indeed all real edge contributions cancel modulo each prime. Thus all fifteen values equal $k$. Both inputs are realizable. For the all-one control, the total of fifteen vanishes in each field, so a spanning tree solves the demands just as for zero. Run the [three-check reduction](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md) on each formula separately. Its canonical syndrome is reached at budget $N/8$, with every kernel difference changing the mark heavier than $N/4$ by the absent-label bound. This needs only a forced mark, even with many satisfying assignments.

With the opposite $b$ the required total is now $`1+|x|`$. The thirteen free sites cannot raise it to fifteen. Letting the fourteenth site vary freely would allow fourteen ones, attaining fifteen. That unguarded comparison admits both marks on one formula and **breaks the promise**. Fixing that site in the two inputs provides a positive control with the other sign while retaining the promise. The exposed interval and residues already decide both inputs.

## The invariant set of records

At the wrong mark, allow every shared bit value compatible with $b,k$, all free bits, and at each vertex every setting of the three real colors satisfying the local demand. Read the corresponding indicators, intermediate sums, shifted colors and clause records. Each such label is a function of one vertex and at most one shared free bit, or is a control or dummy record. Write $C$ for the union of the possible positive labels. Allow a zero at any label when another label of its block is in $C$.

Pick any one such bit setting. Fix a complete local reading that realizes it, even if it reveals both a shift input and a color. For a zero, choose a realizing record of the same block. At a shared demand we can even fix legal complete readings at that vertex of both tori with the same demand. At most one free $`x_i`$ has been prescribed. The other twelve or more suffice to make the total vanish modulo either chosen prime. These can be different completions. They cannot be a common completion because the total is strictly between zero and fifteen.

For the first completion meet every demand on the three-valued torus and choose a single such flow. For the other graph use a defect, defined below. For the second completion interchange the two roles. Fix any remaining free segment bits deterministically. A prescribed reading extends in the balanced graph since deleting one vertex leaves it connected. Subtract the prescribed edge values and solve the remaining demands on a spanning tree. The same argument works in the other graph by adding the negative of the excess demand at a spare vertex.

## A common local law after conditioning

For the graph with excess, place the compensating defect in the unique component larger than half the graph left after omitting the frozen vertex, if any, and the owners being read. Take a uniform affine solution with the frozen reading imposed. Seven omitted vertices still suffice at side ten. Untouched rows and columns cover at least $`2(h^2-7^2)>h^2`$ vertices in one component. The same holds on all larger sides. The usual path translation between possible defect locations avoids these readings. The component for each superset is inside the component for a subset. Thus the projected distributions agree under restriction, including after conditioning on the frozen reading.

This law meets every local test used here.

* For up to three more diagonal trials take any supported pattern. Freeze complete incident colors extending it, rather than conditioning only on its indicator values. These are affine pins. Up to three further owners still fit the seven-vertex bound. Consequently all required joint probabilities have odd denominator, and reducing modulo two supplies the normalized symmetric cubics with the tested slice equations. Their full linear lifts exist in the received system. They need not be short.
* For the untyped modular procedure retain marginals through four owners. Single-bit implications are valid on this support by conditioning and propagating through a further triple. Each detected product is exactly its pair event. Multiplying a partition or split by one more bit preserves the identity under averaging. This is the [four-owner argument](recovering-a-modular-charge-without-the-clause-chart.md#why-a-split-can-change-the-answer) even for expanded partitions.
* Four observed vertices use at most twelve field coordinates. Their marginals in each completion have denominators dividing $`q^{12}`$ for the prime $q$ of the graph carrying the defect. Take their equally weighted rational mixture as positive support. After scaling by their respective $`q^{12}`$, combine the tables using

```math
                   114377536\cdot3^{12}-248975\cdot5^{12}=1.
```

This gives common signed integer marginals on the positive support, even when blocks repeat, with normalization and all linear transport equations. Reduction works in every characteristic. The binary reduction is the table from the five-valued defect.

These are witnesses for a trial, with the marker and trial unchanged across all its equations. They may differ across trials. Permanent deletion of individual failed values cannot touch the indicated domains. Inductively the witnesses use only labels of $C$ and permitted zeros. Propagating any global singleton facts keeps them. At a tentative pin each supported partial choice used by a witness continues to obey the corresponding binary tables. Thus repeating to a fixed point cannot remove that branch.

## The real matrix after a pin

Pinning can make readings of nonadjacent vertices dependent. The following argument needs no conditional independence by graph distance. Compare [Schoenebeck, FOCS 2008, p. 9](https://schoeneb.people.si.umich.edu/papers/LasserreNew.pdf#page=9) on grouping Boolean characters and the [signed-block proof](short-row-boundaries-and-signed-parity-moments-in-lean.md). Here the classes are directions over an odd field, and all factors can be rational.

Consider any one completion and any family of local observations whose triples have consistent laws as above. Each joint law comes from a uniform affine lift on the whole graph. The homogeneous solution space $K$ is common to all of them. Only the right sides change when moving the defect.

At a vertex take the tests $`1[\ell(X)=a]`$ on its vector $X$ of three incident colors, with $`\ell`$ linear. They span all local functions over the rationals. Summing $`1[\ell(X)=\ell(v)]`$ over all forms gives $q^3$ when $X=v$ and $q^2$ otherwise. This identity holds even if the observed values occupy only a proper affine subspace.

If the restriction of a form to $K$ vanishes, its test is a constant by singleton consistency. Otherwise divide the form and threshold by its first nonzero restricted coefficient in a fixed basis of $K$. For distinct normalized restrictions the two forms are independent and uniform on any common affine lift. For equal restrictions their difference is constant on the lift. Its value $`d_{ij}`$ depends only on the two owners. For three forms with the same restriction, choosing one common lift yields

```math
                       d_{ij}=d_{ir}-d_{jr}.
```

Use one reference $r$ per class. Subtract $`d_{ir}`$ from the normalized threshold of form $i$. Write $a$ for this adjusted threshold. The covariance between two tests in that class is then $`1[a=b]/q-1/q^2`$ with $b$ the other threshold. Give each class a private orthogonal space and assign its test the vector consisting of $q$ copies of

```math
                       (q e_a-\mathbf 1)/q^2 .
```

Their ordinary dot products give exactly these covariances. Give each test one extra coordinate along a common axis, equal to its mean. Use that coordinate alone for constants. Linear extension supplies the asserted Gram matrix on all labels. In particular labels determined by fixed colors, padding, or the solved graph are harmless. The rational mixture preserves positive semidefiniteness. As in the parent screen the trace is at most $L+1$, where $L$ counts the labels. This supplies the exact feasible matrix required by the bounded precision test.

## Actual matrix rejections and the numbered layouts

For the exposed block algorithm, keep the trial and all deleted-value constraints. Take the normalized binary cube from the signed table. A free segment unaffected by the trial has all bits fixed to zero in this witness. For each bit its two variable labels and two possible clause labels give the [four-position change](what-rejected-cubic-projections-say-about-a-marked-sat-bit.md#a-change-of-coordinates-that-survives-every-rejection). The clause records with $f=g=0$ have positions zero and one within the block. Both values of this bit are allowed by $C$ and by the trial. All off-direction conflicts prescribe impossible constants. The change therefore preserves the binary conditions. Untouched singleton slice equations are preserved too, since the transform fixes the singleton mask and every block mask. A separate transform can be chosen for each tested row. If the three further diagonal settings are also frozen, one of the five segments is still untouched.

The [swapped-segment recurrence](integer-marginals-and-every-rejected-cubic-sat-address.md#why-all-the-actual-rejection-equations-hold) applies with the clause offset changed to position zero. At any evaluation point other than zero and one, every nonzero row is odd on some such change and therefore admits a zero contraction. At one the all-ones row has contraction equal to the pair marginal by the odd block count. At zero the only nonzero row selects the first label $b=0$. On the wrong branch this is fixed to $k$. Thus at the invariant domain with the controls fixed, the rejected rows are exactly the $Q/2$ copies of the all-ones row and, if $k=1$, the $Q/2$ copies of the first-label row. The required matrix equation holds on each. A larger allowed domain can only lose rejections. This controls recomputation on the actual exposed clauses as in [the prior test](when-recomputing-the-rejected-sat-projections-preserves-a-wrong-pin.md#which-operation-is-tested).

For the reader with **no** clause chart, consider all layouts in [the numbered list](a-moving-charge-survives-every-numbered-cubic-layout.md#no-other-tested-layout-recovers-the-sign). The same last free pair bounds the start. Two lifts differ at entry $(0,0,0)$ by the two marker choices. This excludes the other field sizes by the same alternating positions and even form. For equal sizes contract a free-bit difference against the constant $f=0$ label in the last two slots. The resulting four-position changes again span the field at evaluation two, so the common squaring map forces the same modulus. Injectivity then identifies all tensors after zero padding. A shorter valid layout cannot omit any label used by these witnesses, since a positive trial has a lift with that diagonal one. Appended zero labels give no new information. Thus every one-coordinate split in every such layout has a surviving branch, including the smaller-table binary and modular tests and the real matrix. The separate matrix-rejection assertion above uses the genuine labeled blocks. This comparison makes no claim about a reader changing the physical numbering.

## Verification

* [Exhaustive local test](../experiments/check_each_record_of_the_two_shared_charge_graphs.py), 46d7b415. Each signing has 3,964 variables and 33,151 clauses. A single honest word selects one record in each of the 37,115 blocks. Changing just the demand clause invalidates exactly that row in the same word. In the wrong branch the two primes separately allow 2,730 and 1,430 control strings. Either value on any one of the thirteen sites leaves 1,365 and 715. There are no joint completions. Across the 7,242 local readings per sign the check explicitly extended 14,484 rooted flows and verified every divergence. It also checked all 6,300 joint views of the distinguished sites. The support histogram for 1, 2, 3, 5 and 7 live labels per block is 17, 5,084, 8,206, 208 and 23,600.
* [Pinned affine checks](../experiments/check_affine_views_after_a_shared_cubic_charge_pin.py), 0fb1c8aa. Fix one complete shifted site, with total demand two on the graphs. The remaining circulation dimension is 99. Fields three and five give 490 and 882 directions, respectively. Each has three directions involving nonadjacent vertices. Offset checks total 412,200 and 6,094,400 ordered comparisons per signing. At $`Q=2^{24}`$, modulus 16,777,243, generator two, each free segment has full rank at one generator of each nontrivial subfield including the whole field. The rejection counts 8,388,608 and 16,777,216 follow by the recurrence. Neither the complete field arrays nor the much larger regular files were materialized.
* [Lean 4.19](../lean/ConditionedAffineCharacterGram.lean), 85d610bc. In a clean directory with the pinned toolchain use `lean --trust=0 -DwarningAsError=true ConditionedAffineCharacterGram.lean`. The declarations `commonOffsets`, `deltaSum`, `dotIdentity`, `simplexDot` and `opposite` check the phase alignment, simplex products and final residue interval. They use at most `propext` and `Quot.sound`. The graph, affine laws and SAT compilation are mathematical arguments. The original two checks above and [the previous split](../experiments/check_a_blind_split_in_the_two_odd_charge_tables.py) passed from clean signed archives under `python3 -Bu` with NumPy.

The new fixed-point test takes polynomial time at one index. For $L$ labels one complete pass has at most $2L$ trials, and each successful deletion reduces the finite domains. Each branch uses the parent polynomial projection, table and field screens. Recomputing the exposed matrix rejections adds $Q^2$ binary systems and the supported integer test per trial. Enumerating all thirteen control bits is also constant on this family if they are named. The result concerns separate single-record trials. It does not rule out recognizing the common integer interval, or applying a further adaptive split inside a trial.
