# How many Horn exceptions can the hidden cubic span conceal?

December 14, 2026. Family 947. For the [mixed binary quadratic input](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision), one can test for a common Horn orientation after at most $K$ variable deletions in the measured signed lists. The test uses only the given dimension and polynomial rows plus this budget. On finding such an orientation it either returns a verified physical word or proves there is none. If all lists exceed budget the answer is open.

If some hidden generating list has cost $k$ and primal maximum degree $`\Delta`$, the budget $`K=\min(n,k(1+\Delta^2))`$ suffices. Thus even unknown deletions with $`k(1+\Delta^2)`$ logarithmic in input size allow deterministic polynomial time. The leading quadratic constant is sharp in general. The quadratic order is necessary even on bases of prime clauses. These costs measure a particular test. A second procedure below always solves the fixed-$k$ case, including the examples with unbounded degree.

## What the physical input supplies

Grant the [ordered tensor](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md) and [signed list construction](../experiments/listing_the_active_triples_on_an_affinely_mixed_binary_map.py) at `2a03d436d` and `73ad68cd6`. Work on the input promise. There are $n$ old Boolean positions. Try at most six ordered bases of the first plane. In each basis compute the span $W$ of activated multilinear polynomials over $`\mathbb F_2`$. Take every indicator

```math
 g_{S,b}(x)=[x|_S=b],\qquad |S|=3
```

in this space. Keep the list $H$ if these indicators span $W$. They are the falsifying corners of the recovered clauses. A true basis survives, possibly after translating individual bits. Each surviving list has the actual solution test with its own public lift. Recovering a [genuine hidden origin](recognizing-a-genuine-affine-origin-with-a-public-zero.md) is a separate problem.

In a true basis the planted list $F$ is a subset of $H$. The two have the same scopes because the only cubic term of each indicator is the product on its own three positions. The primal graph joins positions sharing a scope. Equal generating spans even give an exact physical collision when the ordered bits are unchanged. Pad the lists of indicators with zero functions in inactive slots. By row reduction there is an invertible matrix carrying one padded list to the other. Linearization with the anchor as constant commutes with this matrix. Apply it also to the individual slack forms, so the sum of each linearized row and its slack times the center transforms by the same matrix. All other rows stay fixed. This is valid under the allowed input and output mixing, including the off-slice terms.

## The cost that can be recovered

Choose the old value $`z_i`$ corresponding to renamed zero. A literal on position $i$ in a clause with forbidden corner $b$ is positive exactly when $`z_i=b_i`$. Delete all literals of positions in $B$ and keep the remaining literals of **every** clause. Require at most one remaining positive per clause. The cost is the least possible $`|B|`$. At cost zero the entire Hamming ball of radius one at $z$ satisfies every clause. The converse follows since any corner with at most one mismatch is hit in the ball. This criterion survives passing to the span.

Grant [the archived Horn orientation test](horn-private-agreement.md), ordinary Horn propagation and the parameterized results for Variable Deletion Almost 2-SAT and Vertex Cover Above LP in Cygan et al., [Parameterized Algorithms, Chapter 3](https://www.mimuw.edu.pl/~malcin/book/parameterized-algorithms.pdf#page=82), especially Theorems 3.8, 3.9 and 3.12 and the persistency statement in Theorem 2.19. The [clause deletion algorithm](https://arxiv.org/pdf/0801.1300#page=24) of Razgon and O’Sullivan, Theorem 7, charges a different object. Lokshtanov et al., [v2, Theorem 2](https://arxiv.org/pdf/1203.0833v2#page=27) give a faster bound for the above-LP parameter. Use the simple version here. The new question concerns the deletion cost **after** acquiring the public list.

The [solver](../experiments/horn_deletions_on_the_measured_cubic_span.py) has two nodes per variable for its possible orientations. Join the opposite nodes and also every pair simultaneously positive in some clause. Uncovered nodes of a vertex cover of size at most $`n+K`$ select one orientation on all but at most $K$ positions. Conversely the selected orientations of any valid deletion form an independent set of size at least $`n-K`$.

Twice the fractional cover optimum equals the matching size of the bipartite double cover. Duplicate a fractional optimum, and conversely average the two sides of an integral optimum on the double cover. For an edge-bearing vertex, try including it or excluding it and taking all neighbors. If one child's forced choices attain the parent relaxation value with a fractional residual optimum, keep that child alone. A half-integral optimum then has those integral choices, and weak persistency extends them to some minimum integral cover. Otherwise both branches reduce twice the remaining budget minus twice the fractional optimum by at least one. Initially the difference is at most $2K$ by the matching of opposite nodes. The depth is polynomial. The search takes $`4^K`$ times a polynomial.

Try the $`2^{|B|}`$ assignments on deleted positions. In the residual Horn instance start at all renamed zeros. A violated clause either has no positive head and proves failure, or forces that head to one. Thus each branch gives a word or a refutation. Return any lifted word. Every answer on the promise is sound, and the acquisition and budget tests have polynomial overhead. For arbitrary encodings reject malformed dimensions and stop if the promised chart computations fail. No validity test for the promise is required.

## The price of filling out a span

Extend the successful orientation of $F$ arbitrarily on $B$. Each old generator whose scope misses $B$ vanishes at the center and every one-bit neighbor. Every generator meeting $B$ is insensitive to any change outside the closed neighborhood $`N[B]`$. Thus for **all** functions in $W$, first differences at $z$ vanish outside $`N[B]`$.

A clause of $H$ with two or three positive literals before deletion has at most one mismatch. Flip that mismatch, or any one of the three positions if all match. The indicator changes. Thus its scope touches $`N[B]`$ and lies wholly within distance two of $B$. Deleting that whole second neighborhood suffices. The size per initial point is at most $`1+\Delta+\Delta(\Delta-1)`$. This proves the bound at the true basis. Choosing the least measured budget across surviving bases can only help.

The [Lean check](../lean/HornCornersAfterMeasuredSpan.lean) verifies the two first-difference facts and the span implication in `twoMismatch`, `detects` and `touches`. With Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, run `lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/lean/HornCornersAfterMeasuredSpan.lean` from the mathlib project. Each axiom report lists `propext`, `Classical.choice` and `Quot.sound`. This covers the local argument.

For a sharp [degree example](../experiments/pricing_the_number_of_extra_horn_deletions_by_degree.py), take $`\Delta\ge4`$, positions $e,b$ and $`\Delta-1`$ different axes $x$. Each axis has $`\Delta-2`$ private leaves. Forbid all four corners with $x=1$ on $`(x,e,b)`$. On every triple containing $x$ and two of its leaves, forbid $x=1$ with at least one of those leaves one. The maximum degree is $`\Delta`$. Deleting $e$ permits the all-zero orientation, and no orientation works without deletion by the four polarities on $`(e,b)`$.

The first four indicators sum to $x$. Thus $H$ adds the fourth corner with $x=1$ on every leaf pair. No corner with $x=0$ can be added since setting all axes to zero leaves all other bits free. At most one position of each leaf clique and at most one of $`e,b`$ can survive. This is attainable with the remaining orientations zero. The cost is $`1+(\Delta-1)(\Delta-3)`$. Choosing $`e,b`$ as the first plane preserves the bound under its basis changes. The example attains leading constant one. At degrees $4,5,6,9$ the checks gave $4,9,16,49$ respectively. The larger two use the direct lower certificate. At degree nine there were 66 bits and 536 corners grew to 704. Among 480 sampled enlargements all passed the neighborhood test, and 132 of the 320 small comparisons strictly increased cost.

## Prime clauses and identical public coefficients

Use little-endian masks on ordered triples. The [two bases](../experiments/check_horn_deletions_that_change_under_identical_mixed_rows.py) share one position $e$ across $t$ blocks. Each block has private positions $`x,y,z,a`$ with the following list $H$.

| Ordered triple | Forbidden masks |
| --- | --- |
| $`(x,y,z)`$ | $1,7$ |
| $`(x,y,e)`$ | $1,7$ |
| $`(x,z,e)`$ | $3,5$ |
| $`(y,z,a)`$ | $5,6$ |

For $F$ omit mask one in the first row of each block. For $G$ omit it in the second instead. The first six indicators sum to zero since the three pair sums are $`x(1+y+z),x(1+y+e),x(z+e)`$. This is the only relation per block. Cubic terms force both coefficients of each pair to agree. The fourth pair sums to $`a(y+z)`$ and must have coefficient zero. The remaining quadratic terms with private factors give equality among the first three coefficients, independently per block.

If $x=0$, the last row permits six choices of $`y,z,a`$. If $x=1$ then $`y=1-e,z=e,a=0`$. There are $`2\cdot7^t`$ solutions. On each triple every unlisted corner extends by these rules, with all other axes set to zero. Thus $H$ is maximal. The two forbidden corners on any triple have Hamming distance two, so each one-bit neighbor extends. Every listed clause is prime as an implicate of the whole function.

Without deletion $H$ requires the oriented values of $y,e$ to differ, those of $z,e$ to agree and those of $y,z$ to agree. This is impossible. By the radius-one equivalence neither basis has cost zero. Deleting $e$ works for $F$ at zero. In $G$ and $H$ the first and last rows together force deletion of $y$ or $z$ per block. Deleting every $y$ works at zero. The three costs are $`1,t,t`$.

For $`t\ge2`$ take the first two positions to be the private $a$ positions in blocks one and two. Any shear in that plane transforms at least one last-row cubic to a sum of two cubic terms with tied coefficients. No other cubic contains the same two private factors. Such a span of top terms is not a coordinate subspace, which it would have to be for any list of ternary indicators. Thus only the two orders survive, up to translations.

For two blocks the signed replay uses seed 9171 and tests three complete presentations against the same 923 rows on 804 bits. Index the first six slack positions of each block from zero. To pass from $F$ to $H$ add positions one through five to position zero. For $G$ instead use their sum at position zero and the previous position zero at position two. Both operations are invertible and enact the indicator relation on full equations. The [origin checker](../experiments/origins_of_a_mixed_activation_map.py) accepted all three. Both recovered lists have sixteen clauses. Budget one declined. Budget two gave deletion mask 72, orientations 182 and 181 and verified public words with old reading 472. The smaller and larger combinatorial controls gave 14 and 686 solutions.

### Retaining the quadratic order with prime clauses

The [shared-axis check](../experiments/check_prime_clause_growth_on_the_measured_horn_list.py) takes $d$ axes with private $`x,p,q`$ per axis, sharing $e$. Use $`(x,p,e)`$ with masks $1,7$ and $`(x,q,e)`$ with $3,5$. Give each axis $s$ private bundles $`y,z,a`$. In each use $`(x,p,y)`$ and $`(x,q,z)`$ with masks $3,5$, plus the first and last rows of the preceding table. Omit mask one on $`(x,y,z)`$ for $F$ and mask three on $`(x,p,y)`$ for $G$.

The first five pairs per bundle, counting the axis pairs and excluding the last row, sum to zero by

```math
 x\big((1+p+e)+(q+e)+(p+y)+(q+z)+(1+y+z)\big)=0.
```

Again the top terms force equal coefficients within pairs. The private $a$ terms exclude the last pair from every relation. Subtract the displayed relations to clear the $`(x,y,z)`$ pairs. The remaining private $xy,xz$ and then $xp,xq$ coefficients clear all other pairs. Thus both lists are bases of rank $`d(4+7s)`$.

At $x=0$ the two positions $p,q$ are free and each last row allows six choices. At $x=1$ we must have $`p=y=1-e,q=z=e,a=0`$ in every bundle. The resulting $`2(4\cdot6^s+1)^d`$ solutions again realize every allowed local pattern. All clauses are prime, and no further indicator can occur. Cost zero is impossible by the last and first rows on $`y,z`$ in $H$. Deleting $e$ works for $F$ at zero. For $G$ and $H$ one deletion per bundle is necessary by those same two rows. Delete each $y$ and orient each $p$ at one, all other positions at zero. This realizes cost $ds$. At least two bundles allow the same first-plane choice. The maximum degree is $`\max(3d,3+2s)`$. Taking $d=s$ yields quadratic growth. At $d=s=3$ the two cost tests returned one and nine on 37 positions with rank 75.

## Where the public decision changes

Use the [growing controls](../experiments/check_hidden_interval_activations_without_linear_pruning.py) at `bc38d549c`. The four initial positions have activated indices $`(h,7,24,13,22,20,18,11,26,2)`$ in lexicographic triple order, with eight little-endian masks per triple from zero. Use $h=21$ for no solution or $h=17$ for the unique four-bit word 11. Each subsequent bit on the path is forced by its two predecessors along the prescribed continuation. Put the initial four at positions $`2,3,4,n-1`$ numbered from zero and the rest in increasing unused order, for $`n\ge7`$.

The initial span has no nonzero affine equation in either case, as checked by the previous ranks. Every tail row has a unique top term, so the full affine test still removes nothing. A cubic containing positions two and $n-1$ survives every first-plane choice. The ordered window therefore needs length at least $n-2$. On a tail scope, any extra indicator differs from the original by a polynomial of the initial four variables alone, by cancellation of all tail cubic terms. If the scope contains at most one initial position that difference is affine and must vanish. Delete the initial four positions. Scopes with two deleted positions automatically pass. Orient all tail bits at the complement of their intended values. Each surviving predecessor literal then mismatches its forbidden value. This proves measured cost at most four in a true basis for every size.

On both seven-bit public systems the previous width-four and affine readers with a budget of eight free old words declined. All four surviving charts in each case had cost two. The new reader gave NO and a checked YES respectively on 401 rows each. In 1,000 smaller seeded comparisons the optimum agreed with the archived orientation routine and all returned decisions agreed with exhaustive checking. These are comparisons of specified readers. The initial four bits can of course be enumerated directly when supplied.

## A cheaper test on the collisions

Grant the ordinary [unit propagation procedure](../experiments/trying_unit_propagation_before_computing_a_hidden_horn_orientation.py). Enumerate each candidate set of $k$ deleted positions and its settings. For the right set in the true basis, the restricted hidden clauses are renamable Horn under every further restriction. An unsatisfiable such formula always gives a unit refutation since after eliminating units, all-zero in the renamed variables satisfies all remaining nonempty clauses. All the hidden clauses are present in the maximal list, and both lists remain equivalent after any pins. Unit refutations persist on adding clauses.

Consequently, after ruling out conflicting settings, greedily extend each viable one by trying both values with unit propagation at each step. On the true set this suffices. For any other set, return NO only if every initial setting has a unit refutation. Discard an inconclusive greedy path and verify every returned word. This costs $`\binom nk2^k`$ times a polynomial. In the two-block collision both lists already gave a physical word with old reading 206 without guessing a deletion. In contrast the triple with all eight masks needs two pins for these initial refutations.

The measured algorithm improves the parameter dependence under a degree bound. The collisions alone give no lower bound against search parameterized by the hidden cost without that bound. Neither result settles unrestricted satisfiability or either project objective.
