# One paid selector after every single arm survives deletion

December 15, 2026. Family 947. **Deciding whether the original measured map has a zero is NP-hard even given an optimal spanning list paying for both signs of just one selector.** Verification of a zero is polynomial. The reduction and verifier give NP-completeness on the stated promise. We make the optimum exactly one on both answers. At cost zero alone deactivating all retained products gives a word immediately.

The [earlier hard selection instances](when-every-selector-arm-can-be-removed-separately.md) all have easily recovered words. This time the word encodes an arbitrary proper 3-CNF assignment. The selection certificate can be given away. Each individual selector arm, even a one-sided one, can be omitted while preserving the span. There is no nonzero affine polynomial in that span. For each site both one-bit branches survive iterative affine elimination. Even the common affine information from the two trials is empty.

Each endpoint component has three sites and permits one hidden Horn deletion. The total number of deletions grows. The [three-selector algorithm](charging-a-parity-split-with-a-third-pinned-selector.md) retains its parameter guarantee. This is a tool for comparing parameters. It implies neither a lower bound on general polynomial-time computation nor either project conclusion.

## Data and prior comparison

Use the [mixed map entrance](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision), [ordered readings](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md) and [paired scopes](removing-components-before-guessing-hidden-parity-sites.md#what-the-receiver-can-measure). The input is the physical bit count and a spanning list of quadratic equations, with arbitrary invertible affine change of inputs. Outputs can be linearly mixed. The target is a word annihilating every equation. Existence in each reading is equivalent, and a verified word lifts. For a stronger hardness comparison one may supply the reading, generating corners, all changes of basis and the optimal sign choices. For the construction leave two unused old positions first, so the choice of basis in the first two-bit space has no effect. Individual translations preserve the following tests.

In one reading two forbidden corners on a scope agree on a selector and differ at the other two positions, called endpoints. Their disjoint indicator sum over $`\mathbb F_2`$ gives a product of the selector literal by a parity violation. The endpoint graph has one edge between those other positions. Put all products using a fixed selector and trigger sign in one arm. The [cost](when-every-selector-arm-can-be-removed-separately.md#rank-and-words) of spanning the product space $Q$ retains one-sided arms, keeps one or both signs per mixed selector and counts selectors retaining both.

Grant Schaefer's [Theorem 2.1](https://www.khoury.northeastern.edu/home/lieber/courses/csg260/f06/materials/papers/max-sat/p216-schaefer.pdf#page=3) for finite Boolean languages. The structural promises concerning which incidences can coexist and which arms keep rank require a construction. Start from ordinary 3-SAT. Eliminate repeated literals and tautologies. A short clause is equivalent to all its extensions over all signs of enough fresh variables to reach three distinct variables.

Grant the [cryptographic affine elimination and guessing tests](affine-projections-pay-for-two-hidden-parity-selectors.md#comparisons-that-fix-the-decision), in particular Courtois et al., [FSE 2012, Corollary 2 and Theorem 7](https://doi.org/10.1007/978-3-642-34047-5_18), and [failed-literal probing](https://cca.informatik.uni-freiburg.de/papers/BiereJarvisaloKiesl-SAT-Handbook-2021-Preprocessing-Chapter-Manuscript.pdf#page=5), Section 9.2.2. The probe below takes all affine consequences in the current span and substitutes to stability, then intersects the two spaces of affine consequences. It is applied to the **recovered products**, with one recovered old site pinned. More general XOR learning, physical coordinate probes, arbitrary parity queries and branching on a growing set are separate.

## A square for each occurrence

Let $h$ denote the bit saying a particular source literal is **false**. Thus $h$ is the original variable or its complement. Attach two helper sites to each variable, one for each sign, reused across all its occurrences. Let $x$ be the helper for the sign of this occurrence. Use three new sites $u,v,w$ per clause. For the three occurrences in order take

```math
 (y,a)=(u,w),\qquad(v,w+1),\qquad(u,v).
```

For each occurrence activate the two forbidden corners for each of the following four equations, with the leading factor as trigger.

```math
 x(y+a)=0,\qquad h(y+a)=0,\qquad y(x+h)=0,\qquad a(x+h)=0. \qquad (1)
```

Variables here are Boolean and all polynomials use square-free representatives. All scopes are proper and distinct. Use instances with both signs of each variable present, ensured in the reduction below. The endpoint components are the paths from the two helpers through their variable, and the clause triangles. Delete each source variable and each $w$. With reference zero every forbidden corner agrees at most once on undeleted positions. Indeed the only low triggers are deleted. When neither endpoint is deleted the edge requires equality at low values. Thus the whole printed list is an eligible generating list.

The four rows sum to zero. On the quadratic part their supports are the four two-element stars of a square between two pairs. Any three are independent. These four cross monomials are private to the occurrence because one source variable meets one clause only once. Hence the only dependencies are sums of complete squares. This proves trivial affine intersection, individual removability of every arm and the exact rank rule that at most one product per square may be omitted.

The printed corners already form the maximal measured list. Cubic cancellation requires taking both or neither indicator on each scope. Any new indicator must use an existing scope by its top monomial. Its difference with one printed indicator would be a member of $Q$ supported on that scope. Only two cross monomials are available there, both from this square. The parity of the selected cross monomials in a square is even, leaving either none or the two of the printed product. The affine intersection is zero. Thus one obtains only the original two corners.

The [safe component test](removing-components-before-guessing-hidden-parity-sites.md#safe-replacements) cannot fix any of these components. Each has a selector with both triggers used on external edges, so the replacement would have to block both. By that test's clean-component guarantee each component must meet any eligible deletion set in this reading. For $r$ source bits and $m$ clauses, the minimum hidden deletion budget is consequently $r+m$.

## Projection and simultaneous lift

If all three $`h_1,h_2,h_3`$ of a clause are one, the second rows of (1) require $u=w$, $v=w+1$ and $u=v$. Thus every solution projects to a satisfying assignment. In the other direction set every helper to its associated $h$ and choose

```math
 w=0,\qquad v=h_2,\qquad u=(1+h_1)h_2 .
```

The final two products in every square vanish. The first two products vanish on occurrences one and two, and on occurrence three equal $`h_1h_2h_3`$. This is a section of degree at most two on the old bits, including repeated uses of a sign. [Lean](../lean/DependentParitySquares.lean) checks projection without assuming any helper value, this choice of section and redundancy of the four rows.

The [reader](../experiments/dependent_parity_squares_around_one_clause.py) can recover all source sites simply as the middles of three-vertex paths. Enumerate their assignments. Retain each pin and all of its triggered endpoint equations. An inconsistent system excludes this assignment. Otherwise impose every equation on a path edge, including inactive ones. This is safe for the lift on this family since it sets the helpers precisely as above, up to site translations. The remaining equations on triangle sites are exactly the activated ones. A linear solve followed by full verification suffices in each case. The reader gives NO only if the first system was inconsistent on every assignment. This last precaution makes its negative answers sound on arbitrary paired lists. The price here is $`2^r`$ times a polynomial.

## Exact cost one

In each triangle, dropping sign one of $w$ omits the last product of the first square. Dropping sign zero omits the last product of the second. A zero-cost choice also drops one trigger sign of every source variable. Regard those dropped values as its assignment. To avoid a double omission in a square, at least one of the **first two** literals of each clause must then be true. Conversely this condition lets each triangle drop the sign corresponding to a true literal in those positions, preserving rank. This particular zero-cost test reduces to 2-SAT.

Now give each original variable two ports required to be complementary. In every original clause replace each literal by the negative literal on the port that equals one when the old literal is false. For each pair $p,q$ and one guard $g$ shared across the entire input add

```math
 (g\lor p\lor q),\quad(\neg g\lor p\lor q),\quad\space
 (g\lor\neg p\lor\neg q),\quad(\neg g\lor\neg p\lor\neg q).
```

All ports and the guard now occur with both signs. The four clauses enforce complementation independently of the guard. The first-two test would force both values of $p$, so cost zero fails. **Pay for the guard only.** Drop sign zero at every port and sign one at every $w$. On any original clause the first port triggers when one, so that product is kept. On the extra clauses the first position is the guard. No square loses two products. This proves exact optimality and supplies a spanning list in polynomial time on every input. The [control](../experiments/one_paid_selector_still_requires_an_original_witness.py) checks the retained rank directly.

At fixed cost zero a word was immediate. Even a supplied optimum of one now permits the full decision reduction. Any algorithm with running time bounded by a function of this cost times a fixed polynomial would imply $P=NP$. This conclusion uses the rank cost alone. It leaves the separate hidden deletion parameter intact.

## What survives a single pin

Pin a site. Each affected square has one factor fixed. By symmetry suppose it is $x$. At zero the remaining products are generated by $hy,ha$. At one take the triggered equality $y=a$ and the remaining single product $y(1+h)$. The quadratic parts after these substitutions have full rank on these generators. The same calculation holds under translating any site.

A pin on a path imposes at most one equality per incident triangle, because its variable occurs there once. No other edge in that triangle collapses to a loop. A pin in a triangle imposes at most one path equality per incident variable. It may identify a helper with its signed variable throughout many other clauses. In those other squares either the two sites stay distinct or they become the **same signed literal**. In the latter case a single product remains. The other helper, when used, is still a distinct site. Each reduced square still has its own cross monomials by the pair of original variable and clause. Consequently no new affine forms arise after substituting the triggered equalities, in either branch. Even unit propagation from one pin has no initial unit clause.

The affine forms vanishing in each trial are spanned by that pin and those equalities. Opposite triggers on a path address disjoint clauses. Opposite triggers on a triangle address distinct variables. Within each branch the new equalities therefore have independent linear parts, across branches their supports are disjoint, and none uses the pin. The two opposite pin forms are independent as affine forms. Hence the intersection is zero. Iterating just this common-affine rule makes no progress.

## Original checks and scope

For seven or eight forbidden assignments of three source bits the [unshared helper comparison](../experiments/dependent_parity_squares_around_one_clause.py) uses $45$ or $51$ active sites. Sharing gives $30$ or $33$ and maximal lists of $168$ or $192$ corners. The reader finds a word or excludes all words after eight assignments. Every singleton survives, with the predicted linear spaces. All $200$ translated and permuted controls agreed with exhaustive truth, $146$ YES and $54$ NO. On the guarded reduction the retained ranks are $171$ and $180$ after omitting $25$ or $26$ complete arms. The [earlier completion test](../experiments/compatible_selector_arms_on_hidden_cubic_maps.py) returns YES then OPEN. Exhausting seven recovered path middles gives YES on trial $42$ then NO after $128$. The $83$-site NO passed all $166$ singleton trials.

The [physical replay](../experiments/check_dependent_parity_squares_on_mixed_quadratic_rows.py) repeats the first clause on YES in place of the eighth one on NO. Both complete $`59{,}538`$-bit inputs have $`66{,}677`$ rows with respectively $`344{,}004`$ and $`343{,}902`$ nonzero coefficients. The larger receiver knows the fixed triangular shear, translations and output order. It verifies all rows and discovers the activations. It tests eight assignments, returning a verified complete word and an exclusion respectively. The section fails on four mixed equations per violated source clause here. This numerical comparison uses sparse encoding, without claiming a large dense inversion. The separate $804$-bit dense test on one unshared clause with seed $281497$ withholds the entire coordinate system. Both paired readings return a word reading $39$ against all $923$ equations. The larger guarded one-sign tests above start at measured corners.

Run each linked Python control from the root with `PYTHONPATH=experiments python3 -B` followed by its path. Run `lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/lean/DependentParitySquares.lean` from the mathlib workspace. Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` reported no axioms for `DependentParitySquares.projectionLaw`, `sectionLaw` and `redundancy`. The other arguments are mathematical and the replays finite. No priority claim.
