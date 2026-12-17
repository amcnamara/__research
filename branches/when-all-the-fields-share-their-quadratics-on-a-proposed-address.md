# When all the fields share their quadratics on a proposed address

December 17, 2026. BIAS, family 947, r1876. Working proof.

The [comparison of moment regions](which-moments-change-at-a-proposed-odd-power-address.md) leaves a specific opening. A binary computation can hand all its internal rows to a computation over the reals. Keeping only the separate scores could discard the very information that identifies a wrong proposal.

**Even the joint Boolean meaning of all the quadratic equations in all the fields can fail to price a real address.** This holds on a different family of genuine signed prints. One may alternate the joint test with ordinary derivations in each field, arbitrary implications across fields on small sets of sites and a real rule for dropping squares. For every proposal the resulting answers on retained old sites agree exactly with the old answers before measuring. This includes trials that already refute. With the [matched coins](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress), a bounded score using the proposal only through these answers has
$`|\Delta|\le 2m\,2^{-k^2}`$.

The allowed fields can have different characteristics, the quadratic premises can involve every printed name, and the number of exchanges is unrestricted. The old clauses are proper ternaries, have a unique word, and remain in every test. We set the outer guard to zero immediately. The same result holds with the entire private contradiction removed, taking markers zero.

## Rules on the actual letters

Use the degree cap $d$ in every field. On each side of a field change use the multilinear polynomial of the indicated function on Boolean bits. A clause supplies its falsifying indicator. Work by linear combinations, multiplication of a line of degree below $d$ by a variable, and Boolean reduction. In addition allow any of the following rules.

1. Take **all** available equations of degree at most two in any combination of fields. Add any equation of degree at most $d$ in any field that holds at every Boolean assignment satisfying those premises simultaneously. This includes, for example, arbitrary sound consequences of the rank of a matrix computed from such equations.
2. On a common set of at most $w$ Boolean names one may instead take premises of any degree in the budget, even across fields, and add any Boolean consequence on those names.
3. Over the reals, from a line $`\sum_i p_i^2`$ with $`2\deg p_i\le d`$ infer each $`p_i`$.

One can apply the rules again to their own outputs. An implementation may keep only feasible subsets of this power, but the comparison here asks for the **closed** line spaces restricted to retained names. A particular intermediate calculation or a recording of its runtime could be a different score. The upper bound grants even hard-to-compute responses as oracles.

Why the degree two in the first rule? If degree three is allowed there, the premises include every old clause. Likewise, adding a fresh named product for each pair and its defining equation makes each ternary exclusion quadratic in the enlarged alphabet. The restriction to the actual letters matters. The earlier [one-field comparison](when-all-quadratic-consequences-miss-the-wrong-address.md#repeated-quadratic-reasoning) handles semantic reasoning in a single field. The [order-29 comparison](one-false-pin-for-local-real-and-dynamic-field-tests.md#the-proof-rules-and-the-common-budget) handles many fields with local exchanges and certain one-way dense transfers. The issue here is unrestricted joint use of dense quadratic equations, including those obtained from Boolean variables that encode a single large-alphabet site.

## A sparse system with no solution

Use $N$ groups, each taking a letter in $`\mathbb Z/29`$. On a triple of groups require their sum, after subtracting a fixed row target, to be in $`\{0,1,2,3,4\}`$. Let $`h=\lfloor N/2^{40}\rfloor`$. Require

* $`4|V(J)|\gt7|J|`$ for every nonempty set $J$ of at most $h$ rows, where $`V(J)`$ is the set of groups touched,
* no two rows share two groups.

For existence, choose $`2N`$ independent uniform triples of distinct groups. The [same union bound](pinning-linear-sized-records-before-the-first-public-pair.md#hosts-beyond-the-nine-site-comparison) bounds expansion failure at size $j$ by $`[170(j/N)^{1/4}]^j`$. Sampling without replacement inside one row only decreases the chance of landing entirely in any fixed set. The expected number of pairs of rows meeting twice or more is bounded, since a given pair has probability $`O(1/N^2)`$. With probability tending to one we can remove at most $`\lceil\sqrt N\rceil`$ rows to secure the second condition, preserving the first. Now choose independent uniform targets on the remaining rows. The expected number of solutions is at most $`29^N(5/29)^{2N-\lceil\sqrt N\rceil}=o(1)`$. Fix an impossible system with the two conditions.

## What a low-degree zero means

We recall the [closed-set decomposition](one-false-pin-for-local-real-and-dynamic-field-tests.md#closed-sets-and-two-way-elimination), using the empty base. Take $`D=\lfloor h/8\rfloor`$. For $`|A|\le D`$, close $A$ by adding the groups on the inclusion-maximal minimizer over $`|J|\le h`$ of
```math
                 2|V(J)\setminus A|-3|J|.
```
Take these closures and all nonempty-family intersections of them as closed sets. Each contains at most $`4D`$ entire rows. These facts, including nesting and the two-set leaf property, use only the displayed expansion and the arity. Write $`E(U)`$ for the rows contained in a closed $U$.

On a closed set use functions on **all** assignments satisfying its contained rows. Every smaller closed set has all its legal assignments extendible. We use the following linear maps from the decomposition. The details about varying the maps matter here.

* Supply singleton weights of sum one, all nonzero, and supported row tables with each pair marginal the product of the corresponding singleton weights. The real positive choice is uniform at each site and uniform on legal triples. The algebraic choice can use arbitrary singleton weights of this kind over any field. To get the row table start from the product. In translated digits visit forbidden sums from 28 down to 5. Subtract the current mass of each record times the alternating cube with that record at the top and a possible unit decrement at each coordinate. All pair marginals are unchanged and all other affected sums are strictly smaller with no wrap. This is the [integer cube adjustment](pinning-linear-sized-records-before-the-first-public-pair.md#giving-any-one-triple-integer-weight-one) with general singleton inputs. Compare the neutrality framework of [Chan, Ng and Peng, Definition 4.3](https://eccc.weizmann.ac.il/report/2024/066/revision/2/download/).
* Project functions from a closed $U$ to a closed $`X\subseteq U`$ by summing over fresh groups with their singleton weights, multiplying also by the row table divided by the three singleton weights on each row of $`E(U)\setminus E(X)`$. This sends one to one. No supported row mass has to be invertible. Projection of a function depending on another closed $`Y\subseteq U`$ factors through $`X\cap Y`$ by [two-way elimination](one-false-pin-for-local-real-and-dynamic-field-tests.md#extension-kernels).
* Decompose each function into components indexed by closed subsets of its domain. At each subset take its projection there and subtract the lifts of all previous components at proper closed subsets. The sum lifts back to the function. Further lifting to a larger closed set leaves the component vector unchanged. A component projects to zero on each strict closed subset of its index.

For a polynomial on the group indicators with each term using at most $D$ groups, sum these vectors, computing each term inside the closure of its groups. Denote the result by $R(f)$. Local truth on an entire small closure gives zero vector for a local equation and conversely. The constant one has nonzero vector. Multiplication of a zero-vector line by a single-group function preserves zero when every term has room for one more group. Indeed expand each term in its components and multiply in the enlarged closure. Two larger domains containing the same index and the added group have a closed intersection containing both, so the resulting vector depends only on that indexed component and multiplier. Cancellation persists.

Zero vector is independent of the kernels and persists under field extension. For each term expand using the first maps and reapply the second decomposition to its sum of lifted components. Lifting invariance means the second operation on an indexed component is independent of the original term's domain. Hence the same cancellations apply with the second maps. This is the change of maps in the [earlier real-to-integer transfer](one-false-pin-for-local-real-and-dynamic-field-tests.md#combining-the-tests). We use it within an arbitrary field and its extensions. For an initial algebraic choice one can always use the alternating signs on 29 letters, even in characteristic two.


## Specializing the singleton weights

Here is the additional fact that allows a joint rule.

**If every term of $f$ uses at most two groups and $`R(f)=0`$, then $f$ vanishes on every assignment to the groups, including assignments that violate the ternary rows.** The number of terms and their union of supports are unrestricted.

First, for any two fixed groups every nonempty set of at most $`4D`$ rows has a group outside the two occurring exactly once. Otherwise with $j$ rows on $v$ groups we would have $`2v\le 3j+2`$. This contradicts $`4v\gt7j`$ for $`j\ge4`$ and is impossible by integrality for three rows. For two rows use $`v\ge5`$, and for one use $v=3$. Thus the empty-set projection on any pair function uses precisely the **product of the singleton weights**. In its closure sum away each fresh group occurring once by the pair identity and repeat. This proof also works with just one group or none.

Fix an arbitrary group word $a$. Pass to an infinite extension field, for example the rational functions in one indeterminate. At group $i$ use singleton weights
```math
                   (1-t)\delta_{a_i}+t\,w_i ,
```
where $`w_i`$ are the alternating signs. Avoid the finitely many $t$ at which some singleton vanishes. For every other $t$ form the row tables as above. Since the original vector was zero, the empty component is still zero. On the other hand the product formula makes it a polynomial in $t$ of degree at most two with constant coefficient $`f(a)`$. Three distinct permissible values suffice. Thus $`f(a)=0`$. There was no requirement that the extension weights at zero be invertible.

[EveryQuadraticOnTheAddressGroups.lean](../lean/EveryQuadraticOnTheAddressGroups.lean), `25394498d`, checks the exposed pair count (`leaf`), the polynomial expansion (`change`), the three-point inference (`vanish`) and the duality step for slices (`slice`) from its stated tests. It imports the [old duality lemma](../lean/OldAddressProjection.lean). Lean 4.19 at trust level zero reported the standard axioms. The closed-set construction and its use for signed prints here are mathematical arguments.

## Keeping a second system of arbitrary clauses

Let the second system have Boolean variables $y$, with the same rules and bounds. Allow $`3\le d\le D`$, $`w\le D`$. In each field let $V$ be its closed space of lines. Substitute each variable of the joint proof by a constant, a function of one group $x$, or a literal on the $y$ side. The choice is a Boolean function fixed across the fields. Suppose each input line becomes a line of the second system or vanishes on the legal closure of its groups. We show that every conclusion depending only on retained letters is already in the corresponding $V$.

Maintain, in the field of the current line $f$, the assertion
```math
                     R_x\big(q_y f(x,y)\big)=0
                        \quad\text{for every linear functional }q
                        \text{ annihilating }V.                         \qquad (1)
```
Here $q$ acts on functions on all Boolean assignments of $y$. Equivalently, each scalar entry of the vector $`R_x f`$, as a function of $y$, belongs to $V$. This equivalence uses finite linear duality. The assertion holds initially and under linear combinations. Multiplication on the group side uses the vector rule. Multiplication by a retained literal uses the equivalent form, since each entry in the parent has degree at most $`d-1`$ in $y$.

For the joint quadratic rule apply the specialization to $`q_y f`$ for **each** premise. Condition (1) now gives
```math
                         f(a,\cdot)\in V
                  \quad\text{for every group word }a.                 \qquad (2)
```
The slice still has degree at most two in $y$. For a fixed $a$ all these premises are therefore available in the second system, each in its own field. The semantic implication remains sound after fixing the common Boolean substitution. Apply it in the second system. This gives (2) for the conclusion, hence (1). If a line vanishes as a function on the unrestricted product of all groups, its component vector is zero. Indeed expand in a product basis with the constant and the indicators of all but one letter at each group. This expansion does not enlarge any term's scope, and all coefficients cancel. No satisfying assignment of the impossible group system was used.

For a local exchange use the groups of **all** the names in that exchange. Lift to their common closure. The contracted premises vanish at every legal assignment there. Fixing such an assignment gives lines in the second system on at most the original number of names, so the local inference applies. The conclusion returns to zero vector by this same common closure.

For the extra real rule take the positive real maps. The empty component of a square is the sum over all indices of the squared norms of the components of the parent. Indeed for two terms use the closure of their union, within the bound since both have degree at most $`d/2`$. Distinct components are orthogonal by projection through the intersection. Components at the same index use its ordinary law on legal assignments. Every legal assignment has strictly positive mass there. Apply this identity for each $y$ to a zero sum of squares in the joint proof. By (1) its empty component is a line in $V$. This line is a sum of positive weights times the squares of the individual scalar entries of all parent vectors. Each entry fits the same half-degree bound in $y$. Absorb the square roots into the summands. The second system can drop these squares and recover every entry. This proves (1) after the rule as well.

Finally $`R_x(1)\ne0`$, so (1) yields the desired projection. This proof charges a fixed cap on each system throughout, including after arbitrary reuse and cancellation. It does not treat a change of the Boolean alphabet during the derivation.


## Actual signed measurement trials

Take the [original sizes](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$, and $`R_0=26k(s+2)`$ raw chains. Put $`W=R_0+k^2`$. One may take $B$ blocks, with $N$ groups in each, satisfying
```math
                          10^6 B^2 N W \le n .
```
For example take $B=N$ the largest integer satisfying this bound. One block suffices without additional old trials and allows $N$ of order $`n/W`$. Allow a separate arbitrary proper unique payload on up to $BN$ bits.

Print the impossible group clauses of each block with [29 indicators per group](pinning-linear-sized-records-before-the-first-public-pair.md#giving-any-one-triple-integer-weight-one), pair exclusions, a split disjunction and a negative triple for each forbidden record. Fix the pads by seven exclusions. On a legal local assignment the disjunction wires can be chosen by the one asserted letter. Every bit so far is constant or a function of one group.

Use the [switch construction](one-false-pin-for-local-real-and-dynamic-field-tests.md#a-false-pin-on-the-literal-print) on these inner clauses, without its outer matrix compiler. Each block has its own switch $s_0$ and filler bits. Require each original bit and each filler of the block to imply $s_0$. For each inner clause with literals $a,b,c$ use a new variable $v$ and impose
```math
 (\neg s_0\vee a\vee v),\quad
 (\neg v\vee s_0),\quad
 (\neg v\vee\neg a),\quad
 (\neg v\vee b\vee c).
```
Use both sign paddings of short clauses on a different nonfiller in the same block. At $`s_0=0`$ every bit in the block is forced to zero. At $`s_0=1`$ take $`v=1-a`$ in truth values, so every split wire still depends on at most one group. The remaining condition is precisely the impossible one. Hence the old input really is unique, with all switches off. The switch is internal to the old input and distinct from the outer guard.

There are at most $`55N+3`$ original bits and $`40801N+7`$ split wires per block. Follow [the interleaving](what-the-old-clauses-still-allow-at-every-measured-address.md#the-old-instance). After each nonfiller insert a run of $W$ fillers for each of the $B$ blocks. Append a last set of $B$ runs and include remaining padding positions as additional fillers in the first run of its block. This fits by the displayed bound. Except with probability at most $`m2^{-k^2}`$, **every** designated run spans all $`R_0`$ output directions on the raw chains. For one nonzero row combination each of its $W$ bits is independent and fair. Union over combinations and runs.

Permit arbitrary additional old bit pins, and arbitrary test equations on nonfillers and fresh variables, as long as they touch fewer than $B$ blocks altogether. Choose one untouched block. The retained system consists of the other blocks and payload with the extra tests, with tested fillers fixed at their pinned values and all other retained fillers set to zero. These substitutions only specialize pinned literals and drop implications. Every resulting input on retained names is available in the original trial through the cap, by the pin equations and complete paddings. For conflicting pins the answer is already a refutation. The retained system is independent of the measured proposal.

Release the untouched block with switch one. In each slot choose the fillers of this block to reset all raw prefixes to specified constants at the exit of that slot. Its required contribution is the sum over the binary field of a constant vector and a constant vector times the one nonfiller bit read there. This uses the constants at entry and the fixed fillers of the other blocks. Take separate preimages in the spanning run for those two vectors. Every filler and intermediate measurement prefix is now constant or a literal of that same bit. Thus each is a function of one group or a retained literal. Use the last runs to realize any desired individual raw outputs summing to the given proposal. Give every remaining deterministic helper its computed value, with guard and markers zero and either legitimate array endpoint. The later measurements have zero coefficients on old bits and their private chains. Equivalently omit the outer contradiction and use zero markers. Arbitrary physical polarities, permutations and shuffles do not change the substitution.

Every clause now has exactly the required property for (1). In particular the parity transitions hold pointwise and the only active old clauses needing the group relations hold on their legal closures. Hence **all retained-only lines** coincide with those from the retained system alone, with the extra rules. The reverse inclusion follows by lifting those retained inputs. This also proves equality with the old trial alone, by the inclusions of its initial clauses. One may query arbitrary retained consequences or refutation at either array endpoint. Without further tests the retained part has a genuine assignment, so wrong proposals also survive.

Even the real moment feasibility check with these derived equations survives in the no-extra-test case. Use an actual solution of the retained system and project the released terms to the empty component. Positivity follows from the squared norm identity, and (1) makes every derived line zero in this functional. The statement does not identify all moment optima between addresses.

## Signed scope

For a score valued in $`[-1,1]`$ using the proposal only through the indicated answers, couple all coins and choose the same calls adaptively. The event on runs applies to all choices, with no loss per query. On it the score difference is zero. Off it the loss is at most two. This proves the claimed bound, smaller than any inverse polynomial in $m$. If a separate print check of probability at least $p$ is imposed the bound increases by at most a factor $`1/p`$.

This obstruction has a simple limitation. With the displayed layout known, testing the all-off assignment on the blocks costs only evaluation, and on an easy payload this can expose the true address. The proof prices the particular way of using the old clauses above, even with genuinely mixed internal equations. It proves no bound on unrestricted algorithms and gives no class conclusion.
