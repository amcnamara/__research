# When the smallest public selector projection excludes the unique word

**Every minimum can eliminate the only satisfying assignment.** For each fixed tensor order $`d\ge2`$, including twenty, there are connected, uniquely satisfiable proper ternary inputs for which **both** settings of every free variable survive the binary equations through all slots. Every such projected list has exponential size. The smallest dimensions over all variables and both settings occur only at false commitments. The same holds after adding the label conflicts detected by two-record Boolean propagation. Renaming the variables, reversing their signs consistently, and permuting the clauses cannot break this strict comparison.

A second family is solved by repeatedly choosing the minimum. It also has a cheaper propagation solution. On both families a real capacity argument on the recovered groups settles every switch. The obstruction is to the size heuristic for [producing a public pair](verifying-a-public-pair-without-a-supplied-lift.md), family 947. It does not preclude using the same projection data in another way.

## Rule

Use the [public equations](pinning-field-symbols-in-every-fiber-of-the-public-selector-tensor.md#which-lists-to-use) in the [collapsed source chart](what-the-first-random-label-costs-on-public-prism-equations.md#public-choices). Grant the real outer mode, both prescribed signs tested separately, fixed padding bits, and the canonical split helper equal to the complement of the first source literal. Thus the input to the first search is just the proper signed source. Each source assignment lifts to the public guarded system. The uniqueness below is at the source. Even a fixed source assignment could have many lifts if private choices were left unrestricted.

Fix the only surviving corner of each seven-exclusion triple. Add a conflict between labels whose joint Boolean assignments contradict each other or give a contradiction by unit propagation, including repeated trials of the same label. A self-conflicting label can equivalently conflict with every record of every other block. Keep these conflicts throughout elimination.

The normalized binary symmetric table has order $d$. Conflicting entries vanish, summing over any block in one slot gives the same contraction, and the total is one. The first marginal equals the diagonal $v$. A trial sets the variable indicator in **every** column, using [whole-slot elimination](retaining-a-real-selector-in-a-small-public-affine-bucket.md#the-test-and-the-clock). For a site $i$, value $b$ and block total $`\tau`$, impose

```math
     T(e_{i,1},J)=bT(\tau,J)
```

for all residual tuples $J$, together with every previous commitment. This annihilates the other value's full fiber. Project the resulting affine space to all diagonal coordinates, keeping variable and record positions. If one instead intersected a precomputed affine space on diagonals alone with this bit, both feasible sides would have the same dimension.

Enumerate when the current projected size fits a positive polynomial cap. Check the actual selector and formula before emission. Otherwise measure the dimensions on both consistent settings of every varying site. Commit to a minimum, breaking ties arbitrarily. Decline on inconsistency or exhaustion. An impossible branch among the two settings of a site is harmless to remove, since every genuine selector has a tensor power. In particular the examples below grant such tests at the first step, where **none** of the free site settings can be removed.

[The explicit routine](../experiments/public_branch_dimensions_at_both_settings_of_a_selector_bit.py) at `fd186aca` uses the public equations directly in `greedy`. It measures all competing choices before each commitment. The number of rounds is at most the number of sites. With $L$ labels there are $O(L^2)$ propagation tests, at most $O(L^2)$ eliminations on systems with at most $L^d$ unknowns and polynomially many equations at fixed $d$, and at most the polynomial cap many final word checks. Decline when neither enumeration nor another commitment is possible. This bounds work on YES and NO. Include the polynomial public encoder, split and [both verifications](../experiments/verifying_a_public_pair_without_a_supplied_lift.py) on actual returns. No inverse-polynomial guarantee on all satisfiable formulas follows.

## Modes with an exact dimension

Fix $`q\ge d(2d+1)+2`$. Use one public false constant $f$ from three sites fixed by seven exclusions. A mode consists of a bit $m$ and $q+1$ pigeons. Each has $q$ color indicators whose integer sum is $m$. Write the sum as binary splits $p=x+y$, starting with $p=m$. One child is the next color and the other the residual. Both final children are colors. Print four signed clauses per split,

```math
 (f,\neg x,p),\quad(f,\neg y,p),\quad(f,\neg x,\neg y),
                \quad(\neg p,x,y).
```

For each pair of pigeons and each common color, forbid jointly choosing the two indicators using a binary exclusion padded with $f$. The only assignment in a mode is all zero. Activating it would inject $q+1$ pigeons into $q$ colors.

Let $B=q^2$. The free diagonal dimension in one mode is $B$. If the mode is on, optionally force one named pigeon into a subset of $`k\ge1`$ colors. Its projected dimension is

```math
         A_k=k-1+q\bigl(q-1-\mathbf1_{k=1}\bigr),
              \qquad A_q=B-1.
```

Here the tested subsets arise from pinning a color or a residual. For an active mode one may alternatively forbid every other color through all slots. In the singleton case explicitly pin the remaining color on. The actual single-site comparisons below require no extra pins.

**Upper bound.** On a split the only permitted local records are projections of $000,110,101$ in order $p,x,y$. Invalid records are excluded by direct propagation. Each projected record mass is affine in the three site marginals. For a collision or implication the analogous set has at most three different Boolean pairs and their masses are determined by their two site marginals and normalization. To see that these are the actual marginals, sum a clause and a variable slot against each other, using conflicts to remove mismatches. It follows in particular that the split sums hold modulo two. Residuals and all records are determined by the mode and color coordinates. When on, each pigeon has odd color total. The designated pigeon has $k-1$ free coordinates. If its color is forced, that color cannot occur in another pigeon. For a residual excluding all but one possibility, simultaneous activation of that same color elsewhere forces the mode on, the designated color and a collision by unit propagation. These constraints give the displayed upper bound. When off, either variable of a split being on propagates to the root. Its incompatibility with the fixed off value therefore forces zero. The off case contributes exactly one point.

**Matching lower bound.** Grant [the signed injection marginals](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#protecting-a-designated-answer) used at `79352135`. In an on mode prescribe up to two pigeons any distinct colors. On the rest use the signed injection tables through $2d$ pigeons avoiding those colors. Order the remaining palette with any chosen anchor color first. Every unprescribed pigeon has first marginal equal to the point mass at this same anchor, even though the pair entries avoid all collisions. These are binary reductions of signed marginals, so equal one-site readings do not imply a common assignment.

Each label needs at most two pigeon readings. Pushing forward the signed tables defines consistent normalized entries on all tuples of length at most $d$. Any nonzero entry has a compatible local injection. The extra pair conflicts do not delete it. A tested pair fixes at most four pigeon readings besides the at most two originally prescribed. At every other single block use all local injections extending these choices. They stay nonempty and consistent on common owners. In a unit step extend such a reading to include the owners of the clause making the step. This is possible using at most four more owners, as $`q\ge12`$. The extended reading satisfies the clause and all previously forced bits by induction, so the new bit is also consistent. This proves no contradiction. Fixed constants and intermode choices can be held at their chosen values. This argument needs only extension of local assignments, without any signed weights on those longer extensions.

For $k=1$, fix the designated color and vary a single other pigeon off the common anchor to any other available color. The resulting contrasts span the $q-2$ independent directions in each other pigeon. For $`k\ge2`$ compare two choices of designated color with one anchor outside both. This gives all $k-1$ designated contrasts. For any other pigeon and fixed designated color $a$, vary just that other pigeon between any two colors distinct from $a$. If the two colors exhaust the two admissible values of $a$, bridge the contrast through a third color in two moves. Consequently every other pigeon contributes all $q-1$ directions. Including the off point when the mode is free adds one dimension.

[GuardedPigeonPin](../lean/GuardedPigeonPin.lean) checks the functional form of the last argument. An affine functional constant on the anchor and one-owner variations must have equal coefficients on the other owner's available colors. If the designated owner can take two values, those coefficients are constant on the whole palette. The proof uses `Finset.add_sum_erase` to cancel all untouched contributions. It does not assume orthogonal units on the selector ring. The injection construction and the dimensions of the spans are mathematical arguments.

## When a wrong choice wins

Take one central mode $c$ with $a$ leaves enabled at $c=0$ and $b$ enabled at $c=1$. Require $`a+b\ge2`$. A leaf enabled on side $t$ has its own mode $z$ and the single additional clause

```math
                  (f,\neg z,[c=t]).
```

Within a connected star all modes share the three forced sites. This source has exactly one satisfying assignment. In fact $c$ and every $z$ must vanish by the pigeon argument, forcing every split value. We may independently reverse any site orientation throughout the print. This reverses the corresponding assignment value. Call the orientation above the positive convention.

For fixed $c$, combine the on or off choices by products of the local tensors. A linking record is then fixed. Conversely its first marginals are determined by the two mode marginals since the fourth joint choice is excluded. A leaf on the disabled side has all its positive site labels incompatible with the pinned center by unit propagation. It cannot contribute a diagonal direction. The two dimensions after pinning $c$ are therefore exactly

```math
                     aB,\qquad bB+A_q.
```

With $c$ free, both sides permit all their own variations and use disjoint private coordinates. In the projection, the change in the center bit adds one dimension beyond their direction spaces. The result is $(a+b+1)B$. Equivalently use the local upper bounds and the affine span of the constructed product witnesses. This avoids assuming a general binary tensor decomposes into conditioned tensors at the same degree.

The same count gives all site tests. Write $k=q$ for a local mode itself and otherwise let $k$ be the number of colors producing one at the tested color indicator or residual. Set $D=(a+b+1)B$. A positive test forces activation. Its dimensions are

| Position | Pinned to one |
| --- | --- |
| Center | $`bB+A_k`$ |
| Leaf enabled at zero | $`(a-1)B+A_k`$ |
| Leaf enabled at one | $`(b-1)B+A_q+A_k`$ |

Indeed the tested site forces its own mode on. If in a leaf it also forces the appropriate center value by propagation. Testing it jointly with any site on the disabled side detects the conflict. The only further restriction in the tested mode is that a single pigeon take one of $k$ colors, unless the mode itself was pinned.

At zero, a center mode pin costs $aB$ and a leaf mode pin costs $D-B$. A private site set to zero leaves $`q-k\ge1`$ permitted colors if its mode is on. The dimension is $`D-B+1+A_{q-k}`$. Off and on witnesses give the extra direction. All the other unrestricted modes retain their full contribution by taking the span over the two center values as before. For a singleton allowed set, another pigeon choosing that same color forces activation and a contradiction with the zero test. Thus the missing color in each other pigeon is required even when activation is optional.

Take $a=b+2$ and let $`b\ge2`$ grow. Every true-compatible setting leaves at least $(a-1)B$ dimensions from other leaves enabled at zero. The false center pin already beats this with $(b+1)B-1$. The global minimum is

```math
                  bB+A_1-1=bq^2+q(q-2)-1.
```

It is attained at an occupied color of a leaf enabled at one. Every minimizing choice therefore excludes the true assignment. All consistent trial dimensions grow linearly with the print length at fixed $q$. Even enumerating **every** one-bit neighbor with projected size under the cap before the first commitment helps on none of these sufficiently large instances. The conclusion concerns a method that makes the commitment irrevocable. It does not price arbitrary backtracking.

At $`a=0,b\ge2`$ the true center setting is the only setting leaving dimension zero. Take any number of such stars sharing only the fixed constants. The other components add their unchanged dimensions to a trial in one component. The minimum rule therefore finishes a component each time. It either reaches a list small enough to check, containing the true assignment, or determines the whole word. This is a polynomial first-pair construction on these positive examples by the [verified split](verifying-a-public-pair-without-a-supplied-lift.md#which-verifier-to-run).

## What the public reader sees

[`identify` and `root_steps`](../experiments/public_branch_dimensions_at_both_settings_of_a_selector_bit.py) receive signed triples, the filter order and for the latter the cap. They do not receive the mode names, clique partition, signs or a starting selector.

1. Fix the seven-exclusion scope, remove its true clauses and drop the false padding literals. In the remaining ternary clauses a center or leaf mode occurs $q+1$ times, a residual twice and a color once. Recover a root's active sign as the opposite of its ternary literal. Traverse the split from that root. The child signs identify active literals, with the residual continuing to one other ternary clause. The final two children are interchangeable.
2. Verify the three corresponding binary clauses for each split. The remaining pairs on colors must form disjoint cliques, each containing one indicator per pigeon of one mode. Check every edge. The remaining mode edges must be implications into the indicated centers of stars. Check orientations and exact multiplicities. Refuse off the recognized chart.
3. Use the dimension counts on each recognized star, adding the dimensions of the other stars. The accelerated test implements the full minimum rule up to the first choice leaving a partially decided star or the first request for nonsingleton enumeration. In those cases it declines. On a completed component recover the forced values directly by propagation. Every final word is checked on the original clauses.

All these scans are polynomial, even using all pairs in a recovered clique and recomputing every score at every step. The negative result uses only the first commitment and also holds for full elimination. The general elimination reader accepts arbitrary proper formulas, with the stated possibility of declining.

**Comparison.** The earlier [cheap propagation rule](../experiments/check_interleaved_public_pivots_and_the_ternary_charge.py) takes a most frequent site, tries both values and keeps the larger number of fixed sites. Here a center has the largest frequency. In one mode there are $w=1+(q+1)(2q-2)$ sites. At $a=b+2$ the two trials fix $3+(b+1)w$ and $4+aw$ sites respectively. The latter fixes the center on, leaves its pigeon choices unsettled and wins strictly. The comparator therefore also loses the unique word. On $a=0$ it solves each component. In contrast the recovered color cliques give a direct **capacity** proof. An active mode requires $q+1$ units and has at most $q$ available. Fix all modes off, propagate and check. This reaches both families. The result does not imply a failure of real capacity methods or address generation on these formulas.

## Checks at the original names

[Reproduction script](../experiments/check_projected_rank_after_a_public_selector_commitment.py) at `16d5b096`. The two disabled branches on the [earlier pinning source](retaining-a-real-selector-in-a-small-public-affine-bucket.md#checked-instances) each propagate all 218 variables. On the active side only four are fixed and the four independent flips retain sixteen false diagonals. Direct whole-slot elimination at order two on the four-pigeon compact model gives dimensions zero against twelve. Giving the compact switch two leaf copies on its zero side changes these dimensions to 18 against 8. With three leaves they become 27 against 8. These compact figures concern the explicit block model.

On the actual signed star inputs the checker uses $d=2,q=12$. Gaussian elimination on the one-pigeon variations yields dimension 120 at $k=1$, then 133 through 143 for $`2\le k\le12`$. For every variable and setting, the checker independently joins these local dimensions over the permitted center sectors and compares with the fast formula. These large counts use the proven span, without forming an unrestricted coefficient matrix. The mode results in the positive convention are

| Leaves $a,b$ | Variables | Clauses | Center zero | Center one | Minimum | Site and bit in received order |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| 0, 2 | 864 | 4533 | 0 | 431 | 0 | 369 at zero |
| 4, 2 | 2012 | 10569 | 576 | 431 | 407 | 5 at zero |
| 10, 8 | 5456 | 28677 | 1440 | 1295 | 1271 | 2 at zero |

On the last two rows the independent maximum-propagation comparator fixed 864 against 1152 sites and 2586 against 2874 sites. Its subsequent contradiction was checked. A single deleted or duplicated row in the positive multisystem test broke recognition. The ordinary elimination tests directly ran two proper small signed formulas and the unsatisfiable eight-corner control.

The signed three-star positive has 2586 sites and 13585 clauses. Starting from dimension 1296 the commitments at sites 1047, 1083 and 2414 were one, zero, zero and left dimensions 864, 432, zero. All original clauses passed. The cheaper comparator also passed in six trials. On this actual word the [public full address routine](../experiments/compressed_public_address_on_a_verified_sat_assignment.py) used 1953893963 labels, order twenty, field size $`2^{38}`$ and 649 samples. The producer used order two to **find** the word. At the checked line the two final field values were 247733754426 and 254971882729. The two starts of the first address on that chain were $(0,1)$ and $(1,0)$, each with identical stitches. These are line checks only. The full positive conclusion uses the split theorem. The actual signed controller bits included both values. Projecting them through the [shortened hub](../experiments/check_odd_prefixes_before_generating_a_public_pair.py) gave all eight verified endpoint calls on 3144952 rows with budget 393119.

A clean archive of `16d5b096` passed the Python suite and both Lean declarations at trust zero under Lean 4.19.0 with mathlib `c44e0c8e`. Their axioms are `propext`, `Classical.choice` and `Quot.sound`. The first compact reversal took less than one minute. The prior comparison took about two minutes, including [recomputed tentative pins](when-recomputing-the-rejected-sat-projections-preserves-a-wrong-pin.md), full affine restrictions and the random pivot law. Those ask for feasibility, hashing or an ordering of records. Here one chooses by the actual projected **dimension** of each branch. A criterion which uses the recovered pigeon capacity or verifies a word before committing remains outside the obstruction.
