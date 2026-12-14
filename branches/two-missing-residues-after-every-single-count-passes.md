# Two simultaneous counts can exclude a marker that every single count retains

**There are growing numbered inputs on which every single verified integer count admits even a Boolean placement at the wrong marker. Two verified counts together rule it out by four linear range tests.** This works at both signs. The failure persists if one uses the entire core system in either field and any one linear combination of the other. The width needed for the example after scaling by fifteen is just one.

There is also a polynomial search for **any pair** that excludes a common real placement under independent symmetric group bounds. It allows arbitrary projected ranks, omissions and repetitions. Its worst case is impractical. An inexpensive search suffices for the actual family below. These are tests of a given tuple of demand sites. They give no lower bound against a decision procedure on the whole input.

## What is tested

Use the [same numbered sites and affine projections](one-bounded-integer-from-the-numbered-cubic-syndrome.md) in both fields. Assume independent intervals as in [the single-count result](which-single-integer-counts-can-exclude-a-demand-trial.md). In each signed group of size $m=2k+d$, with $`k\ge1`$, demand between $k$ and $k+d$ positives. Exact real Gram witnesses exist for every placement of the groups, including either putative marker. The signed first moments of every passing screen obey the approximate box and two token bounds there. The groups and signs can be supplied or found in the scope of the [unfiltered maximum test](one-step-changes-of-the-maximum-on-hidden-demand-intervals.md). Arbitrary placement refers to the real constraints. The two finite fields impose further restrictions.

Write $P$ for the convex hull of those placements in raw bit coordinates. A row $w$ is an integer weight vector whose restrictions at three and five are certified in the two affine spaces, with respective right sides giving $r$ modulo fifteen for $`w\cdot z`$. Where the program counts complemented literals it adds $`\sum_i\max(0,-w_i)`$ to both sides. Work below with the raw sums. One seeks two such rows whose image of $P$ misses the corresponding translate of $`15\mathbb Z^2`$. The two integers must be attained on the same point. A row available only at one prime can first be multiplied by the other prime to give a valid row with correspondingly scaled right side. All completeness statements here concern the indicated real image. Requiring the common point to be Boolean would give a different test.

## Two signs and three varying groups

Use sixty tokens per polarity per group. Groups $A,B,C$ have sizes 127, 128, 128. Add $`m\ge1`$ pairs $`E_j,R_j`$ of sizes 134 and 120. Group letters also denote counts in the chosen orientations. The [numbered source](../experiments/shifted_interval_images_in_the_numbered_demand_plane.py) gives both fields the following equations on the same sites, where $`\kappa`$ is the printed sign and $`\beta`$ the trial marker.

```math
\begin{aligned}
 X &= A+B+\sum_j R_j =0,\\[0pt]
 Y+4(\beta+\kappa)&= A-B+C+4(\beta+\kappa) =0,\\[0pt]
 E_j+R_j&=0\qquad (1\le j\le m).
\end{aligned}
```

These are actual equations after restricting the degree-four field spaces. In the printer $-B$ uses $q-1$ repetitions at prime $q$. All appearances of a complemented site change the affine constant along with the coefficient. Use the [signed packets and lift](which-single-integer-counts-can-exclude-a-demand-trial.md#growing-rank-at-the-two-marked-signs) with fresh links on long rows. Summing each linked row gives the displayed equation. Conversely at either prime realize any solution on group counts by lifting its residues to 58 through 62. Every bank then has at least 58 eligible sites. Choose arbitrary subsets of the indicated sizes. The shifts of that field can be solved, with independent compensating defects in the other field. The [signed injection extension](thirteen-available-destinations-for-the-projected-demand-rows.md) supplies the local field moments and binary freezes. Swapping two sites in any group forces every projected relation to be constant there after orientation. Varying the field solution forces it into the displayed span. The ranks are exactly $m+2$. For the real placements use actual token injections for the whole interval and independent defects in both fields, as in the parent. These are separate extension arguments.

Write $a=A-60$, $b=B-60$, $c=C-60$, and subtract all fixed multiples of sixty from the two totals, including the rigid $`R_j`$. Thus $x=a+b$, $y=a-b+c$ on the real image. All additional groups can use count sixty. The correct marker has a joint word. At $`\kappa=0`$ use $(0,0,0)$ and at $`\kappa=1`$ use $(7,8,8)$ for the excesses, then solve both sets of shifts and fill the token banks. At the opposite trial

```math
       x\equiv0,\quad y\equiv11\pmod{15},\qquad
       0\le x\le15,\quad -8\le y\le15 .
```

If $x=0$, both $a,b$ are at their minima and $`0\le y\le8`$. If $x=15$ both are at their maxima and $`-1\le y\le7`$. Neither interval works. The following two additional linear tests implement exactly the needed exclusion.

| Test | Surviving pairs after the coordinate bounds |
|---|---|
| $`-8\le x-y=2b-c\le16`$ | $(0,-4),(15,11)$ |
| $`0\le x+y=2a+c\le22`$ | $(0,11),(15,-4)$ |

These tests must apply to the **same pair**. Either of the last two tests used alone retains two pairs. In the plane the width in direction $(s,t)$ is $`7|s+t|+8|s-t|+8|t|`$, at least fifteen for every nonzero integer direction, with equality at $(1,0)$. This alone ensures a real hit for every projection onto a single linear combination of these two coordinates.

### Why unrestricted single counts also pass

Freeze $`E_j,R_j`$ at sixty. Enumerate the $`8\cdot9\cdot9`$ integral excess triples. Let $p$ be the other prime from $q$. Impose both equations on $x,y-11$ modulo $q$ and a single line modulo $p$. Take the lines in order $(1,j)$ for $`0\le j\lt p`$ followed by $(0,1)$. The counts of surviving triples are

| Full prime | Survivors in line order |
|---|---|
| 3 | 6, 12, 14, 16, 14, 10 |
| 5 | 4, 8, 8, 6 |

In particular **every** choice of one line per prime has an integral placement. An arbitrary verified row induces at most one line per prime after freezing the extra groups. Differences by multiples of fifteen at individual sites are immaterial on this Boolean witness. Hence any magnitude of coefficient, any restriction of support and any choice of basis are allowed. The individual real test can use this placement even if the chosen integer is far from its midpoint. This also disposes of the [two separately reduced rows and their difference](seven-or-fifteen-copies-for-arbitrary-charge-rows.md) when each row uses only its own prime. As a boundary, reducing the third width to two and the target to eight gives counts 0, 4, 2, 0 when five is the full prime. The stronger assertion would fail there.

Even assigning raw integer answers to **all** verified CRT rows with each pairwise difference checked separately is possible. On the three core groups take all bits equal to a half, keeping a fixed actual placement of the extra groups at sixty. Write $M(w)$ for the resulting raw scalar. The centered core has $2x=15$, $2y=7$, so $`2M(w)\equiv2r\pmod{15}`$ for every verified row. Answer $M(w)$ when integral and $M(w)+15/2$ otherwise. Restricting the extra groups as above leaves a symmetric real interval about $M(w)$. It contains some integer of the right residue by the enumeration. When the midpoint is half integral, the nearest such integers lie at distance $15/2$, so **both** are feasible. The difference of the answers for any two rows equals the midpoint for their difference or one of its two nearest such integers. The difference is itself a verified row, so the same argument gives a feasible real test. There is no additivity requirement on this answer function. The pair test above requires consistency of both the sum and the difference with the same answers.

### Finding the two rows on the print

[family](../experiments/two_verified_totals_on_independent_token_intervals.py) tries a width-seven group and two distinct width-eight groups in both orders, with both relative orientations. The signed vectors for the first two are added for one row and subtracted for the other, which also gets the third vector. For each row try the fifteen centered target residues. Eliminate all rigid medians with the [recorded lift](which-single-integer-counts-can-exclude-a-demand-trial.md#elimination-with-a-recorded-lift), recompute membership and both affine constants, and apply the four tests to all pairs of surviving raw sums. Reversal of either proposed axis at the outset only exchanges which tests are sums or differences. A different valid rigid lift has the same centered value on $P$ and the same centered residue. Its change in the raw offset is included in the field check. The small program uses [raw_values](../experiments/centered_integer_from_arbitrary_projected_charge_rows.py) on each direction. The combined coefficient bound fourteen gives less than one unit of total endpoint error already at $`n\ge12`$, $`L\ge4n`$ by the estimate below. A true opposite word would pass all four on its own two raw integers.

The numerical tests supply the intended tuple. The public entry also tries the published untyped and ordered tuple sources on each accepted layout. The family has an ordered demand stride. The widest slack is fourteen at size 134. The fourth-moment pivot condition holds since $`3(134-1)-2>15^2`$, and the smaller groups with positive width also meet it. There is no general guarantee for acquiring an arbitrary hidden tuple.

## A complete search on independent groups

Suppose some verified pair misses its translate. Then a pair can be found in polynomial time, including when site coefficients may vary within a group. The following explicit bound uses [Hurkens' exact planar flatness theorem, as stated in Theorem 4.3](https://arxiv.org/pdf/1412.7676#page=14). The rest of the argument bounds the cost of finding the two axes without being supplied any initial pair.

### Balance and the first axis

Work on oriented signs $`\chi_i=\pm(2z_i-1)`$, taking the sign of the group orientation and transforming coefficients accordingly. Enlarge each group by $d$ auxiliary positions of coefficient zero in each objective. The new variables may range over $`[-1,1]`$ subject to sum zero in each enlarged group. This gives exactly the desired convex hull upon restriction. At a vertex two unsaturated entries in one group could be perturbed against one another, and a sole unsaturated entry is impossible by parity. Thus each vertex is a balanced sign pattern, and every allowed placement extends to one. These additional positions are a counting device only.

For a raw count $`w\cdot z`$ the centered value is $`2w\cdot z-\sum_i w_i`$. The target class becomes

```math
                     h=2r-\sum_i w_i \pmod {30}.
```

Equivalently its class modulo fifteen and its parity determine it. Subtracting a common constant from the oriented coefficients in a balanced group does not affect the centered functional. The largest centered value $D$ equals the width in uncentered units and the sum of absolute deviations after subtracting an integer median in each enlarged group. This is the [median identity](which-single-integer-counts-can-exclude-a-demand-trial.md#why-thirteen-controls-every-single-count). In particular $D$ and $h$ have the same parity. The centered range is $`[-D,D]`$.

Run the complete single-count test first. A miss is also a pair miss by duplication. Hence assume every verified scalar hits. A centered image of dimension less than two cannot witness a pair miss. A primitive integer normal makes one axis identically zero because the vertices are integral. Complete the normal to a unimodular matrix. The constant axis then hits its class automatically, and the remaining row hits by hypothesis. Unimodular axis changes preserve the pair condition, since they preserve the lattice and transform both offsets along with the rows.

Translate the two-dimensional centered image by the negative target and divide by thirty. It is a compact convex body missing the integer lattice. The theorem gives a primitive integer direction of width at most $`1+2/\sqrt3`$. Choose it as first row with a unimodular completion. Thus

```math
               1\le D\le\left\lfloor15(1+2/\sqrt3)\right\rfloor=32.
```

Its median-subtracted coefficients have at most 32 nonzero positions and magnitude at most 32, and the spread within each enlarged group is at most 32. We next bound a second row without enumerating the original axis changes.

### A bounded second axis

Use first and second centered image coordinates $u,v$. Choose a first hit $`s\in[-D,D]`$ of smallest absolute value. Then $`|s|\le15`$. Its vertical section has length strictly less than thirty, since an interval of length thirty hits every prescribed second class.

**Interior hit.** Suppose $`|s|\lt D`$. Scale the section at zero by $`1-|s|/D`$ and translate it towards a point over the corresponding extreme of the first axis. Convexity puts this translated section over $s$. Therefore the section at zero has length less than $`30D/(D-|s|)`$. The denominator is even and at least two, so $`D/(D-|s|)\le1+15/2`$. By central symmetry the upper endpoint over zero is less than $255/2$. The upper boundary of the image is concave and piecewise linear. A supporting line there of slope $`\lambda`$ gives

```math
             \max(v-\lambda u)<255/2 .
```

Round $`\lambda`$ to a nearest integer $j$ and replace the second row by $v-ju$, transforming its class as well. The maximum increases by at most $`D/2\le16`$, so the integer median cost of the new row is at most 143. In particular its coefficient spread is at most 143 within every enlarged group.

**Extreme hits only.** Here all first hits are at one or both endpoints. The maximizing face for $u$ is a product of faces selecting the upper half in each group. The only varying positions in a group are those tied at the dividing value with at least one tied position chosen and one omitted. Any two of the varying positions can exchange signs at two vertices of that face. The opposite face, if needed, is its negative and has the same varying positions. Since the section at the hit has length less than thirty, all second coefficients on these varying positions in a given group differ by at most fourteen.

Subtract a common integer in each group equal to one of these second coefficients, or zero if the group is fixed. Leave the varying coefficients unchanged thereafter. Reduce each fixed coefficient to the range $`[-14,15]`$ modulo thirty. The value change on each tested face is a constant multiple of thirty because the reduced positions are fixed signs on that face. Both extreme tests are therefore preserved. Positions with equal first coefficient are either all fixed or all varying, so equal auxiliary coefficients stay equal. Returning to genuine positions by subtracting a common auxiliary coefficient preserves the centered tests. Reductions by thirty do not change either field row or the target parity. The new spread is at most 29 within each group.

### A support bound independent of the number of groups

Take the first axis in its median-subtracted form and any point in a hitting section $u=s$. Freeze its signs, possibly fractional, at the at most 32 nonzero positions. In a group with $e$ frozen entries and at least $e$ others, assign $e$ of the others the opposite values, one per frozen entry. Otherwise freeze the entire group at the original point. At most 64 positions have now been fixed. This partial assignment has a product of balanced groups left, of even sizes, all at the **same** first hit.

Variation in the second row on this product has centered length less than thirty. Otherwise there is a joint hit. Its sum of absolute median deviations on the remaining positions is integral and at most fourteen. Subtract a median of the remaining positions throughout each group, taking any group entry if none remain. At most $64+14=78$ nonzero positions remain in all. Every coefficient still has magnitude at most 143 by the spread bound. This step is an existence proof. Neither the hitting point nor the frozen positions have to be supplied.

### Restoring offsets and testing the range

In [the exhaustive search](../experiments/two_bounded_counts_from_a_missing_planar_lattice_point.py) enumerate the first and second supports among the at most $2n$ positions and coefficients within the bounds just proved. Auxiliary positions in a given group must have equal coefficients, so a common nonzero value costs $d$ support positions. Remove them by subtracting that value throughout their group. In a rigid group the subtracted median was unrestricted. Try all fifteen centered classes for each row, eliminating rigid medians by the same recorded quotient used in the one-count test. This works because any constant oriented coefficient in a rigid group has centered value zero, and the true original row gives one way to fill the quotient. The chosen lift per rigid group costs at most seven in magnitude. It can change the raw offset. Recompute both field constants as well as membership. The centered target is still correct modulo fifteen, and its parity is unchanged since rigid groups have even size. This proves preservation modulo thirty.

In particular all genuine coefficients have magnitude at most $143+7=150$. Subtracting the common auxiliary value uses the within-group spread, even if the median itself was arbitrary. There are $`O(n^{110})`$ support pairs up to absolute constants, with polynomial additional work. This is a worst-case existence and time bound. The constant and degree preclude treating the exhaustive version as a practical general solver.

For clarity the test can use solely univariate real screens after proposing the rows. Start with the two lists of admissible raw integers from the actual field constants and real tests. To separate a candidate pair outside the exact image, consider the coordinate axes and normals perpendicular to every nonzero projected exchange within one enlarged group. The edges of the balanced group polytope exchange two entries, since an edge has exactly two free positions in one group. Each edge of the two-dimensional projection has a preimage face containing an edge projecting nontrivially along it. Indeed the vertices of the face are connected by exchanges within it. A segment needs only the normal to the segment and the coordinate bounds. A point needs just the latter. This proves sufficiency of the listed normals. For each normal $(a,b)$ test that the single scalar $ax+by$ of the proposed pair is feasible for the combined raw weights. The **same pair** must survive all these directions.

A normal can use integers of magnitude at most 300. Combined raw coefficients have magnitude at most 90,000. At scale $T$ the [sorting bound](reading-rigid-demand-groups-from-the-maximum-gram-total.md#endpoint-precision) limits the error at either endpoint by

```math
             \frac{Tn(n/2+6)}{2(L+1)^2}.
```

For $`n\ge12`$, take $`L\ge220n`$ for the worst-case search. If required, use that many diagonal labels by appending otherwise unused labels in the **real screen alone**. An exact witness extends by zeros and the principal submatrix inherits the smaller tolerance. The unchanged token equations therefore give the stated bound below one. All projected extrema are integers. Every integer between extrema is realized in the real screen by convex interpolation. Thus no exterior pair survives under the hypotheses, and every genuine hit survives. On arbitrary inputs outside those hypotheses a failed set of real tests still excludes a true solution if the field rows and site tuple are verified. The groups then only propose directions. The guarantee does not replace verification on the received input.

## Verification and limits

* [The numbered comparison](../experiments/check_a_missing_joint_residue_after_all_scalar_counts.py), `828eac11`. At 637 sites both honest words passed all 3,856,578 base ternaries per sign. At 1,653 sites the indexed size is 9,417,570 ternaries per sign. The projected ranks were three and seven, the two wrong trials at each size both retained four raw pairs before the two additional directions, and no pair afterward. Each correct trial retained two pairs under the four tests. Both orders and affine basis changes passed. The earlier single-row search returned no exclusion on either trial and its companion difference procedure retained both. The explicit centered control checked 225 coefficient triples and 50,625 ordered differences. These numerical runs use signed packet substitution and exact interval maxima on the designated tuple. The growing full matrices and their full Gram systems were not materialized. All eight calls on a separate 1,130,296-row miniature passed the public matrix entry.
* [The smaller exhaustive search and geometry check](../experiments/check_two_lifts_of_the_same_affine_constraint.py), `71b3930a`. Take four groups of size three with one to two positives in each. On their four excesses above one require $(1,1,4,6)$ with right side three in both fields. The earlier arbitrary-site search returned no winning scalar, and all 169 reduced group lifts hit. Using the whole-group option with support cap four and coefficient caps six and seven, the new search found $(-5,-5,-5,0)$ and $(-2,-2,7,3)$, both multiples of the original equation modulo fifteen. The first sum must be zero or $-15$, fixing the first three excesses to all zero or all one. The second cannot then reach its only admissible value nine. Thus even one affine dimension per field can exhibit the separation. This smaller example uses the abstract interval interface. In a separate signed comparison with rigid and loose groups, rational section interpolation agreed on all 7,197 candidate pairs from 1,920 calls, of which 4,721 pairs were outside the image. The two Python checks passed in order from the clean `71b3930a` archive with NumPy and `python3 -Bu`.
* [JointDemandWindow.lean](../lean/JointDemandWindow.lean), `8c8ff9b9`. Lean 4.19 with `--trust=0 -DwarningAsError=true` checked `joint`, `rectangle` for scaled integer coordinates, `differenceParity` and `supports` from the numerical inequalities. The axiom reports use at most `propext`, `Classical.choice` and `Quot.sound`. The geometry, projected rank and exhaustive algorithm are mathematical arguments outside those declarations.

The cost of testing a pair on independent groups is distinct from finding the original sites, certifying independence, or deciding SAT without the projection hypotheses. The existence proof uses a bound for dimension two. No simultaneous search theorem in unbounded dimension follows.
