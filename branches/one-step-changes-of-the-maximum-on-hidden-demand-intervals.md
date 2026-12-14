# One-step changes of the maximum on hidden demand intervals

**Unfiltered integer maxima recover an unknown partition into signed intervals.** A deterministic polynomial number of tests suffices for any fixed $C$ and widths $`d\le C\sqrt{m\log_2(2n)}`$, where $m$ is the individual group size and $n$ the total number of sites. This scale is sharp up to constants for the maximum-only interface. In the numbered example below, two groups have widths six and one. At both primes every column is distinct up to scaling. The recovered groups give a single decisive count for every size. Direct access to the token lists also suffices on this example.

## The observable and the first change

Take the [same observable and hypotheses](reading-rigid-demand-groups-from-the-maximum-gram-total.md#the-observable) on a tuple of $n$ sites. In positive coordinates each group has $m=2k+d$ sites and from $k$ to $k+d$ ones, with $`k\ge1`$. Different groups can have different parameters. Every placement in these intervals has real witnesses. Each accepted moment obeys the approximate box and capacity inequalities there. The input order and the complement of every bit are arbitrary.

For $`|w_i|\le2`$ use the greatest integer accepted for the signed total $`w\cdot z`$ **before** testing modular conditions. Its value is the exact maximum over interval placements. We use the [endpoint error](reading-rigid-demand-groups-from-the-maximum-gram-total.md#endpoint-precision) of less than one at the printed dimensions. Intervening integers can be extra. A placement attaining the maximum may violate the SAT clauses elsewhere.

Fix a pivot $i$, give all others weights $`\pm2`$, and subtract the maximum at pivot weight $-1$ from the maximum at $+1$. Let $h$ be the number of positive oriented weights among the $r=m-1$ other members. Sorting within this group gives

```math
 D(h)=\begin{cases}
  2 & h\lt k,\\[0pt]
  1 & k\le h\lt k+d,\\[0pt]
  0 & h\ge k+d.
 \end{cases}
```

A complemented pivot has slope $2-D(h)$. When $`d>0`$, the earlier requirement of a jump of two misses the entire group.

Start with weights satisfying $`|2h-r|\ge d+1`$. Reversing all other weights swaps the two extreme slopes. Bisect the order in which they are reversed, keeping two different endpoint slopes, until a single reversal changes the slope. Monotonicity is unnecessary. The changing site is in the pivot group. At a positive width the change has magnitude one. The product of the change and the old raw weight is positive exactly when the two polarities agree.

At **both** ends of this change flip each remaining weight separately, restoring it before the next test. Outside the group the slope never changes. Inside the group, in order of increasing $h$, the endpoints have counts $h,h+1$. Adding one at the first end or subtracting one at the second traverses the crossing. One of these is the effect of flipping the tested member. Either endpoint with nonzero change gives the relative polarity by the same product rule. When $d=1$ both endpoints can change and the signs agree. The rigid case still works by the jump of two. Repeat with one pivot from each remaining group. Additional work after finding a start is $O(n)$ maxima per group.

## Finding a start on an unknown subset

This is a hitting-set problem for signed thresholds. Grant [Rabani and Shpilka, Theorem 1.1](https://doi.org/10.1137/090764190) with their [corrigendum](https://doi.org/10.1137/20M1310321) for general threshold nets, and [the earlier four-wise sign and block construction](../experiments/attachment_reads_on_switched_triangles.py) at `974bbd02` for a known support. Here is a direct version for an unknown subset. It uses only one family of pair-collision hashes. The full polynomial factor for this family is included.

[The implementation](../experiments/signed_slack_groups_from_unfiltered_integer_maxima.py) first tries the signs of linear characters on the binary site indices. Distinct columns suffice for a second moment of $r$ on the signed subset. Next it tries the four-wise signs. Their sum $S$ on the subset satisfies $E S^2=r$ and $E S^4=3r^2-2r$. Thus some $`S^2\ge 3r-2`$. This already gives a sufficient start when $`(d+1)^2\le3r-2`$. In particular the two printed widths need only the first family.

For the general guarantee fix a positive integer `exponent`, let $b$ be the bit length of $n$ and take $t$ the largest power of two at most $b$ times this exponent. If $`t\ge n`$ try all signs. Otherwise use $t$ buckets.

1. Send a binary index $i$ to its dot products with $`u=\log_2 t`$ consecutive length-$`b`$ windows of a seed of $b+u-1$ bits. For two distinct indices the difference is nonzero. Its first set bit gives a different leading column in each shifted row, so collision probability is $1/t$. Try all $O(nt)$ seeds.
2. For $`r\ge t`$ there is a seed whose bucket occupancies $`l_j`$ **on the unknown subset** have $`\sum l_j^2\le r+r^2/t\le 2r^2/t`$. Hölder gives $`\sum\sqrt{l_j}\ge r^{3/2}/\sqrt{\sum l_j^2}\ge\sqrt{rt/2}`$. For a four-wise random sign vector, each bucket's expected absolute imbalance is at least $`\sqrt{l_j/3}`$ by the same moment interpolation. Try each vector and all $2^t$ choices of whole bucket reversals. The maximum imbalance is at least $`\sqrt{rt/6}`$.
3. For $`r\lt t`$ use the additional power masks. Take a binary field of size $`Q=2^{b+t}`$. A nonempty sum of powers with exponents in the subset of indices is a nonzero polynomial of degree below $n$. All bad field arguments combined number at most $`(n-1)(2^r-1)\lt Q`$. At a remaining argument the $r$ powers are independent over the binary field. All binary linear functionals on them realize every orientation. Try all $Q^2$ argument and functional pairs. The trial-division field constructor costs polynomial time in $Q$.

Take the exponent sufficiently large depending only on $C$ so $`rt/6\ge(d+1)^2`$ whenever $`r\ge t`$. This follows from $`r\ge m/2`$ and $`t\ge b\cdot\mathrm{exponent}/2`$. The four-wise columns exclude the sums of up to three earlier columns at each stage, giving $O(n^3)$ seeds. The entire start list therefore has length $O(n^4t2^t+Q^2)$. Use at most two slope evaluations per start per pivot. Each maximum takes at most $2n+1$ real tests. The default exponent zero stops after the four-wise list. Any miss merely removes a proposal.

### Limitation of unfiltered maxima alone

Even give the membership of a single $m$-site group, hiding only its relative signs. Compare to the box oracle ignoring that group's capacity. A deterministic algorithm on this reference fixes its sequence of linear objectives, with arbitrary real weights and ties resolved by a fixed box optimizer. With independent uniform hidden signs, this optimizer has a binomial number of oriented ones. Its probability of violating the interval is at most $`2\exp(-d^2/(2m))`$ by the ordinary fair-coin tail bound. Outside these events the actual maximum values agree at every step by induction, including for adaptive queries. The group can be placed beside independent known groups.

A randomized classical procedure using $J$ such queries therefore guesses the orientation up to reversal with average success at most

```math
   2^{1-m}+ 2J\exp(-d^2/(2m)).
```

For $`d/\sqrt{m\log(2n)}`$ tending to infinity this rules out polynomial-query recovery. It concerns only the values of these support functions. Observing optimizers, full Gram matrices, token conflicts or even other forms of feasibility would change the comparison. No bound on deciding the mark follows.

## Two actual fields with no parallel columns

Use the [numbered charge printer](seven-or-fifteen-copies-for-arbitrary-charge-rows.md#realization-on-protected-inputs) with $k=60s$ for integer $`s\ge1`$. Take two hidden pools of sizes $2k+6$ and $2k+1$. Each has two complete private banks of $k$ tokens, one for each polarity. Write $A,B$ for the two positive counts, $`\beta`$ for the trial and $`\kappa`$ for the fixed sign. After independent complements the two total rows in [Slack](../experiments/weighted_demands_with_no_equal_projected_columns.py) impose

```math
 A+B+\beta+\kappa=0\pmod3,\qquad
 A+2B+\beta+\kappa=0\pmod5 .
```

Partition the first $2k$ sites of each group privately into blocks of eight. On each octet and on the remaining sextet put two more equations per field. In that block use the indicated columns in order, truncating after six as necessary, and require both coordinate sums to vanish.

```math
 (1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1),(1,-1),(-1,1).
```

Use $q-1$ occurrences for coefficient minus one. Each equation has its own tori, using the same links for long rows as in [the repeated shift construction](searching-for-a-shared-signed-row-can-be-harder-than-reading-the-marker.md). The last singleton in the second group participates only in the two totals.

**Feasibility and protection.** Take four ones per octet in two opposite pairs. Give both remainders the value $`\kappa`$ on every site. This attains both totals when $`\beta=\kappa`$, and all tokens can be placed. Conversely put $a=A-k$, $b=B-k$. Then $`0\le a\le6`$, $`0\le b\le1`$, so

```math
   0\le a+7b+\beta+\kappa\le15.
```

Both primes divide this same expression. Thus $`\beta=\kappa`$. At either trial each field alone can meet its equation inside the real interval. Keep the four per octet, leave the last singleton zero and choose a sextet count from 0, 2, 3 and 4 as needed. Three is available using the first, third and sixth columns. The [earlier regular lifting argument](searching-for-a-shared-signed-row-can-be-harder-than-reading-the-marker.md#protection-and-an-explicit-layout-rule) gives the reached signed instance with protected mark. For arbitrary placements in the intervals use actual injections and the [independent defects in both fields](reading-rigid-demand-groups-from-the-maximum-gram-total.md#a-growing-change-to-both-fields) to witness the real maxima. This also allows the binary freezes. Each module has its own colors, each shift reads just one control, and fixing a repeated control presents no conflict across the modules.

### Exact projected spaces

The [degree-four calculations on the individual shifts](one-bounded-integer-from-the-numbered-cubic-syndrome.md#one-field-calculation-at-a-time) imply every displayed row. We check the reverse containment in either prime $q$.

For a block of length $l$ equal to six or eight, consider all Boolean subsets satisfying the two local equations. Their differences at equal count span dimension $l-3$ over the field. A short proof is to use differences of opposite pairs, then differences of zero-sum triples. A functional vanishing on the pair differences has the same pair sum everywhere. Subtract half this sum as a constant so opposite values become negatives. Comparing the triple $(1,0),(0,1),(-1,-1)$ with its negative forces the value at $(1,1)$ to be the sum of the two axis values. In an octet use $(1,0),(0,-1),(-1,1)$ in the same way. This leaves only the two local coordinates besides the constant.

Realize each comparison by setting the untouched octets to count four, the sextet and singleton initially to zero when untouched. A separate octet in the first group varies by at most two about four to meet the global equation. Counts two through six are all possible by pairs, triples and complements. Thus in each group both polarities have at least $k-4$ available sites. Even comparisons on the sextet need at most its four chosen sites plus two more in the first group.

After removing the local coordinates, any implied row is constant on each block. Transfer a unit increase from count three to four in an octet, from two to three in the sextet, or from zero to one in the singleton. In return reduce the count of a distinct reference octet in the first group from four by its required coefficient, one or two. Adjust a third untouched first-group octet by at most two, identically on both sides, for the global equation. Each site count again leaves at least $k-4$ choices per polarity. This forces the remaining coefficients to be proportional to the total row.

Each placement used in this span argument lifts in the selected field. Solve that field's balanced shifts, allow defects on the other, and use the [signed injection tables](thirteen-available-destinations-for-the-projected-demand-rows.md) on the token banks. There are at least 56 eligible sites, enough for the ten-token argument at its original size, also after the binary freezes. The affine constant is fixed by any one lifted placement. This proves equality of projections. The [two-sided copy test](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md#growing-controls) still acquires the tuple, since both banks use complete lists, the control signs vary under the local defect laws and every color occurrence belongs to a separate local module. Growing $k$ only increases the two-sided site multiplicities. The basic numbering can also place the true literals consecutively on a stride-two tuple.

### Which test distinguishes the signs

Each field has rank $60s+3$. Every column has a nonzero entry on the total row. The block coordinates are private, nonzero and distinct within their block. There is only one singleton. Thus even projective column equality gives no pair in either field. Relative signs from the join of equal columns, the earlier odd-class normalization, and a large packet of sites identified by equality of columns all fail on this tuple. The product of the separate site lists is $2^n$. The rigid sweep returns no group.

Apply the new pivot procedure, keeping exactly the proposals for signed constancy within each returned group. The local rows disappear because differences of their opposite columns span their two coordinates. The remaining spaces are one-dimensional. Try every pivot for normalization, then the centered representative modulo fifteen. On a pivot in the first group the coefficients in the positive orientation are $(1,7)$ up to simultaneous negation. Check membership and the affine constant in the **original** projected spaces. For raw coefficients $`w_i`$ the nonnegative count is $`w\cdot z+\sum_i\max(0,-w_i)`$, so add that same offset modulo each prime.

The weighted count lies in $`[8k,8k+13]`$ in either orientation. Its real error on each side is at most $`7n(k+2)/(2(L+1)^2)<1`$ since $`L\ge2n`$ and $`k\ge60`$. At the wrong trial its residue is fourteen, also after reversing all terms. The honest count has a true witness. The [reader](../experiments/signed_slack_groups_from_unfiltered_integer_maxima.py) tries the untyped and strided tuples under the earlier layout tests. Proposals alone never eliminate a trial. A verified excluded count on some tuple suffices, because every true short lift gives a feasible placement for the same mark in every verified layout.

The comparison grants a cheaper route when the token observations are supplied. Aligning the [two token components](../experiments/signs_and_capacities_from_overlapping_token_lists.py) already identifies the signed groups. Nor does the singleton-column comparison rule out inspecting small combinations of projected columns or recognizing the printed modules. The sharp threshold concerns scalar observations during acquisition. It gives no lower bound on reading the mark from unrestricted data.

## Replay

Use `python3 -Bu` with NumPy on [the pivot controls](../experiments/check_slack_pivots_before_testing_a_charge.py) and [the two fields](../experiments/check_repeated_totals_on_two_hidden_slack_groups.py) in the clean archive `1011e892`, following `d0741837`.

* All 960 small two-group cases passed in 65,280 maxima. At widths six and one with alternating polarities, 2,004 maxima recovered both groups. On 14 hidden sites among 16 with width twelve, the best unbucketed imbalance over the fourteen was ten. Every pivot there missed. Bucketing recovered all sites, including the other pair, in 35,696 maxima. Power masks covered all sixteen orientations on all 35 four-subsets of seven. For the seven-site width-five control only 128 of 2,187 ternary objectives changed any maximum, each at a single antipodal pair of signs.
* On a three-site local table of counts one and two, the numerical real test accepted all integers from minus one to four at weights $(-1,2,2)$, including the two extra interior integers zero and three. The endpoint was correct on all three direct directions. Permutations and simultaneous complement give the sweep for all eight orientations.
* On the 247-site base both honest words satisfied every one of the 3,366,104 literal clauses. At ranks 63 and 123 the signed totals surviving at 247 and 487 sites were respectively 480 or 493 and 960 or 973 depending on sign and orientation. Neither wrong trial survived. The two sizes used respectively 2,002 and 2,000 maxima, then 3,926 and 3,924. Large totals used the proved support law. The tests applied signed substitutions to the locally recovered field templates. The 487-site base size and additional numbered padding were indexed. No large dense Gram program or full regular matrix was materialized. All eight complete 1,130,296-row miniature entry tests passed.
* [SlackDemandPivot.lean](../lean/SlackDemandPivot.lean) at `1011e892` imports [RigidSiteSlope](../lean/RigidSiteSlope.lean). Lean 4.19 with `--trust=0 -DwarningAsError=true` checked `ends`, `step`, `change`, `relative` and `marker`. The relative sign lemma is axiom free. The others use at most `propext`, `Classical.choice` and `Quot.sound`. The mask and projection proofs above remain mathematical.
