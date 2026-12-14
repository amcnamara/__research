# Which single integer counts can exclude a demand trial

**For independent signed intervals the search for any decisive single count is polynomial, with arbitrary rank at three and five.** It can require a common coefficient on a whole group or allow different coefficients on individual sites. The algorithm allows omissions. It even detects when the latter freedom is essential. It uses lists of six and seven terms after eliminating the rigid groups, with each term itself allowed to cover many sites.

There is a growing numbered family where one integer works but the **same** fractional assignment satisfies every centered row of both fields, all their prescribed residues and all the integer difference tests. On the first two groups a count of one copy and four copies uses all thirteen available units of variation.

## Scope and normalization

Use one trial and one tuple of $`n\ge12`$ distinct numbered sites, with $`L\ge4n`$ diagonal labels. Grant [the two projected systems on these raw bits](one-bounded-integer-from-the-numbered-cubic-syndrome.md) and the [independent interval hypotheses](reading-rigid-demand-groups-from-the-maximum-gram-total.md#the-observable) on the real Gram screen. The latter includes exact feasible moments for **every** placement in the intervals and the approximate box and token bounds for all surviving real tests. Each group has size $m=2k+d$ with $`k\ge1`$, and in its own positive orientation its count lies in $`[k,k+d]`$. Supply these groups and orientations, or recover them by [the signed pivot test](one-step-changes-of-the-maximum-on-hidden-demand-intervals.md). After finding a group, one more integer maximum on its oriented bits gives $k+d$. Its orientation can be reversed independently since the interval is symmetric.

Assume both field systems separately consistent. Inconsistency already excludes the trial. A [single count](seven-or-fifteen-copies-for-arbitrary-charge-rows.md#scope-of-the-result) consists of signed integer weights $`w_i`$ on the raw bits $`z_i`$. Use $`|w_i|`$ literal copies, complemented for negative coefficients. The vector must lie in both projected coefficient spaces modulo the respective primes. For each prime the constant is read from that same linear combination. A count is decisive if no integer with the two prescribed residues within the term count passes the real screen. Only this test on this tuple is being characterized.

Let $`M=\sum |w_i|`$, $`V=w\cdot z+\sum_i\max(0,-w_i)`$, and $`\chi_i=2z_i-1`$. Then $`2V-M=w\cdot\chi`$. An affine field row $`p\cdot z+p_0=0`$ gives the centered pair

```math
             (p,h_q),\qquad h_q=-2p_0-\sum_i p_i\pmod q .
```

For any sought row with coefficients $w$, combine the two centered right sides as one residue $h$ modulo fifteen. A group orientation $`s_i=\pm1`$ means that $`s_i\chi_i`$ is positive at its selected bit. The oriented coefficient is $`a_i=s_i w_i`$.

## Why thirteen controls every single count

For each group append $d$ zero coefficients to its oriented coefficients. The allowed sign patterns are exactly the restrictions of balanced patterns on the resulting even list. Indeed the old sign sum lies between $-d$ and $d$ with the parity of $d$, and the new signs can cancel exactly that sum. The maximum of the signed objective on the enlarged list is the sum of the largest half minus the sum of the smallest half. This equals the sum of absolute deviations from any median. In particular the total maximum on all the groups is

```math
       D=\sum_G\min_{c_G\in\mathbb Z}
             \left(d_G|c_G|+\sum_{i\in G}|a_i-c_G|\right).
```

The minimum of the objective on the allowed signs is $-D$. Thus the exact extremal **uncentered** counts are $(M-D)/2,(M+D)/2$. Convex interpolation of the two actual real witnesses makes every intervening integer feasible. This argument concerns real moments. Some interior counts may have no Boolean placement.

Consequently $`D\ge14`$ rules out decisiveness. Among fifteen consecutive count values every residue is attained. Equivalently the centered progression

```math
                   -D,-D+2,\ldots,D
```

then meets every residue modulo fifteen. For a decisive count $`D\le13`$ and this progression misses $h$.

For **group-constant** coefficients the formula reduces to $`\sum_G d_G|c_G|`$. Any coefficient of a rigid group, where $`d_G=0`$, costs nothing. In the general case charge the same for the median, plus one per unit of individual deviation. All these charges are nonnegative integers. Take a median in each group. There are at most thirteen units to pay, independently of the original magnitudes and number of independent rows.

## Elimination with a recorded lift

Here are the operations in [one](../experiments/one_decisive_count_from_independent_demand_intervals.py). Write $`g_G`$ for the vector supported on $G$ with entries $`s_i`$. Give the following signed generators either polarity.

* A rigid $`g_G`$ is free.
* A positive-width $`g_G`$ costs $`d_G`$. Discard any generator above thirteen.
* To allow arbitrary coefficients add a unit at each site at cost one. There is a useful compression. Within a group collect equal oriented columns in **both** projected spaces. Their coefficients agree modulo fifteen. A swap of a one and a zero in any two of these positions is possible, so the absolute difference of their oriented coefficients is at most $D$. At $`D\le13`$ the coefficients must be equal as integers. Thus a class of size $l$ needs only its common signed generator at cost $l$. If the entire pool is one class, its median is that common coefficient since $`d\lt m`$, so no deviation is needed.

For each $q$ reduce modulo the span of all centered pairs $`(p,h_q)`$ together with $`(g_G,0)`$ for the free groups. Gaussian elimination records a private extra coordinate for each free generator. Do **not** eliminate on these coordinates. The ordinary remainder is a linear function of a submitted pair. Combine the two remainders coordinatewise by the Chinese remainder theorem.

Seek a charged vector $e$ with charge $`J\le13`$ and an $h$ outside $`-J,-J+2,\ldots,J`$ modulo fifteen for which $(e,h)$ has zero combined remainder. If

```math
          (e,h)=(p_q,h_q)+\sum_{G\ {\rm rigid}}\lambda_{q,G}(g_G,0)
                  \pmod q ,
```

subtract the free part, using centered lifts of the two $`\lambda_{q,G}`$ in $`[-7,7]`$. The resulting $w$ has the required affine rows. In the implementation the extra coordinates after subtraction store the **negative** multipliers. Recompute both offsets and membership against the original spaces.

Why is one hit enough? The lifted $w$ has $`D(w)\le J`$ by the median formula, using the submitted coefficients as candidate centers. Also $D(w)$ has the parity of $J$. Each single-site contribution has that property and a whole group has $`m\equiv d\pmod2`$, including the rigid groups. Thus its progression is contained in the missed one. Each returned coefficient is at most twenty in absolute value, thirteen paid plus seven free. By [the sorted support bound](reading-rigid-demand-groups-from-the-maximum-gram-total.md#endpoint-precision) at scale twenty, the excess in the observed **uncentered** maximum, or shortfall at the minimum, is at most

```math
           \frac{20n(n/2+6)}{2(L+1)^2}<1 .
```

Here the threshold in the sorting argument has absolute value at most twenty and each residual coefficient at most forty. Hence no extra integer beyond either endpoint can pass. The lifted count is decisive. Conversely every genuine decisive count gives such a hit at $J=D$ by the median decomposition, without needing a numerical bound for the original potentially enormous coefficients.

For the search use a meet-in-the-middle table. Enumerate signed multisets of at most six charged generators and store one path per charge and remainder. Enumerate those of at most seven on the other side. Match opposite remainders after including $(0,h)$ and check the total charge and progression condition. A minimum decomposition never needs cancelling copies of the same generator, and any length up to thirteen splits into these two lengths. Replacing a left path by a stored one preserves the test even if cancellation becomes possible. There are $O(n)$ generators and hence $O(n^6)$ left and $O(n^7)$ right entries, with polynomial elimination and key costs. Sorted tables suffice for worst-case polynomial time.

[The public entry](../experiments/one_decisive_count_from_independent_demand_intervals.py) uses the earlier verified layouts, two untyped or ordered tuple sources and the pivot procedure at a fixed exponent. It runs the actual real screen for the returned count. A sole surviving marker on a verified layout gives the conclusion for the protected input. The search for a decisive count on a given tuple is complete under the stated hypotheses. The public entry can decline elsewhere, including when it cannot acquire the intended groups. Bad proposals cannot themselves exclude a true short solution. No search bound for arbitrary systems of several simultaneous counts is asserted.

## Growing rank at the two marked signs

Take the [numbered independent banks](one-step-changes-of-the-maximum-on-hidden-demand-intervals.md#two-actual-fields-with-no-parallel-columns) of sixty tokens per polarity. In [Many](../experiments/two_centered_tests_and_a_mixed_charge_with_thirteen_units.py) use groups $A,B$ of sizes 129 and 121, and $`m\ge1`$ additional pairs $`E_j,R_j`$ of sizes 134 and 120. A group name also denotes its oriented positive count. In each field impose

```math
 \begin{aligned}
         A+4B+\beta+\kappa+\sum_j R_j&=0,\\[0pt]
         E_j+R_j&=0\qquad(1\le j\le m).
 \end{aligned}
```

Here $`\kappa`$ is the fixed sign and $`\beta`$ is the marker trial. The two order-specific coefficient lifts are one and four on $B$. The print uses ordinary shifted occurrences of each same numbered bit, with the usual fresh links between parts of long equations. Arbitrary site complementations change the coefficients and offsets together.

Both actual ranks are $m+1$ after group restriction. The individual signed-shift calculation gives the displayed rows. For reverse containment take an arbitrary field solution on the counts and lift each residue to a count in 58 through 62. Choose arbitrary subsets of these sizes. Solve the shifted graphs of that prime and put independent defects in the other. On each token bank there are at least 58 destinations of either polarity, enough for the [signed local lift and the binary freezes](thirteen-available-destinations-for-the-projected-demand-rows.md). Swapping any two sites within a group now forces constant oriented coefficients. Realizing all the field count solutions supplies the claimed rank and constants. With **both** fields using defects, every interval placement with actual token injections gives exact real moments, as in [the preceding construction](one-step-changes-of-the-maximum-on-hidden-demand-intervals.md#exact-projected-spaces). Its complementary-class acquisition and ordered alternatives continue to apply. The largest slack here is fourteen on 134 sites and $`3(134-1)-2>15^2`$, so the fourth-moment pivot guarantee suffices.

Put $a=A-60$ and $b=B-60$. The rigid counts are all sixty. At the honest trial take $`a=9\kappa,b=\kappa,E_j=60`$. On the opposite trial

```math
      a+4b=14\pmod{15},\qquad 0\le a\le9,\qquad 0\le b\le1 ,
```

which is impossible. Thus the printed input has the same protection and reached lift as in the [earlier transfer](searching-for-a-shared-signed-row-can-be-harder-than-reading-the-marker.md#protection-and-an-explicit-layout-rule). Individually each field permits a placement in the intervals even at the opposite trial. Take $b=0$ and $a$ the least nonnegative residue of $`-\beta-\kappa`$.

The earlier [single-row proposals](../experiments/signed_slack_groups_from_unfiltered_integer_maxima.py) decline at these ranks. Every decisive vector must be group constant by the swap bound. It must have coefficient zero on $`E_j`$ by its width fourteen. Write $t$ for its coefficient on $A$. Then its coefficient on $B$ is $4t$ modulo fifteen. A zero value of $t$ modulo fifteen gives no marker exclusion, since a term supported only on the rigid groups satisfies its required residues there. For absolute centered representatives of $t$ from one to seven the respective minimum widths are

```math
               13,\quad25,\quad30,\quad37,\quad50,\quad60,\quad65 .
```

Only the signed choices $(1,4)$ and $(-1,-4)$ can win. This is sharp. Increasing the first group by one site gives the actual opposite solution $(10,1)$, which also has a complete printed witness. This width-fourteen control deliberately loses the protected-bit promise.

### One common fractional witness defeats the centered comparison

Even grant **every** row choice in the [two-count and difference comparator](seven-or-fifteen-copies-for-arbitrary-charge-rows.md#a-cheaper-test-when-multiple-totals-are-permitted). Center every coordinate separately modulo its own prime. In the oriented coordinates the coefficients on $A,B$ are then $(u,u)$ at three and $(v,-v)$ at five, with $u,v$ in the respective centered ranges. Keep $`E_j=R_j=60`$ and put

```math
                             (a,b)=(9/2,1/2).
```

Use the **same** half mixture of real witnesses at $(0,0)$ and $(9,1)$ at the wrong trial. After subtracting the multiples of sixty, every centered ternary row reads $5u$, every centered order-five row reads $4v$. These are integers of residues $-u$ and $-v$. The integer differences are consistent too. A change of raw bit polarity contributes a fixed integer to each signed count and its offset. Thus even joint tests of these centered totals with those field requirements miss. The mixed row $(1,4)$ instead reads an excess of $13/2$ there. This separation does not cover arbitrary changes of integer representatives or new congruences on combinations.

### A proper subset can be necessary

In the same source use just nine specific sites of $A$ and one of $B$ in the first equation. Keep all token capacities. All patterns on these ten sites are possible in the independent real placements by using sixty positives on the other 120 sites of each group. The two field projections remain exactly as displayed with $A,B$ replaced by their measured subcounts. In each field prescribe the measured single bit either way. Use between one and eight positives on the nine sites to realize the required residue. Swaps give constancy within the nine and varying the measured bit fixes its relative coefficient. Vary any one unmeasured site by itself around a baseline of sixty. The available counts per polarity stay at least 58, so the same lifts force zero on every unmeasured site.

No group-constant row now sees the marker. For $m=1$ the earlier proposal function can actually return the surviving $`E_1+R_1`$ equation. The check uses the integer witness at $`E_1=R_1=60`$ or its correctly lifted complement. An initial expectation of no proposal overlooked this surviving equation. Allowing individual sites gives the ten-site decisive count, with the same width-thirteen argument. The construction of this variant names a constant number of special sites. The algorithm itself has a polynomial bound even without a known distinguished subset.

## Verification

* [Small independent comparison](../experiments/check_thirteen_units_against_all_small_charge_combinations.py) at `408253fd`. Enumerated all 54,525 placement-versus-median controls and 823,228 bounded coefficient lifts on 24 pairs of two-dimensional systems. The latter exhaust possible decisive counts up to centering a reference coefficient on each rigid group. Each other coefficient in that group differs by at most thirteen, and in a group of positive width a single bit can vary alone. All 48 decisions agreed. On twenty cases only the arbitrary-site mode succeeded. A seven-group case required both lists, with 19,825 left entries.
* [Numbered comparison](../experiments/check_the_mixed_count_against_all_centered_charge_rows.py) at `408253fd`. The opposite trial gave the interval 360 through 373 at rank two, 600 through 613 at rank six and 60 through 73 for the ten-site variant. All require residue fourteen in the recorded orientations. At rank two each sign passed all 2,921,602 base ternaries on the honest word. Both trials passed all 2,925,786 on the released control. The restricted-site signings used 2,456,448 clauses apiece. The rank-six comparison used 1,520 sites and indexed 8,482,594 base ternaries per sign. The experiments use signed template substitution, the proved interval maximum and indexed padding. They neither construct the huge regular matrices nor run their full Gram systems. All eight 1,130,296-row miniature calls went through the public entry. Both Python checks passed with NumPy and `python3 -Bu` from the unmodified commit.
* [ThirteenDemandUnits.lean](../lean/ThirteenDemandUnits.lean) at `aa4df021` checks `fourteen`, `thirteen`, `shrinkVariation`, `centerOffset`, `midpoint`, `minimum` and `marker` with Lean 4.19, `--trust=0 -DwarningAsError=true`. The seven axiom reports use at most `propext`, `Classical.choice` and `Quot.sound`. The median identity, elimination procedure and lift arguments remain mathematical.
