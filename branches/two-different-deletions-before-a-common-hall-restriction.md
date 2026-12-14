# Two different deletions before a common Hall restriction

**Exactly $14+3m+t$ runs suffice and are necessary** for two rooted blocks, $m$ freely variable two-by-two blocks and $t$ independent single cells. The minimum number of shared NOTs for naming a Hall clique is $`\lceil\log_2(14+3m+t)\rceil`$. With just one two-by-two block the fifth NOT is compulsory at side ten. The [three independent cells](fourteen-hall-runs-from-two-aligned-doubles-and-three-independent-permissions.md) reach that threshold at side eleven.

## Permissions and reports

Each shore is a clique on $n=8+2m+t$ vertices. Cross permissions are present below the block diagonal and absent above it. In the two initial blocks, permissions range independently over all submasks of the root $D$, the hexadecimal four-by-four mask `ff77` with fixed holes at the first two entries of column 3. Bits run from the least significant bit in row-major order, with indices starting at zero. Every other diagonal bit is independent. A positive input requires a clique of $n+1$ named vertices. Negative outputs may be arbitrary for the lower bound. The circuit clears them to zero.

Use the [ordered extraction](hall-witness-switches-on-ordered-triangular-block-hosts.md). The first row block used and the last column block used must coincide. A gap would violate a permission in one direction or allow at most $n$ vertices in the other. In that block of side $h$ keep the tag and at least $h+1$ local names. Any legal local word can be trimmed in fixed order and extended by all earlier columns and later rows. A projected change forces a genuine name change. No rule fixes which block to use, even after abandoning one.

A run is an interval of identical reports in a descending positive chain. Let $L$ be the largest number of runs from the input. It cannot increase on restriction and decreases strictly for any change, even when the former name is still legal. For a mask $x$, its game price $p(x)$ is zero for an empty menu. Otherwise minimize over its legal words one plus the maximum price obtained by dropping one required permission. The [game calculation](a-fixed-row-before-the-hall-switch.md#prices-before-returning-to-the-roots) gives monotonicity and the sum of component prices as a floor on $L$. This uses an adversary choosing deletions after seeing the report. Choosing one report simultaneously at every input can cost more.

## A loss that extends to earlier inputs

Write $`a\le x`$ for a restriction, allowing more than one deletion. For every legal word $w$ at $x$ require a choice $`a\le x`$ losing $w$ with $p(a)+1=p(x)$. Require in addition

```math
\forall y\ge x\text{ with } p(y)\le p(x)+1,\quad
\exists b\le y:\quad a\le b,\quad p(b)+1=p(y),\quad w\text{ illegal at }b .
```

The same $a$ works for all earlier inputs. Each $b$ can depend on $y$. Singletons satisfy the requirement. For two-by-two masks with a report, price is the number of permissions minus one. The positive masks are the full square, the four three-cell masks, and the four aligned pairs.

* At the full square drop any required cell. This also works for a report using all four names.
* At three cells any report needs two adjacent cells. Delete its outer cell, keeping the other aligned pair. In the full square the same deletion costs one.
* At an aligned pair set $a=0$. From any three-cell predecessor delete a required outer cell there. Every resulting pair contains the empty mask.

The rule is closed under ordered products. Tag $w$ by its active factor. Apply the rule only in that factor, leaving every other coordinate at its respective current or earlier value. Each local price gap is at most the total gap by monotonicity. A local gap of zero is possible even with a positive total gap. This explains the weak inequality on $p(y)$.

## Why the rule suffices

Use the [fixed-row projection](a-fixed-row-before-the-hall-switch.md#the-restriction-on-actual-names). Hold 0700 present and 8000 absent in a rooted block. This gives a freely variable three-by-three game on the other rows and old columns, plus one independent permission 0800. Selecting column 3 forces word 244. Otherwise deleting row 2 from the report if present gives a legal three-by-three word. This projection only applies with the three fixed contacts held present.

The peaks are the three masks missing one last-row cell from the three-by-three block. They have price four, retain four at pairwise intersections, and have distinct unique reports common to all their price-preserving restrictions. These are 27, 43, 51 in the small coordinates. Two different peaks cannot both attain their floor at the same other inputs. Equality through their intersection forces a common report, and their distinct favorites exclude a peak report. Dropping a maximizing required cell in the reported companion preserves both equalities and leads to a contradiction at companion price zero. This last argument works for arbitrary additional blocks. It also gives the extra unit for one $D$ against arbitrary companions, as in the fixed-row proof. At price six it would have to use its sole common word 124 or descend on the companions. All three lifted peaks with the new permission enabled lose 124 and would be cheap.

Consider two rows of peaks in one factor against all three columns of peaks in another. Let $x$ be all remaining blocks, including any independent permissions from the projection. At each corner and each horizontal or vertical intersection the floor is $B(x)=8+p(x)$. Call equality cheap and a level above it high. A corner is covered at $x$ if either

1. its own level is at most $B(x)+1$, or
2. there exists $`y\ge x`$ with $p(y)=p(x)+1$ where all three incident intersections are cheap.

In the second case their reports coincide. Every horizontal intersection meets the vertical one at the same floor. A high incident intersection at $x$ must read the corner's direct report or the common earlier report, by equality of levels.

Suppose all corners are covered. The [two-row argument](every-independent-permission-after-two-rooted-hall-blocks.md#the-common-deletion) uses no choice of deletion up to this point. At least two vertical intersections are high, and each column pair has a high horizontal intersection. Thus all high intersections connect through those two columns and give one report. A common row report at two covered corners of the same row must be that row's favorite. An earlier certificate forces this through its cheap horizontal intersection. With two direct bounds, a price-preserving restriction losing the report would make both column peaks cheap. The same reasoning holds for columns. The two high verticals give two different rows and columns, ruling out either local tag. The common report is some legal companion word $w$.

Choose $a$ as in the rule. Every corner stays covered.

* When all incident intersections were cheap, the old setting $x$ itself certifies the corner at $a$.
* A direct corner touching a high intersection loses $w$, hence stays directly bounded.
* For a corner certified from $y$ and touching a high intersection, all three intersections at $y$ used $w$. Pass to its own $b$ given by the rule. Their levels fall, their floors fall by one, and they stay cheap. Since $`a\le b`$ and $p(b)=p(a)+1$, this gives the needed earlier certificate.

Iteration to zero contradicts the forced companion report. Hence some corner costs at least $10+p(x)$.

For completeness, first oppose $D$ to all three peaks. A cap of $11+p(x)$ makes all three levels equal to that value by the single-double bound. The same floor at their pairwise intersections and all same-price peak restrictions forces one report, which cannot belong to the peaks. If from $x$, descend by one, preserving the contrary cap. A report from $D$ must be 124, since losing it at a price-six restriction would make all three peaks cheap. Restrict $D$ to its three lifted peaks with 0800 enabled. All corners now cost at most $10+p(x)$, contradicting the grid bound with the extra singleton. Thus one of the three levels is at least $12+p(x)$.

Finally a cap of $13+p(x)$ on two doubles again lets us descend if the answer belongs to $x$. Otherwise it persists on every price-six restriction of its double because the opposite double retains the extra unit. The report 124 then disappears on all three lifted peaks, giving the impossible cap $12+p(x)$ against the remaining double and one more singleton. This proves the lower bound at every companion input, including $p(x)=3m+t$ at the full setting.

## The two incompatible deletions really occur in the small comparison

The [earlier warning](a-fixed-row-before-the-hall-switch.md) uses companion mask 3 and report 13, which needs both permissions of row zero. At predecessor 7 the only price-one loss leaves 5. At predecessor 11 it leaves 10. No single edge works at both. The move from 3 to 0 loses report 13 and ends below both 5 and 10. Here the companion masks and report numbers are decimal.

The [checker](../experiments/check_different_companion_deletions_on_two_rooted_hall_blocks.py) realizes these as two simultaneous certificates on the eighteen-point intersection grid. Its four slices pass 540 ordered comparisons including equality. The first and last corners are $e=(3777,3777)$ and $f=(5777,6777)$ in hexadecimal. Let $R$ and $S$ be the downward closures of their respective three incident intersections. Each has five points. Entries give level and companion report, except A55 which is a local report from the first root in four-side coordinates. Use the first applicable entry in a row.

| Companion | Exceptions | Otherwise |
|---:|---|---|
| 15 | $e$ gets 12, A55. $R$ gets 11, 7. | 12, 14 |
| 7 | $e$ gets 12, A55. $S$ gets 10, 13. $f$ gets 11, 13. | 11, 7 |
| 11 | $R$ gets 10, 13. | 11, 13 |
| 3 | $e,f$ get 11, 13. | 10, 13 |

The high reports along $`15\to7\to3`$ are 14, 7 and 13. At 7 the corner $e$ uses its certificate at 15. While going to 3, restrict that certificate to 11. At 3 the only earlier certificate shown for $e$ comes from 11 and that for $f$ from 7. All six corners are covered. The replacement at $e$ from 7 to 3 is voluntary, with both raw eleven-sets ff7 and ffd00 still legal. This is a partial table. Its continuation is ruled out by the descent, which needs both earlier choices and the common restriction to zero. All 17 legal local reports, including the surplus case, passed 33 earlier-setting tests.

## Actual inversion and word costs

Use the [seven-run local circuits](fourteen-hall-runs-from-two-aligned-doubles-and-three-independent-permissions.md#upper-and-original-signed-words), then any fixed choice on each positive two-by-two input and each available singleton. Choose the first live block. Proper restrictions of a positive two-by-two mask have strictly lower price. Thus each local table costs at most its assigned run count. The positive thresholds of the local levels can be sorted. Decode their total using the earlier shared binary decoder with rank zero merged into one, undo the sort and gate both output polarities by the live bit. This is a polynomial-size circuit for a growing number of blocks. Conversely $q$ NOTs allow at most $2^q$ intervals of monotonicity on a chain. Named cliques have fixed weight, so the report is constant in each such interval.

The side-ten program has 32 independent input bits, 7,633 entries before adding opposite rails and 8,533 after, with five NOTs. It passed 33,329 input checks, including the two isolated 14-bit tables, all 16 isolated companion masks and a 33-point chain attaining 17 positive runs. The last change with both roots empty goes from companion 7 to 3. Both 2,330,613-bit completions pass all 5,981,976 original clauses on the 22-vertex host with two isolates. The old word fails just clause 5,981,424 after cross pair $(9,18)$ disappears. The inversion bound concerns the named output. The subsequent SAT completion was priced by full clause scoring.

[DescendingHallCompanions.lean](../lean/DescendingHallCompanions.lean) checks the product, the finite two-by-two rule and the singleton rule. Theorems `descend`, `impossible` and `peak` verify the induction with the geometric forcing and report comparisons explicit in `GridLaws`. The finite price table and the interpretation of those hypotheses are established above and in the checker. Using Lean 4.19.0 with `--trust=0 -DwarningAsError=true`, `product` reports propext and Quot.sound, `one` reports propext, and `two` and the three induction results report propext, Classical.choice and Quot.sound. This result makes no lower-bound claim for unrestricted matching algorithms.
