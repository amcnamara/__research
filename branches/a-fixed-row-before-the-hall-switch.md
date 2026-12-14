# A fixed row before the Hall switch

The [repaired induction](every-independent-permission-after-two-rooted-hall-blocks.md) gives the correct result on the original overfull menus. Each of two ordered blocks ranges below `ff77`. With $t$ further independent permissions the exact worst positive run count is $14+t$. A second proof uses **a whole three-by-three block plus a genuine independent switch**. One fixes three permissions while taking the restriction. This proof also gives the extra unit at a single aligned double against arbitrary companions without the earlier staged certificate.

The two values at $t=0,1$ supply the outstanding premise of the [independent unpinned check](which-hall-names-must-survive-the-extra-switch.md). Together with the [top reduction](a-nineteenth-hall-run-on-two-free-blocks-and-a-switch.md), they give 19 runs with five shared inversions for two *free* blocks followed by one switch. Additional switches after two free blocks are a separate question.

## The restriction on actual names

A block of side $m$ permits the union of a row set and column set of total size at least $m+1$ if every selected cross pair is present. Take several blocks in order. All pairs below the diagonal are allowed and all above it forbidden. The shores are cliques of size $n$ equal to the sum of the sides. A positive report names an $(n+1)$-clique. Its first used row block and last used column block coincide. Otherwise it requires a forbidden cross edge or uses at most $n$ names. At most $n-m$ names lie outside the common block. Retain the block tag and **all** its selected local names, including any surplus. Conversely trim a local report to $m+1$ in public order and add earlier columns and later rows.

Now insert a new row in a side-$`m`$ block and join it to every old column. Add a new column, with no old neighbors. Its remaining contact, with the new row, has bit $z$. Keep all $m$ added old-column contacts present. The old $m^2$ bits remain free.

* If a local report selects the new column, it cannot use an old row. To reach $m+2$ it must use the new row and every column. This one report is possible exactly at $z=1$.
* Every other report leaves a legal old report after discarding the new row if it occurs. In reverse, append the new row to an old report.

Both maps are fixed on the names, independently of the permissions. A change under projection requires a real change. Thus this restricted block has the run problem of an old block and an independent singleton, in either direction. This also holds inside any ordered product. The argument makes no assertion about arbitrary deletions of the fixed contacts. For the application the old rows are $0,1,3$, the new row is 2 and the new column is 3. In row-major masks with bit zero first the fixed contacts are `0700`, the optional contact `0800` and the sole new word is 244, in decimal with rows before columns.

Without the restriction the original whole-cone assertion fails. The lone mask `0800` is negative. At `3377` the extra bit gives no gain. Even a full inserted row is insufficient if the inserted column has another contact. At `f777` enabling `0800` adds 244 but leaves price six.

## Prices before returning to the roots

Use $L$ for the maximal constant run count descending through positive inputs from the given point. It cannot increase under restriction and decreases strictly whenever the reported names change, even voluntarily. We may keep this same $L$ when passing to any projected game below. For a single block write $p$ for zero on negative masks and otherwise the minimum over legal reports of one plus the largest price after deleting a required permission. Allowing surplus names gives the same minimum by trimming. The sum of the prices is always a lower bound on $L$. Delete a maximizing required edge from the chosen block and use induction, including the case of a last positive report. In a restricted product use just the components of that product and their ordinary prices.

Here are all finite local facts needed. The [independent checker](../experiments/check_hall_reports_with_a_universal_row_and_one_switch.py) starts with the masks allowing a report. To retain threshold $j+1$, require that for **each** allowed report a required single deletion retains threshold $j$. This counts every surplus word. For a mask, intersect the menus at all of its same-price submasks to obtain its common choices.

| Block | Price | Common choices |
|---|---:|---|
| Side three, one hole in last row, in columns 2, 1, 0 respectively | 4 | 27, 43, 51 respectively, a singleton in each case |
| Pairwise intersection of distinct such masks | 4 | Every report at that intersection |
| Side four, `ff77` denoted $D$ | 6 | 124 |

Call the three punctured masks peaks. Their lifts with the switch off are `3777`, `5777` and `6777`. With it on they are `3f77`, `5f77` and `6f77`. All three latter masks are restrictions of $D$ and lose 124. The favorite 124 requires all first three contacts in row 3. Intersection of **all three** peaks has price only three. The proof uses intersections of pairs, with one such intersection allowed in each axis.

**One cheap peak.** Hold fixed an arbitrary product of companion masks of total price $K$. Call a peak cheap at $L=4+K$. Two different cheap peaks would agree through their intersection by the floor. The agreement persists to every same-price restriction of each peak. Their disjoint common choices force a companion report. Delete a required permission maximizing the residual companion price. Both levels drop, and the new price is at least $K-1$, so it equals $K-1$ and both stay cheap. Descend to zero, an impossibility.

**One double.** Against the same arbitrary kind of companion, $`L(D)\ge 7+K`$. At equality with the lower floor $6+K$ a companion answer gives the same descent. An answer in $D$ has to persist on all its price-six restrictions, hence is 124. Restrict $D$ to each lifted peak with the new contact on. Each level is now at most $5+K$. In the smaller game the peaks have price four, and their common companion includes the enabled singleton. All three would therefore be cheap. This proves the single-double assertion with only two peak choices needed.

## Direct and earlier reports

Use two peaks as rows and all three as columns, with a set $S$ of enabled independent singleton contacts. The floor is $`B=8+|S|`$ at all six corners and their incident meets. A meet intersects two row peaks at a fixed column or two column peaks at a fixed row. Call a meet high above $B$, cheap otherwise. Each corner has three incident meets. Two certificates can supply a report at a corner.

1. The corner itself has level at most $B+1$. Use its projected report.
2. For **that corner** at one previous setting $`S\cup\{j\}`$ with $`j\notin S`$, all its incident meets are cheap. Use their common projected report. The vertical meet intersects each horizontal one at a point still of full floor, forcing agreement.

At any incident high meet the certificate determines its answer, by equal levels. For the second certificate compare the previous meet to this same meet now. Their levels must both be $B+1$. This remains true if different corners choose different previous settings.

For equal row answers at two corners in one row, the answer must be that row's favorite. For two direct certificates an equal-price row restriction destroying the word would make two opposite peaks cheap with that same restricted companion. For a previous certificate, the cheap horizontal meet there already retains the whole row peak, hence every same-price restriction of that row must keep its word. The column argument uses the vertical meet. This verifies the source laws even for a mixture of the two certificates and for an arbitrary number of switches.

If every corner has a certificate, at least two verticals are high and at least one horizontal is high for each column pair, by the one-cheap result. The high edges form a connected graph on at least five corners. The two high verticals join through a horizontal and every horizontal touches one of them. A third high vertical also attaches. Hence one common answer occurs on every high edge. It cannot be a row or column answer, since two rows and two columns each see two corners and have different favorites. It must be an active switch $x$.

Deleting $x$ preserves coverage. Any untouched corner uses the setting just left as its previous certificate. A touched direct corner loses its answer and stays within the direct bound. At a touched previous certificate the three cheap meets there all used $x$. Deleting it there loses that word and exactly one unit of floor, so each stays cheap. The contact $j$ of that certificate differs from $x$. Their deletions commute, giving the required new previous setting. Induction down to the empty set is impossible. In particular some corner costs at least $`10+|S|`$. This supplies the local hypotheses of [the two-row Lean proof](../lean/TwoHallRowsThroughArbitrarySwitches.lean). Its purely formal horizontal indices with identical endpoints can use the corner level and report. They are incident to no corner under its definition of `touch`.

## Two returns to the actual masks

First consider $D$ opposite all three small peaks with $k$ switches. Some level is at least $12+k$. Otherwise all three levels equal $11+k$ by the one-double result. The same lower bound holds at their pairwise meets and at every same-price restriction on the peak side. Thus their common answer cannot be local to the peaks. An independent switch reduces the contrary hypothesis to $k-1$ by deleting it. A common answer from $D$ must be 124. Otherwise losing it at a same-price restriction of $D$ makes all three peaks cheap. Now restrict $D$ to a lifted peak with its contact on. The new levels are at most $10+k$ across the whole grid, whereas two rows against three columns with $k+1$ switches need at least $11+k$ somewhere.

Finally suppose $`L(D,D)\le13+t`$ with $t$ enabled switches. A singleton response again gives the smaller case. A response from either double persists across every price-six restriction of that block since the opposite double keeps the extra unit. This forces 124. The three lifted peaks with the contact enabled would then all have level at most $12+t$ against the other double. This contradicts the preceding paragraph at $k=t+1$. The two applications may put the peak side in either order. Swapping the local tags in the abstract game preserves all its possibilities.

The [seven-run selectors and sorted thresholds](fourteen-hall-runs-from-two-aligned-doubles-and-three-independent-permissions.md#upper-and-original-signed-words) give the matching upper and the exact shared inversion price $`\lceil\log_2(14+t)\rceil`$. This prices named Hall witnesses with arbitrary negative behavior. The signed completion and unrestricted matching decision are separate operations.

## Limits and signed checks

In a two-by-two companion, take the present mask 3 and the report 13 (row zero with both columns). Previous masks 7 and 11 both admit this report. Their prices are two, against one now. The moves dropping that price by exactly one are respectively just mask bits 2 and 1. Either bit gives the required drop now. No choice preserves **both** distinct previous costs. Thus one cannot simply replace the commuting singleton operations in the two-row proof by independently maximizing arbitrary companion deletions. This is a failure of that inference, with no counterexample to a global selector bound asserted.

The checker used 10,884 local report pairs under $D$. On the 512 small masks and both settings it checked 2,052 lifts including 100 overfull words. At all 4,096 masks below `7777`, only the 512 with `0700` held gain a unit. Of the 144 ordered intersections on the twelve peak and meet settings, those requiring all three holes have the smaller price as expected.

For zero, one and two external contacts it enumerated every whole $(n+1)$-set against the original permissions on 169, 338 and 676 settings respectively. It compared 6,500, 14,729 and 33,020 legal full reports, including 2,860, 7,280 and 17,784 with local surplus. On the single external switch setting `(3f77,5f77,1)`, changing `7f7` to `bf70` while deleting the first `0800` is voluntary. Both hexadecimal ten-sets are legal before and after. A selector may make that choice, but then pays for it. All 108 candidate high incidence patterns had five or six connected corners. Factoring these patterns against independently assigned direct or previous origins at each corner checked 2,797,632 transitions with four switches. This counts tests of the maintenance rule, without asserting every pattern extends to a global assignment.

Run `python3 -B experiments/check_hall_reports_with_a_universal_row_and_one_switch.py`. The checks need no SAT solver. For [the Lean file](../lean/HallCliqueWithOneFixedRow.lean), compile in `lean/` with the following commands on Lean 4.19.0.

```sh
export LEAN_PATH="$(mktemp -d)"
for m in HallPunctureCompanionDescent TwoHallRowsThroughArbitrarySwitches HallCliqueWithOneFixedRow
do
  lean --trust=0 -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "$m.lean" || exit
done
```

The overfull projection and both extensions (`project`, `extend`, `switch`) use `propext` and `Quot.sound`. The common descent (`descend`) reuses [the earlier simultaneous companion argument](../lean/HallPunctureCompanionDescent.lean). Its hypotheses include the forced common choice at the proposed cap, its loss and the child obstruction. The lifted grid price (`liftedExpense`) uses the supplied local laws and floor identity. These last two results additionally use `Classical.choice`. The finite table, numbered interpretation and derivation of the local laws above are mathematical and executable checks outside these declarations.
