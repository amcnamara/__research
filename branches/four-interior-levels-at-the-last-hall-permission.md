# Four interior levels decide the last Hall permission on a fixed terminal family

The six corner levels and all eighteen reports together can lose the answer to a switch deletion. On the following terminal family, **four individual interior levels suffice, and omitting any one of them is fatal**. This is a statement about projecting the finite necessary conditions for the [two rooted blocks](fourteen-hall-runs-from-two-aligned-doubles-and-three-independent-permissions.md). A table passing those conditions can still fail on other inputs.

## Which terminal data are retained

Use the three price-four peaks 3777, 5777, 6777 in hexadecimal, with row-major permissions. For the row block let $a,b$ be the first two peaks. For the column block let $p,q,r$ be the three in order. Write $`s=a\cap b`$ and abbreviate a column intersection by juxtaposition. The eighteen points are

```math
\{a,b,s\}\times\{p,q,r,pq,pr,qr\}.
```

The first two rows and first three columns give six corners. At a switch value $z$ the local game floor is $8+z$. Call a point cheap at the floor and bounded through one above it. Use the following established necessary tests.

* Levels cannot increase on restriction and must fall for different reports. This includes turning the switch off. Each report names a legal local five-set with its block tag or the available singleton.
* A cheap local report must survive every restriction of its own mask at the same price. At fixed opposite input at most one of the peaks on an axis is cheap.
* At a common mask against two distinct opposite peaks, two bounded reports naming this mask cannot both require the same edge removable at unchanged price. Otherwise one restriction makes both opposite peaks cheap. In particular a common report in this block must survive all those restrictions. The unique such local five-sets for the first two peaks are 55 and 87 in decimal.

At $z=1$ fix the report everywhere to the singleton except at $(b,r)$, where it is the column word 103. Set that corner to 11 and the other five corners to 10. Each interior level is 9 or 10. Let $C$ be the set at 9. This gives a legal upper table in the stated tests exactly when $C$ is downward closed and obeys the at-most-one rule. The labels are unchanged as $C$ varies. These hypotheses describe a partial continuation with one exceptional corner, not the all-bounded impossible top in the earlier result.

## The exact test

A lower table at $z=0$ meeting all those conditions exists if and only if
```math
(s,r)\notin C\qquad\text{and}\qquad
\{(a,pq),(b,pr),(b,qr)\}\not\subseteq C .
```

To see necessity, all five singleton corners must become bounded and every member of $C$ must remain cheap, since losing the singleton forces a strict drop. At a noncheap intersection of two bounded corners their reports therefore agree.

1. If $(s,r)$ remains cheap, then $(s,p),(s,q)$ must be noncheap. Each of the first two columns has equal reports. At least one of $(a,pq),(b,pq)$ is noncheap too, so the four reports on those columns agree.
2. If $(a,pq),(b,pr),(b,qr)$ remain cheap, then $(b,pq),(a,pr),(a,qr)$ must be noncheap. This joins the two bounded corners in row $b$ and the three in row $a$. At least one of $(s,p),(s,q)$ is noncheap, again joining all four.

The common word can come from neither block. A row answer would have to survive every price-preserving restriction in each of rows $a,b$, requiring both 55 and 87. A column answer has the same conflict at $p,q$. The switch has disappeared. [Lean](../lean/OneHallSwitchAtFourIntersections.lean) checks the two equality patterns and the forced drop at a cheap singleton. Both declarations are axiom-free under Lean 4.19.0 at trust zero. The game hypotheses and the finite census are separate.

For sufficiency, [the checker](../experiments/check_the_hidden_meets_in_a_terminal_hall_switch.py) enumerates just the twelve interior height flags. It records one explicit switch-off table for each of the 14 inclusion-maximal passing ideals. It verifies signed labels, the two-point tests, all comparable pairs in each slice and every cross-slice comparison directly. Decreasing $C$ only raises upper bounds while keeping the same reports, so the same lower table still works. The checker applies each needed comparison to all 133 passing instances.

| Cheap vertical intersection | All three specified horizontal intersections cheap | Upper tables | With continuation |
| --- | --- | ---: | ---: |
| No | No | 133 | 133 |
| No | Yes | 3 | 0 |
| Yes | No | 35 | 0 |
| Yes | Yes | 1 | 0 |

For the first failure take just the downward closure of $(s,r)$. Removing its maximal point suffices to pass. For the second take the downward closure of the three indicated horizontal intersections. Removing any one of the three maximal points suffices. Each change moves one level from 9 to 10. Thus even retaining all the other levels and all the reports misses that distinction if that particular coordinate is dropped.

The lower tables voluntarily replace the column word 103, which remains legal at $(b,r)$ after deleting the switch. The checker also reruns the [two smaller blocks](a-nineteenth-hall-run-on-two-free-blocks-and-a-switch.md#a-voluntary-change-that-costs-the-extra-step) where the analogous choice is verified on all 512 inputs. It would be incorrect to assume that every differing report lost a required permission.

This retires the six-corner projection as an exact recurrence. It does not preclude one-sided lower bounds from a weaker projection. The four-level test uses absence of every singleton on the lower slice. With another singleton available, the four reports forced to agree could all choose it. Those continuations remain to be priced. There is no extrapolation to nineteen switches or to unrestricted circuits.
