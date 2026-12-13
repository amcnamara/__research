# The missing meets of two guarded Hall layers

**One set of actual enabled and disabled replies passes all 200 triple tests, including both earlier mixed predecessors. Two missing intersections make these very terminal replies impossible.** The obstruction remains after discarding every intermediate reply and every choice of which assignments were high. It gives an additional constraint on a possible 33-run policy. It leaves 33 versus 34 open.

## Which layer supplies a name

Use the [mixed-payment opening](one-sided-hall-switches-and-the-eighteen-guard-families.md#the-constraint-on-a-more-general-opening) on six ordered side-three blocks followed by a singleton. A positive answer names a twenty-clique on two shores of size nineteen. The singleton reply $S$ disappears on disabling its cross permission. Height counts runs on a descending positive chain. All word changes, even voluntary, require a drop. Nothing here constrains negative outputs.

Use $P=510,Q=509$ and their intersection $D=508$. Retain all sixty binary strings outside prefixes starting with $PPPP$. In a triple test vary three positions between $P,Q$ and use $D$ elsewhere. The 180 extra tests each replace one fixed $D$ by a [guard](one-sided-hall-switches-and-the-eighteen-guard-families.md#host-and-inherited-obstruction) at 506, 502 or 381. A true selector needs at least two high assignments per test per layer. A high in the enabled layer reaches level 27, in the disabled layer 26.

Give every paid terminal its actual enabled name $A$. If $A=S$, record its actual disabled name $B$ as well. Let $a$ have five initial doubles and the last block full. On an unpaid terminal use the earlier enabled name at $a$ as $A$, and, if this is $S$, take $B$ at the disabled $a$. These unpaid names are virtual and need no legality on the terminal.

For an enabled high, all extensions agree on $A$, which must be legal at the test if any extension is paid. For a **disabled** high, all extensions having $A=S$ agree on $B$. On a mixed profile these may include unpaid extensions even if no paid one uses $S$.

To see the latter claim, an actual paid switch at height at most 27 leaves at most 26 after deletion. This gives the disabled equality directly. On a mixed profile take the intersection $r$ of the earlier full-last inputs of a paid and an unpaid extension. Its enabled level is at most 27, and it lies above $a$ and the test. The full-block bonus gives at least 27 enabled and 26 disabled at $a$. When the earlier enabled name is $S$, the enabled $r$ must give $S$. The disabled $r$ thus has level at most 26. A disabled high below it must agree with the disabled $a$ via this common ancestor. This holds even if the **enabled** test was low. A wholly unpaid profile gives no such forced name at the test.

## Actual simultaneous control

Keep the original single unpaid prefix $x=PPPQP$. Before the final puncture put the sixth-block lift of 57 at level 28 in both layers outside the restrictions of $x$. At $x$ and below it preserve [the earlier switch entries](two-orders-of-a-switch-before-the-six-block-hall-projection.md#an-explicit-comparison-on-the-original-bits). In particular the proper restrictions including $a$ have $S$ at 27 enabled and sixth-block 46 at 26 disabled. We allow the final levels at $Q$ to change, as the [fixed-level obstruction](one-sided-hall-switches-and-the-eighteen-guard-families.md) requires.

Take the retained terminals in lexicographic order with $P$ first. The letters A, B and C denote the lifts of first-block 46, first-block 54 and sixth-block 46. Use those names in both layers at 27. For D, E and F respectively, give the corresponding ordinary name after disabling at 26, and $S$ at 27 when enabled.

```
FFAFAADBBFCFDFDFFFAFFFDFFFFFCFDFFFDECADDDCDDAFDFFFDFFFDFFFFF
```

Both terminals extending $x$ are F. Thus even those physical endpoints agree with the virtual values here. This table came from testing equalities on the two sets of terminal replies. The [verifier](../experiments/check_the_two_hall_layers_above_their_first_forced_meets.py) reconstructs every intermediate name without a solver.

For each of the 1,600 test assignments, enable a high exactly when the enabled ancestors all give one legal reply, or there are none. Disable a high analogously using just the disabled replies of switched ancestors. If the relevant set is empty choose a legal first-block lift of 54 or 46. A disabled failure gives that fallback at level 25. An enabled failure gives the actual disabled answer at 26. These are proposed levels in a finite ordered set.

The table below counts high assignments out of eight. With a fresh disabled witness chosen separately for each test, all eight would meet the disabled check in each row, because a legal fallback exists. The actual common replies give smaller sets.

| Varying positions | Guard | Enabled | Disabled | High in both |
|---|---|---:|---:|---:|
| 236 | none | 4 | 3 | 2 |
| 145 | none | 2 | 3 | 0 |
| 236 | 381 in position 1 | 4 | 4 | 2 |
| 234 | 381 in position 1 | 4 | 3 | 1 |

The 3,800 entries include the earlier partial prefixes and both switch layers. All 71,211 ordered comparisons pass, with 52,568 changes including 10,152 voluntary changes. Every one of the 400 high sets contains two profiles that are not antipodal. Run the Python checker with assertions enabled.

## Earlier disagreement plus a disabled high

Forget the assigned intermediate levels and names. Retain the displayed terminal names and their enabled cap of 27. At any unguarded assignment with two different enabled terminal ancestors the enabled height is at most 26. If this assignment is a disabled high, both layers must therefore have height 26 and the same name. A switched ancestor fixes that name to its disabled reply.

For three triples, exactly two assignments per triple permit disabled highs. The other six have conflicting disabled replies among switched ancestors. Both surviving assignments are compulsory. Five force the enabled name by the preceding paragraph.

| Triple | Assignment | Forced enabled name |
|---|---|---|
| 123 | $PPP$ | sixth 46 |
| 123 | $QPQ$ | first 46 |
| 134 | $PPQ$ | sixth 46 |
| 134 | $PQQ$ | sixth 46 |
| 346 | $PPP$ | first 46 |
| 346 | $PPQ$ | unforced by this argument |

Intersect 134 at $PPQ$ with 346 at $PPP$. Their distinct level-26 answers force the enabled intersection $DDPDDD$ to the floor of 25. Intersect 134 at $PQQ$ with 123 at $QPQ$ to obtain the same conclusion at $DDQDDD$. The [aligned-pair bound](overlapping-cubes-force-the-seventeenth-run-on-three-free-hall-blocks.md#the-positive-permission-problem) forbids simultaneous floor levels at those opposite punctures. The singleton is a valid fixed companion here, since it has just one loss to zero.

In general, fix any position. Among unguarded profiles forced in both layers at 26, there must be one symbol for which **all** such profiles specifying that symbol have the same ordinary name, if any. Otherwise two different replies at each symbol force opposite floor intersections by restricting all other masks to $D$. This extra constraint relates disabled highs in different triples. It need not use one common name across distinct positions.

[ForcedHallLayerMeet.lean](../lean/ForcedHallLayerMeet.lean) verifies the mixed disabled transfer, forced name and common-restriction inequalities at trust zero in Lean 4.19. The four declarations use propext, Classical.choice and Quot.sound. The profile census, price floors and aligned-pair premise remain separate. The new constraint has been applied here to this one terminal table. It is not a general lower bound for arbitrary terminal choices or earlier openings.
