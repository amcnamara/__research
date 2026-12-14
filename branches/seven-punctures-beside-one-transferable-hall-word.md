# Seven punctures beside one transferable Hall word

**All twenty binary triple projections still allow just one transferable assignment on 236.** This is sharp under the existing terminal levels. The same table survives every unguarded test in which the low profiles must project onto all pairs. A further deletion at mask 381 breaks the table.

## What stays fixed

Use the [two-layer permission model and comparison](how-many-hall-profiles-transfer-between-two-triples.md#the-precise-comparison). Six ordered side-three diagonal blocks and a final singleton lie between two cliques of size nineteen. A positive report names twenty vertices. Use the full physical word, with arbitrary negative replies and every positive name change charged. The only switch report is $S$.

Write $P=510$, $Q=509$, $D=508$ and $F=511$. The binary prefixes on the first five positions omit those starting with $PPPP$. The other thirty are paid except for $x=PPPQP$. Each paid terminal ends at $P$ with enabled and disabled levels $(27,26)$ or at $Q$ with levels $(27,27)$. At $x$ the two pairs are $(27,26)$ and $(26,26)$. Keep both orders of the puncture and switch deletions and the old payment conditions before the last puncture.

For each choice of three positions vary their symbols between $P,Q$, fixing all others at $D$. A high assignment has level at least 27 enabled or 26 disabled. Each layer needs at least two highs per triple. For positions 2, 3 and 6, a transferable assignment means that the paid terminal extensions have a common ordinary reply if each may use either of its two layers. Thus agreement of an extracted value alone would not establish success in this test.

## Necessary costs with one transferable assignment

By [the complement argument](how-many-hall-profiles-transfer-between-two-triples.md#why-the-complement-forces-one), any enabled high of 236 other than $PPP$ has a common ordinary reply on the paid enabled extensions. Consequently at least one assignment transfers. If only one transfers, $PPP$ is high and uses $S$. Of its eight binary extensions two were omitted and one is unpaid. **All five paid extensions must use $`S`$** on enabling, by the level-27 tie.

Fix a candidate ordinary twenty-set $U$. Each of the seven nontransferable assignments has a paid extension lacking $U$ from both layers. One terminal projects to only one assignment. Hence **at least seven of the 58 paid terminals omit $`U`$**. If we can choose any ordinary reply available across the layers at each paid terminal, the minimum sum of Hamming distances to $U$ is at least fourteen. Distinct twenty-sets differ by at least two bits. No transfer cost or edit charge is imposed on the unpaid entries in this comparison.

## Simultaneous attainment

Use the first-block local words 54 and 46. Each supplies four local vertices, then the ordered extension adds all sixteen forced outside vertices. Denote the resulting incidence words by $U,V$, respectively. They differ by two bits.

Index the six symbols in position order by 0 for $P$ and 1 for $Q$. On the disabled paid terminals use $V$ precisely on

```
110110 100000 011110 011111 010111 001111 000111
```

Use $U$ elsewhere on that paid layer. On enabling, change exactly the five paid terminals of 236 type $PPP$ to $S$. Keep the old unpaid entries at $x$. The seven displayed terminals project bijectively onto the assignments other than $PQP$. Each such assignment also has a paid $U$ above it, even when only the disabled layers are examined. No terminal exposes both $U$ and $V$ on its two layers. Hence $PQP$ alone transfers, with $U$. This attains the three lower bounds together.

For a partial prefix on $P,Q,D$ with a retained extension and last mask $F$, outside the restrictions of $x$ take level 28 and the sixth-block lift of 57 in both layers. At and below $x$ keep the [earlier replies](two-orders-of-a-switch-before-the-six-block-hall-projection.md#an-explicit-comparison-on-the-original-bits). These include the enabled switch at the all-double prefix and level 27.

For the three other last masks use the following completion. Write $R,L$ for sixth-block lifts of 46 and 54. Preserve the disabled binary-prefix terminals ending in $P$. On all other inputs, inspect the enabled binary terminal ancestors.

* If these have one common word different from $R$, use it at 27 on enabling and also on disabling at last $Q$. On disabling at last $P$ or $D$, keep that word at 26 if ordinary.
* In all remaining cases use $R$ at 26 when enabled or ending in $Q$, and $L$ at 25 otherwise.

The [source checker](../experiments/check_all_twenty_axes_at_the_hall_switch.py) reads all 1,920 named entries against the original cross permissions, including all partial prefixes with at least one retained extension. Every one of 82,215 comparable pairs including equality passes. Of 55,496 changed words, 28,466 are voluntary. Run with Python and assertions enabled. The search for a table tried color equalities on common terminal extensions. The verification reconstructs the witness directly without a solver.

## Why all unguarded tests pass

Every triple in **each** layer has two adjacent high assignments. There are nine enabled triples with exactly two highs, nine with three and two with four. At 236 the two enabled highs are $PPP,PQP$. At 156 they are $QPQ,QQQ$, addressing the earlier obstruction.

This adjacent pair matters. An earlier trial with enabled highs $PPP,QQQ$ alone at 236 passed the cardinality test. The other six assignments included every setting of every pair and each symbol three times, violating the [pair projection lemma](a-second-change-at-price-four-on-six-hall-blocks.md#a-bound-using-only-pairs-of-coordinates). When the highs are adjacent, fixing their two common bits suffices to ensure a high. Any larger family varying at least three positions that realizes every pair has such a profile. Indeed choose any varying triple, then fix the required two bits. The remaining positions restrict to $D$ without changing their price on the three-symbol domain. For a fixed last mask $F$ outside the varying positions the required threshold increases by one. There at most one assignment of any varying triple can lie below $x$, so the earlier full-mask rule also gives a high.

[HallHighEdge.lean](../lean/HallHighEdge.lean) checks the implication from a full pair projection and the distinct choice of missing terminals for the unfavorable profiles. In Lean 4.19 with trust zero, `hit` is axiom-free and `distinct` uses Classical.choice. The raw count and height tests are separate.

## First unsupported restriction

Hold position one at $Q$, delete cell 7 to obtain 381 and vary 234 with both other companions at $D$. The price stays four in position one. Above five assignments the enabled terminal ancestors agree but that word fails the deletion. Above the other three the level-27 ancestors already disagree. No enabled high among these eight is possible for this table. The [guarded loss criteria](a-sixth-shared-inversion-on-six-free-hall-blocks.md#finite-contradiction) therefore remain material. To apply them to the whole switched comparison requires varying the paid labels again.

This test preserves the gap of 33 to 34 runs on the full ordered host, with six shared NOT gates in either case. It says nothing about deciding the language with unrestricted circuits.
