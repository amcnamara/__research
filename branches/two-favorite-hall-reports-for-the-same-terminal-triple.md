# Two favorite Hall reports for the same terminal triple

The transfer in [the six-block lower bound](a-sixth-shared-inversion-on-six-free-hall-blocks.md) uses the level at a common **earlier** restriction. Both inequalities needed there hold on the ordered positive input. When all extensions are unpaid the substituted report can be illegal, even on a level-26 test. A single paid extension suffices for legality. The difference occurs with both real favorites and nested nonmaximal exceptional families.

For the particular forty-eight paid terminals at 2c1fda33, **two tests of the same triple** already force opposite reports without specifying any of the intermediate answers. The general refutation for all payments and all selectors remains the parent's separate finite certificate.

## Order and menus

Number row and column vertices from zero, with column bits shifted by 18. Above the six diagonal three-by-three blocks the cross matrix is zero, below them it is one. A nineteen-set must meet both shores. Its earliest row block cannot precede its latest column block. Strictly separating them gives at most eighteen vertices in total, so both indices equal one decisive tag. This leaves fifteen possible vertices outside the tag. At least four come from its six vertices.

In the tag, first take rows in order and then columns in order. Extract the first four and record the tag. Each answer with $i$ vertices inside the tag has $`\binom{15}{19-i}`$ choices outside, since all outside cross permissions are fixed ones. On the full input this gives

```math
6\left(15+6\cdot15+105\right)=1260
```

legal reports with 90 extractions. In general equal extracted answers do not imply equal original reports. A four-set containing local bit five, however, is the extraction of just one nineteen-set. The fifth or sixth selected vertex cannot come after bit five. The selected four then force all fifteen outside. This applies to first-tag local words 46 and 54, whose actual masks are 1572862 and 1835006, and to last-tag 57.

Use symbols 1 and 2 for punctures 510 and 509. Write $D=508$ for the common double and $F=511$ for full. The [independent raw checker](../experiments/check_two_levels_before_the_last_hall_puncture.py) computes local prices in increasing mask order. Choose an available four-set minimizing one plus the largest price after deleting one required edge. An empty menu has price zero. Every restriction losing a report lies below such a deletion, and the checker verifies monotonicity at all single deletions. Prices are five at $F$ and four at both punctures, $D$, 506, 502 and 381. The unique local choices surviving every price-four restriction of symbols 1 and 2 are respectively 54 and 46. Mask 502 loses 46 and mask 381 loses 54.

## Which levels are equal

Use the [earlier prefix coverage](which-prefix-families-avoid-the-sixth-hall-loss.md). The level $L$ counts constant runs of the extracted report on descending positive chains including the first run. For $`b\le c`$ write $w$ for that report. The inequality

```math
L(b)+[w(b)\ne w(c)]\le L(c)
```

holds by prepending $c$. It makes no charges for changes invisible to the extraction.

Under the proposed cap 32 there are thirty retained prefixes outside 1111 followed by either symbol. Let $A(x)$ be the prefix input with the sixth block full. Its level is at most 27. A paid prefix has level at most 26 or reports the prior last-block choice $H$ lost on either terminal puncture. Thus a paid terminal has level at most 26. Each of the ten pairs of coordinates has a setting whose retained extensions are all paid.

Let $a=(D,D,D,D,D,F)$ with level at least 26 by the full-block bound, and $W=w(a)$. Suppose a test $t$ of level at least 26 lies below two terminals with distinct payment statuses, one on prefix $x$ unpaid and the other on $y$ paid. Their prefix intersection $`r=A(x)\cap A(y)`$ contains both $a$ and $t$. The unpaid prefix at 27 reports something other than $H$. If $A(y)$ is at 27 it must report $H$, so $r$ cannot be at 27. If $A(y)$ costs at most 26, so does $r$ directly. Thus

```math
26\le L(a),L(t)\le L(r)\le26.
```

Both lower settings read $w(r)$, even if incomparable. The paid terminal also has level 26 and reads $W$ by comparison to $t$. This argument uses no equality on a strict drop. On a test containing only paid extensions their reports agree with $w(t)$, which can differ from $W$. On a test containing only unpaid extensions one writes $W$ everywhere for the label test, with no inference about $w(t)$. The loss guards in the original checker implement precisely that distinction. No maximality of the unpaid family is used.

## A change with one paid extension

Use the following two settings with the fifth block variable and the sixth fixed at symbol 1 at the test. Write $x,y$ for the two prefixes, in order of their fifth symbol. The test has the first mask shown, the next three unchanged, fifth $D$ and last symbol 1. Its only terminal extensions have prefixes $x,y$.

| First four | Test mask | Common choice $U$ | Opposite $W$ |
|---|---:|---:|---:|
| 1112 | 502 | 54 | 46 |
| 2112 | 381 | 46 | 54 |

Initially only $x,y$ are unpaid. Set both prefixes and $r$ to 27 with first-tag $U$. Every other retained prefix takes last-tag 57 at 27. Set the two displayed terminals and the test to 26 with $U$. Set $a$ to 26 with the opposite $W$. These are legal original answers. On the 75 directed comparable pairs including reflexive ones, the level inequalities hold with 31 voluntary changes. In particular $U$ remains legal at $a$ and the change there is permitted. Conversely $W$ is illegal at the test.

Now pay $y$ by taking last-tag 57 at 27, leaving just $x$ unpaid. Both exceptional sets satisfy the ten pair conditions, and both can be enlarged while retaining those conditions. Of all original answers at $r$ and both levels 26 and 27, just $(26,U)$ remains compatible with the prefixes and test. It forces the same actual answer at $a$. Alternatively pay $y$ by giving it level 26 and choice $U$. The same levels and common choice work. These are partial comparison controls, with no claim that the assigned levels arise from a selector on the entire host.

## Two tests suffice for the fixed relaxation

Take the forty-eight paid terminal words in [the prior control](a-sixth-shared-inversion-on-six-free-hall-blocks.md#why-the-earlier-intersection-matters). For each assignment on positions 2, 3 and 6, numbered from one, check which terminals contain the test graph by comparing all cross permissions. Require the paid answers above it to agree and to be legal there. Leave all other answers unspecified.

| Other positions | Assignments surviving | Common paid answer | Unpaid extensions in order |
|---|---|---:|---|
| All $D$ | 111, 121 | 46 | 2, 3 |
| First 502, others $D$ | 112, 122, 212 | 54 | 1, 3, 1 |

Every survivor has both payment statuses. Each row needs a high assignment by the [projection bound](a-second-change-at-price-four-on-six-hall-blocks.md), which actually supplies at least two. The first row thus requires $W=46$ and the second $W=54$ at the very same $a$. This contradiction uses only the fixed paid terminal choices.

Across all twenty triples, using all doubles and the nine one-position tests per triple, all 200 menus separately permit at least two assignments if the earlier common report is forgotten. Reinstating it leaves 158 menus allowing any $W$, 36 requiring 46, four requiring 54 and two allowing only those two. These counts refer to compatibility with the tested names and loss guards. Other constraints could remove additional assignments.

## Verification scope

Run `python3 -Bu experiments/check_two_levels_before_the_last_hall_puncture.py`. A clean eb54954e archive passed. [VirtualHallAnswer](../lean/VirtualHallAnswer.lean) at 824dfccb also rebuilt under Lean 4.19.0 with `--trust=0 -DwarningAsError=true`. Its four declarations use only `propext`, `Quot.sound` and, in three, `Classical.choice`. The comparisons and level premises above supply the inputs to those abstract lemmas. Granting the parent's separate finite refutation and upper construction, this sustains 33 runs and six shared inversions on this ordered host with unrestricted replies on negative inputs. The local two-test witness does not replace that refutation.
