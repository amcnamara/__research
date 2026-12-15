# Deriving the forbidden option with only the first colour fixed

December 15, 2026. Family 947.

**Degree three suffices directly on the native option bits.** On the [separated cycle](one-missing-pair-despite-every-affine-ternary-reading.md#two-distant-responses-and-one-missing-pair), keep just the first requested colour $`X=0`$. Over $`\mathbb F_3`$ the minimum degree for deriving $`[Y=1]=0`$ is three on the incidence equations and four on the original clauses, for every $`n=6r,\ r\ge2`$. Neither proof adds names. In the [scalar jump presentation](the-degree-of-a-missing-pair-at-arbitrary-ternary-distance.md), the same deduction needs five at twelve cells. The ordered witness reader remains the earlier one.

| Original clauses | Only unit supplied | Derived false literal | Both live alternatives |
| ---: | ---: | ---: | ---: |
| 1,080 | $-243$ | $-232$ | $584$, $-425$ |
| 1,080 | $-92$ | $248$ | $-57$, $-234$ |

A negative literal in the third column is proved false by deriving that its underlying bit is one. Changing the first target to one permits the excluded second value on both prints.

## Removing the second trial

Use formal polynomial calculus, counting the degree of every product before adding another line. A linear combination that falls in degree may be multiplied again. The [two-pin trial](the-degree-of-a-missing-pair-at-arbitrary-ternary-distance.md#back-to-the-original-clauses) has exact refutation degree three on native options and four on print. Any direct deduction of the indicated unit, followed by subtracting its contrary trial equation, refutes that trial. This gives both lower bounds, including when the first unit is written with four ternary clauses and two private pads.

[Atserias and Ochremiak, v2, Lemma 7](https://arxiv.org/pdf/1711.07320v2#page=21) gives a bounded substitution comparison. The [Cslib restriction lemma](https://www.cslib.io/cslib-frontier/CslibFrontier/Logics/Propositional/Algebraic/PolynomialCalculus/Restriction.html#Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_update) records the two-refutation argument of Impagliazzo, Pudlák and Sgall, Lemma 5.1. Here the other child is satisfiable. We need one conclusion at the parent.

For an affine option $y$, suppose a refutation at degree $d$ uses a list $T$ and $`y-1`$. Suppose each used premise of $T$ and $`(y-1)y`$ can be derived at degree $`d+1`$ on the available list. Then derive $y$ there at degree $`d+1`$. Multiply every trial line by $y$. The missing axiom becomes the given Boolean equation. For a premise of $T$, charge its actual degree after importing it. In a multiplication step commute $y$ past the factor. This costs one above the degree of the original product even after earlier cancellations.

[FormalAffinePC.excludeOption](../lean/UnpinningOneOption.lean) checks this argument. The [native imports](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md#the-fourth-degree-suffices-on-every-table) cost four on the signed clauses, and the first pinned unit costs at most three. The option $y$ is the signed rare literal. Weighting the native cubic trial therefore proves the printed upper bound of four. For the sharper native upper bound we keep the indicator equations throughout.

## Equations passed between two cells

Use [the same coordinates](the-degree-of-a-missing-pair-at-arbitrary-ternary-distance.md#the-shared-translation). Write $`m=n/2`$, $`j=m-1`$. Cell $i$ sends centred trits $`a_i,b_i`$ one and two sites forward on a cycle. Write $`c_i=0`$ for $`0\le i\lt m`$ and one on the other half. The two outgoing links at zero have exchanged destinations and reversed signs on the physical graph. The sum of conservation rows forces $`a_0+b_0=0`$. Hence [the two arrivals agree with the rejoined ones at degree two](what-crossing-two-reversed-ternary-links-costs-in-proof-degree.md#native-proof-transfer). This uses the actual normalization on the physical bits.

Conservation makes $`a_i+b_i+b_{i-1}`$ independent of $i$. Its value $t$ is $`b_{n-1}`$ by the normalization. Set $`Y=b_{n-2}`$ and supply $`a_j=0`$ only. Thus $`a_{n-1}=-Y`$. All trits denote existing options. Their scalar value is the difference between the indicators of one and two. Equalities of scalars imply the corresponding indicator equalities at degree two by the formula $`[v=d]=1-(v-d)^2`$ using the Boolean, sum and collision rows. This also handles the sign on $`-Y`$.

At the cut after cell $i$ retain the five trits

```math
 (t,Y,b_{i-1},a_i,b_i).
```

Take the two nonzero indicators of each trit as coordinates and write the zeroth as one minus their sum. A transition through cell $i$ uses the union of the two adjacent cuts plus the raw colour $w$ on its first internal link. These are eight slots. At an end, copies denote the same option and are tied by linear equations. There are 969 formal monomials through degree three on sixteen coordinates and 286 on the retained ten. Squares and cubes count separately.

More explicitly, use a triple of indicators for each raw colour. Let $`P_d`$ cyclically shift its indices by $d$, and let $`\mathbf 1`$ be the vector of three ones. In the following equations trit names denote these vectors. With $`c=c_{i-1}`$ put

```math
 x=P_{-c}a_{i-1},\qquad h=P_{c+1}b_{i-2},\qquad
 z=a_i,\qquad V=P_2 b_i,\qquad W=P_1 w.
```

The remaining internal vectors $u$, $s$, $q$ can be read off from three label totals. The fourth label total remains an equation.

```math
 u=\mathbf1-z-w,\quad s=\mathbf1-x-W,\quad
 q=\mathbf1-V-s,\quad h+u+q=\mathbf1 .
```

Impose conflicts within each option vector and within each colour of the four triples $`(z,w,u)`$, $`(V,s,q)`$, $`(x,W,s)`$, $`(h,u,q)`$. Replacing an affine factor in such a pair product by an equal one uses the difference equation times the other affine factor. This fits degree two. Add the scalar flux rows on both cuts by telescoping. At the two ends use the three boundary identifications above and at $j$ include the first pin. Every local row is now available on the original native indicators within the cap. An affine substitution at the end of a local proof preserves degree by distributing each multiplication. In particular repeated slots and the two marked readings introduce no extension variables.

## Two passes and a repeatable calculation

[The checker](../experiments/carrying_a_forbidden_ternary_option_through_a_cycle.py) adds incoming rows to the cell rows. Eliminate with high degree first. Each new pivot of degree at most two enters a queue for multiplication by each coordinate. The low pivots span the entire part of the space available for multiplication, since distinct higher pivots cannot cancel in a nontrivial combination. At termination eliminate again, putting terms involving a forgotten coordinate first. The remaining pivots span exactly the rows supported on the output cut. No values are assigned to forgotten coordinates.

In the forward pass start empty at cell zero and call the resulting space after cell $i$ by the name $`L_i`$. Return from the last cell with $`R_{n-1}=0`$. At cell $i$ feed in $`L_i+R_i`$ and project in the opposite direction to get $`R_{i-1}`$. Reusing a forward line is legitimate since it has already been derived.

At twelve cells $`L_{11}`$ has dimension 282 and contains the target. At eighteen and twenty-four cells the reverse pass through cell four gives $`R_3`$ of dimension 264 containing the target. In each test the target is the single coordinate for option one of the second retained trit. The following equality checks at twenty-four use the ranks of both spaces and their union in each direction.

| Two cuts | Forward dimension at either and jointly | Reverse dimension at either and jointly |
| --- | ---: | ---: |
| $5$, $8$ | 229 | 254 |
| $14$, $17$ | 229 | 247 |

Thus we may repeat cells six through eight and cells fifteen through seventeen equally often. Each triple is unmarked and has constant incoming charge. Its forward space returns to the same space, so the three intermediate steps can be copied. Its reverse computation sees the same forward spaces and also returns to its starting space. Inserting the first triple moves the first request and the charge boundary by three. Inserting both moves the end and the aliases there by six. The deduction in $`R_3`$ is unchanged. This covers every remaining length. Once the chart is given, telescoping and the bounded local calculations require linearly many formal steps with a fixed constant. This does not bound the cost of discovering a chart on other inputs.

## Checks and scope

Run `python3 -B experiments/carrying_a_forbidden_ternary_option_through_a_cycle.py` with assertions enabled. At twelve cells the recovered native quadratic space on each signed ordering grows from 215 to 420 dimensions out of 1,176 and misses the target. At 12, 18, 24 and 30 cells the checker matches every signed rare site back to the ordered presentation and compares the full multisets of scopes. It evaluates every retained row on both successful signed siblings. The witness checks also include 150 cells, with the first request changed to revive the missing colour as a control.

The finite row calculations are Python certificates. Lean checks the general one-child weighting lemma only. With Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` on `LEAN_PATH`, put a clean directory first on that path, copy the three Lean sources there and run

```sh
for f in DegreeOfAnEditedHallLine AffineSubstitutionInPolynomialCalculus UnpinningOneOption
do
  lean --trust=0 -DwarningAsError=true -o "$f.olean" "$f.lean" || exit 1
done
```

`#print axioms FormalAffinePC.excludeOption` reported `propext`, `Classical.choice` and `Quot.sound`. This result concerns one consequence in three presentations of a prescribed family. It does not establish a general procedure for satisfying Boolean formulas or a complexity-class separation.
