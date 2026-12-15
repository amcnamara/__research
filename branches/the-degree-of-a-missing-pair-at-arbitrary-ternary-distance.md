# The degree of a missing pair at arbitrary ternary distance

December 15, 2026. Family 947.

**Keep the first requested colour fixed.** On the [separated cycle](one-missing-pair-despite-every-affine-ternary-reading.md#two-distant-responses-and-one-missing-pair), the second colour has two legal choices. Testing the third by adding its pin costs degree three over $`\mathbb F_3`$ on native option bits and degree four on the original signed clauses. Both costs are exact at every length in that family. No new product or choice variable is needed. The ordered table reader already decides the pair and supplies the successful words.

There is a different cost for deriving the exclusion with only the first pin present. On the twelve-cell scalar equations this takes degree **five**, although pinning the excluded value gives a cubic refutation. We keep the requested value as a scalar in that comparison. The signed clauses use actual rare bits.

| Clauses before pins | Fixed first literal | Second value zero | Second value one | Second value two |
| ---: | ---: | ---: | ---: | ---: |
| 1,080 | $-243$ | $584$ live | $-232$ excluded | $-425$ live |
| 1,080 | $-92$ | $-57$ live | $248$ excluded | $-234$ live |

For each sign, changing the first colour to either other trit allows every second trit. All four one-dimensional projections are full. These are the original two clause lists, without any change to the links between requests.

## What the transfer needs

Use formal polynomial calculus over the ternary field, with all intermediate degrees charged before cancellation with other lines. Any affine factor can be used by distributing multiplication over its terms. We allow further multiplication after a degree fall. Boolean variables have their Boolean axioms. Scalar trits have $`x^3-x=0`$. A native option is one of three Boolean indicators for a link. Include all the sum-one rows and pair exclusions at the links and at the vertex labels, even inside the squares. In this basis, trit pins and single indicator pins are interchangeable at degree two by [the indicator formula](one-link-option-or-two-interior-colours-on-a-ternary-tour.md#what-counts-as-one-name).

The [single-value calculation](which-affine-readings-on-a-ternary-cycle-can-miss-a-colour.md#cubic-rejection-at-fixed-flux) propagates at a **fixed** flux. In this example every flux occurs on the open instance. The [parallel-edge rejection](two-parallel-edges-explain-the-missing-interior-colours.md) uses two incident labels at the same pair of vertices. Here the requested links have disjoint ends. For the transfer I checked bounded-degree substitutions and polynomial-calculus ideal membership for constraint languages. [Atserias and Ochremiak, v2, Lemma 7](https://arxiv.org/pdf/1711.07320v2#page=21) use monomial equations with bounded substitution hypotheses. [Bortolotti and Mastrolilli, v1, Theorem 3.14 and Corollary 3.15](https://arxiv.org/pdf/2609.28243v1#page=13) transfer solvability via interpretations with a degree factor. The issue here is preserving cap two under a variable-length insertion, and resolving cap three without conditioning on another trit.

### The shared translation

Write $`n=6r,\ m=3r,\ j=m-1`$ with $`r\ge2`$. The rejoined positive drawing has a short link $`a_i`$ and long link $`b_i`$ from cell $i$ to cells $`i+1,i+2`$ respectively, cyclically. The outgoing labels are centred. Put $`c_i=0`$ on the first half and $`c_i=1`$ on the second. The offsets on $`a_i,b_{i-1}`$ are $`-c_i,c_i`$. In the physical drawing swap the destinations of $`a_0,b_0`$, negate the two transmissions and exchange their offsets. The total offset is zero.

By [rejoining](what-crossing-two-reversed-ternary-links-costs-in-proof-degree.md#native-proof-transfer) both physical readings are the corresponding positive readings plus the **same** $`a_0+b_0`$. On the physical system conservation forces this sum to vanish, so we may keep its actual readings as positive ones with that normalization. In the free positive system the indicators themselves cannot simply be translated by relabelling as the shift depends on the word. We will derive the contradiction directly from the two invariant reading forms and use a fixed normalization only for the lower bound.

Grant [the local square calculation](one-ternary-product-or-a-split-at-six-crossing-links.md#the-interior-square-and-its-replacement). Conservation and the product of the two differences hold at degree at most three using vertex slopes, hence also by [affine substitution on native options](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md#simulating-slopes-on-incidence-bits). In the present coordinates conservation makes $`t=a_i+b_i+b_{i-1}`$ constant across cells. Define the jumps and their equations by

```math
 u_i=b_i-b_{i-1}+t,\qquad
 (u_i+t-c_i)u_{i+1}=0,\qquad \sum_i u_i=0.
```

Here $`a_i=b_i+u_i`$. The coefficient of $t$ in the sum vanishes since three divides $n$. Write $`p=u_j,\ q=u_{n-1},\ s=\sum_{i=0}^{j}u_i`$. The two measurements are

```math
 X=a_j+a_0+b_0=s+p+t,\qquad
 Y=b_{n-2}+a_0+b_0=-q-t .
```

For the first identity, integrate the first $m$ differences of the long readings and use $`mt=0`$. For the second use the last jump. Thus we keep $`s+p+t=0`$ in every trial and add $`q+t+1=0`$ on the failed trial.

## Carry a factor through the first half

The last link product now says $`u_0=0`$ since $`q+t-1=1`$. Here is the key inference, valid for any affine form $B$ and nonzero field constant $d$.

```math
 B(t-d)=0\quad\Longrightarrow\quad B=0 .
```

Start with $`Bu_0=0`$. To obtain $`Bu_{i+1}=0`$ for $`i\lt j`$, form

```math
 B(u_i+t)u_{i+1}-(Bu_i)u_{i+1}-
 \big(B(t-d)\big)u_{i+1}=dBu_{i+1}.
```

Every line on the left multiplies a quadratic by an affine form. Only a scalar is inverted. Sum the transported lines, counting the final one twice. Subtract the result from $`B(s+p+t)=0`$ to obtain $`Bt=0`$. The premise then gives $`dB=0`$. This is [Lean-checked](../lean/PropagatingAFactorAlongATernaryInterval.lean) as `TernaryInterval.follow` and `TernaryInterval.erase`, including propagation over an arbitrary finite first interval and the two copies of its last jump.

For $`i=n-2`$ take $`B=u_i+t-1`$. Its product with $q$ vanishes, giving the premise with $`d=-1`$. Hence $`u_i=1-t`$. Continue backward to $`i=m`$ with the same form and $`d=1`$, using the newly derived value for the following jump. The last application uses $`B=p+t`$ and $`d=1`$, since the local charge changes there. We obtain

```math
 p+t=0,\qquad
 \sum_{i=m}^{n-1}u_i=(m-1)(1-t)-1-t=1 .
```

The fixed first reading forces $`s=0`$ and the total jump sum gives the contradiction. These steps take $`O(n^2)`$ affine multiplications and additions in the jump equations, with no field equation required. All expressions here use existing affine forms. A quadratic product that took degree three to obtain can still be multiplied by one affine factor.

## Why two cannot suffice at any separation

### A strengthened finite test

Use the twelve-cell case, indexed from zero. Strengthen its normalized native equations by requiring

```math
 a_0=b_0=0,\quad b_9=-t,\quad
 (a_{10},b_{10})=(2-t,1),\quad (a_{11},b_{11})=(2,t).
```

Here $`t=b_{11}`$ is an existing trit. We retain both trial readings. The condition on $`b_{10}`$ is already the second reading. These additional restrictions are allowed for a lower bound regardless of what degree would be needed to derive them.

The [formal computation](../experiments/refuting_a_separated_pair_of_ternary_readings.py) eliminates every affine equation and keeps the constant. On the resulting 44 variables the span of quadratic rows has rank 208. Adjoining every product of a degree-at-most-one pivot with a variable gives final rank 675 in dimension 1,035, without one. The program reduces every allowed pivot product against the completed space. Degree order ensures that every low-degree parent is spanned by the low pivots. This proves dynamic survival, including arbitrary reuse. Boolean squares follow from sum-one and pairs by multiplying the sum by the relevant option.

For the projected jumps alone, strengthen by $`u_0=0,\ u_{10}=1-t`$. The remaining eight variables give rank 10 of 45, stable without one at degree two. This separate check avoids charging a square product below its established native cost.

### Insertions by threes

Insert $`3(r-2)`$ positions immediately after old zero and the same number just before old eleven. Keep the old jumps. In the first insertion use zero jumps. In the second use jumps $`1-t`$. The jump preceding each insertion already has that value. Every product touching the inserted interval is therefore zero or an old product. The sum, the first-half sum and both requested readings are unchanged. This is an affine substitution proving the projected lower bound.

The same operation on the native variables needs all the option bits. After $k$ steps in the first insertion the long reading is $`-kt`$. After $k$ steps in the second it is $`1+k(1+t)`$. In each case take the short reading to be the long reading plus the chosen jump. The state consisting of the latest short and the last two long readings repeats after three steps. Thus both incoming readings at each retained cell are restored. The crossing at old zero only exchanges and negates two zeros. At the first inserted cell in each run the incoming readings are functions of $t$ by the strengthened conditions. Every new cell satisfies the square test, so for each of the three values of $t$ fix an internal completion from its fifteen boundary states.

Map each new option to the sum of those old indicators of $`b_{11}`$ for which its value is one. This map is affine. Sum-one, Boolean and conflict rows on inserted cells follow at degree two by the old trit's sum and pair equations. Explicitly, reduce a quadratic in its indicators by squares and pairs. The remaining affine form vanishes at each of the three unit vectors and hence is a multiple of their sum minus one. At old cells an incoming label agrees with the original indicator by the affine trit equality and the quadratic indicator formula. Multiply this resulting linear equality by the other option for an incident conflict. This verifies all interface rows at two.

Consequently any quadratic refutation would restrict to one on the strengthened twelve-cell system. The same lower bound holds for slopes by their affine simulation on options. A quadratic refutation in the free rejoined option system would survive adding the normalization. On that normalization the reversed arrivals agree with their rejoined labels at cost two. Our strengthened system also meets $`a_0=0`$, so the lower bound applies with that alternative anchor as well.

## Back to the original clauses

The [degree-four derivations](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md#the-fourth-degree-suffices-on-every-table) import the native totals and exclusions. Append either two signed units or four clauses per unit with a fresh pair of pads. In the latter case the four violations sum to the unit at three. The native refutation then works at four.

For the lower bound fix both requested link groups to their prescribed copies and canonical majority values. Their endpoints are disjoint, so a pure row meets at most one fixed link. Drop the four exterior majority clauses on every other link. For a dropped clause set its link's three rare bits to zero and all other unfixed rare bits to one. Every pure row retains a one. Vary the dropped clause's three majority coordinates independently and leave the remaining coordinates consistent with the retained clauses. Every other dropped clause misses a direction. The [alternating third difference](before-counting-a-signed-colour-once.md#what-cap-three-misses-on-the-existing-signs) isolates that clause with unit coefficient and kills every quadratic.

On these retained assignments any degree-three proof line restricts to a combination of dropped violations. When a line is multiplied, its degree is at most two beforehand. The differences force all its coefficients to vanish, so its product still restricts to zero. The constant one cannot appear. This proves the raw degree even for unit pins, and hence also for the padded requests.

## Deriving the answer without the second pin

In the twelve-cell **scalar** equations keep just $`X=0`$. Write $`A=q+t=-Y`$. Excluding the second value one means deriving

```math
 A(A-1)=0 .
```

This is a nonzero scalar multiple of the corresponding ternary indicator. The [separate test](../experiments/keeping_the_first_ternary_reading_without_the_second_pin.py) eliminates the two sums and retains all field equations. At degree four there are 1,365 monomials in eleven remaining variables. The dynamic ranks are 23, 276, 978. After checking closure under every allowed product, the program sets free column 74 to one in the dual system, all other free entries to zero and solves for pivot entries in increasing order. There are 151 coefficients equal to one and 129 equal to two. Every retained pivot has pairing zero and the target has pairing two.

For the upper bound multiply every line of the cubic jump refutation by $`A(A-1)`$. The unavailable trial axiom now requires only $`A(A-1)(A+1)=A^3-A`$, which follows by linear combination of the field rows. All multiplications of weighted parents fit cap five. This proves exact degree five on that twelve-cell presentation. The upper bound holds at every length. Resolving the corresponding direct deduction using the original option names is a separate comparison.

## Replay and limits

Run `python3 -B experiments/refuting_a_separated_pair_of_ternary_readings.py --full-native` and `python3 -B experiments/keeping_the_first_ternary_reading_without_the_second_pin.py` with assertions enabled. The first command checks all nine word decisions on both signs at 1,080, 1,620 and 13,500 clauses. Every returned word is checked both on the original clauses and against the three alternatives after fixing the first literal. The twelve-cell comparison verifies 280 alternating cubes per sign. It also recovers the incidence charts from the printed clauses with the two signed requests as units. Each gives ranks 214, 519, 619, 680 at degree two.

The following computations on the twelve-cell fixture use scalar reading forms on the **full indicator variables**. Changing between unit and scalar pin equations can change intermediate ranks. The cubic column gives the rank when one is first found. The lower bound uses the completed quadratic column.

| Presentation | Quadratic rank | Cubic stopping rank |
| --- | ---: | ---: |
| Original option names | 680 of 1,128 | 16,252 of 18,424 |
| Free positive option names | 465 of 1,176 | 16,886 of 19,600 |
| Positive with first short link zero | 680 of 1,128 | 15,913 of 18,424 |

Every inserted Boolean, conflict, sum and pin row is checked by formal reduction on 12, 18, 24, 54 and 150 cells. The insertion argument covers all intermediate and larger lengths of this form. Only the factor transport was checked in Lean, at trust zero with Lean 4.19.0, mathlib `c44e0c8ee` and the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The ordered incidence construction and the exact finite ranks use the linked proofs and Python checks.

The result changes which consequences are available at a prescribed degree on this family. It supplies neither a general bound for arbitrary pairs nor a complexity-class conclusion.
