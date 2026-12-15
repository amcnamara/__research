# Anchoring one end or the other of the same two reversed links

December 15, 2026. Family 947.

**Result.** The one-degree allowance for normalizing a positive ternary drawing is sharp. On one false internal colour, with all original option bits present, ordinary polynomial calculus needs degree three with no normalization, three with the short link fixed and two with the long link fixed. The original crossed drawing takes two. The same signed literal is tested in all four calculations. The distinction persists with an arbitrarily large positive attachment. A public reader can contract this attachment and return checked words for both other colours.

[Reproduction and reader](../experiments/choosing_the_cheaper_anchor_on_one_internal_ternary_option.py) · [Closure invariant](../lean/QuadraticProofInvariantAfterAnchoringATernaryLink.lean) · [Corrected direction of the transfer](what-crossing-two-reversed-ternary-links-costs-in-proof-degree.md#native-proof-transfer).

## One request

Use four [ternary squares](one-link-option-or-two-interior-colours-on-a-ternary-tour.md#what-counts-as-one-name). With the first and second incoming readings centred by subtracting zero and one, and the first and second outgoing readings centred by subtracting zero and two, the boundary condition over $`\mathbb F_3`$ is

```math
X+Y=Z+T,\qquad (X-Y)(Z-T)=0.
```

Each permitted boundary has a unique internal colouring. In row-major order of the four links of the internal complete bipartite graph, the first link adds one and the rest transmit unchanged. Keep every internal option.

In the positive drawing the two links leaving cell $i$ are numbered $`2i,2i+1`$. In this order they advance one and two cells modulo four. The arrival list is $`(6,5,0,7,2,1,4,3)`$. Exchange the destinations of links $`g=0`$, $`h=1`$ and negate their transmissions in centred coordinates. This has minimum two reversals. The cycle-sign test in the [two-reversal reader](../experiments/reading_a_ternary_arc_when_two_negative_links_cancel.py) finds precisely the pairs $`(0,1)`$ and $`(5,6)`$. We keep the former fixed throughout.

Take the **second internal link of cell one**, index $`e=13`$ after the eight exterior links. Request its actual transmitted colour one. No other reading is prescribed. The source constructor numbers its option $`3e+1=40`$ from zero. The signed literal at key position 121 is 32 or 1 for seeds 37 and 38. The script compensates for the exterior centring convention of `matrix` by subtracting two also on the right of this odd internal index.

Write $y$ for crossed readings and $x$ for positive ones, retaining the raw colours on internal links. Summing conservation gives $`y_g+y_h=0`$. In the other direction add $`\lambda=x_g+x_h`$ to every reading. This commutes with the internal twist and makes each reversed transmission supply the other link's value. The positive request becomes

```math
M=x_e+x_g+x_h=1.
```

It survives arbitrary common translation. The five positive solutions modulo translation, obtained by trying all sixteen choices of square lines, have crossed colour counts **3, 0, 2** in order. In particular this test cannot be converted by just permuting the three options into an exterior reading of a centred drawing with the same cover counts. Zero would extend there and negation would pair the two nonzero fibres.

## The proof cost

Use exact-one indicator sums and pair exclusions at each link and for each vertex colour. Include Boolean equations. Write $P$ for the free positive rows with the request, $`P_g,P_h`$ for adding respectively $`x_g=0,x_h=0`$, $`P_*`$ for adding $`x_g+x_h=0`$ and $N$ for the actual crossed trial. In each case the scalar reading is a weighted sum of its indicators. The degree-two identity for an indicator at $a$ is $`1-(x-a)^2`$. Thus a pin on one reading and the corresponding option pin are equivalent at a degree floor of two.

[Atserias and Ochremiak, Lemma 7](https://arxiv.org/pdf/1711.07320v2#page=21) assume Boolean evaluations and bounded substitutions with unit coefficients. [Bortolotti and Mastrolilli, Lemma 3.13 and Corollary 3.15](https://arxiv.org/pdf/2609.28243v1#page=13) give a transfer for fixed interpretations with a linear degree allowance. For the question here we need to distinguish consecutive degrees.

For $`D=\max(2,\deg_{\rm PC})`$ the [translation argument](what-crossing-two-reversed-ternary-links-costs-in-proof-degree.md#native-proof-transfer) gives

```math
D(N)=D(P_*),\qquad D(F)\le D(P)\le D(F)+1
\quad(F\in\{P_g,P_h,P_*\}).
```

Adding an equation can only lower the optimum. The earlier display at `2a2bd5c23` had this direction reversed and is corrected at `8eb6a716e`. For the upper bound on the free system, multiply a translated proof by each selected link option and add the three final lines. For the sum normalization use the internal option $`x_e=i`$ and translation $`1-i`$. Its selector times $`x_g+x_h+2(1-i)`$ vanishes by the request and the selected value. Thus internal options work in the same proof. The equality for $N$ follows by factoring differences of squares to identify options at the reversed destinations at degree two.

### Full dynamic check

Eliminate every affine row first, keeping respectively 16 or 15 independent variables. These rows are consistent. Even after the crossed affine reading is imposed, its option at one has a nonzero linear part (entry 2 in the twelfth free coordinate, numbering from one). So a direct unit on that option cannot produce an affine contradiction either. Affine substitution preserves a degree cap and each monomial differs from its substitution by multiples of the linear equations within the same cap, by changing one factor at a time. The edge totals and excluded pairs give the Boolean squares by multiplying a total by an option. It therefore suffices to start with the substituted pairs.

The following lists give the rank and, after a slash, its dimension in degrees zero and one together. Each arrow includes **all** products of every current affine consequence by one variable. The quadratic ambient dimensions are 153 in the first row and 136 elsewhere.

| Trial | Complete quadratic rounds | Exact degree |
|---|---|---:|
| Free positive | 72/0 | 3 |
| Short anchor | 71/4 → 110/4 | 3 |
| Long anchor | 71/5 → 114/6 → 122/9 → 133/14 | 2 |
| Sum normalization | 71/5 → 116/7 → 130/13 → 136/16 | 2 |
| Crossed | 71/5 → 116/7 → 130/13 → 136/16 | 2 |

For a separate check on monomial elimination, evaluate formal quadratics on zero, the unit vectors, their doubles and sums of distinct pairs of unit vectors. These evaluations are injective by univariate interpolation on each axis followed by extraction of each cross coefficient. Remove the affine extrapolation from the last two groups of evaluations. Pivot there first, then among the linear differences and finally on the constant. The rows after the first group of pivots span every possible affine cancellation. A final constant pivot detects rejection, even if other pivots are missing. An unchanged space without this pivot survives every use of the multiplication rule since the degree is charged before cancellation. The [Lean lemmas](../lean/QuadraticProofInvariantAfterAnchoringATernaryLink.lean) check this last induction for any spanning set of the low rows. The ranks are computed in Python.

The independent monomial implementation stops as soon as one appears, at rank 132 for the long anchor and 133 for each of the last two tests. It also derives one at degree three in each of the first two. The full calculation uses no split on the value of an option.

## A larger drawing and a public choice

Cut positive link four and one link of a disjoint connected positive square drawing and exchange destinations. Take for example a rightward and downward square torus of side at least three. The new index of the requested internal link is the number of exterior links plus five.

Summing conservation over the attached cells equates the two boundary readings at degree one. This equates corresponding indicators at degree two by the square identity. The resulting equality is linear, so every old pair exclusion can be restored at two. Conversely set every centred reading of the attachment to the value of the old cut link. Internal options come from translating the zero cell, so each maps to a single old indicator. Every new total or exclusion maps to an old link total or exclusion, up to relabelling. This substitution retains the request and each normalization. Thus all five degrees in the table persist.

The reader takes signed clauses and a requested rare literal. After the [square reconstruction](../experiments/reading_overlapping_squares_of_a_ternary_transport.py), it tries the connected four-cell sets containing that internal edge. It uses a reference colouring from imposing both lines per cell. A nonempty exterior must have just one entering and one leaving link. To contract it, start a unit shift at one end and propagate shifts by the slopes of the edge permutations, checking connectivity and agreement. At every removed vertex subtract the reference colours and divide by its propagated shift. The three differences sum to zero because a proper palette sums to zero. Summing with opposite signs on opposite shores cancels every internal link, forcing the same normalized displacement at both ends. Conversely every displacement extends by adding it times the propagated shifts to the reference. The new edge records all three lifts.

Match the resulting sixteen vertices to the fixed drawing. For each graph match a permutation of one palette forces every other permutation along a spanning tree. Check all 72 options and the prescribed option. These searches have constant size after contraction. For the missing value replay quadratic closure. For each other value expand a placement and check every original clause and the requested literal. A failed recognition yields no verdict.

Both signings passed all three requests at 360, 1,170, 1,800, 4,770 and 11,250 clauses. The last negative literals were −2207 and 5213. The earlier exterior reader declines the two base requests for the missing internal colour. On each original 360-clause file, quadratic rejection also holds after directly extracting the native equations in the recovered order.

The printed clauses themselves require degree four by the [fourth-degree entrance](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md#the-fourth-degree-suffices-on-every-table) and [isolated cubes](before-counting-a-signed-colour-once.md#what-cap-three-misses-on-the-existing-signs). Each pure row uses each edge at most once. The script checks the 92 surviving cubes per base sign. The degree change concerns the rejoined indicator presentation of an internal request. The construction leaves a visible two-edge cut and gives no general witness algorithm.
