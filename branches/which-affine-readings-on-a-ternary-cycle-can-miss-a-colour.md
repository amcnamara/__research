# Which affine readings on a ternary cycle can miss a colour?

December 15, 2026. Family 947.

**Result.** Give each short and long link of the positive step-one, step-two ternary cycle an arbitrary additive offset. Require total offset zero. From seven cells on, an affine function of the exterior readings that misses even one trit must depend only on the flux, the sum of one short reading and its two neighbouring long readings. This dependence holds on the entire conserved affine space. Six cells can fail.

Swap the destinations of **any two distinct links**, negate both transmissions and allow arbitrary offsets on the resulting drawing. For every length at least five, every false request for one exterior colour has ordinary polynomial-calculus degree exactly three on the exterior scalars, on the native option bits and on the vertex slopes. It has degree four on the original signed clauses. In particular the [missing colour in a full affine hull](two-actual-ternary-values-inside-a-full-affine-hull.md) needs no split and no new names. The [bounded-width solver](../experiments/testing_the_actual_affine_values_on_two_step_links.py) already decides a requested value on these cycles.

[Signed trials and local ranks](../experiments/refuting_the_missing_flux_with_unrestricted_ternary_offsets.py) · [Short cycles and exceptional requests](../experiments/isolating_all_ternary_readings_that_miss_a_value_on_short_and_long_links.py) · [Formal cubic propagation and finish](../lean/ClosingACycleOfWeightedTernaryImplications.lean).

## The same literal on two different trials

Use the [signed construction](../experiments/checking_affine_ternary_words_before_and_after_rejoining.py) of `3103cf647` with seeds 37 and 38. There are eight cells and 720 clauses. The two negative tails leave cell zero. Require centred zero on the last long link. Both choices of offset used for the original eight-cell test **exclude** that trit. Moving the shift from the third ordinary long link to the second supplies the live comparison. The signed literal at position 142 remains 84 or 318.

| Placement of unit offset | Requested zero | Other two | Quadratic native rank | Cubic native result |
|---|---|---|---|---|
| On the negative short link | Excluded | Both live | 143 → 268 of 528 | One derived |
| On long link three | Excluded | Both live | 143 → 268 of 528 | One derived |
| On long link two | Live | Both live | 143 → 268 of 528 | 5,983 of 5,984, no contradiction |

These are dynamic calculations on each recovered indicator chart. At two, the slope ranks are 32 → 47 of 136 throughout. At three, both negative trials refute and the live one stops at 815 of 816. The public [affine reader](../experiments/reading_a_ternary_arc_without_a_common_centre.py) and the independent reconstruction from the given cyclic order verify all live readings against the clauses. At seven cells, moving from negative short to long link one changes the answer on literals −84 and 360. At 129 cells long link two excludes 130 and 4942, while long link one and the negative short placement both admit them.

## Coordinates and proof convention

Work over $`\mathbb F_3`$. Use [the square with a fixed interior twist](one-ternary-product-or-a-split-at-six-crossing-links.md#the-interior-square-and-its-replacement) in its ordered frame. There are $`n\ge5`$ cells indexed cyclically. The first and second departures are $`a_i,b_i`$, going one and two steps forward to the first and second arrival respectively. All exterior readings below are centred. An arrival adds the edge offset to the tail value. Each square equates incoming and outgoing sums. The product of the two differences, incoming and outgoing, vanishes. Every allowed tuple lifts inside the cell.

Use formal polynomial calculus, charging the degree before cancellation in each multiplication and allowing unrestricted reuse. Scalar rows include $`x^3=x`$. Native rows include all three Boolean options per edge, the link and vertex-colour totals and all pair exclusions. They include every interior edge. A slope and an intercept at every vertex describe its affine permutation of the three port labels. The [degree-two reading identity](one-link-option-or-two-interior-colours-on-a-ternary-tour.md#what-counts-as-one-name) expresses option $i$ as $`1-(x-i)^2`$. Thus a direct option pin and a reading pin are exchangeable at a degree floor of two.

We grant the [slope substitution](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md#simulating-slopes-on-incidence-bits) from native rows, and the local square product from vertex slopes at three. Linear transport may include constants. Formal affine substitution preserves degree, including multiplication after a degree fall. Eliminating a linear row is reversible at the same cap by telescoping the substitutions in each monomial. Field equations for affine combinations follow at three by Frobenius. [Atserias and Ochremiak, Lemma 7](https://arxiv.org/pdf/1711.07320v2#page=21) assume bounded substitutions with unit coefficients and Boolean evaluations. [Bortolotti and Mastrolilli, Lemma 3.13 and Corollary 3.15](https://arxiv.org/pdf/2609.28243v1#page=13) allow a linear degree factor for fixed interpretations. Here each step at the quadratic or cubic threshold must be charged separately.

### Rejoining

Write $`g,h`$ for the selected negative tails, $`\delta_j`$ for the offsets on the crossed graph, and $`\Delta=\sum_j\delta_j`$. Summing conservation gives $`y_g+y_h=-\Delta`$. At the old destination of $g$ the arrival is $`-y_h+\delta_h=y_g+\Delta+\delta_h`$. The positive graph therefore has offsets $`\Delta+\delta_h,\Delta+\delta_g`$ on $`g,h`$ respectively, and the rest unchanged. Their total vanishes.

Conversely add $`\Delta+x_g+x_h`$ to every positive reading to obtain the crossed readings $y$. So $`y_e=v`$ tests

```math
x_e+x_g+x_h=v-\Delta.
```

The positive system with this row and normalization $`x_g+x_h=-\Delta`$ agrees with the crossed one in scalar variables. At the native level, equality of the two incoming readings yields equality of corresponding indicators by factoring a difference of squares. This produces linear rows at cost two. They restore even the changed pair products at two. We will use the normalized native comparison in both directions. For any further normalization that only chooses a common shift we respect the [corrected inequality](what-crossing-two-reversed-ternary-links-costs-in-proof-degree.md#native-proof-transfer) at `8eb6a716e`. Adding an anchor may lower the free degree. The lower bound below checks the anchored variables directly.

## Two independently adjustable jumps

Write $`\alpha_i,\beta_i`$ for the rejoined offsets. Define the following quantities in the positive chart.

```math
\begin{aligned}
T_i&=a_i+b_i+b_{i-1}, & T_{i+1}-T_i&=\alpha_i+\beta_{i-1},\\[0pt]
u_i&=b_i-b_{i-1}+T_i, & w_i&=T_i+T_{i+1}+\beta_{i-1}.
\end{aligned}
```

The second identity on the first line is conservation. At cell $`i+1`$ the two differences give, up to unit factors,

```math
(u_i-w_i)u_{i+1}=0,\qquad \sum_i u_i=\sum_i T_i.
```

At a fixed flux all $`T_i`$ are fixed. Conversely the displayed sum lets us integrate the $b$ differences, with one common translation free. The short readings then follow from the definition of $`T_i`$. Thus conservation imposes just that one sum on the jumps at fixed flux.

Use an affine parameter $t$ increasing each $`T_i`$ at unit rate. Write $`w_i=c_i-t`$ and $`\sum_i T_i=S+nt`$. There is always a solution for some $t$. In fact, if $`w_j=0`$, set every jump to zero except $`u_{j+1}`$ and choose that jump for the sum. Otherwise the only possible jump vectors are zero and $w$. A nonzero jump forces its predecessor to equal its nonzero weight and this proceeds all around the cycle.

Now let an affine function miss a trit. The coefficient of the common translation is zero, since otherwise translating a solution realizes every value. Hence on conserved assignments it has the form

```math
d+f t+\sum_i p_i u_i.
```

Suppose $`j,k`$ are nonadjacent indices with $`c_j=c_k`$. Choose $`t=c_j`$ and set $`u_j=u_k=0`$. In the open arc from $j$ to $k$ choose **any** position $r$. Set all earlier jumps on that arc equal to their weights, leave $`u_r`$ free and set later jumps to zero. Do the same at any position $s$ on the opposite open arc. Every product holds, including those touching the endpoints. The only condition on the two free trits is their sum. If $`p_r\ne p_s`$ this realizes all three values, contradicting the premise. Thus all coefficients outside $`\{j,k\}`$ agree.

At $`n\ge8`$ two disjoint such pairs exist. Four occurrences of one type give the two diagonals in their cyclic order. Otherwise two types each occur at least three times and each contains a nonadjacent pair. The two complements intersect, so all $`p_i`$ agree. The sum now reduces the function to one of $t$ alone, on the entire conserved space. The finite check below adds $`n=7`$.

For a sum of three links with at least two distinct indices this leaves exactly a flux. Indeed let $`s_i,l_i`$ count short and long occurrences. Independence from the free long readings means $`l_i=s_i+s_{i+1}`$ modulo three. With one short the other two links are its adjoining longs. With two shorts there is no wrap in any sum but the right side counts four. With three shorts a nonzero residue would alternate around the entire cycle, requiring more than three occurrences. The remaining zero-residue cases would repeat one link three times.

## Cubic rejection at fixed flux

Write $`s=\sum_i T_i`$ and $`W=\sum_i w_i`$. A missing value gives all weights nonzero and $`s\notin\{0,W\}`$. This is exactly where we can scale $`z_i=u_i/w_i`$. The projected rows give $`F(i,i+1)=0`$ for $`F(i,j)=(z_i-1)z_j`$. They compose formally.

```math
F(i,j)z_k-F(j,k)(z_i-1)=F(i,k).
```

Grow paths from and to one index $j$, including the full lap. This uses linearly many affine multiplications at degree three. For $`Z=\sum_i w_i z_i`$ the weighted rows now give $`(z_j-1)Z=0`$ and $`(Z-W)z_j=0`$. Multiply $`Z-s=0`$ by $`z_j-1`$ and $`z_j`$ and subtract. Since $`s\ne0`$ and $`W-s\ne0`$ we obtain both $`z_j-1`$ and $`z_j`$. The [Lean proof](../lean/ClosingACycleOfWeightedTernaryImplications.lean) checks the propagation and finish with arbitrary field weights. The induction needs no branch on a jump.

For projected quadratic survival the leading products of the jumps at adjacent indices are independent modulo their sum. A linear multiple of the homogeneous sum with no squares has zero multiplier, and the distinct adjacent monomials are independent. No nonzero affine row can therefore arise after the linear eliminations. For the larger native language we need the next argument.

## Native quadratic survival at fixed flux

The normalization for a physical flux request fixes one link among $`a_i,b_i,b_{i-1}`$ because it fixes the sum of the other two. We allow one arbitrary short or long link as the anchor. Translate all colours in cell $i$ by $`k_i`$, adjusting edge offsets accordingly. This is an option permutation and commutes with the internal twist. It changes $`T_i`$ by $`k_{i-1}-k_i`$ while keeping $`u_i,w_i`$ unchanged. After rotation put the anchor on $`a_0`$ or $`b_{-1}`$. Use the translations to put $`T_0=s`$ and all other totals zero, taking the remaining common translation to make the anchor zero. All offsets are now determined.

```math
\alpha_i=-T_{i+1}-w_i,\qquad
\beta_{i-1}=w_i-T_i-T_{i+1}.
```

The [five-block method](what-crossing-two-reversed-ternary-links-costs-in-proof-degree.md#a-local-invariant-for-quadratic-proofs) previously used constant weights. Here the leading forms depend on their neighbouring weights. The finite verification below includes **every** nonzero pattern.

### Local affine substitution

Represent three raw options by $`(1-B,-x-B,x-B)`$ for first and second moments $`x,B`$. The sum is one. Three incidences at a vertex have the required palette totals exactly when their first moments sum to zero and their second moments sum to two. A shift $p$ changes the second moment to $`B+2px+p^2`$. These are linear identities on the options and do not assume $`B=x^2`$.

Start with four variables $`(b_i,A_i,B_i,W_i)`$ per cell and $`a_i=T_i-b_i-b_{i-1}`$. Use $`A_i,B_i`$ for the second moments of raw transmissions $`a_i,b_i+2`$. In cell $i$ put $`p=\alpha_{i-1}`$ and $`q=\beta_{i-2}-1`$. These are the two shifts on **raw** colours. Set

```math
\begin{aligned}
X&=A_{i-1}+2p a_{i-1}+p^2,\\[0pt]
Y&=B_{i-2}+2q(b_{i-2}+2)+q^2,\\[0pt]
m&=-A_i-B_i+X+Y+1,\\[0pt]
l&=-a_{i-1}-p-m-1,\qquad Q=1-X-W_i-2m.
\end{aligned}
```

The internal transmitting pairs in row order are

```math
(m,W_i),\quad (-a_i-m,2-A_i-W_i),\quad
(l,Q),\quad (-b_i-2-l,2-B_i-Q).
```

Indeed the first port receives the extra unit shift. The second-moment total there gives $Q$, while the last remaining second-moment total gives the displayed equation for $m$. The last first-moment total is conservation. Thus the substitution satisfies all affine totals. Each of the eighteen forms assigned to cell $i$ uses only blocks $`[i-2,i]`$.

### The finite certificate

Apply the following procedure to the substituted Boolean equations $`f^2-f=0`$. The six or five restrictions below are only a choice of substitution for a lower bound. They need no proof in the system.

1. Eliminate the chosen anchor equation. Use just the Boolean rows of cells $`-2,-1,0,1`$. Eliminate their quadratic columns by field row operations and impose all resulting affine equations. The total number of independent restrictions including the anchor is six for a long link and five for a short link. Check that no block outside $`[-3,1]`$ is constrained, and that the prescribed option becomes one.
2. Compute ranks of all Boolean rows with and without their constant and linear terms. For the long anchor both ranks are $`18n-26`$. For the short anchor both are $`18n-20`$. These checks use all signs and all three totals for lengths five through ten. At eleven use all signs except for fixing indices three and four to one, for a reason given below. This is 7,584 checks per anchor.
3. For a centre $j$ with $`[j-2,j+2]`$ disjoint from $`[-3,1]`$, restrict the quadratic columns to those five free blocks. Only the seven cells $`[j-2,j+4]`$ can contribute. They have rank 82, falling to 64 upon removing the eighteen rows of the central cell. The [certificate](../experiments/refuting_the_missing_flux_with_unrestricted_ternary_offsets.py) checks all 128 adjacent weight lists. In this window the offsets needed for cell $i$ use only $`w_{i-1},T_{i-1},T_i`$ with both totals zero. The check depends on no other charge.

Here and in step one mixed quadratic columns are divided by two, an invertible rescaling. For lengths above eleven, in any combination with zero quadratic part the third check forces all coefficients off cells $`[-5,3]`$ to vanish. What remains uses blocks $`[-7,3]`$ and weights $`[-6,2]`$. These eleven blocks remain distinct, and the restrictions in step one are identical up to an invertible change of free coordinates. The two omitted weights in the length-eleven test do not appear. Thus the two ranks being equal at eleven suffices to show the remaining affine part vanishes for every length.

The resulting span contains no nonzero affine row. All pair products are in it because on a sum-one triple the three Boolean rows give the three sums of two pair products and two is invertible. In any cap-two derivation a parent used for multiplication has degree at most one, so its substituted image in the span is zero. Induction handles arbitrary reuse, as in [the formal closure invariant](../lean/QuadraticProofInvariantAfterAnchoringATernaryLink.lean). Consequently there is no quadratic native refutation. The slope simulation transfers that lower bound. Dropping the anchor cannot make a quadratic proof possible.

## Short cycles and all other requests

Here is the reproducible finite argument for five through seven cells. It covers arbitrary affine measurements of the exterior readings on the positive system, and the original single-option tests after the two reversals.

First parameterize $`w_i=c_i-t`$. Replacing the parameter by $`t-c_0`$ subtracts $`c_0`$ from all types and adds $`nc_0`$ to $S$. Translate the cells so that $`T_i=t+S[i=0]`$ in the new coordinates. This is possible since the desired differences of totals sum to zero and are independent of $t$. The offset formulas then recover the entire positive instance. Allow cyclic rotation followed by this same normalization and take one representative per orbit. No reflection or negation of the internal twist is assumed.

Try the three values of $t$ and all $`3^n`$ jump vectors. Impose the products and total, integrate from $`b_{-1}=0`$ and record all readings. Translation-invariant measurements that may see a free long coordinate are, up to constants, the projective rows of

```math
(T_0,b_0,\ldots,b_{n-2})
```

with a nonzero coefficient after the first position. Scale the first nonzero coefficient to one and test all three targets. The common translation is fixed here by replacing every reading by its difference from $`b_{-1}`$. This affine substitution works on conserved variables before any case analysis. For each miss run formal closure on the projected products with $`T_0=t+S`$ and the field equations. Thus the computation includes the constant $S$ in the measured row. The [finite test](../experiments/isolating_all_ternary_readings_that_miss_a_value_on_short_and_long_links.py) gives the following counts.

| Cells | Charts | Charts with a miss outside the flux | Such projective row and target misses | Refuted at two | First refuted at three |
|---:|---:|---:|---:|---:|---:|
| 5 | 51 | 22 | 78 | 0 | 78 |
| 6 | 138 | 12 | 70 | 4 | 66 |
| 7 | 315 | 0 | 0 | 0 | 0 |

The four quadratic exceptions cannot be physical triples. In coordinates $`(T_0,b_0,\ldots,b_5)`$, restoring the last coefficient by translation invariance, their directions up to scale are

```math
(0,1,2,1,2,1,2),\qquad (1,2,2,2,2,2,2).
```

For three summands to touch six distinct long coordinates after replacing the short readings requires three short summands using disjoint pairs. This gives zero flux coefficient and six identical long coefficients. Neither displayed row qualifies. Consequently **every** missed physical triple takes exactly three on the projected scalar system as well. Positive and crossed projected trials substitute into each other by the affine translation in the rejoining step, with the same local differences.

The same degree holds if the three option indicators of just the prescribed reading are restored to the projected system. Write $L$ for that reading, $v$ for its demanded value, and include the actual definition $`I_a=1-(L-a)^2`$ for each option. If only $`I_v=1`$ is imposed, multiply $`(L-v)^2=0`$ by $`L-v`$ and apply the field equation at degree three to recover the reading pin. Conversely, the scalar pin gives the defining equations with all indicators specialized to their required constants at degree two. The Boolean, total and pair equations then hold identically. Thus adding these names cannot supply a quadratic shortcut.

For the physical tests take each missing sum of three link readings with at least two distinct links, excluding the flux triples. Pick a requested summand leaving two different tails. There are 204 and 140 missing multiset-target pairs at lengths five and six, giving 404 and 268 choices after selecting the requested summand. These counts keep all link positions in each representative.

For the native lower bound work after rejoining with the normalization. The cell translations used above change the normalization constant and the target by known amounts. Use the remaining common translation to put the sum of the two selected tails at zero. This leaves the triple sum unchanged. Cross the two tails, exchanging their offsets, to realize this normalization with $`\Delta=0`$. This step transfers at cost two, with all three options retained. On **all 672** such crossed trials, eliminate the affine equations and form the full quadratic closure, multiplying each affine consequence by each free variable until stable. None contains one. The packed procedure also rechecks every allowed multiplication on its final low pivots. Thus the projected upper bound and the native lower bound give degree exactly three on both native options and slopes in every physical case.

For a physical exception take five cells, $`S=0`$ and $`c=(0,0,0,1,1)`$. Cross $`a_0,b_4`$ with the corresponding offsets exchanged, and ask for colour two on $`a_0`$. The triple is $`2a_0+b_4`$, outside the flux family. The actual 450-clause requests −154 and −107 are rejected and both alternatives have verified words.

## Costs and scope

The [degree-four import of all native totals](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md#the-fourth-degree-suffices-on-every-table) and the [alternating cubes](before-counting-a-signed-colour-once.md#what-cap-three-misses-on-the-existing-signs) give exact degree four on the printed clauses with the single requested option. Every pure row meets each edge at most once. Acquisition of a square order and construction of a positive word are separate problems. The proof assumes the displayed ordered chart for the classification. The original signed tests use the public reader.

The checks include 480 flux values on random balanced offsets, and both signs of six more densely shifted cycles, varying $`\Delta`$ through the field and testing all three true or false answers each time. At 66 cells, 93 ordinary offsets are nonzero. On large cycles the proof uses only a linear number of propagations after the fixed local derivations and linear elimination. Expanding each affine multiplier in the original variables and writing the resulting bounded-degree rows costs polynomial work. The witness comparison grants the known width test. This does not decide several requests simultaneously or a general signed cover.

Run both Python files linked above with Python 3.14 from the experiments directory. The two declarations in `ClosingACycleOfWeightedTernaryImplications.lean` use Lean 4.19 and mathlib `c44e0c8e`, after building `DegreeOfAnEditedHallLine`, `AffineSubstitutionInPolynomialCalculus` and `TwoFilledColoursOnOnePureRow`. Both pass `--trust=0` with `propext`, `Classical.choice` and `Quot.sound`. The local rank certificates and finite classification are executable Python checks outside Lean.
