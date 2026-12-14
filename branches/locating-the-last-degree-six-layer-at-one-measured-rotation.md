# The last degree-six layer at one marked prism rotation

Family 947. Consider one [numbered two-route prism](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) with the supplied frame pins, disjoint signed pair observations and two unobserved names. Recover one conflict graph. The marked cell chooses the rotation $00$ exactly when neither of two adjacent positive flags is occupied. Both endpoints count as distance zero. After deleting inactive flags, assume degree at most six at every vertex at distance at most $h$ from the nearer endpoint. Count distinct positive neighbors, including those just outside the ball. Degrees **beyond** the ball may grow with the input.

**Decision at fixed radius.** Put $`A_0=B_0=1`$ and
```math
(A_{j+1},B_{j+1})=((A_j+B_j)^5,A_j^5),\qquad
p_j=\frac{2B_j}{A_j+2B_j},\qquad W_h=|p_h-p_{h+1}|.
```
A polynomial-time classical draw has total variation strictly less than $`W_h/2`$, including heat and discretization. For **every smaller fixed positive tolerance**, obtaining such draws and relatively approximating the number of independent sets reduce to one another by randomized polynomial-time oracle reductions. This holds for either the measured pair law on the two untouched names or just its XOR. With a bipartite conflict promise the equivalent count is $`\#\mathrm{BIS}`$. The hard direction already works with unit activities, one contact per simple edge and one connected graph.

| Degree bound through distance | Worst width $`W_h`$ | Consequence at error $1/4$ |
|---:|---:|:---|
| 7 | .50021716418688… | Relative counting comparison |
| 8 | .49609280466973… | Classical polynomial draw |

The eight-layer upper bound follows already from [the weighted calculation](covering-degree-six-weighted-rotation-odds-at-the-two-name-prism-marker.md) at 0e891213. That argument also compares two completions of the same induced ball. Here even a **global** algorithm at a strictly smaller error gives the count reduction. The other new step is the endpoint guarantee on the actual finite-temperature file. The [earlier connected comparison](connected-unit-counts-from-a-prism-edge-with-equal-neighborhoods.md) lets two separate old shores compete. Here both banks coexist in one ground shore. The [bipartite mirror comparison](reading-one-both-absent-rotation-on-bipartite-untied-prism-cycles.md) at ab7a3d9c puts arbitrary degrees immediately beyond the roots. It supplies the bisection method and the two-root normalization. The depth calculation and a small correction for eliminating repeated contacts are needed here.

## A finite improvement over the exact width

Use [ReceivedJoin](../experiments/receiving_colored_prism_joins_from_numbered_measurements.py) then [RotationFactors](../experiments/rotations_of_two_routed_colors_at_ranked_prism_joins.py) as in the weighted calculation. The receiver recovers the triple incidence, marker and physical inversion. Merged flag circuits with different conflicting nominations are forced vacant. A binary contact contributes the single allowed rotation for each of $00,10,01$. Each unary attenuation costs one cell. Thus at $k$ cells there are at most $2k$ flags, with positive activities $`\lambda_v=2^{-j_v}`$ and $`\sum_v j_v\le k`$. At the floor the occupied flags have the independent-set law weighted by their activity product. The first untouched bit is fair, and the second differs from it by marker membership XOR inversion. This uses the same number of physical lifts per logical ground word. We retain the [earlier coin](when-a-two-route-prism-marker-needs-no-completion-count.md) for every other rotation and for forced cases, with its quarter guarantee only.

For the positive marked edge $xy$, let $`R_x`$ be its first endpoint's occupation odds with $y$ removed, and similarly for $`R_y`$. Their shared denominator is the total weight on the graph without either end. Thus marker membership has probability $`1/(1+R_x+R_y)`$. At each vertex in the induced residual graph use
```math
R_v=\lambda_v\prod_{i=1}^d (1+R_{u_i})^{-1}.
```
The child $`u_i`$ is evaluated after deleting $v$ and its earlier neighbors. This is the chain rule for vacancy, even with overlapping neighborhoods or cycles. During the first $h$ levels and at their boundary there are at most five children by the degree promise and deletion of the parent. The unrefined terminal interval is $`[\lambda_v/32,\lambda_v]`$. Neither calculation uses an assumption about degrees beyond that boundary.

By [the two-end power inequality](covering-degree-six-weighted-rotation-odds-at-the-two-name-prism-marker.md#sharp-continuous-bound), based on [Weitz, STOC 2006, Lemma 4.2](https://www.drorweitz.com/ac/pubs/ind_from_tree.pdf#page=12), these intervals propagate to width at most $`W_h`$. The regular unit ratios are the two successive $`B_j/A_j`$ at $j=h,h+1$. The same bound includes marked activities summing to less than one by interpolation with the zero interval. The exact bound will pay for a physical coin even when there is no fixed margin to spare.

* Stop with the exact activity if a residual vertex has no child. Otherwise, at depth $h$, take the first child $u$ after deleting $v$. Its odds are at least $`\lambda_u 2^{-d_u}\ge2^{-3k}`$, where $`d_u`$ is its actual remaining degree. Indeed every subsequent conditional vacancy has probability at least one half. Replace the upper endpoint by $`\lambda_v/(1+\lambda_u 2^{-d_u})`$. The drop is at least $`\lambda_v2^{-3k-1}`$. The lower endpoint can be raised to $`\lambda_v2^{-d}`$.
* Propagate this one improvement up the path. All interval inclusions have the same favorable direction at each step after swapping lower and upper. A change $`\Delta`$ in one child changes the corresponding endpoint by at least $`\lambda_v\Delta/64`$, since at most four other reciprocals occur and $`(1+x)(1+y)\le4`$ for ratios in $`[0,1]`$. At the final marker the change is at least one ninth as large. The vertices of the selected path are distinct, so their product of activities is at least $`2^{-k}`$. The path uses at most $k$ edges. The drop in width is at least $`2^{-4k-6h-5}\ge 2^{-10k-5}`$.
* Without such a path both root evaluations are exact. In this case there is more than enough room. The regular lower and upper ratios stay respectively at most $1/10$ and at least $3/5$ by induction under $`z\mapsto (1+z)^{-5}`$, so $`W_h\ge25/66`$.

The [implementation](../experiments/two_arms_before_an_unrestricted_prism_bank.py) checks the entire degree promise on the recovered graph. It intersects the answer with the earlier bounds, applies the inversion, rounds the midpoint down on the $12k+12$ bit grid and draws the fair mate. With $N$ free bundles the positive-gap mass is at most $`2^N q\le2^{-13N-217}`$ at registered temperature. Thus rounding and heat cost less than $`2^{-12k-11}`$, strictly below half the width improvement. Acquiring the file and checking the ball take polynomial work. Each of the two unfoldings has at most $`\sum_{i=0}^h5^i`$ vertices, each requiring polynomial-bit arithmetic at fixed $h$. Malformed or unpromised candidates can be declined.

## Two independent banks in the same graph

Start with an arbitrary simple graph $G$ on $n$ vertices after removing isolates, restoring their factor two each at the end. An empty remainder is immediate. Write $Z$ for its independent-set count, used only in the analysis. In the general case put $D=V(G)$ and $`A=\varnothing`$. For a bipartite request take the two parts $A,D$, meeting each component. Put $`a=|A|`$, $`d=|D|`$.

Use the edge $xy$ and grow a full five-child tree of height $h+1$ from each endpoint. On **each** arm independently perform the following operations.

1. Add an independent bank of $t$ vertices, each adjacent to every leaf.
2. Take $r$ fresh copies of $G$. Join every bank vertex to every copy of $D$.
3. When $A$ is nonempty add one extra vertex adjacent to every copy of $A$. This supplies a second contact to degree-one vertices without repeating a single conflict.

For $`r,t\ge2`$ the resulting simple graph is connected with minimum degree at least two. The extra vertex preserves bipartiteness, since $D$ may be placed on the leaf side and the extra vertex on that same side. All vertices through distance $h$ have degree exactly six. The first unrestricted degree occurs at distance $h+1$.

There are two possibilities in an arm. With the bank empty, the attachment beyond the tree has weight $Q$. With it nonempty, the tree sees only vacant leaves and the attachment has weight $W$. Explicitly
```math
Q=Z^r+\mathbf{1}_{a>0}2^{rd},
\qquad
W=(2^t-1)(2^{ra}+\mathbf{1}_{a>0}).
```
The extra terms arise when the additional vertex is occupied. In that case all copies of $A$ are vacant. Copies of $D$ are free in the empty-bank branch and forced vacant otherwise. There is no extra vertex for general $G$.

Write $u,v$ for the root-vacant and root-occupied weights in one arm before the marked edge. Then
```math
(u,v)=Q(A_{h+1},B_{h+1})+W(A_h,B_h).
```
The occupied-occupied combination is forbidden. Thus the root state counts for $00,10,01$ are $u^2,vu,uv$, giving floor XOR probability $2v/(u+2v)$ with the inverted marker. This normalization includes arms in different bank states. Mixing the values $`p_h,p_{h+1}`$ using only the two attachment weights would miss the vacant-root factors.

### Cells, names and total size

Let $m$ be the number of input edges and $`L=\sum_{j=1}^{h+1}5^j`$. The displayed construction has
```math
2(1+L+nr+t+\mathbf{1}_{a>0})\ \text{flags},\qquad
k=1+2\big[L+r(m+a)+t(5^{h+1}+rd)\big]\ \text{cells}.
```
Use [unit_contacts](../experiments/unit_independent_sets_with_a_both_absent_prism_marker.py) with $xy$ first. Each flag's successive nominations form a circuit. The two nominated rotations in a cell are distinct. The all-vacant assignment selects the marked rotation and gives the required default without knowing $Z$. The [physical compiler](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md) takes $V=81k$ service variables, $`M=6\lceil(3+3V)/6\rceil`$ old edges, $N=38M/3$ free bundles, $90N$ frame pins and $30(2+4V)+14$ measurements on disjoint named pairs. Each signature and its completion uses the original orientation. At the floor each compatible choice has the common service factor $`2^V3^{M-3V}`$ and the common named factor $`2^{29N-29(2+4V)-14}`$. Both cancel. The physical files at full strength charge $(7(2N+31)+6)N/2$ pivots with 570 or 750 clauses each. Constructing and reading the full files is polynomial at fixed $h$. The asymptotic reduction allows these very large constants.

### Recovering an unknown count

Set $`C=\lceil\log_2(A_{h+1}/A_h)\rceil`$ and use $t=C+j$. This integer is computed by bit lengths and one shifted comparison. Let $`F=r\log_2(Z/2^a)`$, which lies in $`[0,rd]`$. For every positive $j$,
```math
2^{F-j-2}
\ \le\ R=\frac{QA_{h+1}}{WA_h}
\ \le\ 2^{F-j+2}.
```
Indeed $Q/Z^r$ is between one and two since $`Z\ge2^d`$ in the bipartite case. The factor $`W/2^{t+ra}`$ is between one half and two. Rounding $C$ only decreases the ratio relative to the ideal offset, by at most a factor two. The odds $v/u$ are the average of the two pure odds with weights $`R:1`$. The readout $`z\mapsto2z/(1+2z)`$ is 2-Lipschitz. Thus $`j\le F-b`$ gives XOR probability within $`2^{3-b}`$ of $`p_{h+1}`$, and $`j\ge F+b`$ gives the corresponding bound at $`p_h`$. Which is higher depends on parity.

For requested relative error $`\epsilon`$ and failure probability $`\eta`$, both in $(0,1)$, grant a fresh sampler at TV error $`\rho\lt W_h/2`$ and choose fixed rational $`0\lt s\le W_h/2-\rho`$. Use the [mirror bisection](reading-one-both-absent-rotation-on-bipartite-untied-prism-cycles.md#from-a-fixed-error-to-a-relative-count) with
```math
2^{3-b}\le s/4,\quad b\ge3,\qquad
r=\lceil 8(b+1)/\epsilon\rceil,\qquad
J=\mathop{\mathrm{bitlength}}\nolimits(rd).
```
The heat contribution is below $s/4$ since $`N\ge r`$. Outside the ambiguity band the sampler mean is on the correct side of the midpoint of $`p_h,p_{h+1}`$ by at least $s/2$. Compare the mean of $`\lceil 2\mathop{\mathrm{bitlength}}\nolimits(\lceil J/\eta\rceil)/s^2\rceil`$ fresh XOR bits to this midpoint. Hoeffding's inequality and a union bound pay at most $`\eta`$ over the adaptive search. Use sentinels $0,rd+1$ and move the lower one to $j$ if the test favors $`p_{h+1}`$. After at most $J$ comparisons the lower sentinel $`\ell`$ differs from $F$ by at most $b+1$, allowing arbitrary responses inside the band. The lower sentinel never exceeds $F+b$, and the upper never falls below $F-b$.

Use the earlier integer root operation to round $`2^{\ell/r}`$ down on a grid of spacing $1/r$. The exponent error is at most $`\epsilon/8`$, and the true normalized count is at least one. Hence rounding and exponent errors together give relative error less than $`\epsilon`$. Multiply by $2^a$ and restore the isolates. This is the algorithm in `Comparison.estimate`. Its query is the complete signed clauses, pins, measured pairs and actual tap. No decomposition or count is given to the sampler.

Conversely attach $`j_v`$ private leaves to vertex $v$. Summing each leaf gives the desired activity up to a common power of two and preserves bipartiteness. The ratio of the independent-set count after deleting $x,y$ to that before deletion is the $00$ probability. Leave the new leaves in both counts. Relative estimates of both counts within $`\rho/32`$ with individual failure at most $`\rho/16`$ suffice after clipping and rounding to within $`\rho/8`$, since the numerator is at most the denominator. Allow $`\rho/4`$ for heat. For the finitely many smaller sizes where the heat bound exceeds this allowance at fixed positive $`\rho`$, direct enumeration of the calibrated law followed by sufficiently precise dyadic rounding suffices. Apply the physical inversion and add the fair first name. This direction makes no promise of a complete conditional exterior.

For general graphs the lower reduction already implies a bounded-error decision for independent set given such a sampler. For example replace each vertex of an $n$-vertex request by $n+4$ mutually independent twins and each edge by the complete cross conflicts. Each occupied original vertex contributes $`2^{n+4}-1`$ possibilities. An independent set of size at least $l$ gives a count at least $`(2^{n+4}-1)^l`$, while a negative instance has count at most $`2^n(2^{n+4}-1)^{l-1}`$. Relative error $1/4$ separates these bounds. A uniform efficient quantum sampler at the smaller tolerance would therefore put NP in BQP. Under the external premise $P=BQP$ this would imply $P=NP$. Such a sampler has not been established. The bipartite comparison alone gives no such claim.

## Checks on the comparison

The [integer checker](../experiments/check_arm_layers_and_root_comparisons_on_weighted_prism_graphs.py) at bea72d90 evaluated 3,735 dyadic intervals against direct subset sums. Twenty reduced scalar tests counted the expanded graphs by vertex deletion and recovered the unit rotations. In two further height-one controls the 571-cell five-cycle and 531-cell bipartite six-cycle gave a valid enclosure at their specified radius. Asking for the next radius, the previous fixed-depth reader and the exact pendant/twin reader all declined.

At $h=7$ the offset is 327050. The following are compact integer calculations with 128 copies. They do not enumerate the hundreds of billions of cells or call a physical sampling oracle.

| Graph | $Z$ | $a$ | Bank sizes | XOR at the three sizes |
|---|---:|---:|---|---|
| Five-cycle | 11 | 0 | 327472, 327492, 327512 | .60253225, .44630837, .10231636 |
| Six-cycle | 18 | 3 | 327179, 327199, 327219 | .60253225, .44204415, .10231632 |

At $s=1/10000$, take $b=19$. With $`\epsilon=1/5`$, $`\eta=1/100`$, $d=6$ the schedule charges 800 copies per arm and at most 13 comparisons of 2,200,000,000 fresh draws each. The finite search check exercised 378 adversarial threshold paths on the integer normalized counts through six bits. The large sampling schedule is a polynomial bound only.

[LastDegreeSixLayer](../lean/LastDegreeSixLayer.lean) at 3e8906fc checks the individual propagation step `path_step`, terminal conversion `read_gain`, independence calculation after joining two identical arm sums `joined` and contaminated ratio estimate `compare`. Lean 4.19.0 with mathlib c44e0c8e passed `lake env lean --trust=0 -DwarningAsError=true` on all four with only propext, Classical.choice and Quot.sound. The graph induction, threshold reduction and physical interpretation are separate arguments. The checker and the Lean file both passed in the clean 3e8906fc archive.

## The ninth versus the tenth incident edge

Keep the degree bound six through distance **seven**. Limit degree to $D$ at distance **eight** only, with no restriction farther out. The quarter guarantee holds for $D=9$. The relative count comparison applies already at $D=10$.

For a general last distance $h$ and fixed $`D\ge6`$, change only the initial pair of bounds to $`L_0=2^{1-D}`$ and $`U_0=1`$. Continue with the five-child recurrence. In the weighted proof the depth-zero normalized ends are still both equal to the activity. The sequences remain nested since $`L_1=1/32\ge L_0`$ and $`U_1\le U_0`$, so the admissible exponent $L(1+U)/(U(1+L))$ remains nondecreasing. The condition $`4LU\le1`$ holds initially and follows from $`L\le(1+U)^{-5}`$ thereafter. Thus the same width proof applies. The finite strict improvement also survives. Only the terminal may have more than five children, and this step uses the first remaining neighbor for its upper improvement. All ancestors have at most five children. The final cap is checked on **graph distance**. A longer unfolding path returning to a smaller distance encounters the stricter bound.

For the lower direction retain every vertex through depth $h$. Give each terminal $D-1$ bank-facing leaf children. An empty bank uses the pair obtained by starting at $`(2^{D-1},1)`$ and performing $h$ regular five-child updates. A nonempty bank still uses $`(A_h,B_h)`$. These replace the two pairs throughout the same comparison, including the offset and midpoint. In the size formula replace the final $`5^{h+1}`$ by $(D-1)5^h$ in both the tree and the bank links. The parameter `outer_degree` implements this on both the drawing and the reduction side, with default six.

| $D$ at distance 8 | Offset | Absolute difference of pure XOR probabilities |
|---:|---:|---:|
| 9 | 2,799,074 | strictly between .499793720248 and .499793720249 |
| 10 | 3,189,137 | strictly between .500008308749 and .500008308750 |

The integer test checks the two strict enclosures by cross multiplication. For each cap it also checks two reduced-depth bipartite wirings by deletion, including rejection at the preceding cap. At ten the six-cycle at 960 copies per arm and bank sizes 3,190,236 and 3,190,284 gives floor XOR .1025242658… and .6025324621…. The larger wiring has 22,450,068,435,931 cells. For quarter error, $s=1/250000$ allows $b=23$. At the preceding $`\epsilon,\eta`$ this comparator uses up to 12 rounds of 1,375,000,000,000 samples. Again only the counts, precision and query sizes were computed at this scale.

## Same two names on both physical layouts

[Numbered check](../experiments/check_mirrored_bank_attachments_from_numbered_prism_pairs.py). These two cases use **reduced** height zero with one child per root and one copy per arm. The first has two bank vertices and one vertex beyond them. The second has a single bank vertex adjacent to both endpoints of a further edge. Both use 11 cells, 33,896 free bundles, 3,050,640 pins and 106,994 comparisons. They are finite checks of the two-root formula. The original exact table and the earlier eight-layer coin both work here.

The packed loader used shuffled signed clauses and the received names, pins and pair targets. On each layout it held the printed rows, frame and tap fixed while changing the pairs. Neither the graphs nor their degrees or identities are supplied to the decoder. Each base file uses one repeat, with the variable costs charged by multiplicity at the registered $2N+31$ repeats. The two SHA-256 digests in order are `116b657c5f0b7f6f9c4f04eedfeca757801f891fa841c55820518a2466370b6c` and `09c12a8eda91da5011ce385c170bac23d66f16bacbb56f12e6f38dc2ee3cb332`.

| Layout | Base clauses | Tap | First repaired costs | Second repaired costs |
|---|---:|---|---|---|
| Bare | 125,584,680 | 59178007, 64284347 | 1639432864, 1639161572 | 1636584298, 1634820900 |
| Decorated | 165,243,000 | 88553408, 89476866 | 1651234319, 1651234319 | 1650759558, 1645333718 |

The marked-edge counts in absence, presence order were $70,49$ and $56,49$. The recovered inversion therefore gives floor XOR-one probabilities $10/17$ and $8/15$. The depth-zero membership intervals $`[5/13,1/2]`$ and $`[3/7,1/2]`$ already certify the quarter target. The deeper computation gets the exact floor values before rounding. The sector order in the price table is XOR one, then zero. Eight named draws and their eight deterministic repairs passed the signed pin and comparison checks, with unchanged taps. All repaired costs lie below $362085800220/16$. The repairs certify passage only. They are separate from the two-bit sampler. The physical replay used the original uniform-cap code at bea72d90. The later optional cap in 626ac677 retains the same default.
