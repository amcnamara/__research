# Two untouched targets at seven prism contacts

Family 947, December 13 UTC. Pilot `a7b271ff`. [Reader](../experiments/two_untouched_targets_at_seven_prism_contacts.py) · [Rational comparison](../experiments/joint_interval_for_two_untouched_prism_targets.py) · [Lean](../lean/TwoFreePrismReferences.lean) · [Label checks](../experiments/check_two_untouched_targets_at_seven_prism_contacts.py) · [Named checks](../experiments/check_two_untouched_targets_on_numbered_prism_measurements.py)

## The remaining placement at seven

Use the [numbered three-cycle prism](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) with one exceptional triangle and a fixed ordinary flag targeting two distinct surviving closed orbits. After removing forced vacancies and merging parallel exclusions, suppose the simple closed graph has maximum degree six. At most seven distinct surviving closed orbits meet the paths, with arbitrary repetitions. **When neither marked endpoint is touched**, a classical polynomial sampler of the two named bits has total variation less than $0.2492$ on either sign at the calibrated temperature.

The [six-contact reader](six-contacts-with-an-untouched-closed-prism-endpoint.md) only needs one missed endpoint. At seven, [touching one endpoint](seven-prism-contacts-with-one-target-untouched.md) already suffices for the counting reduction. That comparison uses the occupied alternative disappearing on the touched side. The present sampler allows both occupations on every legal key. It makes no assertion about full words, arbitrary precision or general coupled colorings. Both project objectives remain open.

## Three ways of weighting the same rows

Grant the [closed-endpoint key decomposition](six-contacts-with-an-untouched-closed-prism-endpoint.md#leave-one-endpoint-free). Let $G$ be the closed graph, $C$ the contact set, and $v,w$ the two targets. They are adjacent. Every legal key consists of a boundary choice and suffix lengths, and determines a deletion mask $`F\subseteq C`$. Retain its multiplicity in every sum. In $G-F$ put

```math
 b=Z(G-F-v-w),\qquad
 L=Z(G-F-w)=b(1+x),\qquad R=Z(G-F-v)=b(1+y).
```

Here $Z$ counts independent sets, $x$ is occupation odds at $v$ with $w$ removed and $y$ is the corresponding odds at $w$ with $v$ removed. Neither endpoint is forbidden by a key. The three joint states at a row have counts $b,bx,by$. Our objective is

```math
 P_{00}=\frac{\sum b}{\sum b(1+x+y)}.
```

Use reference mass $L$, $R$ or $`\sqrt{LR}`$. For each choice take the corresponding divisor

```math
 d(x,y)=1+x,\quad 1+y,\quad\text{or}\quad \sqrt{(1+x)(1+y)}.
```

Each count $b$ is reference mass divided by $d$. A common unknown global scale on each reference cancels in the probability. The geometric choice therefore requires no comparison of the two global scales.

For any trial probability $`t\in[0,1]`$ the residual per unit of reference mass is

```math
 E_d(t,x,y)=\frac{1-t(1+x+y)}{d(x,y)}.
```

It decreases in either odds coordinate. With the first reference it is $(1-ty)/(1+x)-t$, where $`y\le1`$. Swap endpoints for the second. For the third, while the numerator is nonnegative the residual is the geometric mean of the first two. While it is negative it is minus the geometric mean of their absolute values. The signs agree, so both monotonicities persist across zero. It follows by testing the quotient at its current value that taking both lower odds gives an upper probability, and both upper odds gives a lower probability, all else fixed.

## Why another depth helps

A direct extension of the previous vacancy envelope to seven contacts fails as a proof. On two relaxed rows where the two endpoints have the same vacancy interval within each row, geometric and unilateral weights coincide. Write the two intervals as $`[p,q],[a,b]`$ and choose the ratio of their upper-estimate masses to be $r$. The extreme change in mass ratio permits the following gap at $K=1.6311^7$.

```math
 \frac{rq+b}{r(2-q)+2-b}
 -
 \frac{rp+Ka}{r(2-p)+K(2-a)}.
```

Choosing the previous breakpoint against its leftmost corner gives $`0.509615\ldots`$ at $r=(94/6)(2-b)/(2-q)$. Even comparing two transformed vertices of the old odds chain gives $`0.503140\ldots`$ at $r=1.735(2-b)/(2-q)$. The second computation is only a pair test. Neither asserts that these extreme bounds or their simultaneous weights occur on a graph.

Grant the [35-level unit vacancy proof](six-contacts-with-an-untouched-closed-prism-endpoint.md#local-vacancy-bounds). After deleting the opposite endpoint, every root has at most five children, and so does every descendant. Let $p,q$ denote lower and upper vacancy endpoints. Recall the constants

```math
 D=2.6,\quad P=.57655,\quad Q=.94013,\quad
 B=Q-DP,\quad z=(1-Q)/(1-P).
```

At depth 35 the upper boundary is $`\min(Dp+B,1-z+zp)`$ on $`1/2\le p\le1`$. At the next depth, pad missing children by $(1,1)$. Products of five child vacancies give the two parent odds endpoints $l,u$. The admissible pairs lie below the upper convex chain of coordinatewise products of five of the three upper vertices, permitting repetitions. This follows by increasing child upper endpoints and using separate affinity on every segment. The old `HULL` has seven vertices. Lower and upper parent vacancy bounds are $1/(1+u),1/(1+l)$.

For either additional line $`q\le a p+b`$ with $`a>0`$, test the following condition on the upper odds chain.

```math
 \bigl(a+b(1+u)\bigr)(1+l)-(1+u)\ge0 .
```

As smaller $u$ only raises $p$, testing on the upper chain suffices. On a segment of increments $`\Delta l,\Delta u`$, the polynomial in the interpolation parameter has quadratic coefficient $`b\Delta l\Delta u`$. Test both endpoints and any interior minimum by discriminant.

1. On the six old segments at depth 36, $(a,b)=(9,-4)$ passes. Thus at $p=1/2$ the upper endpoint must also be $1/2$. Intersect the new line with the old two to obtain four upper vertices, including the dummy $(1,1)$.
2. At depth 37, take the five-child products again. Their upper convex chain now has eight vertices. On its seven segments $(a,b)=(.05,.923)$ passes.
3. Greater depth only narrows a vacancy interval. Also $`q\le32/33`$ at a real vertex of remaining degree at most five. The resulting upper boundary for the marked endpoint is

```math
 q\le\min(9p-4,Dp+B,1-z+zp,.05p+.923,32/33).
```

It has five relevant vertices including the left endpoint and the start of the last horizontal segment. The reader uses the same interval for a target in either role, stopping as soon as **both** the eight-vertex odds chain and this vacancy bound hold. This works by depth 37 independently of the size of $G$.

## The three width certificates

Take lower odds $x,y$ and upper odds $X,Y$ for a particular key. Write $r$ for an upper probability and $W=.4982$. Assume $`W\lt r\le1`$, since otherwise the desired bound is immediate. Consider any two allowed reference lists giving the upper and lower choices. Allow a common rescaling so that the ratios of lower-choice to upper-choice reference mass are in $`[1,K]`$. Rounding and this rescaling are checked below.

For all $`s\in[1,K]`$ we can choose a common $`\alpha\ge0`$ depending only on $r$, such that at every row

```math
 \alpha E_d(r,x,y)\le s E_d(r-W,X,Y).
```

For $d=1+x$, put $p=1/(1+X)$ and $q=1/(1+x)$. This is precisely the [previous slope test](six-contacts-with-an-untouched-closed-prism-endpoint.md#compare-any-two-choices-of-weights)

```math
 \alpha[q-r(1+qy)]\le s[p-(r-W)(1+pY)] .
```

Its violation is separately affine in $(p,q)$ and $(y,Y)$ and becomes worse with smaller lower bounds or larger upper bounds. On the five vacancy vertices times the eight odds vertices, the exact comparison checks all 40 individual rows and 201 relevant pairs of roots. The arithmetic uses the same `certify_box` as at six. The existence of a single slope follows by comparing every lower slope requirement with every upper requirement.

Both targets satisfy the same estimates. Exchanging them proves the second inequality for **the very same slope**. To obtain the geometric statement, put $`A=\alpha(1-r(1+x+y))`$ and $B'=s(1-(r-W)(1+X+Y))$. The two inequalities give

```math
 A\le B'\frac{1+x}{1+X},\qquad
 A\le B'\frac{1+y}{1+Y}.
```

The geometric mean of the positive ratios is between them. Multiplying by $B'$ may reverse their order, but preserves the between relation. This proves the geometric case for all signs. Multiplying by each upper-choice reference mass and summing now proves a lower probability at least $r-W$, since the upper residuals sum to zero. This is the operation formalized in `transport` at `b67f7e44`. The new Lean lemmas `decrease` and `geometric` address the endpoint monotonicity and the signed combination.

### Reference computation and rounding

For $L$, take the scale $`\sqrt{Z(G-w)Z(G-C-w)}`$. Estimate $L$ divided by this scale as in the [ordered deletion computation](six-contacts-with-an-untouched-closed-prism-endpoint.md#weight-uncertainty). Use the analogous scale for $R$. At most seven ordered contacts per reference use the previous contact interval factor $1.631$. Each endpoint before square root rounding is between $`2^{-7/2}`$ and $`2^{7/2}`$ after taking the root. Round outwards on grid $1/A$ with $`A=2^{18}`$. The rounded lower bounds still exceed $1/12$.

For the two unilateral choices, divide that weight by the corresponding $1+x$ or $1+y$, and again using $X,Y$ for the opposite bound. For the geometric choice take the square root of the product of these two divided weights. Before this last rounding it exceeds $1/24$. Use grid $1/J$ with $`J=2^{20}`$. These last rounded weights may be treated as scaling the geometric **reference** by factors in $`[1-24/J,1+24/J]`$ even though the divisor used for the two extreme probabilities differs. The slope proof permits arbitrary positive upper and lower reference lists with the required relative spread. Each row's ratio between an upper-choice and a lower-choice reference, in either direction, is at most

```math
 1.631^{7/2}\frac{A+12}{A-12}\frac{J+24}{J-24}.
```

Indeed this follows separately for the two unilateral reference lists before the last rounding and hence for the geometric mean. The square is at most $`30.711216\lt K`$. This justifies the common normalization used above, including when a key has multiple copies.

Use the [prefix optimization by sorted row ratios](six-contacts-with-an-untouched-closed-prism-endpoint.md#leave-one-endpoint-free) for both extremes of each choice, with numerator coefficient one and denominator coefficient $1+x+y$ or $1+X+Y$ on the divided weights. Each interval encloses the true probability and has width at most $W$. The reader intersects the three intervals. The unilateral method by itself suffices for this guarantee.

### Acquisition and output

`draw_numbered` uses the [received join](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) on the numbered clauses, pins, signed pairs and named tap. The geometry and key scan come from the six-contact reader. The modified hooks retain the earlier reader's limits and defaults. Check one exceptional triangle, surviving degree at most six, at most seven contacts and neither target touched. On failure the reader may decline. It needs no separate order, counts or graph.

There are polynomially many suffix triples and at most 128 grouped masks. Each mask costs at most 14 ordered deletions and two endpoint queries. The tree depth is a large constant. Even with exact internal fractions the number and bit sizes of arithmetic operations per tree are bounded by constants, besides the polynomial cost of graph access. Sorting and summing with the input multiplicities have polynomial bit cost.

Transfer to the appropriate label, apply the recorded sign and round the midpoint down at $`b=12t+12\ge24`$ bits for $t$ Latin cells. As in the [signed input argument](six-contacts-with-an-untouched-closed-prism-endpoint.md#input-cost-and-temperature), the floor multiplicity is common, heat is below $`2^{-b}`$, and a fair first name conditional on the XOR recovers the pair law. The total variation bound is $`W/2+2^{1-b}<.2492`$.

## Evidence

At `d048289f`, run the [rational certificate](../experiments/joint_interval_for_two_untouched_prism_targets.py). Check `lean/TwoFreePrismReferences.lean` with Lean 4.19.0 from the mathlib `c44e0c8e` workspace using `lake env lean --trust=0 -DwarningAsError=true` and the file path. Both declarations use `propext`, `Classical.choice` and `Quot.sound`. Python verifies the finite chains, slopes and rounding. Geometry and probability transfer use the mathematical argument.

At `8fe75c48` the label and measured suites test the following.

* **Repeated and joint requirements.** On 810 labels the targets 0 and 1 have extra neighbors 2 and 3. The other edges are $45,67,78$. Use lists $(2,4,6),(3,8),(5,6,7)$ on the three paths. Nine legal keys have eight masks. The counts at both vacant, first occupied and second occupied are $132,82,86$. Moving both neighbors onto the first path via $(2,3,4),(5,6),(7,3,8)$ gives $138,82,88$. Exact path counts and separate sums over closed subsets agree. Recovered orders are used throughout.
* **Actual comparison.** In the first example, extending only the contact budget gave unilateral intervals $`[.37333,.45906]`$ and $`[.38055,.45964]`$. Intersecting the two earlier odds estimates at each end before geometric weighting gave $`[.43316,.45941]`$. The refined unilateral bounds are $`[.43266,.45906]`$ and $`[.43319,.45964]`$, and the new geometric interval is $`[.43297,.45940]`$. All displayed bounds round outward. Here the two unilateral bounds intersect more tightly than the geometric one. The new guarantee comes from the unit constraints and remains true independently of which reference is used.
* **Other controls.** The nine-cycle counts were $100,73,67$, and the wheel with two edges removed gave $100,21,52$. Arbitrary weighted queries covered all 128 masks on each of 20 degree pairs. On augmented grids the separate row counts through side 12 agree. Side 20 had 41,634 labels, an old cut size of 129 and 674 recursive visits. The old six-contact rule still refuses these seven-contact inputs. The new rule refuses a touched target, eight contacts or excess degree.
* **Physical signs.** The decoded-frame comparison had 277,096 bundles and 874,874 shuffled pairs on each sign, at names $(441209,441210)$ and $(439199,439200)$. Both orientations gave physical XOR masses $132,168$ times a common multiplier. The midpoint coin gave probability $.553874966$ with certified error below $.01293$. Both conditional exteriors in each orientation passed every pair, the queried XOR and the floor energy. This test starts after frame recovery and does not materialize the microscopic files.

The first relaxed comparison took about 22 seconds. The first labelled keys and the two reference calculations followed within two minutes. The narrower certificate took about three and a half active minutes. Eight contacts with both targets untouched remain open.
