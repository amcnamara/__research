# Balancing the fixed prism marker at average degree four

Family 947, decision `balancing-the-fixed-prism-marker-at-average-degree-four`. Take the [fixed-index construction](tuning-the-connected-prism-front-at-one-fixed-back-length.md) at `f4ca0445`, the [seven-layer reader](estimating-a-seven-layer-prism-edge-with-an-arbitrary-attachment.md) at `0d6ec869` and the [two tilts](connected-unit-counts-from-a-prism-edge-with-equal-neighborhoods.md) at `92bd2e2f` as given. Here the mean degree is on the **connected exterior** $J$ of the front, after removing its height-eight marker and the incoming bridge. Write $`m=|V(J)|`$, $`e=|E(J)|`$ and $n=976562+m$. The back has one height-seven marker followed by $j=n$ path sites. Both graphs are simple of maximum degree six. The common multiplicity cancels, the two taps are fair individually, and their XOR reports occupation of either endpoint of the marked edge, up to the same known offset on both shores.

## What the density decides

* At exact mean degree $2e/m=4$, even at exact mean $417/100$, a quarter-accurate reader on all these original inputs would yield relative approximation of arbitrary degree-six independent-set counts. The same reduction with bipartite inputs gives the separate bipartite comparison. Each schedule fixes $n$, both edge totals, the two names, physical clauses, pins, and number of measurements throughout, including between tilts. Only the signed observations vary.
* The back dominates uniformly if $`2e/m\ge849/200`$ or if the minimum exterior degree is at least three. A polynomial-time classical draw uses the measured pair, with error below one quarter on the actual thermal law. This covers connected examples where both the earlier pressure certificate and a direct degree-product bound leave too wide an interval.
* With unrestricted minimum degree the interval $(4.17,4.245)$ has no asserted transition here. This comparison uses independent-set shores. The coupled edge-coloring experiment has a different joint constraint.

By the [general degree-six transfer](one-bounded-vacancy-census-at-the-degree-six-prism-threshold.md) using [Sly and Sun](https://arxiv.org/pdf/1203.2602#page=2), a uniform polynomial quantum reader on the general exact-mean files would imply $`\mathrm{NP}\subseteq\mathrm{BQP}`$. Relative counting gives the reader by the reverse direction of the parent. Thus under the external premise $`\mathrm P=\mathrm{BQP}`$ such a reader exists exactly if $`\mathrm P=\mathrm{NP}`$. Its unrestricted existence is open. The bipartite version inherits only the [bipartite counting comparison](bipartite-counts-from-two-occupied-shores-of-a-measured-sat-prism.md).

## Removing pendant trees first

Put $T=178667/100000$, $g=1045157/10^6$, $`L=1618033/10^6<\varphi<1618034/10^6=U`$ where $`\varphi`$ is the positive Fibonacci root. Let $Z$ count independent sets. The sufficient bound is

```math
 Z(J)g^{2e-2m}\le T^m
 \qquad\text{when the two-core is nonempty.}
```

At the prescribed high density, the connected graph contains a cycle. Every leaf deletion preserves $2e-2m$. Take the peeled trees oriented toward the remaining core. For any such tree on $k$ vertices with root $v$ take the message $`(Z(T_v),Z(T_v-v))/T^k`$. From at most five incoming messages $`(x_i,y_i)`$ compute

```math
 A=T^{-1}\prod_i x_i,\quad B=T^{-1}\prod_i y_i,\qquad (X,Y)=(A+B,A).
```

Every message is bounded coordinatewise by a convex combination of the following four points, all divided by $100000$.

```math
 (111941,55971),\quad(111738,60160),\quad(101901,97491),\quad(101454,98379).
```

Indeed the update is nonnegative and affine in each child separately. Testing the $126$ unordered multisets of size zero through five proves induction by expanding the mixture. The [exact test](../experiments/peeling_the_exterior_at_the_fixed_prism_calibration.py) at `1abf6248` bounds each updated point by a point on one of the three successive line segments.

At a remaining core vertex of core degree $r$ use the site measure $`(a,b)=g^{r-2}(A,B)`$ for vacancy and occupation, using its at most $6-r$ attached trees. The partition on this weighted core is precisely $`Z(J)g^{2e-2m}/T^m`$. Apply [Sah, Sawhney, Stoner and Zhao, Theorem 1.12](https://arxiv.org/pdf/1809.09462#page=5) to its bipartite double cover with the hard-core edge indicator. The cover count dominates the squared count by [the swapping argument](https://arxiv.org/pdf/0909.3354). Indeed in two independent sets the vertices present exactly once induce a bipartite graph. Swap their layer labels on one canonically selected color class per component. Edges between those vertices now join equal labels, giving a valid configuration on the cover. The same singly occupied vertices recover the swaps and all site weights are preserved.

Each original edge with site measures $(a,b),(c,d)$ and respective degrees $r,s$ therefore contributes at most the following factor to the product bound.

```math
 \left((a+b)^s c^r+a^s\left((c+d)^r-c^r\right)\right)^{1/(rs)}.
```

For fixed remaining arguments the expression inside the root is increasing and convex in any one child message, by its displayed form or its symmetric version. In particular it suffices to replace each child at both sites by a hull vertex, separately for this edge. The $126$ possible site types give $8001$ unordered cases. The largest quantity **before** the root is $`127g^{48}/T^{12}<1`$. This proves the bound. At $`400e\ge849m`$ use $`200(2e-2m)\ge449m`$ and $`T^{200}\lt g^{449}L^{200}`$ to obtain $`Z(J)\le L^m`$. [Lean 4.19](../lean/PrismPressureHull.lean) checks the one-child convex replacement and this last implication at trust zero. The finite enumerations, double-cover reduction and graph theorem are separate.

Let $V,W$ count the free and blocked height-eight marker, and $`B_i`$ the back count after $i$ path sites. Erasure gives $`V/2\le W\le V`$. The recurrence $`B_{i+2}=B_i+B_{i+1}`$ and consecutive ratios in $`[1,2]`$ give $`\varphi^m/2\le B_n/B_{976562}\le 2\varphi^m`$ by induction. The integer marker calculation gives $`2^{-25000}\lt V/B_{976562}<2^{-21}`$. The front/back ratio thus lies below $`2^{-20}`$. The function `dense_pair` reconstructs both graphs, checks equal positive scalars, the offset, the fair first tap and the density from the named observations. Use the exact back rate with the two-sided allowance $`2V/B_{976562}`$ and reflect for offset one. The previous `coin` uses the midpoint rounded down to 16 bits and one independent fair bit. Even with the checked thermal allowance $1/4000$ this gives the required TV. The short-marker harness uses the unreduced ratio $`VL^m/B_n`$ when the shortcut is unavailable.

## Two kinds of block at exact mean degree

Here and below the count of a detached chain assumes its incoming neighbor vacant. The elementary dense block is $`K_{6,6}`$ minus one edge, entered and left at those two endpoints. It has twelve vertices and adds thirty-six edges including the incoming bridge. Its terminal table indexed by vacancy then occupation, and its row transfer from the previous contact state to the last state, are

```math
 \begin{pmatrix}63&32\\32&1\end{pmatrix},\qquad
 D=\begin{pmatrix}95&33\\63&32\end{pmatrix}.
```

The first cheap test already invalidates the conjectured back dominance at mean four. Follow twelve hubs with four leaves each by five dense blocks. This adds 120 vertices and 240 edges. Its extension counts with a free or blocked entrance are $14235331537469057429143552$ and $13442023700357165621444608$, both greater than $`U^{120}`$. Repetition can beat the fixed front deficit. To enforce the same exterior mean exactly one must also pay for the missing first bridge, the input graph, and the copies needed for inversion.

Use a bigger tree block. Its top has four children, each with five children. Each of the twenty bottom units, including that child, is a six-site path entered at an end or a star with five leaves entered at its center. The top serves both as entrance and exit, so its degree is at most six. The block adds 125 vertices and 125 edges with its bridge. At $i$ stars in the first $i$ positions, let $`(x_i,y_i)`$ count top vacancy and occupation. The tree transfer is

```math
 R_i=\begin{pmatrix}x_i&y_i\\x_i&0\end{pmatrix}.
```

Use $a$ tree blocks followed by $b$ dense blocks. Set the first $h$ of the $20a$ bottom units to stars, the remainder to paths. Let $`C_h`$ be the sum of row zero of the transfer product. A switch multiplies the extensions by $33/21$ when its parent is vacant and $32/13$ when occupied, by conditioning on all sites outside that unit. These bounds hold even with the far end and the incoming bridge fixed. If the attached front core has count $`A_k`$ and the entire front has count $`D_h`$, then

```math
 \frac34 A_k C_h\le D_h\le A_k C_h,\qquad
 \frac{33}{21}D_h\le D_{h+1}\le\frac{32}{13}D_h .
```

The first factor follows because before adding the bridge the two endpoints have independent occupations of probability at most one half.

### Integer schedule

Take accuracy $`\epsilon`$ and failure allowance $`\eta`$ in $(0,1)$. As in the parent, a degree-six input of order $`d\ge1`$ needs at most $2d$ rooted component requests, each of order $`s\le d`$ and edge count $f$, with a spare incidence at a root $u$. Connect a path of $r$ sites to the front marker. At each site hang a copy by its root, plus $k$ leaves, $k=0,1$. Take the same schedule for every request and tilt.

```math
 r=3000\lceil32d/\epsilon\rceil,\qquad
 M=976562+195312+r(d+2).
```

Write $`\delta=400`$ or $417$ for one hundred times the desired mean. Choose the least $`m\ge64000M`$ congruent to $1751$ modulo $3000$ at $400$, or to $369400$ modulo $600000$ at $417$. Before the new blocks the exterior has $`m_0=r(s+1+k)`$ vertices and $`e_0=r(f+2+k)-1`$ edges. Set

```math
 \begin{aligned}
 24b&=\delta m/200-e_0-m+m_0
     =(\delta-200)m/200+1+r(s-f-1),\\[0pt]
 250a&=(600-\delta)m/200-1+r(f-3s-1-2k).
 \end{aligned}
```

The residues give integers on division by $24$ and $250$ respectively, and $r$ is a multiple of both. Then $125a$ and $12b$ differ by at most $2M$ from $`(600-\delta)m/400`$ and $`(\delta-200)m/400`$. Both are positive. This solves

```math
 m_0+125a+12b=m,\qquad e_0+125a+36b=\delta m/200.
```

Attach at the last path site. All inter-block links are bridges, so the graph is connected and stays bipartite on the bipartite promise. The last dense exit has a spare incidence. No marker neighborhood has been changed.

### Separation despite paying the incoming contacts

For each row in this table multiply the matrix by the positive column $`(1,q/100000)^\top`$. The resulting entries divided by the corresponding input entries and raised to the reciprocal block size satisfy these bounds by integer powering.

| Transfer | $q$ | Lower | Upper |
|---|---:|---:|---:|
| $`R_{20}`$ | 92769 | 1.78577 | 1.786 |
| $`R_0`$ | 67669 | 1.637 | 1.638 |
| $D$ | 72481 | 1.48914 | 1.49 |

Each constant run costs at most a factor two in either direction, by comparison of this column with the all-ones column. With $`w=600-\delta`$ the two strict checks are

```math
 (1.78577^w\,1.48914^{400-w})^{20}>2U^{8000},\qquad
 2(1.638^w\,1.49^{400-w})^{20}\lt L^{8000}.
```

The two block-size corrections cost at most $`2^{4M}`$. Thus $`C_{20a}>\varphi^m 2^{m/8000-4M-2}`$ and $`C_0<\varphi^m 2^{-m/8000+4M+2}`$. We have $`1\le A_k\le2^{M}`$ and $`\varphi^m/2\le B_n\le2^{M+1}\varphi^m`$ since $`B_{976562}`$ uses $976562+195312$ vertices. In both directions the favorable ratio at an endpoint exceeds $`2^{m/8000-5M-4}>2^{16}`$.

### Reduction on the actual observations

Use the same `FixedFile` interface as in the parent. For $Q=n+195312$ use $T'=3Q$ services and $S=7Q$ sources. The extra copies of service 01 and chain extensions have one active filling and one inactive filling. Both counts have the same scalar $`3^\ell`$ for $`\ell`$ spare old edges. The 56 internal tap constraints and three cross-bundle pairs give $`2^{57}`$ lifts at fixed spins and leave the first exposed bit fair. A sign flip on the last cross-bundle pair complements the XOR, and can be undone on the second output. The total observation length is $30(3S-2n-195312+4T')+59$. The [conditional algorithm](../experiments/fixed_density_at_the_seven_layer_prism_marker.py) at `c1db413f` uses offset zero and reuses the complete printed clauses, pins and exposed pair. The reader receives only those data and the signed observation list. The algorithm uses polynomial bit complexity, including printing, multiplying the two-by-two transfers with counts of linear bit length, and the following calls.

On the front the XOR-one rate is above $.60253$ and on the back below $.10232$, including either contact state. Take the midpoint as threshold and $`\alpha=.000105`$, the half-gap in excess of $1/4$. The losing shore and the parent's thermal tail each cost at most $`2^{-16}<\alpha/4`$ on separated inputs. Thus a quarter-accurate oracle has mean on the right side by at least $`\alpha/2`$. Per rooted request at failure budget $`\beta=\eta/(2d)`$ and per tilt use at most $`t=\mathop{\mathrm{bitlength}}\nolimits(20a)`$ comparisons. Take at least $`2\log(2t/\beta)/\alpha^2`$ fresh trials at each. The one-sided bounded-mean inequality and conditional union bound cover both tilts.

Start with the two known sides and bisect, ignoring how answers in the middle band are chosen. At the final low $h-1$ and high $h$,

```math
 2^{-16} B_n\lt D_h<(32/13)2^{16}B_n,\qquad
 2^{-16}B_n/C_h\lt A_k<2^{18}B_n/C_h .
```

Hence the ceiling of $`B_n/C_h`$ has log error below $`19\log 2<17`$. Divide out the **respective** chain at each tilt. With $Z$ the count of the requested component and $z=Z(G-u)/Z$, the two masses equal $`(2^k Z)^r\Phi_r(z/2^k)`$ for the parent's attached-path polynomial $`\Phi_r`$. Its ratio has logarithmic slope at least $r/150$ on $`[1/2,1]`$. The same projection and rounding on the $1/(2r)$ and $1/r$ grids gives log error at most $5120/r$, inside the parent's $`\epsilon/(8d)`$ relative budget. Multiplying component counts and summing at the decomposed roots gives the claimed approximation. Conversely the recovered graph counts and the counts with the marked ends removed give the normalized pair law with the parent's error allowances.

## Where the earlier tests stop

For the pressure test let $`X=Z_J(3/4)(4/3)^{\mathbb E_{3/4}|I|}`$ and $`\Delta=\log Z(J)-\log X`$. The earlier interval uses the blocked marker times $X$ through the free marker times $X(209/200)^m$, possibly widened by outward rounding. As in the [fixed-index proof](tuning-the-connected-prism-front-at-one-fixed-back-length.md#the-earlier-interval-at-the-crossing), $`\Delta\ge m/71680`$ by conditioning off an independent subset of size at least $m/7$.

On a sweep at most one tree block is partially switched. For each other block condition on **all exterior sites** of the block. Its incoming and outgoing contacts are free or blocked. Subtract the smallest conditional expected size at activity $3/4$ from the largest at one. Per vertex this costs less than $.062$ in the star tree, $.034$ in the path tree and $.068$ in the dense block by direct rational differentiation or enumeration. The remaining at most $M+125$ sites have occupation at most one half. Monotonicity of the **total** expected size in activity gives

```math
 \Delta\le \log(4/3)\left(.068m+(M+125)/2\right)<.021m .
```

Thus both the downward and upward log slacks exceed $900$, since $`\log(209/200)>.04`$. Throughout the uncertain range $`2^{-18}\le D_h/B_n\le 2^{18}`$ both extreme marker rates occur within $`2^{-16}`$ of points in that earlier interval. Its width exceeds $.499$. Every sweep enters this range.

The positive result also changes a decision. Use $`s\ge32768`$ successive groups, each of three all-star blocks then forty dense blocks. Append a connected six-regular graph of $`d\le s`$ vertices with one edge opened, attached at one exposed end. For instance take the Cartesian product of a periodic square grid with a triangle, $d=3q^2$ with $`q\ge4`$. The marker attaches to the first top. Then

```math
 m=855s+d,\qquad e=1815s-1+3d,\qquad 400e\ge849m .
```

The smallest row sum of $`R_{20}^3 D^{40}`$ exceeds $`U^{855}/32`$. Keeping the final $d$ sites vacant gives $`Z(J)\ge\varphi^m2^{-5s-d}`$. The same conditional mean calculation, with $d$ exceptional sites, gives $`\Delta<.021m`$. Consequently the pressure upper endpoint divided by $`B_n`$ exceeds $`2^{-25002-6s+.019m}>2^{16}`$. Its lower endpoint is below the actual front/back ratio, now below $`2^{-20}`$. It declines.

The direct [unweighted edge product, Theorem 1.2](https://arxiv.org/pdf/1805.04021#page=2) is loose on the same inputs. Each group has 300 leaf edges with degrees one and six. Every other edge contributes at least $`127^{1/36}`$ by the 36 degree cases. Even dropping the final bridge, this upper bound on the count is at least

```math
 (65^{50}127^{1515/36})^s\,127^{(3d-1)/36}
 > 2^{s-1} U^m (7/8)^d .
```

Indeed $`65^{50}127^{1515/36}>2U^{855}`$ and $`127^{1/12}>7U/8`$. Since $`(7/4)^5>16`$ and $`4s/5\ge26214`$, this still exceeds the scale needed for the high side by more than $`2^{16}`$ after paying the free-marker deficit and Fibonacci factor. These are failures of those enclosures. They give no lower bound against other algorithms exploiting the block structure.

## Replays and limits

The [arithmetic checker](../experiments/check_fixed_density_at_the_seven_layer_prism_marker.py) at `c1db413f` enumerated the $4096$ dense masks, checked the $21$ tree transfers by direct recursion, checked the connected construction on both tilts, and covered $9312$ order and edge budgets. It ran 24 reduced integer bisections with three different response rules inside the ambiguous band. On a reduced marker and a 6,888-site exterior with 14,663 edges it certified interval width below $.005525$. The construction was checked after preserving the original vertex labels in the test graph. Renumbering an intermediate graph had displaced an attachment to a degree-six vertex, violating the cap.

These full seven-layer $`K_{3,3}`$ runs use $`\epsilon=1/2`$, $r=1152000$. Nonnegative transfers rounded in both directions at 80 decimal digits enclose the counts. $h$ is the first index with front above back. Entries are normalized ground XOR probabilities rounded down to nine decimals.

| Mean | $j=n$ | $k$ | $h$ | Start | At $h-1$ | At $h$ | Finish |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 664824915313 | 0 | 43608567656 | .102315370 | .324896116 | .386398122 | .602532463 |
| 4 | 664824915313 | 1 | 43608458915 | .102315370 | .313462684 | .390165577 | .602532465 |
| 4.17 | 664825345962 | 0 | 48546272176 | .102315370 | .327587317 | .389064914 | .602532463 |
| 4.17 | 664825345962 | 1 | 48546163435 | .102315370 | .316122102 | .392820200 | .602532465 |

These large cases use counts only. [Lean](../lean/PrismCalibrationOrderAndEdges.lean) at `c19a4277` checks the integer schedule for all $`m_0=3000c`$, $`e_0=3000w-1`$, $`1\le w\le3c`$, $`3000c\le M`$ by exhibiting positive lengths, both equalities and both displacement bounds. The real schedule uses $c=r(s+1+k)/3000$, $w=r(f+2+k)/3000$. Run `lake env lean --trust=0 -DwarningAsError=true <file>` for this file and `PrismPressureHull.lean` in the Lean 4.19 mathlib environment at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The declarations `PrismCalibrationOrderAndEdges.same_order`, `PrismPressureHull.replace_child` and `PrismPressureHull.density` report only `propext`, `Classical.choice` and `Quot.sound`.

## Is a leaf necessary at mean four?

No. Even with **minimum degree two in the exterior**, the same conditional transfer holds on general graphs of exact exterior mean four. For each rooted request the labeled exterior degrees can be fixed through the entire sweep and **between both tilts**. This stronger property concerns the vertices of the graph handed to the compiler. It fixes their source lengths after service padding. It does not fix which pairs of physical addresses carry the changing observations, or require the degree vector to agree across different component requests.

By contrast minimum degree three suffices for the low answer, even without fixing the mean. At each edge with degrees $`3\le i,j\le6`$, the direct unweighted product satisfies $`2^i+2^j-1\lt L^{i+j}`$ by the sixteen integer comparisons. The exponents $1/i+1/j$ sum to $m$. Thus the same receiver with `minimum=True` can use $`Z(J)\le L^m`$ in place of the tree calculation.

At minimum degree two there is a second sufficient density. Put $`g_2=104147/100000`$ and $`T_2=17616/10000`$. Direct rational comparisons at `3ab5dbcb` give, for every $`2\le i,j\le6`$,

```math
 (2^i+2^j-1)g_2^{2ij-2(i+j)}\le T_2^{i+j},\qquad
 T_2^{1000}\lt g_2^{2093} L^{1000}.
```

Taking powers $1/(ij)$ and multiplying gives $`Z(J)g_2^{2e-2m}\le T_2^m`$. Thus the same `minimum=True` call succeeds for mean at least $4.093$ under this minimum. Two switches and one dense block give an exterior of 28 vertices and 59 edges, below the earlier $4.245$ cutoff. On the reduced marker all three switch positions have rates inside the new interval of width below $.005545$, checked by direct vertex deletion. The mean-four obstruction above and the ceiling $4.093$ leave a gap for graphs with degree-two vertices.

### Protecting the input minimum degree

Start with a simple six-regular graph of order $d$, the hard family of [Sly and Sun, Theorem 1](https://arxiv.org/pdf/1203.2602#page=1) at activity $`1>3125/4096`$. In each connected component $H$ choose one edge $uv$. Every independent set omits at least one end, so

```math
 Z(H)=Z(H-u)+Z(H-v)-Z(H-u-v).
```

Every remaining component has minimum degree at least four and a vertex of degree at most five, by connectedness before the deletion. Counting each term as a product therefore needs at most $3d$ rooted requests. This avoids deleting a whole closed neighborhood, which could leave arbitrarily many leaves across the requests.

Take $`r=36\lceil10000d/\epsilon\rceil`$ and failure budget $`\eta/(3d)`$ per request. With log error $5120/r$ per rooted count the log error in one term is at most $`t=5120|H|/r\le1/70`$. Each exact term is at most $Z(H)$ by extending with vacant sites. The absolute error in the sum is at most $`3(e^t-1) Z(H)\le6t Z(H)`$. Clamping to at least one can only reduce error. Thus the component log error is at most $12t$, and the sum over components is below $`\epsilon/4`$. This suffices for relative error $`\epsilon`$.

The coefficient three admits a graph-specific refinement. Let $z$ count sets avoiding both ends. From any such set erase neighbors of $u$ and insert $u$. The other endpoint was already absent, so at most five bits describing the erased subset suffice to invert this map. The same applies at $v$. These two image classes are disjoint. Thus $`Z(H)\ge z+2z/32`$ and the sum of the three unsigned terms is $`Z(H)+2z\le49 Z(H)/17`$. [`PrismCountAtDeletedEdge.condition_number`](../lean/PrismCountAtDeletedEdge.lean) at `52efc14e` proves the injection bound, inclusion-exclusion and this coefficient on the finite simple graph itself. Its trust-zero replay using the command above reports only `propext`, `Classical.choice` and `Quot.sound`. The schedule keeps the conservative coefficient.

### Switch and tilt

In place of each tree block use $`K_{2,6}`$ with hubs $0,1$ and other vertices $2$ through $7$. Delete $02$ and use the two endpoints as entrance and exit respectively. The low version also replaces $06,17$ by $01,67$. Each block has eight vertices and adds twelve edges including its incoming bridge. The next bridge restores the degree of vertex 2. Each change preserves every individual degree. Counting the two terminals and then transferring over the entering edge gives

```math
 Q_+=\begin{pmatrix}33&32\\2&1\end{pmatrix},\quad
 Q_-=\begin{pmatrix}26&24\\2&2\end{pmatrix},\qquad
 T_+=\begin{pmatrix}35&33\\33&32\end{pmatrix},\quad
 T_-=\begin{pmatrix}28&26\\26&24\end{pmatrix}.
```

The four entries of $`T_+`$ are between $6/5$ and $3/2$ times their counterparts in $`T_-`$. This is a comparison after summing the entrance subject to the preceding state, essential because some individual entries of $`Q_+`$ decrease. The detached chain count $`C_h`$ is the sum of row zero of $`T_+^h T_-^{a-h}D^b`$. The switch ratio holds with arbitrary nonnegative messages on both sides.

The path carrying the copies now has $k$ triangles attached at each path site, by edges from that site to **two** triangle vertices. The triangle has four fillings at vacancy and two at occupation. Its count with the original marker, before balancing the degrees, is $`2^{kr}A_k`$. Add a second path of $r$ sites in series, each carrying a triangle by a single bridge and $1-k$ triangles by the two-edge rule. Its detached count $`F_k`$ is known from the two site weights $`4\cdot4^{1-k}`$ and $`3\cdot2^{1-k}`$. Connect the marker to the first path through one vertex of a four-cycle, both edges at that vertex. Continue from the second path to the chain of switches and dense blocks.

Every path site now has two connections along this sequence and one edge to its payload. Sites with the extra triangle have degree five and the others degree three. When changing tilts, exchange the integer labels of corresponding sites on the two paths. The label bearing the extra triangle keeps it, all payload degrees stay fixed, and the four-cycle makes the very first entrance incidence internal to $J$. This last step matters if degrees are taken after deleting the marker. Each dense block has a successor except for the last, whose exit has degree five. Every exterior vertex has degree from two to six.

On the four-cycle the attachment vertex has five vacant and two occupied fillings. The free and blocked marker counts entering the first path become $5V+2W$ and $5V$. Compared to $7V$ and $7W$ the factors are in $`[5/7,10/7]`$. The two further bridges cost at most a factor $3/4$ each in the lower bound. Thus

```math
 \frac{45}{112}\le
 \frac{D_h}{7 F_k C_h\,2^{kr} A_k}
 \le\frac{10}{7}.
```

At the crossing take $`\lceil B_n/(7F_k C_h)\rceil`$ and divide by $`2^{kr}`$ exactly. The upper ratio on the true mass before rounding is below $`(112/45)(3/2)2^{16}<2^{18}`$, the lower exceeds $`(7/10)2^{-16}>2^{-17}`$. The same log budget of 17 holds. Inversion uses the original $`\Phi_r`$.

### Schedule and checks

Put $M=976562+195312+r(d+8)$ and take the least $`m\ge64000M`$ with $`m\equiv32\pmod {36}`$. For a rooted graph on $s$ sites with $f$ edges, set $u=r(s+8)$ and $v=r(f+12)$. Before the blocks, including the four-cycle, the exterior has $u+4$ vertices and $v+4$ edges. Solve

```math
 12a=m-8+v-3u,\qquad 12b=4-v+2u+4a.
```

Because $u,v$ are multiples of 36, $`a\equiv2\pmod 3`$ and both lengths are integral. The final totals are $m$ and $2m$. The lengths $8a,12b$ differ by at most $4M$ from $2m/3,m/3$, using $`0\le v\le3u`$ and $`u\le M`$. They are positive and independent of the tilt. As before use $j=n$ and the same printed file.

Testing columns $`(100000,95558)^\top`$ for $`T_+`$ and $`(100000,92603)^\top`$ for $`T_-`$ gives respective lower and upper per-site factors $1.6898$ and $1.6392$. The integer checks are

```math
 (1.6898^2\cdot1.48914)^{200}>2U^{600},\qquad
 2(1.6392^2\cdot1.49)^{200}\lt L^{600}.
```

The two length errors cost at most $`2^{8M}`$ and the column comparisons a factor four. The portion up to the switches has fewer than $M+4$ sites. Even allowing an extra bridge loss and the back bounds, the favorable ratios exceed $`2^{m/600-9M-10}>2^{16}`$. This proves the separated endpoints used in the empirical bisections.

The [implementation](../experiments/no_leaves_in_the_fixed_density_prism_front.py) and [direct checks](../experiments/check_no_leaves_in_the_fixed_density_prism_front.py) at `593e64b0` build on the single-path test at `4c3be9b3`. The final comparison used 90 labeled degree tables through both tilts on deletions from $`K_7`$, $`K_{6,6}`$ and a 14-site six-regular graph. Six direct counts on joined graphs agreed with the transfer. An initial terminal calculation gave four instead of five fillings after deletion of a vertex of the four-cycle. Direct enumeration of the remaining three-site path caught the error before use. The corrected hostile-response test with 200 copies gave $271/40$ for the true count 7. On the $`K_6`$ request from $`K_7`$ at $`\epsilon=1/2`$ the schedule has $r=5040000$ and $n=j=4913400912574$. The counts use the same outward-rounding procedure as above.

| $k$ | $a$ | $b$ | First high $h$ | Start | At $h-1$ | At $h$ | Finish |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 409443694667 | 136481651556 | 382756147670 | .102315370 | .349573781 | .380097493 | .602532466 |
| 1 | 409443694667 | 136481651556 | 382756329221 | .102315370 | .335583227 | .366181411 | .602532465 |

The triangle tilts are for general graphs. Only the earlier whole-block construction at means four and $4.17$ makes the separate bipartite transfer here.

## Literal two-name control

The [numbered replay](../experiments/check_peeled_density_on_numbered_prism_inputs.py) at `542404ab` takes the signed clauses, pins, 3479 observations and requested pair. It uses two smaller markers, of branching one with heights two and one. The front has twelve vertices and gives $j=12$ on the back. Its exterior is $`K_6`$ with two or three disjoint edges removed. Service and source counts are 19 and 22. The signed base clauses, pins and two physical names are unchanged through all four tests per layout. Contracting the received interior choices gives the following unnormalized counts for offset zero, including the common factor three.

| Exterior mean | Front bins | Back bins | XOR one | XOR one after the sign change |
|---:|---:|---:|---:|---:|
| $13/3$ | 225, 294 | 3660, 4092 | $1462/2757$ | $1295/2757$ |
| 4 | 252, 330 | 3660, 4092 | $737/1389$ | $652/1389$ |

Flipping the final measured sign exchanges both pairs of bins. The first density test returns 01 and 11 in the first row and declines both signs in the second. The minimum-degree reader covered the second row at offset zero with interval $`[.52791682,.53340833]`$ rounded outward and sample 01. Both layouts gave the same answers. The earlier pressure procedure already suffices on the reduced cases. The earlier `OpposedReference` also supplied the complete sampled words below. Its pairs and literal costs are in table order, unchanged then reversed sign in each row.

| Layout | Pair IDs | Measured pairs in the four words | Literal costs |
|---|---|---|---|
| Bare | 984521, 1072402 | 00, 00, 01, 01 | 5788358, 5642723, 5782883, 5766458 |
| Decorated | 1356683, 1377589 | 00, 00, 01, 00 | 5851845, 5654745, 5648175, 5546340 |

* Bare SHA-256 `7b26a9ffa2a74a80b08c3d8dc8201b142bdec6410fab2b498633e1cd8b306feb` on 1971060 base clauses.
* Decorated SHA-256 `0b6bf23c3f6c6cd36810f86e2cadb5ad2ed5aa8fc49be53a274434109aa677c9` on 2593500 base clauses.

The replay checks the pins, observations, minimum energy, base literal losses and independent prices for 1095 repetitions. Two words at a time fit the packed verifier. The repeated versions have 2040486 pivots, 1163077020 bare clauses or 1530364500 decorated clauses per word. Four of the eight words pass the separate strict cutoff $5738866.875$. The requested operation is the distribution on the two names. These small streams test its physical input and scoring, with no claim that they exhibit the large conditional gap.

The arithmetic scripts were replayed from the signed `3ab5dbcb` archive. The two-layout minimum-degree check used the `4c3be9b3` archive with `--physical`. Its earlier single-path tilt is superseded by `593e64b0`. The large literal scan used the working copy of `542404ab` and checked both layouts. To repeat, run the three linked Python checkers from the repository root with `PYTHONPATH=experiments`. Use `--physical` only on the no-leaves checker.
