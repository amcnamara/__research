# Removing exterior bridges at the fixed prism comparison

Family 947. Take the [seven-layer comparison at exact mean four](balancing-the-fixed-prism-marker-at-average-degree-four.md#is-a-leaf-necessary-at-mean-four) and its original signed numbered input. Keep the calibration length $j=n$ equal to the front order. Delete the fixed front marker and its incoming edge to obtain the exterior $J$. In addition to connectedness, maximum degree six and exact mean four, now require **every edge of $J$ to lie on a cycle**. The incoming edge from the marker is outside $J$. Cut vertices inside $J$ are allowed.

**The conditional counting transfer survives.** Given a quarter-accurate draw of the pair, or just its XOR, on every such input, the [reduction](../experiments/closing_the_degree_four_prism_exterior_around_a_deleted_edge.py) estimates independent-set counts on arbitrary simple six-regular inputs to relative error $`\epsilon`$ with failure probability at most $`\eta`$, in randomized polynomial time with the proposed reader. Every labeled exterior degree is fixed during both probes of one component. The unconditional reader at minimum degree three and the one at minimum two and mean at least $4.093$ from [the same comparison](balancing-the-fixed-prism-marker-at-average-degree-four.md#is-a-leaf-necessary-at-mean-four) still apply on their respective domains.

As in the [degree-six census](one-bounded-vacancy-census-at-the-degree-six-prism-threshold.md), use [Sly and Sun, Theorem 1](https://arxiv.org/pdf/1203.2602#page=1) at unit activity, above $3125/4096$. A uniform polynomial quantum draw with the stated accuracy would give $`\mathrm{NP}\subseteq\mathrm{BQP}`$. Under the external premise $`P=\mathrm{BQP}`$ this implies $`P=\mathrm{NP}`$. No such general draw or class separation is established here. The construction uses triangles and addresses general graphs. The bipartite promise and the coupled edge-coloring law are separate.

## Which ring reaches the high side?

Use the [opened blocks and switches](balancing-the-fixed-prism-marker-at-average-degree-four.md#switch-and-tilt) with transfers
```math
 T_+=\begin{pmatrix}35&33\\33&32\end{pmatrix},\quad
 T_-=\begin{pmatrix}28&26\\26&24\end{pmatrix},\quad
 D=\begin{pmatrix}95&33\\63&32\end{pmatrix}.
```
Each sparse block opens $`K_{2,6}`$ at edge $02$ and in the low variant also exchanges $06,17$ for $01,67$. Each dense block opens $`K_{6,6}`$ at edge $06$. Link each exit to the next entrance. Closing the last exit to the first entrance gives the trace of the transfer product. The two sparse blocks agree in every degree, as does the closure at their terminals. The opened dense graph stays connected. For either sparse form, closing the missing $02$ makes the graph bridgeless. This is immediate for the high form. In the low form, the paths $0i1$ for $`2\le i\le5`$, the path $0,7,6,1$ and the edge $01$ cover every edge. Replacing $02$ on any cycle by a path through the rest of the ring proves the claim for that block in the ring. The link edges themselves lie on a cycle through the blocks.

The first candidate period has three sparse blocks and one dense block. It fails even at its high setting. With $`\varphi`$ the Fibonacci root and $`L=1.618033<\varphi<1.618034=U`$, exact characteristic-polynomial tests give
```math
 \rho(T_+^3D)\lt L^{36},\qquad
 \rho(T_-^6D^2)\lt L^{72}\lt U^{72}<\rho(T_+^6D^2).
```
For a positive two-by-two matrix test at a number exceeding half the trace. The characteristic polynomial is positive above the larger eigenvalue and negative between half the trace and that eigenvalue. The corresponding high rates per vertex are approximately $1.617847457$ and $1.618936886$. This is why the construction groups longer runs before closing them.

The [control](../experiments/check_bridgeless_prism_calibration_at_mean_four.py) also counts actual rings by elimination. The contact is site 2 of the first sparse block, with restored degree two. Its blocked count fixes that site vacant.

| Vertices | Setting | Full | Blocked |
|---:|---|---:|---:|
| 36 | Low | 16,068,608 | 8,646,072 |
| 36 | High | 33,247,007 | 17,424,067 |
| 72 | Low | 269,045,444,642,496 | 144,760,561,175,488 |
| 72 | High | 1,160,256,740,744,147 | 608,177,311,205,938 |

The old edge product does distinguish some settings. Per 36 sites its 36th power is $`67^{90}127^{39}7^{27}\lt L^{1296}`$ in the all-low ring and $`67^{108}127^{36}>U^{1296}`$ in the all-high ring. The low bound comes from replacing two degree-$`(2,6)`$ edges by one each of degrees $(2,2)$ and $(6,6)$ in each sparse block. It only gives an upper bound. A ring alone has an exact two-state count at every setting and cannot give the transfer.

## Restoring a deleted edge without a pendant payload

The [previous count](which-edge-pays-for-the-fixed-prism-tilt.md) took three vertex-deletion terms. Attaching each component along a single edge leaves an internal bridge. Instead choose one edge $uv$ in a connected six-regular component $H$. As every cut has even size, $H-uv$ is connected. Any bridge of $H-uv$ separates $u$ and $v$, since otherwise it was a bridge of $H$.

Take a fresh graph on $`0,\ldots,6`$ with edges
```math
 01,\ 02,\ 04,\ 05,\ 06,\ 12,\ 13,\ 14,\ 25,\ 34,\ 35,\ 45,\ 46.
```
Join $u$ to 2 and $v$ to 3. Vertex 6 is the site on the new path. The triangles $012,014,025,046,134,345$ cover all internal edges. The two new edges and all bridges left in the source lie on a cycle through $u,v$ using an internal path from 2 to 3. The terminal sites 2 and 3 have degree four after joining. Vertex 6 has degree two before path edges and optional attachments.

For the four endpoint occupancies $00,01,10,11$, enumerate all 128 cell assignments. The numbers of fillings with 6 vacant and occupied respectively are
```math
 (11,8,8,6),\qquad(7,5,5,4).
```
Let $`a_0,b_0,c_0,d_0`$ be the four counts on $H-uv$, and denote the corresponding two dot products by $A,B$. Erasing either occupied endpoint shows $`d_0\le\min(b_0,c_0)`$. Thus
```math
 Z(H)=a_0+b_0+c_0=2A-3B,\qquad
 8 Z(H)\le A\le11 Z(H),\qquad
 5/8\le t=B/A\le7/11.
```
For the upper bound on $A$ use $`6d_0\le3b_0+3c_0`$. The ratio range is important since we subtract two measured weights.

## Two tilts on one closed backbone

Let $`d\ge7`$ be the input order. Use one request per connected component $H$ of order $s$ with
```math
 r=36\lceil6400d/\epsilon\rceil,\quad
 M=976562+195312+r(d+13),\quad
 m=36\lceil64000M/36\rceil,\quad n=m+976562.
```
An empty input has count one. For a component, place $r$ copies of its opened graph with the cell on a path of the $r$ sites numbered 6. Follow it by a second path of $r$ dummy sites. Each dummy forms a triangle with two private vertices. At tilt $k=1$, add a fresh triangle to each source path site by joining the site to two triangle vertices. At $k=0$, give those triangles to the dummies instead. Each extra triangle has four available states at vacancy and two at occupation.

The source copies use $s+7$ vertices each, with $3s-1+2+13$ edges before their outgoing links. The dummies use three vertices and three edges each, also before their outgoing links. One of the two sites per copy has an extra triangle of three vertices and five edges. Counting one outgoing link per site, the totals before the sparse and dense blocks are $u=r(s+13)$ vertices and $v=r(3s+24)$ edges. Append $a$ sparse and $b$ dense blocks, with
```math
 12a=m+v-3u,\qquad 36b=m+3u-2v.
```
Link the last dense exit to the first source site. These are positive integers since $u,v,m$ are multiples of 36, $`0\lt v\le3u`$ and $`u\le M`$. They give $u+8a+12b=m$ and $v+12a+36b=2m$. Furthermore
```math
 |8a-2m/3|\le2M,\qquad |12b-m/3|\le M.
```

The backbone cycle supplies two incident edges to each path site. Every such site has degree four or six. The source construction and block argument put every internal edge on a cycle, including all edges joining extra triangles. Attach the free end of the height-eight front marker by one edge to a private triangle neighbor of the first dummy, increasing its degree from two to three. This incoming edge is outside the exterior. When changing the tilt exchange the integer labels of corresponding source and dummy sites. The labels with the extra triangles keep them and every degree remains unchanged, including after deleting the marker. As in the earlier result, the degree-vector guarantee is for a fixed component across the complete sweep and both tilts.

## Where the comparisons change sign

Set the first $h$ sparse blocks high and the others low. Write $`C_h`$ for the detached count, the sum of row zero of $`T_+^h T_-^{a-h}D^b`$. A change in one block scales the **complete** count by a factor in $`[6/5,3/2]`$ even around the ring. Each entry of the summed transfer has that ratio, and closing the ring takes a nonnegative linear combination. This comparison cannot in general be used before summing the entrance state.

Use the [positive column checks](balancing-the-fixed-prism-marker-at-average-degree-four.md#schedule-and-checks) at $1.6898,1.6392,1.48914,1.49$. At the two ends each run costs at most a factor two and the size errors together cost at most $`2^{3M}`$. In detail
```math
 (1.6898^2\cdot1.48914)^{200}>2U^{600},
 \qquad 2(1.6392^2\cdot1.49)^{200}\lt L^{600},
```
so $`C_a>\varphi^m 2^{m/600-3M-2}`$ and $`C_0<\varphi^m2^{-m/600+3M+2}`$. The other front sites number at most $M$. For a lower bound on the whole front one may set all those sites vacant. For an upper bound give them arbitrary bits. The back mass $`B_n`$ lies between $`\varphi^m/2`$ and $`2^{M+1}\varphi^m`$. Hence the two favorable ratios exceed $`2^{m/600-4M-4}>2^{16}`$.

## Charging the two path counts

Let $V,W$ be the total and blocked front marker counts. Use the original path polynomial $`\Phi_r(t)`$ on $r$ vertices with activity $t$ and weight $V$ when the first site is vacant, $W$ when occupied. For tilt $k$ set
```math
 A_k=(2^k A)^r\Phi_r(t/2^k).
```
At a source site, vacancy has weight $4^k A$ and occupation $2^k B$. Thus with the marker connected directly to the first source site, the marked source path would have count $`2^{kr} A_k`$. The detached dummy path count $`D_k`$ uses local weights $`3\cdot4^{1-k},2^{1-k}`$. All path polynomials and $`C_h`$ are calculable by two-state products.

The actual incoming edge goes to the first dummy. Delete that edge and the three links between the source path, dummy path and blocks. The product of the four disconnected counts lies between $`2^{kr} A_k D_k C_h`$ and twice this quantity, since adding the hypothetical marker edge would cost at most a factor two. Reinstating any one edge loses at most half the count by erasing one endpoint on all conflicting sets. This works even after the components are already connected. The true front count $`N_{k,h}`$ therefore satisfies
```math
 2^{-4}\le
 \frac{N_{k,h}}{2^{kr} A_k D_k C_h}
 \le 2 .
```
This bound charges the closing link, the changed marker contact and both path interfaces.

Use the [original compiler and tests](balancing-the-fixed-prism-marker-at-average-degree-four.md#reduction-on-the-actual-observations). For $Q=n+195312$ give both layers $3Q$ edge services and $7Q$ sources. These budgets suffice since each service contributes two incidences and there are at most $Q$ vertices in either graph. All unused services repeat the edge $01$, and the source extension keeps the same one active and one inactive filling. The two ground counts share the factor $`3^\ell`$ for spare old edges. Each has $`2^{57}`$ lifts at fixed spins after the tap constraints. The untouched first bit is fair. With zero offset the XOR is the odd event on the selected edge. The observation list length is $30(21Q-2n-195312+12Q)+59$. The printed clauses, pins and requested pair are identical across the complete run at the given $`d,\epsilon`$, including between component requests. Only the measurement list changes. The callback receives those four items without the graph or decomposition.

The registered conditional law has a thermal tail below $`2^{-16}`$. The front ground rate exceeds $.60253$ and the back rate is below $.10232$ for either attachment condition. At a ratio beyond $`2^{16}`$ the losing shore costs at most another $`2^{-16}`$. A quarter draw then has mean on the correct side of the midpoint by at least $`\alpha/2`$, with $`\alpha=.000105`$. Use component failure budget $`\beta=\eta/d`$ and at most $`l=\mathop{\mathrm{bitlength}}\nolimits(a)`$ queries in each of two bisections. The code uses at least $`2\log(2l/\beta)/\alpha^2`$ fresh trials per comparison. The one-sided bounded-mean inequality conditional on the previous transcript and a union bound suffice. This includes the cost of obtaining the conditional sample. No free postselection is assumed.

Use the two known endpoints and allow arbitrary answers in the intermediate range. After bisection the adjacent reported low and high indices $h-1,h$ satisfy
```math
 2^{-16} B_n\le N_{k,h}\le (3/2) 2^{16} B_n.
```
Take the ceiling of $`B_n/(D_k C_h)`$ and divide by $`2^{kr}`$. Before the ceiling the ratio to $`2^{kr} A_k`$ is between $`(2/3)2^{-20}`$ and $`2^{17}`$. Because $`2^{kr}A_k\ge1`$, the estimated $`A_k`$ has absolute log error at most 17.

Apply [the two-tilt inversion](connected-unit-counts-from-a-prism-edge-with-equal-neighborhoods.md) with count cap $`2^{s+6}`$ since the free cell has six unpinned internal sites. Its proof uses only $`1/2\le t\le1`$, the positive count bounds, and the path polynomial. The slope in log activity of the log ratio $`\Phi_r(t)/\Phi_r(t/2)`$ is at least $r/150$ by conditioning on alternating sites. With the inherited grids this gives absolute log errors at most $5101/r$ on $t$ and $5120/r$ on $A$. Project the former estimate to $`[5/8,7/11]`$. The [local Lean check](../lean/ClosedPrismEdge.lean) also verifies, on this interval,
```math
 |\log(2-3x)-\log(2-3y)|\le21|\log x-\log y|.
```
For instance at $`x\ge y`$ bound the log change by $`3(x-y)/(2-3x)\le21(x-y)/x`$ and then use $`1-y/x\le\log(x/y)`$. Thus returning the product of the estimated $A$ and the estimated $2-3t$, clamped below at one, costs at most $112241/r$ in log error per component. Multiplying over at most $d$ components costs less than $`\epsilon/2`$, sufficient for relative error $`\epsilon`$. All grids, matrix powers and literal outputs have polynomial bit cost in $`d,1/\epsilon,\log(1/\eta)`$ apart from the stated reader calls. The constants are large.

## Checks on closed graphs

Signed `b8e2005a` checks the edge, ratio and log-stability inequalities with Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` at trust zero. The declarations report only `propext`, `Classical.choice` and `Quot.sound`. Graph construction, enumeration and the statistical reduction are separate. Signed `b7e76749` implements the conditional reader calls. Its [checker](../experiments/check_bridgeless_prism_calibration_at_mean_four.py) tests the local cell, 17,860 integer schedules and 64 complete joins. It uses the [independent bucket elimination](../experiments/check_named_degrees_and_errors_in_the_prism_tilt.py) from `f2253316` as a comparator.

The 156-site exterior uses $`K_7`$, $r=4,a=8,b=1$, with $(A,B)=(88,56)$ giving 8. The 324-site one uses three copies of $`K_7`$ each missing one edge and linked through the open ends in a ring. Cutting a link leaves **two bridges** before substitution. With $r=4,a=22,b=1$ the weights $(6472,4104)$ give 632. Elimination agrees with the full trace calculation at every switch and both tilts, with no bridge left in either exterior. In that trace, the first dummy's vacancy and occupation weights before the extra triangle are $2V+W,V$, from the actual marker contact. An independent reduced comparison with $r=512$ tries all nine combinations of two constant answers and parity of the index inside the ambiguous band. The largest relative deviation was below $.421$ on this finite test.

At the full seven-layer sizes with $`K_7`$ and $`\epsilon=1/2`$, both tilts use $j=n=4203768912578$, $r=3225600$, $a=350309962668$, $b=116768643556$. The following are normalized ground XOR probabilities rounded down at nine decimals by outward bounds. Here $h$ is the first index with actual front mass strictly above back. This is arithmetic on complete counts. No physical print of this size was built.

| Tilt | Crossing $h$ | Start | At $h-1$ | At $h$ | Finish |
|---|---:|---:|---:|---:|---:|
| 0 | 327474984417 | .102315370 | .352339002 | .382825534 | .602532463 |
| 1 | 327475527466 | .102315370 | .350034348 | .380552378 | .602532464 |

```sh
export PYTHONPATH=experiments OPENBLAS_NUM_THREADS=1
python3 -B experiments/check_bridgeless_prism_calibration_at_mean_four.py
cd /Users/amcnamara/Workspace/math
PATH="$HOME/.elan/bin:$PATH" lake env lean --trust=0 -DwarningAsError=true /Users/amcnamara/Workspace/pnp/lean/ClosedPrismEdge.lean
```

## What the two numbers read on a smaller print

[The received test](../experiments/check_the_two_bridgeless_probes_on_numbered_prism_names.py) shortens both markers to a single pendant per end. It uses one opened $`K_7`$, the seven-site substitution, a dummy, the extra triangle and five new vertices closing the backbone in place of the long transfer segment. Both exteriors have 25 vertices, 50 edges, identical numbered degrees, no bridges and two cut vertices. The front has 29 vertices and the back has the other short marker and a path of length 29. The two tilts use 75 sources and 54 services. The graph on which the physical print is based has 1,672 vertices.

Only the 11,429 disjoint signed pair observations vary between tilts. The input decoder reuses `LastCellNativeWords`, which `independent_set_print` computes from the signed clauses alone. The receiver gets that parse, physical pins, observed pairs, temperature and two remaining physical names. It gets neither the requested shore graphs nor their vertex meanings. It recovers 200,640 exterior sites and 379 residual equations, then checks the affine tap against each of the two lists of local fillings. Only afterwards compare to the generated graphs, requiring an isomorphism preserving the marked edge, a zero offset on both, all activities one and both multiplicative constants exactly 27.

A direct attempt to sum the three original interior choices of every edge together was stopped. On the two original edge orders, [least-current-degree elimination](../experiments/contracting_clean_phases_in_buffered_planar_sat.py) with every cross-edge equation present reaches widths 33 and 29. These refer to that order and graph, without a lower bound on all solvers. Instead [eliminate private incidences and absorb their weights](../experiments/absorbing_incidence_weights_on_measured_prism_pairs.py) on each fixed shore before counting. On the source graphs the same degree heuristic then gives widths six and one. Compute total mass and both-vacant mass by integer elimination on each recovered graph.

| Tilt | Front XOR zero | Front XOR one | Back XOR zero | Back XOR one | Ground probability of one |
|---|---:|---:|---:|---:|---:|
| 0 | 1871424 | 2043360 | 117628686 | 131512869 | $4946527/9372457$ |
| 1 | 1781568 | 1929312 | 117628686 | 131512869 | $4942303/9364905$ |

These logical counts include 27 on each side. The common named multiplicity cancels. Both small rates are near $.528$, so this checks the literal measurement and lifting step only. The separation uses the larger markers and the long run of transfer blocks.

To test restoration directly, on tilt zero set all recovered roots vacant on the front. On tilt one select one of the two marked sites on the back and leave its other sites vacant. Restore the eliminated roots and full interiors by their original lists, lift to the named fiber and independently test the logical energy, the physical pins, every observed XOR, the designated two bits and the loss on all written clauses. These are prescribed ground witnesses. No frequency claim is made about the returned pair.

The base file prints every star once. At fixed pins, 3,375 copies of each free or mixed star at the original temperature give the same distribution on exterior names as one copy with the weight raised to that power. Fixed-only factors cancel. In a direct clause scan, each private name and pivot points to one star, and all such references in each clause must agree. Weight every unsatisfied clause by that star's multiplicity. This describes the full assignment by giving every fresh private name the bit of its original. The scan checks the total of 19,755,516 stars against the separate price by star types. It avoids allocating a separate row for every copy. On four-cycle controls at repetitions 2, 3 and 7 the weighted scan also agrees with [literal replication](../experiments/check_registered_cyclic_planar_sat_words.py) of fresh names for two words on each layout.

```sh
export PYTHONPATH=experiments OPENBLAS_NUM_THREADS=1
python3 -B experiments/check_the_two_bridgeless_probes_on_numbered_prism_names.py small
python3 -B experiments/check_the_two_bridgeless_probes_on_numbered_prism_names.py bare
python3 -B experiments/check_the_two_bridgeless_probes_on_numbered_prism_names.py decorated
```

The bare base has 6,194,760 rows, SHA-256 `9db25b6c2794f5ad1ffb3a6eaafe7b6580fbd62525073614df87eab4d9bd80b7` on little-endian signed int32 triples. The held numbers are 3143705 and 3452376. Tilts zero and one return bits $(0,0)$ and $(0,1)$ with literal losses 30800 and 30521 on that base. Charging the recovered free and mixed losses 3375 times gives 55988590 and 55046965. The large run uses `set.intersection` to find each clause owner. The checked-in form probes the same dictionary on the three names, and reproduces all six fresh-name tests. A second scan of the base clauses by owner gave both costs over 11260644120 rows counted with multiplicity.

The same run completed on the decorated base with 8,151,000 rows, SHA-256 `52c796e64d750e9c9ee9f39a2a5706fbb049b9730a10784991116d27d8c7b43e`. The fixed names 4205428 and 4409294 on this layout give bits $(0,0)$ and $(1,0)$ at base costs 30264 and 30233. The count table agrees exactly. The two weighted scans agree at 55576426 and 55471801 over 14816637000 clauses counted with multiplicity.
