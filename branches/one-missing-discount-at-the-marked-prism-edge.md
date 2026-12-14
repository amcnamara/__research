# One missing discount on a measured prism edge

Family 947. Work on the calibrated [numbered join with one surviving shore](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md). Use its recovered [two-route graph](when-a-two-route-prism-marker-needs-no-completion-count.md), deleting forced occupations and merging repeated conflicts. The remaining activities are one or at most half. Count distinct active neighbors. Permit one marked endpoint $x$ of unit activity to have degree seven. Every other unit has degree at most six. Write $D$ for the degree cap on the discounted sites.

* For $`D\le12`$ the two unmeasured physical names have a uniform classical polynomial-time sampler within total variation $1/4$.
* For $D=13$ a uniform polynomial-time quantum sampler at this error exists if and only if $`\mathrm{NP}\subseteq\mathrm{BQP}`$. The comparison already works on a positive both-absent mark with weights $1,1/2$, exactly one degree-seven unit site, all other unit degrees from two to six, and each discounted degree exactly thirteen. Either sign works. Reading only the XOR suffices.
* Requiring **both** marked weights to be one, the same comparison works at $D=15$. This leaves thirteen and fourteen open for that narrower restriction.

The lower conclusion uses the actual full input. It leaves existence of the general sampler open. With the external premise $`\mathrm{P}=\mathrm{BQP}`$ such a sampler would imply $`\mathrm{P}=\mathrm{NP}`$.

## The upper estimate

Grant the [first discount rule](pricing-adjacent-seven-contact-flags-with-one-tied-rotation-each.md). Without a unit seven at a root it can stop before any discounted graph, however large the degrees are. With one such root its unit computation can encounter a sixth child. The [distance-five rule](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md) can pay for the root but excludes adjacent hubs and degrees above seven. Neither rule prices this combination.

The [new receiver](../experiments/one_unattenuated_seven_at_the_measured_prism_edge.py) first tries the old signed range coin. This covers all forced and other marker types and two discounted ends. In the remaining positive $00$ case order the roots by unit activity first and then decreasing degree. The wanted membership probability is
```math
p=(1+R_x+R_y)^{-1},
```
where each odds deletes the opposite root. The first physical bit is fair, and the second differs by membership XOR the recovered inversion. The joint ground error is the error in this probability.

Each odds uses the product $`\lambda\prod_v (1+R_v)^{-1}`$ in neighbor order, deleting the parent and preceding siblings before each call. This follows by successive conditional vacancies even on overlapping subgraphs. The exceptional root disappears in **both** descendant computations. Thus a child of either root has at most five children if unit and at most eleven if discounted. At remaining height zero initialize $`[l,u]=[\lambda 2^{-d},\lambda]`$ for $d$ remaining children. At positive height use the product with reversed bounds.

Use the [distance-five power calculation](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md#a-rational-width-certificate) on a new list of types. Take $Q=16$. At each child height, $`C_i`$ bounds $`(1+u)^{i/Q}/(1+l)`$ and is at least one. At all heights the crude caps for a unit and a discount are respectively
```math
\max(1,2^{i/Q}/(1+1/32)),\qquad
\max(1,(3/2)^{i/Q}/(1+1/4096)).
```
Indeed $`u\le\lambda`$ and $`l\ge\lambda 2^{-d}`$. For the second type, $`i\ge1`$, the log derivative of $`(1+\lambda)^{i/Q}/(1+\lambda 2^{-11})`$ is positive through half. Initialize with the larger cap at each index. For $`0\lt j\lt Q`$, $r=j/Q$, multiplying the child bounds gives the following alternatives for $u/l^r$.

| Parent | Upper bound |
|---|---|
| Unit | $`C_j^5`$ |
| Discounted | $`2^{r-1} C_j^{11}`$ |
| Exceptional root | $`C_j^6`$ |

For the discount keep the factor $`\lambda^{1-r}`$. For each of the first two types separately, choose the best certified tangent for its row and index $i$. Only **after** this choice take the larger cap over the two types. Explicitly with $`\theta=i/Q`$, the row bound $`D_j`$ and $`a=\theta r`$, try
```math
v>0,\qquad z=\frac{av}{1+(1-a)v},\qquad D_jz^r\le v.
```
The power tangent gives $`(1+v)^\theta/(1+z)`$ as a valid cap. Round each $`C_i`$ and $`2^{r-1}`$ up on the grid $1/S$, $`S=2^{28}`$. Round the second row product up to a multiple of $1/S^6$. The reused searches compare integer powers and retain the crude cap if a tangent fails.

At the root use slope $k^2$ with $k=223/100$. The same test with $z=rv/k^2$ gives intercept $(1-r)v$ for $`u\le k^2l+(1-r)v`$. If the two intercepts sum to $I$, the [two-denominator inequality](../lean/SpacedPrismFlags.lean) bounds the width for $p$ by $(k-1)^2/(k^2-1-I)$. The denominator is positive in both tests. At depth 16 the exact bounds are

| Mate | Width bound before numerical propagation |
|---|---|
| Unit | $1015290003456/2032791100981$ |
| Discounted | $2030580006912/4066160525087$ |

The unit bound at depth 15 exceeds half for this certificate. The reader intersects with the preceding intervals, tries increasing depths and returns at the first certified success. The depth-16 pass has at most $`2(11^{17}-1)/10`$ visits. At most eleven rounded divisions and one attenuation per endpoint contribute at most 24 grid units per visit to the width, since each derivative in the odds is at most one in magnitude. Adding this on the $`2^{-80}`$ grid gives width below .499459. The midpoint rounding and calibrated thermal allowance cost at most $`2^{-23}`$ together under the earlier signed coin. The constant factor in the worst-case polynomial time bound is large.

## Why one more discounted neighbor changes the comparison

Use the [signed insertion reduction](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md#count-by-inserting-edges) at `f13b641c`. Keep its inputs, square calibration, outer comb, ordinary five-child amplification and binary decisions. Replace just the twenty-level connector. The terminal odds before connection are at most .065 or at least .73 outside the ambiguity band of the tested vacancy. Every terminal copy is disjoint. All unit sites in the reused module have degree at most six even after attachment. Put
```math
F(t)=(1+t)^{-5},\qquad T(t)=\tfrac12(1+t)^{-b}.
```
Use $h$ even. The unit seven has two children over ordinary subtrees and four over discounted ones. The other root uses its entire ordinary or discounted tree. For a common terminal odds $t$ the two root ratios are
```math
X=(1+F^{h-1}(t))^{-2}(1+T^{h-1}(t))^{-4},\qquad
Y=T^h(t)\quad\text{or}\quad F^h(t),
```
where superscripts on functions denote iteration. Here $x$ pays no unary. Every $T$ site pays one unary and has $b$ children and one parent, counting the marker edge at the mate. All other internal sites have five children except $x$. Once the marker link is installed the graph is connected.

As $h$ is even, smaller terminal odds give larger membership. The [connector](../experiments/one_exposed_seven_reads_six_regular_counts.py) computes an upper bound on the low membership and a lower bound on the high membership. At scale $`10^{24}`$ start from the exact terminal pair. At each level use the opposite ends, rounding the small-odds bound up and the large-odds bound down. Monotonicity gives the following outward decimal statements.

| $b,h$ | Mate | Low at most | High at least | Gap exceeds |
|---|---|---:|---:|---:|
| 12, 10 | $T$ | .427614 | .928478 | .500865 |
| 14, 16 | $F$ | .383022 | .883466 | .500444 |

The [Lean kernel calculation](../lean/OneMissingDiscount.lean) proves directly for both grid recurrences that half the certified gap exceeds $`1/4+2^{-20}+1/5000`$. It compares integers before decimal conversion. The logic connecting the recurrence to the graph is separate.

For clarity, the underlying count estimator takes a spanning two-factor of a simple six-regular graph on $n$ vertices, counts the cycles and inserts the remaining $m=2n$ edges. It uses vacancies $q,r$ of the two current endpoints and vacancy $t$ at the first after bridging a four-cycle to the second. The multiplying factor is $q+r-((5+2r)t-5q)/2$. Each required vacancy has a site with a spare contact and has a minimum-degree-two component. Bisect at tolerance $`\tau=\epsilon/(200m)`$ as in the parent proof. At each threshold take the midpoint of the **new exact bounds** as decision cut and compare the mean membership after undoing inversion. Outside the band of radius $`\tau`$ the remaining margin is greater than $1/5000$ after the quarter error and the thermal allowance. Hence the same
```math
12{,}500{,}000\,\mathop{\mathrm{bitlength}}\nolimits(\lceil T_0/\delta\rceil),
\qquad T_0=3m\,\mathop{\mathrm{bitlength}}\nolimits(\lceil1/\tau\rceil)
```
fresh calls per comparison give failure at most $`\delta`$ for all the decisions that matter. The inherited clipping and perturbation bounds give relative count error $`\epsilon`$.

### Materialization and scalar accounting

Write $`t_0`$ for the number of terminal modules,
```math
 t_0=2\cdot5^{h-1}+4b^{h-1}+
 \begin{cases} b^h&Y=T^h,\\ 5^h&Y=F^h.\end{cases}
```
Thus the primary construction uses 82,560,391,882 modules. In each, the ordinary amplifier uses $`5^{O(\log(1/\tau))}`$ distinct copies of its tuned comb and source. The terminal count is a fixed constant. Each child list and each measured name can be generated in polynomial total time in the source and inverse accuracy.

Use one binary cell per edge including the first marked link, and one unary per discounted site. Every site has at least two occurrences. The [cyclic nomination and honest default](../experiments/check_one_unattenuated_seven_from_numbered_prism_comparisons.py) use either no occupations or just $x$. A binary cell permits exactly the three independent states with unit multiplicities. A unary contributes two inactive choices and one active choice. With $u$ such cells the logical scalar $2^u$ cancels, leaving precisely the displayed half activities. For $c$ total cells use the [ordered physical compiler](locating-the-last-degree-six-layer-at-one-measured-rotation.md), $V=81c$, $`M=6\lceil(3+3V)/6\rceil`$, $N=38M/3$. Both factors $`2^V3^{M-3V}`$ and $`2^{29N-29(2+4V)-14}`$ are common. Charge $90N$ frame pins, $30(2+4V)+14$ measured pairs, $(7(2N+31)+6)N/2$ pivots and 570 or 750 clauses per pivot. Positive excess has probability below $`2^{-13N-217}`$. The `physical` adapter expands the program and passes only numbered clauses, pins, observations and tap to the sampler.

[Sly and Sun, Theorem 1 and Section 4](https://arxiv.org/pdf/1203.2602#page=20) supply the randomized gap reduction at degree six and activity one. The [parent](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md#original-size-and-complexity-claim) checks simple regular inputs. Composition gives the stated containment. Conversely use the [affine-hash approximation of two counts](testing-a-degree-seven-ceiling-on-the-entire-two-route-prism-conflict-graph.md#complexity-consequences-and-converse) under that containment. Use the full admissible logical choices as witnesses, once with the marker required and once without the requirement. Each local filling has one description, so this counts the unary multiplicities as well. Zero is detected by feasibility. Inverse-polynomial failure and relative error suffice for the signed two-bit output.

## Replays and limits

* `d68f5fbb`. The [received test](../experiments/check_one_unattenuated_seven_from_numbered_prism_comparisons.py) joins the two marked sites to five common independent sites, and $x$ to one more. Two adjacent half-weight hubs see all six sites and all of a five-cycle. Degrees are seven and six on the marked edge, twelve on each hub. Counts off and on the $00$ marker are 140 and 2,820. At either sign the old midpoint misses by .265413 and the previous stopping, spacing and exact pruning entries refuse. The new guarantee is .163112 in 15 visits. From the recognized frame the receiver read 408,314 measurements on 129,352 bundles, with XOR rates $141/148$ at names 207929 and 207930 and $7/148$ at 205919 and 205920. Four full exterior words passed every comparison at zero spin excess. These are ground rates. The replay starts after microscopic frame recognition.
* The miss persists when bridging the five-cycle to a longer cycle. If $Z$ counts the linked exterior and $`Z_0`$ the new cycle alone, $`Z/Z_0=8+3q`$ for a vacancy $`q\ge1/2`$. Membership is $`(64Z+Z_0)/(67Z+3Z_0)`$. The old bounds at the two ends use only their six and five neighbors and the unchanged neighbor activities. At $`Z/Z_0=9.5`$ the error still exceeds .265. Secondary controls also vary the unary exponent.
* `dcb2a00b`. The [reduced tests](../experiments/check_the_two_terminal_banks_of_a_single_exposed_seven.py) materialize height two with 2,241 binary and 17 unary cells or 1,013 binary and four unary cells. Both signs recover the counts and all weights. Independent articulation counts use a pendant per unary and match the directed prediction. At full height the arithmetic test uses repeated subtree multiplicities. On $`K_7`$ each orientation of worst-case synthetic bias and each mate type used 588 threshold comparisons and gave 8.000699 against eight. The largest cell counts in these runs have 127 and 134 digits. They were neither printed nor sampled.
* `3c164ffb`. `OneMissingDiscount.mixed` and `both_unit` reported no axioms in Lean 4.19.0 at trust zero. Both signed Python archives and the Lean archive passed. The formal checks concern the two margins only.

```sh
export PYTHONPATH=experiments OPENBLAS_NUM_THREADS=1
python3 -B experiments/five_steps_between_seven_contact_prism_flags.py
python3 -B experiments/one_unattenuated_seven_at_the_measured_prism_edge.py
python3 -B experiments/check_one_unattenuated_seven_from_numbered_prism_comparisons.py
python3 -B experiments/check_one_unattenuated_seven_from_numbered_prism_comparisons.py bundles
python3 -B experiments/check_the_two_terminal_banks_of_a_single_exposed_seven.py
lean --trust=0 -DwarningAsError=true lean/OneMissingDiscount.lean
```
