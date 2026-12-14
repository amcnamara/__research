# Which edge pays for the fixed prism tilt?

The [mean-four reduction](balancing-the-fixed-prism-marker-at-average-degree-four.md#protecting-the-input-minimum-degree) survives the signed error test. Its degree exchange at `593e64b0` preserves every individual exterior label within a rooted request, after the marker is removed. At a fixed edge of the six-regular source the three deletion terms have condition number below $37/13$. Averaging over edges gives at most $5/2$, but the reduction can encounter a larger value at its chosen edge.

This check grants the fixed marker comparison and its cost per rooted count. It does not assume a sampler exists. It uses no new physical print and only the original construction with bridges.

## Count the two joined paths

In the [checker](../experiments/check_named_degrees_and_errors_in_the_prism_tilt.py), take a seven-site payload with all edges except $20$ to $54$ in a nonconsecutive numbering, rooted at $54$. Each path site receives one payload edge. On the second path the payload is a triangle. Assign a second triangle by two edges to each of the large-degree labels. In one tilt the first path visits $6,14$ and the second $26,30$. In the other tilt the order of these two paths is reversed, with the payloads following the positions and the extra triangles following the labels. Complete three switch blocks and one dense block. A six-site marker brings the graph to 76 sites. Its only attachment is at a new four-cycle.

The independently wired graphs agree edge by edge with all eight outputs of `core_pair` followed by `cells`. Deleting the six marker names leaves the same ordered list of 70 degrees in $`[2,6]`$, with 140 edges. If the four-cycle were bypassed, labels 6 and 26 would have degrees $(2,5)$ or $(3,4)$ respectively after the deletion. The exchange works because the first bridge survives inside the exterior. In general the two path incidence slots remain present at each path site, the payload takes one further slot and the extra triangle takes two at its permanent label. The low to high change within a switch replaces two disjoint edges by another pairing of their four ends. These are pointwise equalities. Different rooted requests can have different payloads and degree tables.

For an independent count eliminate a minimum-degree site, multiplying its incident tables and summing its two values for every setting on the remaining neighbors. Use the original edge indicators. The four-cycle gives five fillings when its entrance is vacant and two when occupied. If $V,W$ count a free marker and one with the attachment forced vacant, the initial state weights are $(5V,2W)$. The payload has nine choices, seven avoiding the root. Each extra triangle has four choices when its path site is vacant, two otherwise. For the single-edge triangle these numbers are four and three. The following direct counts agree with this transfer followed by the published switch and dense matrices. The checker also compares the combined count to the detached normalization and checks the successive ratios.

| Tilt | No high switches | One | Two | Three |
| --- | ---: | ---: | ---: | ---: |
| 0 | 171456353934336 | 217328237710848 | 277646899528512 | 354118744736928 |
| 1 | 172422872001792 | 219162745915776 | 279996064927488 | 357114983205888 |

## A local price for the signed difference

Let $H$ be one connected six-regular component with chosen edge $uv$. Write $z=Z(H-u-v)$ and $U,V$ for the counts containing $u,v$ respectively. Thus $Z=Z(H)=z+U+V$, the positive terms are $z+V,z+U$ and the subtracted term is $z$. For independent relative perturbations of the three terms the absolute relative error per unit perturbation is at most

```math
 \kappa=1+2z/Z.
```

The [earlier endpoint-only bound](../lean/PrismCountAtDeletedEdge.lean) $49/17$ is sharp on two adjacent centers with five private leaves each. Here $z=1024$ and $U=V=32$. Regularity improves the price.

Start in $H-u-v$. Deleting $`S=N_H(u)\setminus\{v\}`$ reduces its count $z$ to $U$. Take any maximal matching in the graph induced by these five sites. Delete the unmatched sites first, one at a time. They are independent, hence each still has at least four neighbors just before deletion. For such a site $x$ the occupied-to-vacant odds equal the probability in the graph without $x$ that all its neighbors are vacant. Test these neighbors successively, conditioning on prior vacancies by removing the tested sites. Each tested neighbor has degree at most five because $x$ was removed. Erasing up to five neighbors and inserting that site maps vacant sets to occupied ones with at most 32 preimages. Its vacancy probability is at most $32/33$.

Thus each unmatched deletion costs a count ratio of at most $a=1+(32/33)^4$. Delete each matched pair together. Conditional on the exterior there are at most three choices on that edge, and $`3\lt a^2`$. This gives

```math
 z/U\le a^5<24,\qquad z/V\le a^5,\qquad
 \kappa\le 1+\frac{2a^5}{a^5+2}<\frac{37}{13}.
```

This also bounds individually chosen edges in disconnected regular inputs by applying the argument to their components.

## Why the average is different

For a uniform independent set put $`p_x=\Pr(x\text{ occupied})`$. Toggling $x$ shows $`\Pr(N[x]\text{ empty})=p_x`$. The expected occupation in $`N[x]`$ is at least $`1-p_x`$. Summing gives $`7\sum_x p_x\ge |H|-\sum_x p_x`$. As $`\kappa=3-2(p_u+p_v)`$, regularity bounds its edge average by $5/2$, attained on $`K_7`$.

To challenge replacing the fixed-edge bound by this average, give two adjacent vertices five common neighbors. For each such neighbor attach its own copy of $`K_{4,4}`$, joining that neighbor to all four sites in the first part. Inside that part add a perfect matching and inside the other part add a four-cycle. Every degree is six. The eight-site block has $9+7-1=15$ choices, seven avoiding the first part. Hence at the original edge

```math
 z=22^5,\qquad U=V=15^5,\qquad Z=6672382,\qquad
 \kappa=8489823/3336191>5/2.
```

The public `regular_split` actually requests two graphs on 46 vertices and five on nine vertices. A second test uses five copies of $`K_7`$ minus one edge, each connected by its two spare ends to opposite ends of $uv$. Here $`Z=9^5+2\cdot7^5=92663`$. Both inputs challenge subtraction of a disconnected product.

## Error after all requests

For per-term log error at most $`t\le1/70`$, each oriented relative error is at most $`e^t-1\le t/(1-t)`$. The signed estimate therefore differs from $Z$ by less than $(37/13)tZ/(1-t)$. For this range,

```math
 \frac{37/13}{1-t}\le 3-\frac92t,\qquad
 e^{-3t}\le1-3t+\frac92t^2.
```

Consequently the estimate is between $`e^{-3t}Z`$ and $`e^{3t}Z`$, and clamping below at one is harmless. Equivalently use the slightly tighter coefficient $37/13+t/(1-t)$ checked in the script. To see this coefficient directly, for the downward error bound the positive terms by $t$ times their mass and the negative term by $t/(1-t)$ times its mass. For the upward error the previous coarser bound already suffices since $`(37/13)/(1-t)<3`$. The backward error estimate uses no independence between requests.

With the parent schedule $`r=36\lceil10000d/\epsilon\rceil`$, take $`t=5120|H|/r`$ on each component. Every product has at most $`|H|`$ factors. The resulting total log error is at most $`3\cdot5120d/r<\epsilon/20`$, on the event all at most $3d$ requests meet their budgets. The union bound and the original failure schedule suffice.

For the 47-site graph and $`\epsilon=1/2`$ use $`\rho=10001/10000`$ or its reciprocal on each requested component count. These factors fall inside the log budget $`5120/(36\cdot940000)`$. Writing $T=22^5+15^5$, the 128 independent sign choices give extrema $`2T/\rho-z\rho^5`$ and $`2T\rho-z/\rho^5`$ as predicted. Both lie in $`Z[\rho^{-15},\rho^{15}]`$.

Run `python3 experiments/check_named_degrees_and_errors_in_the_prism_tilt.py` with NetworkX. The check at `f2253316` uses the two-path constructor and actual split order from `593e64b0`. The full calibration lengths and oracle calls remain analytic.
