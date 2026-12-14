# Calibrating six path contacts at the true temperature

The [two closed targets](six-path-contacts-at-two-closed-prism-endpoints.md) keep their gap on both signs. The original multiplier of 2,500 on trials per decision can drop to **15 on exactly the same queries**. Another option reduces the final amplifier from 80 levels to 66. These are upper bounds on calls to a hypothetical fresh quarter-TV pair or XOR sampler.

## An independent count from each incident row

The [audit at `65e446ae`](../experiments/check_the_margin_at_six_prism_contacts_by_direct_elimination.py) starts with the unsimplified pairs and singleton sources of `0cf1f4d5`. For each pair $a,b$ receiving its singleton from $c$, the two contact bits and the paired activity of the source obey

```math
   x_c\le x_a+x_b\le1.
```

The singleton is forced to $`1-x_a-x_b`$. Each source has exactly one singleton destination. Hence each feasible vector has a unique choice of silent, paired or singleton rotation at every site. The check sums products of these zero-one factors, eliminating all but the three initial flags and two actual endpoints of the first ordinary pair. Every elimination leaves at most five neighbors on these controls. This includes all suffixes without supplying any decomposition into paths.

Only four assignments survive. Writing the boundary in order, they are $100$ with both targets vacant, and $000$ with either target alone or both vacant. In the first case $X$ is forced and every center is vacant. In the second the centers are free subject to the closed edges. Equivalently, for 34 disjoint repeated children with total count $Z$ and root-vacant count $D$, the four counts are

```math
   Z^{34},\qquad Z^5D^5 (Z^6+D^6)^4,\qquad
   Z^5D^5 (Z^6+D^6)^4,\qquad Z^{10}(Z^6+D^6)^4 .
```

The orders of the two singly occupied cases are immaterial. At the fixed ordinary flag the paired activity is impossible, so singleton and silence are complements. The ordinary signal is its singleton marker and the inverted one reads negated silence. Both give either target occupied. With three disjoint edges the counts are $1,9,9,9$. Independent backtracking through the 39 flags, lifting and decoding all 28 assignments on each sign gives 18 ones on both. With $`K_{2,5}`$ rooted at degree five or two the raw eliminations at 1,155 flags give probabilities $0.57113792989$ and $0.04718786434$, respectively. There are 35 sets, with 33 or 19 avoiding the root. Both 20,790-label orders have the prescribed first row and marker positions. The physical transfer uses the common multiplicity in the parent.

## What changes under a sharper calibration

Use occupation odds $x$ at the repeated root. Its vacancy is $1/(1+x)$. Write $`b=1+(1+x)^{-6}`$. The resulting floor probability is strictly decreasing,

```math
   F(x)=\frac{2 b^4}{(1+x)^5+((1+x)^5+2)b^4}.
```

The coarse endpoints $0.065,0.73$ give probabilities $0.56498570245,0.06476440827$. The original cut $2519/8000$ has worst margin above $0.00011059$ after subtracting $1/4$. Thus the parent heat allowance $`10^{-6}`$ suffices while subtracting $1/4096$ from both margins would lose the separation. That limitation concerns only these coarse bounds.

Use the actual [initial interval from `81061718`](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md#compare-one-vacancy). The tuned root starts at least $`\tau/8`$ from the fixed point of $`f(x)=(1+x)^{-5}`$, on the correct side for separated queries. On $`[0.283,0.2874]`$ the absolute slope exceeds 1.09, the fixed point is interior and both ends map past the opposite boundary. At the first even $d$ with $`1.09^d\tau/8>1/200`$ the iterate has therefore exited on the original side. There is no degree-seven connector in this signal. Each remaining level applies exactly $f$ to five disjoint copies.

For each endpoint enclose by rationals on a grid of denominator $`10^{12}`$. Iterate using the previous upper endpoint rounded down after applying $f$ and the previous lower endpoint rounded up after applying $f$. At 80 further levels the low odds are at most $0.063816166108$ and the high odds at least $0.733908599078$. Even the original cut and $1/4096$ now leave more than $0.0006$. For the sharper prices reserve $`10^{-6}`$ for heat. In fact the registered bound $`2^{-13N-217}`$ is smaller already on the 240,160-bundle control.

| Extra levels | Cut on XOR frequency | Certified net margin exceeds | Margin used | Trial multiplier |
| ---: | ---: | ---: | ---: | ---: |
| 80 | 0.31534 | 0.00130410 | 0.0013 | 15 |
| 66 | 0.31503 | 0.00012932 | 0.000125 | 1,600 |

The shorter choice retains the input degree requirements. Only the number of five-child levels changes. For all depths 0 through 65, even the upper enclosure of the absolute difference between the two endpoint probabilities is below $1/2$. Thus 66 is sharp for separating **these two bounds alone** by a threshold with arbitrary quarter errors. This does not establish simultaneous realization of the extremes by tuned inputs.

## Independent insertion replay

In `calibrated_estimate` the earlier sampler controller still uses three vacancy comparisons per inserted edge. For a graph with $m$ missing edges after the initial cycle factor, $`\tau=\epsilon/(200m)`$ and $`J=3m\,\mathrm{bitlength}(\lceil1/\tau\rceil)`$, put $`B=\mathrm{bitlength}(\lceil J/\delta\rceil)`$. The old trial count before either multiplier is $20000B$. The two multipliers in the table are the least integers $k$ with $`k\gamma^2\ge (1/200)^2`$ at the stated margins $`\gamma`$. The one-sided Hoeffding error conditional on any earlier transcript is at most $`\exp(-B)\le\delta/J`$. Only fresh trials of the same comparison are required. Arbitrary replies in the transition band remain allowed. A union bound and the [existing clipped insertion rule](one-exceptional-triangle-at-the-degree-six-prism-marker.md#relative-counts-and-the-conditional-implication) give the same relative approximation guarantee.

For $`\epsilon=1/5,\delta=1/10`$ the checker directly enumerates each small marked component, including square tilts. It reconstructs all adaptive thresholds, encloses the actual amplified odds for every separated query and feeds the closest integer hit count on the required side. In the slack band it varies the reply. The costs count proposed draws, and the outputs are controller simulations.

| Source | Decisions | Original calls | 80-level calls | 66-level calls |
| --- | ---: | ---: | ---: | ---: |
| $`K_7`$ | 546 | 354,900,000,000 | 2,129,400,000 | 227,136,000,000 |
| $`K_{6,6}`$ | 1,008 | 705,600,000,000 | 4,233,600,000 | 451,584,000,000 |
| Two $`K_7`$ | 1,176 | 823,200,000,000 | 4,939,200,000 | 526,848,000,000 |

All three schedules returned the same simulations, respectively $7.99288,127.00618,63.96836$ to five decimal places, against $8,127,64$. The short schedule reduces the number of terminal copies per branch by $`5^{14}`$. The code checks the interior and edge totals, $45+34E$ triangles for a root signal of $E$ edges, and the registered pivot count symbolically. No high-depth printer or sampler run is asserted.
