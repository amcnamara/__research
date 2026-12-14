# Information on a tree of measured cubic totals

The [quadratic chain cost](measuring-information-between-cubic-partial-totals-before-selection.md) fails on branching layouts. With the **same state, exact labels and filter**, the lower estimate for a path at 1,024 field bits exceeds 997.95 bits and a balanced tree costs below 67.74 bits. The tree cost still cannot be arbitrarily small. Its optimal order in the regime below is $`pH\log_2 H`$, even with redundant, arbitrarily dependent leaves.

## Model and result

Use a fixed unrooted tree of maximum degree three with $`m\ge2`$ leaves. Put a binary flag at each leaf with an arbitrary joint law. Partition the leaves by deleting each edge $e$ and let $`U_e,V_e`$ be the two sums of the flagged columns. The columns and an offset $c$ are binary vectors of length $`2b`$. Thus $`Y=c+U_e+V_e`$ at every edge. An event of probability $`p\gt0`$ retains only labels in $`S_b=\{(x,x^3):x\in\mathbb F_{2^b}\}`$. The event may reject additional words or use hidden randomness. Write $H$ for the entropy of $Y$ on success, and measure the **unfiltered** cost in bits,

```math
 C=\sum_{e} I(U_e\,;\,V_e).
```

If $`H\to\infty`$ and $`m/p`$ is at most polynomial in $H$, every such tree satisfies

```math
 C\ge(3/2-o(1))\,pH\log_2 H .
```

For uniform retained labels, $`m=2b`$ and any $`2^{-b}\le p\le1`$ there are balanced layouts and laws with $`H=b`$ and $`C\le2pb\lceil\log_2(2b)\rceil`$. The gap in the leading coefficient remains open. The tree is common to all draws. A cost measured only after learning the sampled label would be a different quantity.

[Van den Nest, Dür, Vidal and Briegel, Theorem 3](https://arxiv.org/pdf/quant-ph/0608060v1#page=7) ([published version](https://doi.org/10.1103/PhysRevA.75.012337)) use the largest edge Schmidt rank to describe a pure state by a tensor network on a given subcubic tree. That statement alone does not price the total of the classical correlations. [The sparse Gibbs tree test](tree-cost-of-an-efficiently-prepared-sparse-sat-gibbs-profile.md#entropy-of-small-independent-row-blocks) uses small independent blocks. Here even three identical copies of every bit are allowed. The proof selects a connected region after seeing the edge prices on one tape. It does not require any prescribed block decomposition.

## A cheap balanced layout

Use the $`2b`$ coordinate columns, zero offset and a mixture. With probability $`\alpha=(p-2^{-b})/(1-2^{-b})`$ draw a uniform graph point. Otherwise draw uniform independent bits. Accept by graph membership alone. The success probability is $p$ and its conditional law is uniform on the graph. At any edge let $s$ be the size of the smaller side. That sum has entropy at most $s$. Its entropy given the other side is at least $`(1-\alpha)s`$ by additionally conditioning on the branch. Thus the edge costs at most $`\alpha s\le ps`$. Bisect the leaf list recursively and suppress the degree-two root. Before suppression, the sum of descendant leaf counts over edges is the sum of depths. This proves the upper estimate. At $`p=2^{-b}`$ the product has zero cost.

For an example directly comparable with the earlier chain control, draw the uniform graph with probability $`p=1/b`$ and the fixed nonmember $`(1,0)`$ otherwise. Number the coordinates with the first field element first. A caterpillar formed by repeatedly splitting off the first leaf contains every proper prefix cut. From the [shared-branch calculation](measuring-information-between-cubic-partial-totals-before-selection.md#equal-retained-laws-at-different-initial-costs), and by charging at most the binary branch entropy per edge in the balanced upper, we get

```math
 \begin{aligned}
 C_{\mathrm{cat}} &\ge p b^2-(2b-1)(p\log_2 3+h_2(p)),\\[0pt]
 C_{\mathrm{bal}} &\le 2pb\lceil\log_2(2b)\rceil+(4b-3)h_2(p).
 \end{aligned}
```

The opening numerical bounds follow from these inequalities. No independence between the two coordinates is needed for these estimates on the shared branch.

## Finite lower bound

Suppress all degree-two vertices, removing only copies of existing nonnegative costs. There are now $`2m-3`$ edges. Fix positive integers $`\lambda,L`$ and define

```math
 \begin{aligned}
 a&=\lceil\log_2(4m)\rceil,\qquad
 t=\left\lceil\log_2\left(6(2m-3)m(1+2m)/p\right)\right\rceil,\\[0pt]
 D&=10(a+t+2)2^L.
 \end{aligned}
```

We will prove

```math
 H\le 8+a+4(\lambda+t)+2D+
       \left(\frac2{3L}+\frac D\lambda\right)\frac Cp .
```

For $`\lambda+t\gt m`$ this follows from $`H\le m`$. Otherwise use the following code. All marginal tables, the fixed tree and the original columns are known to the encoder and decoder. This is an entropy argument. Neither building the tables nor indexing all possible outputs is assumed efficient.

### A price on each outcome

At each edge compute the floors $`u,v`$ of the negative binary logarithms of the marginal probabilities of the two observed totals. Use the joint law $P$ on that edge and the product $Q$ of its marginals. On a sampled cell set

```math
 w_e=\max(0,\lfloor\log_2(P/(3Q))\rfloor),\qquad
 M_e=\min(m,u,v,\lfloor\max(u,v)/2\rfloor),\qquad W=\sum_e w_e.
```

The [likelihood and unequal rectangle inequalities](measuring-information-between-cubic-partial-totals-before-selection.md#from-the-measured-likelihood-to-a-price-at-a-cut) at `f6d16acae` are single-cut inequalities. They give $`\mathbb E W\le C`$ and $`\mathbb E[1_{\mathrm{success}}2^{M_e-w_e}]\le6(1+2m)`$. In particular under success the expected $W$ is at most $`C/p`$, and except with probability at most $`1/m`$ every $`M_e\le w_e+t`$. Use two tag bits to distinguish three cases. On the exceptional set send all $m$ flags at average additional cost at most one bit.

Call an edge light when $`w_e\lt\lambda`$. Otherwise it is heavy. There are $`K\le W/\lambda`$ heavy edges. If any light edge has both marginal prices above $`w_e+t`$, then their maximum is below $`2(\lambda+t)`$ because the cap $m$ exceeds $`w_e+t`$. Send the edge index and the two ranks among the marginal atoms with prices below this threshold. This costs at most $`a+4(\lambda+t)`$ bits. These two sums determine $Y$.

### A region with predictable boundary

In the remaining case orient every light edge from a side of price at most $`w_e+t`$ toward the opposite side, with a fixed tie rule. The head side is the component containing the head after deleting the edge. Choose a light edge with as few leaves on its head side as possible. Restrict to that side and root it at the head. The chosen edge is the anchor. Every light edge inside this region points toward the root. Otherwise its head side would be strictly contained and have fewer leaves. The strict leaf decrease follows from degree three at every internal vertex. For a two-leaf tree there is no strict subedge. If there are no light edges, use the entire tree with an arbitrary root and no anchor.

Measure distances from that root inside the region with light length one and heavy length zero. For $`0\le d\lt L`$ let the ball of radius $d$ have $`v_d`$ original vertices. Its boundary in the whole tree has at most $`v_d+2`$ edges by summing degrees inside this connected set. Every boundary edge is light. Every exterior component has a total of price at most $`w_e+t`$ at its boundary edge, including the anchor when present.

Initially $`v_0\le K+1`$. Expanding one level adds at most one new vertex per previous boundary edge plus at most $K$ further vertices reached through heavy edges. Thus

```math
 v_{d+1}\le2v_d+K+2,\qquad v_d+K+2\le 2^d(2K+3).
```

Each ball and its boundary therefore have sizes at most $`2^L(K+2)`$ separately. Every nonanchor boundary edge is used at just one distance. Some radius has sum of nonanchor prices at most $`W/L`$. [CubicTreeLayers.ball and affordable](../lean/CubicTreeLayers.lean) check the recurrence and the simultaneous size and price conclusion given the disjointness. The orientation and tree premises are proved above. Using a global inward root would fail on the triple-arm test below.

### Encoding the possible labels

For this radius transmit the number of boundary edges in $a$ bits and, for each, its index, the exterior orientation and $`w_e`$ in $`2a+1`$ bits. The exterior leaf sets are disjoint. Send the remaining leaf bits in their known order. There are at most $`v_d`$ of them. These data determine the interior contribution and the lists of possible exterior totals. Each list uses at most $`2^{s_e}`$ values, with

```math
 s_e=w_e+t+1\le\lambda+t,\qquad
 T=\sum_{\partial} s_e\le W/L+\lambda+|\partial|(t+1).
```

Here $`\partial`$ denotes the boundary. Only the anchor price may recur at multiple radii. We still have to encode the actual label within the sum of those lists. A saving of one third is available.

For the coding comparison see [Della Fiore and Dalai, v1, proof of Theorem 2.1](https://arxiv.org/pdf/2106.13196v1#page=2) on separable codes. Choose one representative tuple per label. Equal coordinatewise unordered pairs of symbols for two pairs of different labels would give equal sums of the labels. This identifies the unordered pair by the cubic difference property. The fixed-alphabet asymptotic theorem does not itself cover varying alphabets, tapes and headers. The stronger integer-sum condition in their Theorem 3.2 also need not hold for arbitrary rankings of a list. For example the integer ranks zero and two sum to twice rank one, whereas the two different binary vectors have nonzero XOR.

Here a direct finite split suffices. Take lists in order up through the first point where their total width $x$ reaches $`T/3`$. Take none at $`T=0`$. Thus $`x\le T/3+\lambda+t`$. Let $N$ count possible distinct cubic labels consistent with the transmitted data, allowing all independent list choices. Group one representation per label by the remaining list values. Two different labels in one group have difference specified by the two first-part choices. A nonzero difference allows at most two ordered cubic pairs across all groups. The [earlier unequal-list bound](approximate-psd-ranks-of-the-two-cubic-totals.md#counting-across-a-nonempty-gap) therefore gives

```math
 N^2\le2^{T-x}(N+2\cdot 2^{2x}),\qquad
 N\le 2^{T-x}+\sqrt{2}\,2^{(T+x)/2}.
```

An index of length $`\lceil\log_2 N\rceil\le 2T/3+\lambda+t+2`$ suffices. The receiver can reconstruct this list before reading the index. All branches of the code have known lengths after their headers. The entropy of the label is bounded by the expected length even when distinct descriptions decode to the same label.

At this radius the length after the tag is at most

```math
 a+(2a+1)|\partial|+v_d+2T/3+\lambda+t+2
 \ \le\ a+4(\lambda+t)+2+\frac{2W}{3L}+D(K+2).
```

Using the two other cases, taking retained expectations and substituting the bounds on $K$ and $W$ proves the finite inequality.

For the asymptotic statement take $`\lambda=\lceil H/\log_2 H\rceil`$ and $`L=\lfloor\log_2(H/(\log_2 H)^5)\rfloor`$ for large $H$. Then $`a+t=O(\log H)`$, $`D=O(H/(\log H)^4)`$ and $`D/\lambda=o(1/L)`$. The claimed leading coefficient follows.

## Checks

Run `python3 -B experiments/charging_information_on_a_tree_of_measured_cubic_totals.py`. [The checker](../experiments/charging_information_on_a_tree_of_measured_cubic_totals.py) uses the earlier integer likelihood routine with the actual edge partitions. Conditional entropies and displayed information sums are numerical. Combinatorial, price and support checks use integers.

* At $`b=8`$ the shared graph with fixed rejection has costs 18.614487 and 15.300047 bits on the caterpillar and balanced tree at $`p=1/8`$. At $`p=1/256`$ its costs are 0.976908 and 0.847984. The uniform product at that same smaller probability costs zero on both trees. The graph plus product mixture at $`p=1/8`$ costs 6.282485 and 5.113860. These include all 29 edges. All retained laws are identical.
* On the 476 ordered binary shapes with 4, 6 and 8 leaves, suppressing the root may repeat an unrooted layout. The tests also include three-copy trees. Vary the price threshold, direction of ties and per-word loss allowance. Among 173,566 tests, 37,476 use two small sides and 136,090 use a boundary, including 63,746 with heavy edges. The small boundary decoder builds the actual XOR lists and checks that the true label is present within the counted price. These tests use the measured maximum loss or one bit more to exercise the geometry. The universal logarithmic allowance would be vacuous at these sizes.
* In a second test, three identical copies of all $`2b`$ bits appear in three balanced arms attached to a central vertex. On the uniform graph with odd $b$, cubing permutes the field. Each edge inside one arm ignores the opposite two copies by cancellation. The smaller coordinate subset there lies entirely within one field word and the other side determines it. At each of the three central edges one sum is zero and the other is the label. All three arrows point **away** from the center. At $`b=1023`$ the 6,138-leaf tree has summed information 67,512 bits and 186 heavy edges at threshold 32. With four radii the chosen nonanchor price is 1,022 at radius three. With six radii the first minimum has zero nonanchor price at radius four but still 1,025 boundary edges. Their identities and short values must be paid. The implementation builds the tree and uses exact uniform marginal formulas.
* The finite constants are conservative. At $`H=2^{64}`$, $`p=1/H`$ and $`m=2H`$, substituting the tested integer parameters gives a lower coefficient above 0.637 on $`pH\log_2 H`$. At $`H=2^{1024}`$ it exceeds 1.413. These two evaluations are arithmetic only.

The signed archive `0df8752d0` passed the experiment and `cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/CubicTreeLayers.lean` on Lean 4.19. Both declarations use only `propext`, `Classical.choice` and `Quot.sound`. The entropy coding and the transfer from graph membership are written arguments. No general preparation, SAT decision or class separation follows from this distributional cost.
