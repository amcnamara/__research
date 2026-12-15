# One missing pair despite every affine ternary reading

**A first exterior trit can exclude just one value of a distant second trit even when every scalar affine test is full.** On the directed cycle of steps one and two, the two requested links can have independent adjacent responses at arbitrarily large separation. A separate construction uses eight distinct endpoints for the two observations and the two reversed links. It alternates with the length between eight outcomes and nine. Neither outcome set in that construction comes from a single affine plane.

There is an exact deterministic test for a common plane. In particular, separating **all four** departures cyclically by at least eight suffices at arbitrary offsets. A second linear-time calculation in the ordered chart decides the nine actual outcomes with witnesses, including when the plane test fails.

[Reader](../experiments/keeping_a_second_exterior_reading_on_a_short_ternary_cycle.py) · [Reproduction](../experiments/checking_all_projections_of_two_separate_ternary_pins.py) · [Lean jump tables](../lean/TernaryJumpsOnTwoLongArcs.lean)

## What is measured

Work over $`\mathbb F_3`$ on $`n\ge5`$ cells. Each link carries its departure value. In the positive chart the arrivals add offsets $`\alpha_i,\beta_i`$ on the short and long links $`a_i,b_i`$ from $i$ to $`i+1,i+2`$. Label these links $`2i,2i+1`$. Indices are cyclic. The offsets have total zero. At each cell require equality of the incoming and outgoing sums, with at least one of the two pairs equal.

Use [the rejoining calculation](three-prescribed-ternary-values-without-a-common-centre.md). In the observed chart two links $`g,h`$ exchange destinations and reverse signs. Write $S$ for the total of the observed offsets. After rejoining, each of these two links takes the other's offset plus $S$. Every positive word $x$ gives the original reading on link $e$ by

```math
 Y_e=x_e+x_g+x_h+S .
```

This is invariant under a common translation of all positive readings. Both requests use **the same** translation. For the examples we start with positive offsets and swap the two affected offsets on printing, so $`S=0`$.

Grant the [single-reading theorem](which-affine-readings-on-a-ternary-cycle-can-miss-a-colour.md) and [jump reader](two-actual-ternary-values-inside-a-full-affine-hull.md). In particular the following coordinates are complete.

```math
\begin{aligned}
T_i &= a_i+b_i+b_{i-1}, & T_{i+1}-T_i &= \alpha_i+\beta_{i-1},\\[0pt]
u_i &= b_i-b_{i-1}+T_i, & w_i &= T_i+T_{i+1}+\beta_{i-1},\\[0pt]
(u_i-w_i)u_{i+1}&=0, & \sum_i u_i&=\sum_i T_i .
\end{aligned}
```

The first two equations on the top row leave a free flux parameter $t$, adding a common trit to all $`T_i`$. Thus $`w_i=c_i-t`$. Conversely to prescribe constants $`c_i`$ and $`T_i=H_i+t`$, set $`\alpha_i=-H_{i+1}-c_i`$ and $`\beta_{i-1}=c_i-H_i-H_{i+1}`$. Integrate $`u_i-T_i`$ to obtain the long readings. Then $`a_i=b_i+u_i`$.

At fixed flux, write the two measured rows as a constant vector plus $`\sum_i p_i u_i`$, with $`p_i\in\mathbb F_3^2`$. For a single row with coefficients $`A_i,B_i`$ on short and long links, take its jump coefficient at zero to be zero. Scanning backwards from $`n-1`$ to one, add $`B_i-A_i-A_{i+1}`$ to the succeeding coefficient. This follows by substituting $`a_i=T_i-b_i-b_{i-1}`$ and integrating with $`b_0=0`$.

## A common plane

A plane means nine legal exterior words affine in the two requested trits, realizing them all. The following condition is necessary and sufficient.

* Pick a flux. Pick three sites with noncollinear coefficient points $`p_i`$.
* In each of the three open arcs between those sites there must be a position with $`w_i=0`$.

For sufficiency let the three sites be free. From a free site up to and including the chosen zero, fill subsequent positions with zero. From there up to the next free site fill with the weights. Each local product has a fixed vanishing factor. The sum and two observations now give an invertible three-by-three system.

For necessity, an affine plane cannot be covered by two proper affine lines, each containing only three points. Hence each product has one factor identically zero on the plane. Select one such factor at every row. If the flux varies, two rows cannot both constrain the same jump, since that would require its weight to vanish identically. Every jump is therefore constrained, leaving at most one varying parameter after translation. At fixed flux, the unconstrained jumps must contain three noncollinear coefficient points to give rank two under the sum equation. Between successive free jumps, one row must force the following jump to zero, and the last must force its own jump to its weight. The change between the two rules requires an intermediate zero weight. This proves necessity even when there are extra free sites.

The reader scans for a subsequence of six alternating free and zero positions. It tries both roles at the start and retains one prefix per length and first two coefficient points, discarding the pair after checking noncollinearity at the third free position. All key sets have constant size. [Traldi, Theorem 5](https://arxiv.org/pdf/1607.04233v8#page=5) describes a real cycle space at a given partition. The choice of sites and affine compatibility are additional here.

### A sufficient spacing

Suppose the four departures $`g,h,e,f`$ are in cells with successive cyclic gaps of at least eight. In each open gap the coefficients are constant. Crossing a departure changes that constant by minus its vector of multiplicities, since the short-link formula spreads a change across two successive positions. The four vectors in some order are

```math
 (1,1),\qquad (1,1),\qquad (1,0),\qquad (0,1).
```

No proper nonempty sublist sums to zero and they span the plane. The four gap points are distinct and not all collinear. Among seven sites of a gap some value of $`c_i`$ occurs at two nonconsecutive positions. Two of the four gaps admit the same value. Set the flux to that value. Within each of these two gaps pick a free position strictly between its two zero weights. Take the third free position in a gap whose point is off their line. There are zero weights on both sides of each of the first two sites within their own gaps, as required.

## Two distant responses and one missing pair

Take $`n=6r`$ for $`r\ge2`$, put $`m=3r`$ and $`j=m-1`$. Cross the heads of links zero and one. Set $`H_i=0`$ throughout and

```math
 c_i=\begin{cases}0&i\lt m,\\[0pt]1&i\ge m.\end{cases}
```

Keep the two readings $`X=Y_{2j}`$ and $`Y=Y_{2n-3}`$, on the short link at $j$ and the long link at $`n-2`$. Put $p$ and $q$ equal to the last jump in each half, and $s$ equal to the sum over the first half. Because $`a_0+b_0=t-b_{n-1}`$, we have

```math
 X=s+p+t,\qquad Y=-q-t .
```

Here **exactly** $`(X,Y)=(0,1)`$ is missing. To see the exclusion, fix $`Y=1`$.

* At $`t=0`$, the last jump is two. It forces every preceding jump in the second half to be one and forces $`p=0`$. The second half sums to one. Thus $`X=2`$.
* At $`t=1`$, the last jump is one, different from its weight zero. The first half starts with zero and stays zero because its weight is two. Thus $`X=1`$.
* At $`t=2`$, the last jump is zero and all weights are nonzero. All jumps vanish. Thus $`X=2`$.

For the other eight outcomes and the length transfer define $`R_\ell(w,p,q,s)`$ by starting at jump $p$, appending $`\ell`$ jumps at constant weight $w$, ending at $q$ and summing the appended jumps to $s$. The initial table requires $`q=p,s=0`$. The next table accepts exactly when the previous one accepts ending at $w$ with sum $`s-q`$, or when $`q=0`$ and any previous ending accepts at sum $s$.

From length four the table is full for weight zero. For nonzero weight, a starting jump different from $w$ forces $`q=s=0`$. Starting at $w$ allows any sum when $`q=0`$, and otherwise requires $`s=(\ell-1)w+q`$. The [Lean check](../lean/TernaryJumpsOnTwoLongArcs.lean) proves the base, transition and period three. The first jump of a half is free if the preceding jump equals the preceding weight, and zero otherwise. There remain $`5+3(r-2)`$ jumps there. Hence the two half tables reduce to the same two six-site calculations for every $r$. The declarations `uniform`, `missing` and `possible` verify the reduction and exact image. The program recovers actual readings by the recurrence below.

All-zero jumps realize every flux. Consequently **every affine scalar test that is nonconstant on conserved readings attains every trit**, by the single-reading theorem. In the homogeneous chart two independent adjacent responses are available. Set the flux to zero and all long readings to zero except a consecutive pair of ones. The two nonzero differences are separated by a zero, giving a legal direction. Placing the ones at $`j-1,j`$ changes $X$ by one and $Y$ by zero. Placing them at $`n-3,n-2`$ changes only $Y$ by one. The corresponding outgoing sums are adjacent equal pulses because $`a_i+b_i=-b_{i-1}`$. The spacing grows without bound. The reversed links here do share a departure cell. The [larger-step construction](keeping-an-exterior-colour-while-choosing-a-second-one.md) starts at step two.

At twelve cells the literals for $X$ in order are $`(-243,-340,471)`$ and $`(-92,40,-328)`$ in the two signs. For $Y$ they are $`(584,-232,-425)`$ and $`(-57,248,-234)`$. Each first reading of zero allows the second to be zero or two. Both 13,500-clause signs at 150 cells give the same table.

## Eight distinct endpoints

For $`n\ge8`$ cross links zero and eight. Request links four and twelve. All four links are short in the positive graph and their eight endpoints are distinct. Put $`H_0=1`$ and all other $`H_i=0`$. Take $c$ equal to zero on the first four sites, one on the next two and two from site six onwards.

The exact image is all nine if $`n\equiv1\pmod 3`$ and otherwise all except $`(1,0)`$. To verify the length reduction, keep sites zero through six and apply $`R_{n-7}`$ to the rest starting at jump $`u_6`$. The two readings are determined by the retained jumps and flux, using the origin $`b_{n-1}=0`$. Closure needs just the final jump and omitted sum. Increasing the length by three preserves the required sum and, from eleven cells, the omitted table. It suffices to check lengths eight through thirteen. The replay uses the exact recurrence on all six and continues through 100. A direct enumeration gives 32 translation classes at eight cells.

No common plane works, even on the full cases. Neither of the first two constant runs of $c$ can supply three mutually separated zero positions. With the zeros in the final run, at least two free positions must be strictly between those zeros in the run. Their coefficients agree, since indices seven onward have no measured links. Thus the noncollinearity test fails.

On the 720 clauses only $`(-352,237)`$ and $`(284,143)`$ fail in their respective prints. On both 900-clause versions all nine requests lift, using more than one pattern.

## The smallest possible image

A set of pairs projects onto every trit in every nonzero direction exactly when it meets every affine line. The [Brouwer–Schrijver blocking number theorem, page 251](https://ir.cwi.nl/pub/9858/9858D.pdf#page=1) gives minimum size five here. Directly, a four-point set covering all three values in each direction has just one coincident pair per direction. The six point pairs would have to fit into four directions, since each difference is annihilated by exactly one of them. A smaller set could be enlarged to four.

This bound is attained even at growing distance. Take $`n\ge8`$ not divisible by three and cross links zero and one. Set the positive offsets to one on shorts and minus one on longs. Keep the short link at $`j=\lfloor n/2\rfloor-1`$ and long link at $`n-1`$. The second reading is the flux $t$, with all $`T_i=t`$. The weights are $`-1-t`$ throughout. At zero and one the weights are nonzero. All jumps must vanish or all equal the weight. The sum requires the constant jump $t$, giving first reading $`-t`$. At two, use only the jumps at sites zero and $`j+1`$. They are nonadjacent and can divide the required sum arbitrarily. This changes the integrated long reading at $j$ by any trit relative to the last site, with the jump at $j$ unchanged. Hence the image is

```math
 \{(0,0),(2,1),(0,2),(1,2),(2,2)\}.
```

A projection seeing the first coordinate is full already at second coordinate two. The remaining directions see the flux. The tests include the actual signed eight-cell image and the ordered calculation at each eligible length through 100.

## Reading the pair on the original input

Use `read(C,(first,second),log,try_plane=True)` for signed rare literals. Recover the square chart and try switches to two reversed links, as in the [rejoining reader](when-two-ternary-reversals-must-both-move.md). The implementation also admits a common centre. Check the directed cyclic order after rejoining. It is recovered by the unique out-neighbour sending a link to the other out-neighbour. Use the same tail frame and translation on both links. No cyclic order, offsets, orientation pattern or target word are supplied. Recognition failure gives `None`.

On a recognized input use the plane if available. Otherwise try each flux, saving the first and latest differences $`b_i-b_{i-1}`$, their running total and the two accumulated readings. Charge the constant contributions initially. At each step try each new difference satisfying the product with the previous one. Merge equal keys and retain a predecessor. Check closure and zero total at the end. Induction on prefixes proves that precisely the feasible pairs survive. There are at most $`3^5`$ keys per layer. The ordered computation is linear in the number of cells with linear memory, including the construction of representative words. The public recognition and lifting are polynomial in the explicit formula length. A missing pair returns `False`. Every positive answer is checked on both literals and all original clauses.

The replay compares 275 independent lists against direct enumeration at five through nine cells. Fifty give all nine without a plane. It separately checks 250 marker searches by six-site enumeration and 370 spaced affine planes. On the 20 signed inputs through 20,160 clauses it checks all 180 joint decisions, appending the second literal's clauses while retaining the first on every lifted word. It includes the sparse eight-cell trial with 76 classes that first showed six pairs, both shortened 3,144,952 calls, the original probes, 2,048 host assignments, parity and the heavy refusal.

The obstruction concerns reusing a first requested value. It leaves the steps above one to the separate construction. Even the missing pairs here are decidable efficiently. There is no complexity-class consequence.
