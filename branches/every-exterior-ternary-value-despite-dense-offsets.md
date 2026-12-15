# Every exterior ternary value despite dense offsets

**Theorem.** Consider a recovered chart with two unavoidable reversals which rejoins to the directed circulant on $n$ vertices of steps $`k,k+1`$ with

```math
k\ge2,\qquad n\ge12k+5.
```

Allow arbitrary additive shifts on the links. For **each specified exterior link**, a single choice of which pair to equalize at every cell supports all three possible readings. There is a deterministic polynomial algorithm for the choices and the corresponding original words. Choices may depend on the specified link. This concerns a single request with no history of other pins.

[Dense solver](../experiments/realizing_ternary_measurements_through_dense_offsets.py) · [Signed checks and direct ranks](../experiments/testing_dense_shifts_and_the_two_changed_lines.py) · [Lean finite check](../lean/UnchargedTernaryBlocks.lean)

The [isolated-shift proof](three-prescribed-ternary-values-without-a-common-centre.md) needed an interval clear of shifts. We replace its second adjacent pair by a block of up to $`4k`$ cells for $`k\ge3`$. An explicit list suffices at $`k=2`$. Up to two changes outside the block fix a possible rank defect. All subsequent calculations use the field of three elements.

## Work on the actual offset chart

Use the same [rejoining and frame calculation](three-prescribed-ternary-values-without-a-common-centre.md#rejoin-with-offsets), including the exchange of the two reversed heads. The rejoined offsets $`\delta_j`$ have sum zero. A prescribed exterior reading becomes a specified value of $`X_e+X_g+X_h`$ where $g,h$ are the two reversed arcs and $e$ may repeat one of them. The rejoined local rule takes arrivals and departures in order $`x,y,z,w`$ and requires

```math
x+y=z+w,\qquad x=y\ \text{or}\ z=w .
```

We name the departure equality $F$ and the arrival equality $B$. In the space of homogeneous changes, write $`a_i,b_i`$ for the two departures in order of increasing step. The sums $`z_i=a_i+b_i`$ and one constant $c$ are free coordinates for conservation. In these coordinates

```math
\begin{aligned}
 b_i &= c-\sum_{j=1}^k z_{i+j},\qquad a_i=z_i-b_i,\\[0pt]
 F_i&:\ \sum_{j=1}^k z_{i+j}=z_i+c,\\[0pt]
 B_i&:\ \sum_{j=1}^k z_{i-j}=z_i+c .
\end{aligned} \qquad (1)
```

Indices are cyclic. The actual affine equations can be obtained by putting the offsets back on the arrivals. They have a conserved solution because the total offset is zero and the graph is connected.

Use a homogeneous change $D$ with $`c=0`$ and two consecutive sums one, all others zero. Some such change has nonzero measurement by the [interval coefficient argument](three-prescribed-ternary-values-without-a-common-centre.md#two-local-changes). Rotate the two positions to $`0,1`$. Then $D$ needs $`F_0,B_1`$, the $k$ preceding positions set to $B$ and the $k$ following positions set to $F$. Elsewhere it permits both choices. The same construction works for any linear measurement seeing at least one such adjacent pair.

We will find a pattern with just two homogeneous freedoms, the common translation and $D$, and with one compatible dependency. Once found, solve its affine equations by elimination and move by multiples of $D$.

## How a dependency is represented

Let $`p_i,q_i`$ denote arrival and departure differences. On conserved homogeneous words their joint image has dimension $n$. Indeed the only words with all differences zero are common translations. The image is its own orthogonal complement under the nondegenerate form

```math
\sum_i(p_i p'_i-q_i q'_i)
```

because conservation cancels the product of the two sums at every cell and homogeneous link contributions cancel across endpoints. The dimension is half the ambient dimension.

A relation among chosen line equations on a set of cells therefore comes from a homogeneous word $Y$ with the **opposite** equations on those cells and both differences zero off the set. It is unique up to common translation. In detail, place the relation coefficients on the chosen difference coordinates, with sign reversed on departures and zeros on other coordinates. Orthogonality to the homogeneous image gives the representing word. Conversely each such word gives a relation by the same form. For a conserved affine word $X$, polarization gives

```math
\sum_i\big(p_i(X)p_i(Y)-q_i(X)q_i(Y)\big)
   =2\sum_j \delta_j Y_j .
```

Hence if $Y$ gives the only relation up to scalars, compatibility amounts to $`\sum_j\delta_jY_j=0`$. We call this dot product the charge of $Y$. A change of local origins on the positive chart changes the offsets by a gradient and preserves this charge.

## A block with exactly one relation

Use a contiguous block of $`2k+m`$ positions with the first $k$ set to $F$, the last $k$ set to $B$, and the middle $m$ set according to a string $P$. These are closed equations in the block sums and $c$ by (1). The exterior is a consecutive interval of at least $`2k+1`$ vertices, connected by the two steps. To see connectivity, on $`0,\ldots,2k`$ join each consecutive pair up to $k$ through their common neighbour at the larger step from the first. All higher sites attach by the shorter step. Additional vertices attach in the same manner.

For a relation on this block, subtract a common translation to make the exterior zero. All links touching the exterior are then zero. Thus $`c=0`$ by a window in the exterior, and the first and last $k$ sums are zero by conservation. The remaining unknowns form a string $W$ of length $m$ on the middle positions. Their equations are exactly the opposites of $P$ in (1), with zeros beyond the ends. Conversely those equations suffice. All other required windows are zero by the two margins. We want this space of $W$ to have dimension one. Then the block equations on $`2k+m+1`$ variables have dimension two in their kernel, one translation and one further parameter.

Below digits are trits. A superscript on a letter or digit within a string specifies repetitions.

### Steps starting at three or higher

For $`k\ge3`$ use these possibilities.

| Middle word $W$ | Chosen lines $P$ |
|---|---|
| `11` | `BF` |
| `1211` | `BBBF` |
| $`11\,0^{m-4}\,21`$ for $`4\le m\le k+1`$ | $`BF\,B^{m-4}\,FF`$ |
| $`1\,0^{k-3}\,1212\,0^{k-3}\,2`$ | $`B^{k-2}\,H\,F^{k-2}`$ |

In the last row $H$ is `FFBB` if three divides $k$, and `FFFB` otherwise. For the short words every window reaches the appropriate end of the string. With total $T$ and prefix sum $A$ strictly before a site, the opposite equation requires its entry to be $A$ for an arrival equality or $`A-T`$ for a departure equality. Thus fixing $T$ determines the whole word. Substitution gives the nonzero solutions in the table.

Here is the longer calculation for the last word. Its length is $`2k`$. Number its positions from zero. For $`1\le i\le k-3`$, the opposite equations at $i$ and $`i+k+1`$ have the same window. So write the unknowns as

```math
(u,\ x_1,\ldots,x_{k-3},\ p,q,r,s,\ x_1,\ldots,x_{k-3},\ v),
\qquad T=\sum x_i .
```

The two ends and the equations at $`k-2,k-1,k+1`$ yield

```math
p=u+T,\quad q=-p,\quad s=v+T,\quad u=T+r,\quad v=T-p+r+s .
```

Consequently $`r=p+T`$. The common windows give $`x_i=-(T+r+s)`$. If three does not divide $k$, the opposite equation at $k$ reads $`r=p`$, so $`T=0`$ and every $`x_i=0`$ because three does not divide $`k-3`$. This gives $`s=-r`$. If three divides $k$, the equation reads $`r=-s`$, hence $`x_i=-T`$ and $`(k-2)T=0`$. Again $`T=0`$. Both cases give exactly the multiples of the stated word.

### The case of steps two and three

Here are six small blocks. The final column gives a nontranslation vector of the chosen block kernel, listing its sums followed by $c$.

| $W$ | $P$ | Kernel vector |
|---|---|---|
| `11` | `BF` | `0102121` |
| `1012022` | `BBFBFBF` | `000011012020` |
| `1101202` | `BFBFBFF` | `010212211111` |
| `122021011` | `BBBBFBFBF` | `00000011012020` |
| `1012021011` | `BBFBBFBFBF` | `000000011012020` |
| `10122021011` | `BBFBBBFBFBF` | `0000000011012020` |

For a finite check, pad each $W$ by two zeroes at each end and check the opposite equation at each middle site. Form the matrix of (1) for `FF` followed by $P$ and `BB`. Subtract earlier normalized pivot rows until the first nonzero entry has a new index, normalize and save, skipping zero rows. The ranks in order are $`5,10,10,12,13,14`$. The solver's `small` and `homogeneous` reproduce the checks.

## Placing the relation for arbitrary offsets

For $`c=0`$ the charge of a word with sums $z$ is $`\sum_i\alpha_i z_i`$ with

```math
\alpha_i=\delta_{a_i}+\sum_{j=1}^k(\delta_{a_{i-j}}-\delta_{b_{i-j}}).
```

Seek a middle word of charge zero wholly inside the positions $`[4k+2,n-4k)`$, a string of length at least $`4k+3`$. At $`k=2`$ every string of eleven trits contains a valid placement. Extend an avoiding string by each trit, discarding it if any listed word ending there now has zero charge. Survivor counts from length one through eleven are

```math
3,6,12,24,48,96,78,60,36,12,0.
```

`UnchargedBlocks.eleven` checks the equivalent recursion growing on the left.

For $`k\ge3`$, suppose the placements of all the short words have nonzero charge.

* By `11`, zeroes are isolated, and consecutive nonzero entries agree. At any interior zero the neighbours have opposite signs. Indeed on a window $`(a,0,c,d)`$ this follows from `1121`, `1211` and `11` by `UnchargedBlocks.change`. Use the reversed window at the other end.
* Two zeroes at distance two are impossible. The window $`(0,a,0,b)`$ has one zero charge among the two four-letter tests, as does its reverse. If successive zeroes have distance $`3\le d\le k`$, use the word of length $`d+1`$ with first two digits one and final two digits two and one. The two sampled interior entries agree and cancel. Thus successive zeroes have distance greater than $k$.
* If a zero has at least $k$ positions available on each side, put it at position $`k-1`$ of the last word in the first table, indexed from zero. The sampled entries to the left are $a$, those to the right $`-a`$. The charge is $`a+a-0+(-a)-(-a)-(-a)=0`$. Otherwise the central $`2k`$ entries can be taken constant and the same word works since its digits sum to zero.

This locates a compatible dependency even when no adjacent pair works.

## Completing the pattern outside the block

At either end of the block call a stack of $k$ sums stationary when it is constant $u$ with $`c=(k-1)u`$. For a nontranslation kernel vector at least one end is nonstationary. This is visible in the second table. For the first table, suppose both ends are stationary with values $u,v$. The first $k$ equations force the next $k$ sums to equal $u$, one at a time. The final $k$ force the previous $k$ to equal $v$. For $`m\le k+1`$ these intervals overlap or reach the other end. For $`m=2k`$ use the chosen $F$ at middle position $`k-1`$. It gives $`kv=u+c=ku`$. Together with $`(k-1)u=(k-1)v`$ this gives $`u=v`$ over the ternary field. All sums would then be stationary, contradicting the choice of vector.

Use $F$ from the left of the block down through site two and $B$ from the right through site $`n-1`$. In outward order, the rule appends the sum of the last $k$ values minus $c$. Both runs have length $`L\ge3k`$, where $L$ denotes the length of the run being considered. At sites zero and one keep $`F_0,B_1`$. Their two equations read

```math
z_0-z_1=\sum_{i=2}^{k} z_i-c,\qquad
z_1-z_0=\sum_{i=1-k}^{-1} z_i-c .
```

The sum of the right sides must vanish. When this test has nonzero coefficient on the nontranslation parameter, called the amplitude below, only a translation survives on the block. The two remaining equations then leave exactly the freedom to add $D$.

Suppose the test instead vanishes on the whole block kernel. Choose a nonstationary end. Write $`v_i`$ for the value appended at step $i$ of this run on the unit amplitude, starting at zero. Changing the choice at step $i$ means allowing an additive slack in the append rule there and imposing the opposite equation instead. Consider the first $`2k`$ steps, so that none of the final $k$ choices needed by $D$ can be disturbed. Define

```math
p_i=\sum_{j=1}^k v_{i+j}-c-v_i=2(v_{i+k}-v_i).
```

The last equality uses the recurrence at $`i+k`$. Let $`q_i`$ be the effect of a unit slack at $i$ on the sum test when still propagating all the original recurrences.

1. Some $`p_i`$ with $`k\le i<2k`$ is nonzero. Otherwise two consecutive length $k$ windows agree entrywise. Each element of the second is the same sum of a full period minus $c$, hence the window is stationary. The append recurrence is invertible, contradicting the chosen end.
2. Every $k$ consecutive $`q_i`$ include a nonzero entry. A unit slack begins a response with $`k-1`$ zeroes and a one. Propagate with zero constant. The sums of the latest $`k-1`$ values satisfy the same invertible recurrence and start with one. The coefficients $`q_i`$ read that sequence in reverse order from distance $`L-1-i`$.

If any $`p_iq_i\ne0`$ in this range, change that one equation. The sum test forces its slack to zero and the new equation kills the amplitude. Otherwise select $i$ as in part 1 and $`j\in[i-k,i)`$ with $`q_j\ne0`$. Then $`p_j=q_i=0`$. Change both equations. The sum test forces the slack at $j$ to zero. The new equation at $j$ has zero amplitude coefficient and sees the slack at $i$ with coefficient $`2^{k-(i-j)}`$. Indeed the cumulative response from $i$ through $`j+k`$ starts at one and doubles until the original change leaves the window. That slack also vanishes, and the new equation at $i$ kills the amplitude. This is the elimination in `UnchargedBlocks.repair`.

In all cases the final homogeneous dimension is two. There are $n$ chosen equations on $`n+1`$ conserved coordinates, hence one dependency. It is the one already exhibited inside the block and has zero charge. Thus elimination gives an affine solution. Adding the three multiples of $D$ realizes the three requested values. The placement scan, recurrences and linear solve all take polynomial time.

## Physical trials and limits

Use the [affine reader](../experiments/reading_a_ternary_arc_without_a_common_centre.py) and `solve` from the dense solver. Enumerate the recovered frames and minimum pairs, verifying the cyclic order. When a common centre exists, use the [centred construction](when-two-ternary-reversals-must-both-move.md) instead, or apply the same block proof after subtracting the centre. The affine wrapper deliberately passes over centred charts. Neither an unrecognized chart nor a failure to find the stated order is a rejection certificate.

The [signed comparison](../experiments/testing_dense_shifts_and_the_two_changed_lines.py) numbers the long link first, swaps the two heads leaving vertex zero and reverses those two links. The reversed pair is minimum by four-edge connectivity of the positive graph. Indeed, a switch improving the pair would give a cut through at most three edges in the signed drawing containing a reversed edge. The two reversed edges have the same tail, so the boundary size is unchanged by the swap.

* Use orders $`(n,k)=(42,2),(114,8),(324,18)`$ with all offsets one, or one on even departure vertices and zero elsewhere. The coefficients $`\alpha_i`$ are respectively constant one or alternating one and zero. At the first and last orders also use long offset one, short offset minus one. Then $`\alpha_i=k-1`$. All totals vanish in the field. On each example no adjacent pair has zero charge. A centre would make the rejoined offsets a gradient and all charges zero. Moreover no shift of origins can make both links unshifted throughout $`k+2`$ consecutive departure positions, since this would kill an adjacent charge. Thus one cannot simply reframe these examples to restore the old gap hypothesis.
* The last offset rule also obstructs an unrestricted transition argument. At each head the arrival offsets sum to zero. In the slice $`c=0`$ the departure equation is unchanged. If the last $`2k`$ consecutive sums were zero, the backward test at the middle site fails because the two arrival offsets differ. Its inputs before adding offsets are both zero by (1). The forward test then forces the next sum to zero. An arbitrarily long run need not mix the possible starting and ending states.
* In a further direct control at $`(121,9)`$, give both departures offset one except at vertex 40 where both offsets vanish. The chosen middle word `1121` starts at 38 in the supplied order. Changing both positions 57 and 62 raises the chosen rank from 119 to 120, while changing just one of these leaves 119. Changing 75 alone also gives 120. This tests the two-change rule without asserting its optimality. Independent rank checks over 1,001 placements used zero, one and two changes in 657, 343 and one cases. Another 437 random offset and measurement trials checked all three values, the shared pattern and the common affine line.
* On the 18 signed inputs the measurement is at the second vertex, short departure, with requests `K[28]`, `K[31]` and `K[34]`. The 3,780-clause signs give $`(-1123,631,903)`$ and $`(-936,2260,1497)`$. At 29,160 clauses the signed lists are $`(4185,662,-9931)`$ and $`(16853,3786,8799)`$. All 54 returned words meet the clauses and the requested unit encoded by four clauses. A changed unit costs one. The centred and earlier adjacent-pair readers decline throughout, the latter on both candidate gauges. The [three-change basis search](which-independent-ternary-choices-survive-the-last-check.md) also finds words throughout. The new guarantee is uniform in the offsets and uses one pattern for the three values. Both selector probes, both shortened 3,144,952 comparisons, odd cases, heavy refusal and the 2,048 host assignments pass.

The [group connectivity theorem of Brewer Castano, McDonald and Nurse, Theorem 2](https://arxiv.org/pdf/2306.04151v1#page=2) takes groups of order at least six except seven and has no such local equal-pair constraint. The [smaller-step example](two-actual-ternary-values-inside-a-full-affine-hull.md) can miss a trit despite spanning the affine hull. That is why we construct the three points themselves. The case of [permuted, well separated receivers](one-affine-line-for-three-ternary-readings-after-permuting-distant-heads.md) uses another argument. A request on an interior occurrence also needs a separate test, since the interior reading need not be affine on the constructed line. These are restricted witness calculations. The proof of the general block and propagation claims is mathematical, with the finite Lean checks above run at trust zero on Lean 4.19.
