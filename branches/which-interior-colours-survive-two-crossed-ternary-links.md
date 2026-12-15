# Which interior colours survive two crossed ternary links

[Public reader](../experiments/choosing_a_colour_inside_one_affine_ternary_square.py) · [Tests](../experiments/checking_one_interior_option_against_every_exterior_projection.py) · [Local identities in Lean](../lean/OneInternalTernaryColour.lean)

**Result.** In the [dense offset theorem](every-exterior-ternary-value-despite-dense-offsets.md), suppose the two reversed links $g$ and $h$ rejoin to the directed circulant of steps $`k,k+1`$, with

```math
k\ge2,\qquad n\ge\max(50,14k+3).
```

Allow arbitrary additive shifts. A single request for a colour on an interior edge of a recovered square is decidable in deterministic polynomial time, with an original word on success. The exception to full coverage can be read off locally.

* If the requested cell is incident to at most one of $`g,h`$ in the **rejoined** chart, one pattern of local equalities supplies all three trits on every interior edge of that cell.
* If both are incoming there or both outgoing, two patterns together supply every trit. No single affine line can give every trit on one interior edge there.
* If one arrives and one departs, the physical chart has a negative loop. Two of the four interior edges have only two trits each. The other two have all three. Two patterns give the entire table.

In all three cases every exterior edge has all three trits separately. The last case is a genuine single-literal exclusion. The [older interior control](anchoring-one-end-or-the-other-of-the-same-two-reversed-links.md) also has a missing option, but wire seven is constant in its five solutions. The corrected anchor comparison at `9e475f3f5` concerns proof degree. We use it only as a control.

The input is the signed printed formula and one rare literal. We grant [recovery of the square partition](when-two-square-partitions-give-different-ternary-choices.md), the [minimum pair and affine rejoining](three-prescribed-ternary-values-without-a-common-centre.md#rejoin-with-offsets) and the [compact blocks for exterior requests](every-exterior-ternary-value-despite-dense-offsets.md#a-block-with-exactly-one-relation). The theorem applies when the recovered chart has the stated form. The code tries recovered frames, pairs and orders. An unsupported case can decline. Searches for distorted edge colouring, precolouring extension and transition systems included [Traldi, Theorem 5](https://arxiv.org/pdf/1607.04233#page=5), whose matrix gives the real cycle space of a touch graph for a supplied circuit partition. Here we have to choose local equalities and attain a nonlinear ternary observation.

## The local calculation

Subtract the port constants $`(0,1,0,2)`$ in the recovered order. With the two arrivals first, write the four readings as

```math
(H+p,H-p,H+q,H-q),\qquad pq=0 .
```

The parameter $H$ is their common pair mean. Up to the recovered permutations the interior options are

```math
\begin{aligned}
a&=H+1+p+q+q^2-p^2,\qquad b=-(H+q)-a,\\[0pt]
c&=-(H+p)-a-1,\qquad d=-(H-p)-1-b .
\end{aligned}
```

These are the unique internal colours in the fifteen local states. The constant shift on the first internal edge is applied at the arrival end. The Lean check `square` verifies the four incidence triples, and the finite table in `STATES` also verifies uniqueness. A common change to all four ports adds that same change to every internal trit. Along a line of solutions, at least one of $`p,q`$ vanishes identically, since otherwise the union of their zero sets could cover at most two parameters. Varying the other difference makes each interior expression genuinely quadratic and hence two-valued. This is also checked by `line`.

Let $X$ be the departures of a conserved positive solution after rejoining. Its arrivals add the known shifts $`\delta`$ of total zero. The signed template restores a common translation

```math
Y_i=X_i+S+X_g+X_h,\qquad Y_g+Y_h=-S ,
```

where $S$ is the sum of the signed offsets before rejoining. The positive arrivals, including the translation, agree with the physical arrivals after the swap. Changes of local frame only permute the colours.

If both selected wires occur in the rejoined cell, their sum fixes the sum of the corresponding two local port readings, with known constants. For each possible pair of differences there is exactly one mean. Translate the local coordinates so this sum is zero. The five states are obtained from $`(p,q)=(0,0),(\pm1,0),(0,\pm1)`$. The Lean check `sizes` gives the stated counts for all six choices of port pair. The exact missing colours come by projecting these states through the recovered frame. If the selected ports are on the same side, the mean is fixed, proving the limitation on a single line.

All five states lift. Order the cells with the target at zero. Take the [adjacent sum motion](every-exterior-ternary-value-despite-dense-offsets.md#work-on-the-actual-offset-chart) at positions zero and one, then the one at minus one and zero. The first fixes departure equality and varies the arrival difference at the target. The other exchanges the roles. The dense solver at `e5910c537` realizes either motion for arbitrary shifts. In the rotated order request the sum on the first two outgoing wires. Its first adjacent coefficient is one, so the solver selects exactly this motion. Hence both complete local axes are realized with the forced means. This argument only needs $`n\ge12k+5`$.

## Moving the mean without changing either difference

We now suppose at least one of $`g,h`$ is outside the four incident wires. Write $`z_i`$ for the outgoing sum at site $i$ in a homogeneous change, and $`a_i,b_i`$ for the changes on steps $`k,k+1`$. Use the earlier coordinates

```math
b_i=C-\sum_{j=1}^k z_{i+j},\qquad a_i=z_i-b_i.
```

The two choices $F$ and $B$ set respectively departure and arrival difference to zero. They require the next or the preceding $k$ sums to total $`z_i+C`$. Use a motion $D$ with $`C=0`$, both differences zero at the target and

```math
D_g+D_h-z_0\ne0 .
```

All four ports then change by $`-z_0`$ before restoring the common translation. Thus this motion suffices for every internal edge.

Use the compact words from [the dense construction](every-exterior-ternary-value-despite-dense-offsets.md#a-block-with-exactly-one-relation) in a different role. A word $W$ on an interval of length $m$ specifies the sums inside the interval, zero elsewhere. A pattern $P$ on this interval has **opposite** equations admitting just the multiples of $W$ under zero extension and $`C=0`$. A closed block consists of $k$ letters $F$, then $P$, then $k$ letters $B$. It has two parameters including translation. To use $W$ as a motion choose the opposite of this whole block.

For $`k\ge4`$ take the following active words and their reflections. Reflection reverses the letters and exchanges $F$ with $B$ in the patterns.

* The adjacent word `11`.
* The word $`11\,0^{m-4}\,21`$ for $`4\le m\le k+1`$.
* The word $`1\,0^{k-3}\,1212\,0^{k-3}\,2`$.

Each has its paired pattern from the dense construction. For step three use `11` and `11211` with patterns `BF` and `BFFBF`. For step two use the six words there and their reflections.

### Seeing any nonlocal pair

At $`C=0`$, the wire coefficients in the sums are a positive interval of length $`k+1`$ or a negative interval of length $k$. Let $L$ be the sum of the two wire rows minus the unit at zero. If some adjacent word supported wholly outside $`[-k,k]`$ sees $L$, we are done. Otherwise the coefficients alternate along that outside interval. Some coefficient there is zero by the support bound, so they are all zero.

If either wire interval leaves the window, cancellation outside requires opposite signs and the same exterior endpoint. Indeed an interval is shorter than the window and cannot extend across both ends. Two exterior portions meeting the same side must coincide. If one interval lies wholly outside, the second has to match its entire outside part, and again their far endpoints agree. The wire sum then reduces to a single unit, since the lengths differ by one. If the unit is at zero the two wires have a common departure or arrival there, already excluded. We therefore have either a unit at $`i\ne0`$ inside the window or two intervals wholly inside it.

For $`k\ge4`$, put the target at position $`k+2`$ relative to the beginning of a short word of length $m$ indexed from zero. Only its final two digits `21` are visible in the target window. As $m$ runs from four to $`k+1`$, these yield every adjacent difference on $`[-k,-2]`$. Reflection does the same on $`[2,k]`$. All these changes have both differences zero at the target. A missed row must be constant on each of these two intervals.

To see what remains, write the possible whole wire intervals as

```math
+[-u,k-u]\quad(0\le u\le k),\qquad
-[-u,k-1-u]\quad(-1\le u\le k).
```

The four extreme indices in the two lists give the four incident wires. Every other wire has a coefficient change within at least one of the two intervals of constancy. Two changes on a given side can cancel only with opposite signs and identical endpoints there. On the left this requires a common $u$ in $`[2,k-1]`$. The right endpoints then differ by one and must create no change on $`[2,k]`$, forcing $`u=k-1`$. The wire sum is a unit at one. Reflection leaves the unit at minus one. A unit arising from exterior cancellation likewise must be at one or minus one to survive. In the long word, place the target at position $`k-1`$. The two adjacent sums differ from the central one, and each sum over $k$ neighbours equals the central entry. This disposes of both remaining units.

For $`k=2,3`$, `compact` verifies the finite step directly. Use respectively 19 and 36 rows consisting of the noncentral units and all unordered wire pairs in the window except pairs among the four incident wires. For each word of length $m$ try starts from $`-k-m+1`$ through $k$. Require both window equalities at zero and nonzero evaluation. The test succeeds even when requiring either specified end of the corresponding closed block to be nonstationary, as defined next. These finite loops have no dependence on the circumference.

## Attaching a second block

The active word so far gives a homogeneous motion. We need affine consistency. Use a second, distant word $Y$ from the dense construction with charge $`\sum_e\delta_e Y_e=0`$, evaluating $Y$ on the wires. Its closed block uses the original pattern. Require gaps of at least $`4k`$ between the two **middle words** on each side. Fill the gap going forward from $W$ to $Y$ by $F$, and the gap going forward from $Y$ to $W$ by $B$. Thus the margins immediately around $W$ are the opposites of its closed block. Each gap propagates from $Y$ toward $W$ in its respective order.

A nontranslation solution on a closed block has a **stationary** end if its last $k$ entries toward that end all equal some $u$ with $`C=(k-1)u`$. Its continuation there is constant. For $Y$ at least one end is nonstationary by the [outward propagation argument](every-exterior-ternary-value-despite-dense-offsets.md). We need a gap for which the facing end of the closed block of $W$ is nonstationary too.

For $`k\ge4`$ both ends for $W$ are nonstationary. Here are the details.

* Subtract a translation at a purported stationary end. Its margin and $C$ vanish, and the margin equations force the next $k$ sums toward the middle to vanish. For $`m\le k`$ the full middle is now zero and the other margin follows.
* For $`m=k+1`$ the short word has pattern $`BF\,B^{m-4}\,FF`$. With a stationary left end only the last middle position may remain. The last margin propagates outward from this value by taking sums. The preceding $F$ test sees that value times $`2^{k-1}`$, forcing it zero. With a stationary right end only the first middle position may remain. The $B$ test two positions later sees its value times $`2^{k-2}`$ as propagation runs to the left. These powers are nonzero. The reflected case follows by reversal.
* For the long word the following explicit solution of the closed block is nonconstant on both margins, as seen by substitution in the two window equations. Its constant is $`C=2`$ and the sums are

```math
0^{k-2}\,11\,0^{k-2}\,2112\,0^{k-2}\,11\,0^{k-2}.
```

The closed kernel has dimension two, so this suffices. For $`k=3`$ the two small blocks have both ends nonstationary by direct elimination. At $`k=2`$ we use the side-specific check above.

The [zero-charge placement lemma](every-exterior-ternary-value-despite-dense-offsets.md) needs $`4k+3`$ consecutive positions. For $`k\ge3`$ we have them after reserving the active middle of length at most $`2k`$ and the two gaps. At $`k=2`$ first try the distant adjacent word, which has both ends available. Otherwise choose $Y$ first inside positions 20 through 30. Every required active middle in the finite check lies between minus eleven and eleven. Both gaps are at least eight for $`n\ge50`$. Select the facing end for the active block accordingly. The implementation scans the possible placements.

### At most two changes inside a gap

We justify the rank step for these two general blocks. On the conserved homogeneous space the joint image of arrival and departure differences has dimension $n$ and is its own orthogonal complement for the signed difference form. Consequently the dependencies of a pattern correspond to solutions of the opposite pattern modulo translations. For an affine assignment the right side paired with such a dependency is twice the charge of its representing word. This uses the [full difference identity](every-exterior-ternary-value-despite-dense-offsets.md#how-a-dependency-is-represented) before any equations are removed.

In our pattern the block of $Y$ first leaves a translation and one amplitude. From it the window equations propagate along both gaps up to the middle of $W$. The remaining system on that middle has homogeneous kernel spanned by $W$ at zero outside data. Thus there is at most one freedom beyond translation and $W$. If none, $Y$ is the only dependency up to scale and we are done.

Otherwise take a homogeneous solution $U$ independent of translation and $W$. Its restriction to the closed block of $Y$ has nonzero amplitude. The opposite pattern has the same rank by the difference identity, so it too has an extra solution $V$ with nonzero amplitude on the closed block of $W$. In the chosen gap the two propagate toward each other from nonstationary ends.

Index the gap from zero in propagation order from $Y$. In this order each sum is the previous $k$ sums minus $C$. Let $`p_i`$ be the slack of the opposite test on $U$ at site $i$, and $`q_i`$ the slack of the original test on $V$. Up to nonzero signs $`q_i`$ is the coefficient at that site in the dependency represented by $V$. Both slack sequences have a nonzero entry in every run of $k$ consecutive sites with their required windows in the gap. Indeed for a continued sequence $v$ the opposite slack is

```math
\sum_{l=1}^k v_{i+l}-v_i-C=2(v_{i+k}-v_i).
```

A run of zeroes forces two adjacent windows of length $k$ to coincide. The recurrence then gives the same sum minus $C$ at every position of the second window. It is stationary and the recurrence is reversible. For $V$ read in reverse.

If both slacks are nonzero at one interior site, change its equation. The dependency represented by $V$ forces the original equation too, and the new equation kills the extra amplitude. Otherwise take $`2k\le i\lt3k`$ with $`p_i\ne0`$, then $`i-k\le j\lt i`$ with $`q_j\ne0`$. Thus $`p_j=q_i=0`$. Change both sites. They avoid the first and last $k$ positions of the gap.

On a solution of the changed homogeneous equations, the original dependency forces the old equation at $j$. Through the gap up to site $i$ the propagation therefore agrees with a translation plus some multiple of $U$, except possibly starting at $i$ itself. The new equation at $j$ sees zero from that combination. It sees a slack inserted at $i$ with coefficient $`2^{j+k-i}`$, since the cumulative response doubles until the change leaves the window. Thus even the old equation at $i$ holds. The new equation there kills the amplitude, as desired.

Neither change touches the supports of the differences of $W$ or $Y$. They remain a motion and a dependency respectively. This proves the desired rank and hence consistency by the zero charge. The code tries the unchanged pattern first, then single and paired changes in the permitted interiors. It can accept any consistent pattern, even if its rank is lower. Each trial solves a linear system. Enumerating the displayed word families, rotations, gaps and pairs of sites is polynomial and uses no supplied hints.

## Tests on printed clauses

On the 38-cell step-two and step-three circulant take the incoming long link 70 and the outgoing long link zero at site zero. Exchange their heads, reverse their signs and shift ordinary wire two by one. This creates one negative loop, which cannot switch away. The other negative lies on a cycle avoiding the loop. Indeed deleting the two original links leaves a connected graph by four-edge connectivity, and the reconnected outside link joins vertices in that graph. Hence the minimum is two. The physical cubic graph has parallel occurrences at the loop. The square reader distinguishes the two occurrences. Using the negative loop as an internal edge instead would change the square monodromy to a reflection, outside the required three-cycle. The tests recover the chart from the clauses.

Both 3,420-clause prints pass all 228 exterior requests each. Inside the loop cell the following table shows the two exclusions on each print. Every other listed literal has a checked word.

| Internal edge | Seed 37, in colour order | Seed 38, in colour order | Missing colour |
| ---: | --- | --- | --- |
| 76 | $`-1010,533,-1497`$ | $`960,-1882,990`$ | None |
| 77 | $`-427,1954,-95`$ | $`287,1228,-89`$ | 1 |
| 78 | $`1424,1093,-386`$ | $`-765,1127,1422`$ | 2 |
| 79 | $`-1489,560,1847`$ | $`-1940,118,-704`$ | None |

Keep the clause signs and replace the reversed pair by the two tails at zero. With the same ordinary shift the previously missing colour on edge 77 is now attainable. The tests also replace the single shift by alternating nonzero shifts on all ordinary links. They check the loop, a common tail and a neighbouring interior request through 15,390 clauses. At the neighbour the template motion is needed by this construction since the adjacent sum alone cannot vary the mean with stationary local differences there. These tests include orders smaller than the sufficient bound for which the algorithm succeeds directly.

At `3ca980d32` run

```sh
PYTHONPATH=experiments python3.14 -B experiments/checking_one_interior_option_against_every_exterior_projection.py
(cd lean && lean -t 0 OneInternalTernaryColour.lean)
```

The checks include 358 compact block computations, the finite visibility tests for both ends, and 420 further dense trials with the two anchors near the requested cell. Among the 374 trials with at least one anchor outside, 284 used the first pattern and 90 used one change. This gives no lower bound of two on repairs. The testing code uses the independent packed row operations. A stale pivot in a previous rank regression was corrected separately at `ad4164111` with all 1,190 previous ranks rechecked.

The argument supplies a single named option. It gives no simultaneous extension guarantee for a list of interior requests, and no decision for unrestricted satisfiability.
