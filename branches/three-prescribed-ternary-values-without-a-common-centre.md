# Three prescribed ternary values without a common centre

**Claim.** On a [recovered square chart](one-ternary-equation-per-square-in-a-signed-cover.md), suppose the minimum number of reversed links is two. In some choice of local frames with those two reversals, one ordinary link adds a nonzero offset and there are no other offsets. Suppose exchanging the two reversed heads gives the directed circulant of steps $`k,k+1`$ on $n$ vertices, where

```math
k\ge2,\qquad n\ge13k+12 .
```

For **every exterior link**, one can find a single pattern of local choices and three solutions of that pattern realizing the three possible readings of that link. The search is deterministic and polynomial on the original signed input. No particular frames, reversals or order have to be supplied. The pattern may depend on which link is specified. The proof also gives a directly testable sufficient condition for more general offsets and smaller orders.

[Rejoining code](../experiments/reading_a_ternary_arc_without_a_common_centre.py) · [Two adjacent pairs](../experiments/choosing_two_adjacent_pairs_on_an_affine_ternary_cycle.py) · [Rank and signed tests](../experiments/checking_two_adjacent_pairs_at_a_missing_centre.py) · [Lean recurrence check](../lean/UnequalTernaryResponses.lean)

## Rejoin with offsets

All calculations below are over $`\mathbb F_3`$. After subtracting the fixed port offsets $`(0,1,0,2)`$ from each square, the arrivals $x,y$ and departures $z,w$ obey

```math
x+y=z+w,\qquad x=y\ \text{or}\ z=w .
```

A simultaneous centre satisfies both equalities at every square. That condition is invariant under any common affine change of the four readings at each square. In the stated construction no such centre exists. Indeed the positive rejoined circulant is four-edge-connected. It is connected since the steps differ by one. Each step contributes an even number across any cut by its cycle decomposition. A cut of size two would give invariance under one step. Its translates by that step give at least three crossing occurrences from a single crossing of the other step, since both step orders exceed two. Delete the two rejoined links and the one ordinary shifted link. The remaining links therefore connect all vertices in the original drawing too. The four equal readings of each central square would be common across that connected graph, impossible on the shifted link. The test in the reader is simply a linear consistency check in the actual coordinates.

Recover the square data, signed coefficients and candidate minimum pairs as in [the centred calculation](when-two-ternary-reversals-must-both-move.md). A physical request is an indexed rare literal selecting one colour of an external link. For a candidate pair $g,h$ use the resulting local signs. Write $`Y_j`$ for the departure reading on link $j$, and $`c_j`$ for its additive offset. Its arrival is $`Y_j+c_j`$ on ordinary links and $`-Y_j+c_j`$ on the two exceptions. Let $`S=\sum_j c_j`$. Summing conservation forces

```math
Y_g+Y_h=-S .
```

Exchange the two arrival positions. Make every sign positive and set

```math
\delta_g=S+c_h,\qquad \delta_h=S+c_g,\qquad
\delta_j=c_j\quad(j\notin\{g,h\}).
```

These offsets sum to zero. The actual incoming readings are preserved because $`-Y_g=Y_h+S`$ and conversely. Every positive word $X$ with these offsets gives a signed answer by putting

```math
Y_j=X_j+S+X_g+X_h .
```

This is the unique common translation imposing the required sum. Thus a request $`Y_e=v`$ is the following single measurement on the positive chart, with multiplicities retained even for $`e=g`$ or $`e=h`$.

```math
L(X)=X_e+X_g+X_h=v-S. \qquad (1)
```

A common translation does not change any line choice or (1). Changing the local origins on the signed chart by $`u_i`$ changes $S$ by the negative of the sum of the shifts at the two reversed **tails**, with the convention that a new reading is the old one plus $`u_i`$. Indeed each square has two inputs and two outputs, and on a reversed link the ordinary subtraction of the tail shift becomes addition. The net change is $`2(u_{\mathrm{tail}(g)}+u_{\mathrm{tail}(h)})`$, the **negative** of that sum. Substitution shows that the rejoined offsets change by the ordinary head shift minus tail shift. A global reversal of all trits just negates everything. These are all frame differences after fixing the sign pair on a connected chart, up to port ordering. Reversing the drawing exchanges inputs with outputs and preserves the local alternatives.

In particular the rejoined offsets in some frame have support at most three. We need no algorithm to identify those three positions. The vanishing tests used below are frame-invariant. As usual an exact refusal requires an exact test on a faithful chart. The reader reports a decline outside its methods. The fallback after rejoining keeps a single running measurement trit in the boundary table, fixing $`X_g=0`$ to remove the common translation. It declines above ten exposed links.

## Two local changes

Recover the cyclic order by [alternating visits](when-two-ternary-reversals-must-both-move.md#a-basis-of-legal-positive-words) and verify all heads. In the **homogeneous** space of changes let $`a_i,b_i`$ be the readings on the arcs of steps $`k,k+1`$ respectively. The sum $`z_i=a_i+b_i`$ and a constant $c$ are free coordinates. Indeed conservation gives $`z_{i+k+1}=b_i+a_{i+1}`$, so

```math
b_i=c-\sum_{j=1}^k z_{i+j},\qquad a_i=z_i-b_i .
```

Write $F$ for choosing equality of the departures and $B$ for equality of the arrivals. The chosen equation on changes at $i$ is respectively

```math
F_i:\ \sum_{j=1}^k z_{i+j}=z_i+c,\qquad
B_i:\ \sum_{j=1}^k z_{i-j}=z_i+c . \qquad (2)
```

Define $`D_i`$ by $`c=0`$ and $`z_i=z_{i+1}=1`$, all other sums zero. Its outgoing difference is nonzero precisely at $`i-k,\ldots,i-1,i+1`$, its incoming difference precisely at $`i,i+2,\ldots,i+k+1`$. This follows by counting the two nonzero terms in (2). It has nonzero departure readings only in $`[i-k,i+1]`$ with cyclic indices.

Choose $i$ such that $`L(D_i)\ne0`$. To see existence, in the $z$ coefficients of $L$ at $`c=0`$, a short step contributes a positive interval of length $`k+1`$ and a long one a negative interval of length $k$. Three contributions of like sign can sum to zero only if their intervals coincide, impossible since $`g\ne h`$. With mixed signs the two like-signed intervals must be disjoint to be cancelled by the third and their total length exceeds its length. At least one coefficient is zero outside the three intervals. If every adjacent sum vanished the coefficients would alternate, and this zero would propagate to every coefficient. This proves the choice of $i$.

Rotate so $`i=0`$. For an integer $s$ between $`k+2`$ and $`n-k-2`$, choose the following pattern.

```math
F\text{ at }0,\ 2,\ldots,s-1,\ s+1,\qquad
B\text{ everywhere else}. \qquad (3)
```

It admits $`D_0`$ and a common translation. The **opposite** pattern admits $`D_s`$. These statements hold even if the two active regions overlap. We next determine when the first two changes span the entire kernel of (3).


## Two recurrences starting at the second pair

The block from $`s-k`$ through $`s+k+1`$ is closed under its chosen equations. Write its sums as

```math
(u,\ t_1,\ldots,t_{k-1},\ p,\ q,\ t'_1,\ldots,t'_{k-1},\ v).
```

For $`j=s-k+1,\ldots,s-1`$ the forward window at $j$ and backward window at $`j+k+1`$ are identical, so $`t_i=t'_i`$. Write $`T=\sum_i t_i`$. The forward equation at $`s-k`$ and backward equation at $s$ give $`u+c=T+p`$ and $`p+c=T+u`$. Thus $`p=u`$ and $`T=c`$. Likewise $`q=v`$. The remaining forward windows contain $`T-t_i+p+q`$ and hence $`t_i=-(u+v)`$ for every $i$. These conditions also suffice. Subtract a common translation to set every $`t_i`$ to zero. Then $`c=0`$, and the remaining solution on this block is a multiple of

```math
(1,\ 0^{k-1},\ 1,\ -1,\ 0^{k-1},\ -1).
```

Here an exponent on zero denotes a run length.

Propagate left by the forward equations down to index two, and right by the backward equations up to index $`n-1`$. In each direction a new entry is the sum of the last $k$ entries in propagation order. For unit amplitude the left initial list is $`(0^{k-1},1)`$ and the right one is its negative. Define

```math
a'_0=\cdots=a'_{k-2}=0,\quad a'_{k-1}=1,\qquad
a'_{j+k}=\sum_{i=0}^{k-1}a'_{j+i},\qquad
r_j=\sum_{i=1}^{k-1}a'_{j+i}.
```

The two propagation lengths are $`j=s-k-2`$ and $`M-j`$ with $`M=n-2k-4`$. At the first pair the two equations on the remaining variables are

```math
z_0-z_1=\sum_{\ell=2}^{k}z_\ell,\qquad
z_1-z_0=\sum_{\ell=1-k}^{-1}z_\ell .
```

Adding them gives the block amplitude times $`r_j-r_{M-j}`$ equal to zero. If the coefficient is nonzero, only the common translation and $`D_0`$ remain. If it vanishes there is exactly one more free parameter.

### Why some coefficient works

The sequence $r$ satisfies the same order-$k$ recurrence by linearity. It starts with $`1,2`$ if $`k\ge3`$, and with $`1,1,2`$ if $`k=2`$. Suppose it agrees with its reflection on $`2k`$ consecutive indices. It satisfies both the forward and backward recurrences within this interval. For each contained window of length $`k+1`$, either end equals the other end plus the interior sum. The ends agree because two is invertible. The interval therefore has period $k$, and every term in its second half is the same sum of the first half. All terms on the interval agree. Subtracting successive recurrence equations gives

```math
r_{i+k+1}=2r_{i+k}-r_i .
```

The constant propagates backwards to the start, contradicting the initial entries. Thus every $`2k`$ consecutive candidates contain a usable coefficient.

## Compatibility with actual offsets

Fix a pattern with the nonzero coefficient. Conservation alone is consistent since the rejoined shifts sum to zero and the graph is connected. Its affine space has dimension $`n+1`$. The homogeneous calculation says the $n$ chosen line equations restricted to this space have rank $`n-1`$, so there is exactly one compatibility condition.

For a conserved affine word $X$ let $`p_i(X),q_i(X)`$ be its arrival and departure differences, respectively. For a homogeneous word $D$ evaluate differences without the offsets. Polarizing the identity for squared differences gives

```math
\sum_i\big(p_i(X)p_i(D)-q_i(X)q_i(D)\big)
=2\sum_j\delta_j D_j .
```

Indeed the terms involving the two sums at each vertex cancel by conservation, and the edge terms telescope except for the additive shifts. Take $`D=D_s`$. At each vertex where (3) sets one difference to zero, $D$ has the other difference zero. Thus the left side is a combination of the chosen equations alone, with at least one coefficient nonzero. This is the entire compatibility test. In particular (3) has an affine solution precisely when

```math
\sum_j\delta_j(D_s)_j=0 . \qquad (4)
```

Adding a vertex gradient to the offsets does not affect (4) by homogeneous conservation. This argument uses the opposite pattern on the second pair. Simply erasing coordinates at which a single line was fixed would not preserve the difference-of-squares identity.

In the sparse frame each of at most three shifted arcs spoils at most $`k+2`$ consecutive placements of $s$ by the support bound for $`D_s`$. Intersect with the $`n-2k-3`$ consecutive allowed placements. The complement has at most four intervals. To see this even across index zero, a forbidden run wrapping past the end can only truncate the ends of the allowed interval. At least

```math
n-2k-3-3(k+2)\ \ge\ 8k
```

placements remain. One interval has length at least $`2k`$. The reflection argument now supplies a consistent pattern with exactly the two homogeneous directions found above. From any solution, adding multiples of $`D_0`$ realizes all three measurements because $`L(D_0)\ne0`$. Translation back to the signed chart gives all three actual readings, under the same line choices. Every other exterior link can be tested in turn without assuming any history.

The code computes all pair evaluations by sliding sums. It scans placement and response tests directly, then solves the chosen linear system with the requested value imposed. It can try every minimum pair and either orientation of the recovered order, with polynomial overhead. In particular it requires no guess of the sparse frame. For general $m$ shifted links in the rejoined frame, the same proof works if $`n-2k-3-m(k+2)\ge 2k(m+1)`$. For dense offsets no such interval is guaranteed.

## Signed evidence and limitations

The family has unbounded width. For $`n=k^2`$ take both reversals at a common tail, so crossing them just exchanges its two recipients. The graph contains the $`k\times k`$ grid on indices $`ik+j(k+1)\pmod n`$ with $`0\le i,j\lt k`$. They are distinct first by reducing modulo $k$ and then by dividing by $k$. Four-edge connectivity ensures that the pair cannot be switched to fewer reversals. The graph is simple, so another square in the physical cubic drawing could not use two external links between the same two cells. The square partition is forced, and [frame recovery](when-two-square-partitions-give-different-ternary-choices.md) applies. A single ordinary shifted link already makes the simultaneous centre impossible here.

* On the old `MISS` control cross and reverse `3,11` and add one on ordinary link zero. Both 720-clause signings now permit every reading of link eleven, including `-31` and `-204` which formerly failed. On eleven vertices with steps two and three, crossing `0,4` and shifting `1` permits every reading of link two. The small boundary tables have widths six and eight.
* The six larger tests use $`(k,n)=(2,38),(3,51),(5,90),(12,180),(14,196),(18,324)`$, with departures indexed long first. Cross and reverse `0,1`, shift `2` and ask for `3`. Each sign gives a common pattern for all three readings. On 29,160 clauses the literals are `4185,662,-9931` and `16853,3786,8799`. The [prior search through three changed positions](which-independent-ternary-choices-survive-the-last-check.md) also finds each of the 48 individual hits in the small and large tests. The additional result is the shared pattern guarantee for all orders in the theorem.
* On steps one and two use the [actual two-value test](two-actual-ternary-values-inside-a-full-affine-hull.md) from `bf52041ab` and `3103cf647`. At orders 8, 17 and 129 with the specified ordinary offset, each signing loses one of the three values. The 11,610-clause requests `130` and `4942` are empty, both alternatives give checked words. The centre and the affine span alone cannot settle such questions.
* Independent elimination checks 3,689 homogeneous ranks, 2,290 offset compatibilities and 168 translated triples. The signed run also checks every returned word, conflicting trials, the old probes and shortened calls, heavy refusal, parity and the 2,048-assignment host. A clean archive of the signed trials reproduces these results.

[Zaslavsky, Theorem 3.6](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=12) gives signed incidence rank. [The affine piece calculation](one-affine-piece-suffices-for-a-prescribed-ternary-arc.md) uses an unconstrained junction. Here all cells retain their two alternatives. The [group-connectivity comparison](https://arxiv.org/pdf/2306.04151v1#page=2) in Theorem 2 needs order at least six except seven. None of these comparisons supplies the actual shifted three-valued image. Lean 4.19.0 at `--trust=0 -DwarningAsError=true` checked `SlidingResponse.noWindow` given the recurrence difference and both interior sums, and `rejoin` and `translate`, using only `propext` and `Quot.sound`. The block analysis and graph construction are written proofs with executable checks. This restricted result gives no class implication.
