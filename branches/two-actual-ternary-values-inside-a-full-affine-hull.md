# Two actual ternary values inside a full affine hull

[Exact image](../experiments/testing_the_actual_affine_values_on_two_step_links.py) · [Original signs](../experiments/checking_affine_ternary_words_before_and_after_rejoining.py) · [Lean checks](../lean/TwoAffineValuesOnATernaryCycle.lean)

For every $`n\ge5`$ there is a chart with two unavoidable negative links and one shifted positive link on which **one arc realizes exactly two colours**. Even the affine hull of the actual solutions fills the space allowed by conservation. The value test and construction take linear time on the recovered cycle.

This distinguishes a prescribed affine value from the [homogeneous use of a span](which-three-arc-sums-are-invisible-after-the-heads-are-rejoined.md). The guarantee with [one fewer independent equation](which-independent-ternary-choices-survive-the-last-check.md) is existential until the equations have been chosen. [Zaslavsky, Theorem 3.6](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=12) gives signed incidence rank. [Traldi, Theorem 5](https://arxiv.org/pdf/1607.04233#page=5) constructs real cycle spaces for a supplied circuit partition. Neither implies that each trit in an affine projection is attained.

## Two unavoidable reversals

Over $`\mathbb F_3`$ use the [square equations](one-ternary-equation-per-square-in-a-signed-cover.md). Incoming and outgoing sums coincide, and at least one pair has equal readings. Start with short arcs $`a_i:i\to i+1`$ and long arcs $`b_i:i\to i+2`$, cyclically modulo $n$. Exchange the heads of $`g=a_0,h=b_0`$ and negate those two links. On one ordinary long link $`b_r`$, $`1\le r\le n-2`$, add one at arrival. Request a tail value on $`b_{n-1}`$.

Since the negatives leave the same cell the simple graph is unchanged. It has only trivial four-cuts and no smaller cuts by the [short and long calculation](which-three-arc-sums-are-invisible-after-the-heads-are-rejoined.md#short-and-long-links). Switching changes the negative set by symmetric difference with a cut, so its minimum size is two. A common centre satisfying both equalities would give a single value at each cell by conservation. The unshifted short links starting at cells one through $`n-1`$ force these values to agree everywhere. The shifted long link contradicts that.

Grant the [public rejoining and recovery](../experiments/reading_a_ternary_arc_without_a_common_centre.py) at `bfc9c1577`. Summing conservation forces the two negative tails to sum to minus one. Thus at the original head of $g$ the new arrival is $`-h=g+1`$, and likewise for $h$. Rejoin positively with offsets one on $`a_0,b_0,b_r`$ and zero elsewhere. Conversely, translate any positive word $X$ by $`1+X_g+X_h`$ to restore the negative tail sum and thereby the crossed chart. The original requested trit is

```math
1+X_g+X_h+X_{b_{n-1}}.
```

As a second experiment put the single extra shift on the negative $g$ itself. Its arrival is $`1-g`$ while the other is $`-h`$. The same calculation gives opposite rejoined offsets $`+1,-1`$ on $`g,h`$ and zero elsewhere, with the same request. Again a common centre is impossible as the negative arrivals would require two different constants. Use $`r=0`$ only as a flag for this placement.

## Decision by differences

For any rejoined offsets $`\alpha_i,\beta_i`$ on short and long links, the total must vanish. Use the arc names for tail readings and put

```math
T_i=a_i+b_i+b_{i-1},\qquad d_i=b_i-b_{i-1},\qquad t=T_0.
```

Conservation becomes $`T_{i+1}-T_i=\alpha_i+\beta_{i-1}`$. For any $t$ and any list of jumps $d$ summing to zero, integrate from $`b_0=0`$ up to common translation and set $`a_i=T_i-b_i-b_{i-1}`$. This gives all conserved assignments. Equality of the incoming or outgoing pair at vertex $`i+1`$ becomes

```math
d_i=L_i=T_{i+1}+\beta_{i-1}
\quad\text{or}\quad
d_{i+1}=R_i=-T_{i+1}.
```

For each $t$ check whether $`L_j=R_{j-1}`$ somewhere. If so, set every $`d_i=R_{i-1}`$ except $`d_{j+1}`$. The test at $j$ is satisfied on the left. Set the unused difference to make the sum zero. Otherwise each difference can satisfy at most one test. There are as many differences as tests, so every difference must satisfy one. Going around the cycle forces all left or all right. Test both sums.

### Which value is missing?

In either experiment let $`u_i=d_i+T_i`$ and $`c_i=T_i+T_{i+1}+\beta_{i-1}+t`$. The latter is independent of $t$. The entire test takes the form

```math
u_i=c_i-t \quad\text{or}\quad u_{i+1}=0,
\qquad
\sum_i u_i=S(t)=nt+1+2r.
```

Indeed $`T_1=t+1`$ and $`T_2,\ldots,T_{r+1}`$ are $`t+2`$ when that range is nonempty. All others equal $t$. The sequence $c$ is one at positions zero through $r$, zero elsewhere. This also holds at the opposite-offset control $`r=0`$.

Both $`t=0,1`$ have a shared slot since both symbols occur in $c$. When $`t=-1`$ no slot is shared. The sum required for $u$ is then $`1+2r-n`$, while the two uniform choices give $`n+r+1`$ and zero. Their differences from the required sum are $`2n-r`$ and $`n-1-2r`$. Neither vanishes exactly when

```math
r\equiv 2n-1\pmod 3.
```

Hence the physical arc, whose value is $`1+t`$, realizes one and two always, and misses zero exactly at this residue. There is an ordinary placement among $`r=1,2,3`$ for every allowed length. With the shift on the reversed link instead, the missing case is precisely $`n\equiv2\pmod3`$.

### The affine hull is full at every miss

Work modulo common translation. For the rest of this calculation take the missing residue. Then $`S(t)=n-1+nt`$, and the number of ones in $c$ is $`r+1\equiv -n`$ modulo three. We show that differences of actual words at fixed $t$ generate the entire zero-sum space of jumps, allowing both feasible values of $t$ across the collection.

Fix a slot $j$ with $`t=c_j`$. Put $`u_j=0`$. Going forward around the cycle, use $`u_l=c_l-t`$ up to but excluding some free slot $i$, fill that slot to match $`S(t)`$, and set all later positions to zero until returning to $j$. This satisfies every test. Moving the free slot from $i$ to $`i+1`$ changes only those two coordinates by opposite amounts, provided $j$ is distinct from both. The change is nonzero precisely when

```math
S(c_j)-\sum_{l=j+1}^{i}(c_l-c_j)\ne0
```

using the forward cyclic sum. Evaluate this expression with $`j=i-1`$ and $`j=i+2`$, respectively. The results are

```math
n-1+(n+1)c_{i-1}-c_i,\qquad
(2n-1)(1+c_{i+2})+c_{i+1}.
```

If both vanish and $n$ is zero modulo three, the four consecutive bits would be $`1,0,1,0`$, impossible for a single run of ones. At residue one simultaneous vanishing requires a zero-to-one transition from $i$ to $`i+1`$. At residue two it requires a one-to-zero transition. The [Lean lemma on these four bits](../lean/TwoAffineValuesOnATernaryCycle.lean) checks the implications. Thus at most one adjacency is lost, and the remaining differences form a connected path or cycle. They span all zero-sum jumps by telescoping. Since $t$ itself varies, the affine hull is the whole conserved chart modulo translation.

Common translations of a positive solution are solutions, so the unrestricted positive hull is full too. On the crossed chart the restoring map is affine and maps the conserved positive space onto the conserved signed space. To see surjectivity, a conserved signed word already has negative tail sum minus one and hence is a fixed point of the map after rejoining. The same full-hull conclusion therefore holds in the physical readings. This says nothing about a hull taken in quadratic indicator coordinates.

## Other linear requests on the same cycle

Use the [short and long order test](../experiments/reading_a_ternary_sum_along_a_cycle_of_short_and_long_links.py), which checks the two outgoing neighbours at every cell. The successor is the one pointing to the other. Verify that the resulting successor permutation is one cycle and that every other neighbour lies two steps ahead. This needs neither a supplied starting wire nor the original gauge.

The callback accepts arbitrary rejoined offsets. On any triple of the flux form $`a_i+b_i+b_{i-1}`$, evaluate $`T_i`$ at the at most three surviving choices of $t$. For another translation-invariant row $`\sum_i(A_i a_i+B_i b_i)`$, substitute the conserved chart. The constant at fixed $t$ is $`\sum_i A_iT_i`$. The remaining coefficient on $`b_i`$ is $`B_i-A_i-A_{i+1}`$. Fix $`b_0=0`$ and take suffix sums of these coefficients for the jump weights on indices from one through $`n-1`$.

Keep the first jump, last jump, accumulated jump sum and accumulated weighted sum. Extending one position checks the intervening disjunction. Closing the cycle checks the last disjunction and requires total jump zero. Keep one predecessor per state to produce an actual assignment for each surviving weighted sum. Only $`3^4`$ states are needed per position. Thus this ordinary bounded-width computation also gives the exact image in linear time for an arbitrary row after chart recovery. The proof of the missing residue did not require the table.

## Controls and limits

For the original prints use the [public reader](../experiments/reading_a_ternary_arc_without_a_common_centre.py) and [exact callback](../experiments/testing_the_actual_affine_values_on_two_step_links.py). The long and short arcs have tail indices $`2i+1`$ and $`2i`$, respectively. At `3103cf647` the [comparison](../experiments/checking_affine_ternary_words_before_and_after_rejoining.py) separately constructs the actual selected triples and all literal values from the known order. It also calls the public reader with only the clauses and one literal.

* Direct enumeration at length five gives counts $`3,9,0`$ for $`t=0,1,2`$ on the shifted ordinary arc at $`r=3`$, and $`9,3,0`$ on the opposite-offset example. Both have augmented rank six with one translation fixed. The program checks all 164 missing placements through length 32 and compares 1,200 arbitrary translation-invariant rows with direct solutions under random balanced offsets.
* For each length in $`5,6,7,8,9,17,129`$, test the ordinary placement $`r\in\{1,2,3\}`$ of the missing residue and also the shift on the negative arc. Use seeds 37 and 38 and all three requested trits. There are 64 checked hits and 20 exclusions. At 11,610 clauses, literals $`130,4942`$ are impossible on the ordinary placement and possible with only the negative arc shifted. Both other readings work in both cases.
* On the first six lengths, the [basis reader](../experiments/looking_for_a_visible_kernel_in_one_ternary_basis.py) at cap three constructs all 54 positives, rejects eight and declines ten. The receiver's bounded table already solves all 24 tested zero-value requests at width six. This is a changed decision for a truncated orientation search and a limitation of the affine-hull test. There is no obstruction to bounded-width search.

```sh
PYTHONPATH=experiments python3.14 -B experiments/checking_affine_ternary_words_before_and_after_rejoining.py
(cd lean && lean -t 0 TwoAffineValuesOnATernaryCycle.lean)
```

The replay includes both original polarity probes at 720 clauses, both shortened calls, the heavy refusal, parity and host checks. Lean verifies the local normalization, field arithmetic and transition implications. The cyclic argument and the reconstruction from signed clauses are outside the Lean check.
