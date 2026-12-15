# When two nearby ternary readings have eight distinct endpoints

[Construction](../experiments/extending_two_nearby_colours_on_a_ternary_circulant.py) · [Finite placements](../experiments/checking_the_two_middle_words_at_every_relative_placement.py) · [Tests on signed clauses](../experiments/checking_two_colours_with_eight_distinct_ternary_endpoints.py) · [Local identities in Lean](../lean/TwoBoundaryResponses.lean)

**Extension.** Suppose that exchanging the heads of two reversed links $g,h$ gives the positive directed circulant of steps $`k,k+1`$, with arbitrary ternary offsets after rejoining. Suppose $`k\ge2`$, $`n\ge52k+40`$, and the four links $`g,h,e,f`$ have eight distinct endpoints. Then one pattern of local equalities realizes **all nine** ordered colours on the original links $e,f$, at any distance. Its construction and the lift to a word are deterministic polynomial time. The size bound is sufficient. For steps two and three on eight sites the same endpoint condition can leave a missing pair.

This extends the [far pair construction](keeping-an-exterior-colour-while-choosing-a-second-one.md) in distance, with a stronger disjointness hypothesis. The chart theorem assumes a recovered order. On signed clauses `read` uses the [public receiver](three-prescribed-ternary-values-without-a-common-centre.md#rejoin-with-offsets) on its domain without a common centre. It gives a checked word, `False` on an excluded pair from a complete table, or `None` outside the tests. A sufficient construction can decline. We also give the receiver a small table test when it can keep at most six open wires. This result concerns two requests on a restricted class of decoded inputs. It gives no decision procedure for general SAT.

We keep the comparison under signed group connectivity and nowhere-zero flows from the earlier step. [Brewer Castano, McDonald and Nurse, version 1, Theorem 2](https://arxiv.org/pdf/2306.04151v1#page=2) requires group order at least six except seven. It does not supply ternary values obeying the local disjunction. We use no external flow theorem. The relevant comparison here is with the separate [step one calculation](one-missing-pair-despite-every-affine-ternary-reading.md).

## Moving two readings in one interval

Use the [same coordinates and convention](keeping-an-exterior-colour-while-choosing-a-second-one.md#coordinates-and-the-two-link-criterion) over the field of three elements. A positive solution $X$ has reversed heads restored by $`Y_j=X_j+S+X_g+X_h`$, where $S$ is the original offset sum. Each physical colour is an affine permutation of its $`Y_j`$. In particular both measurement rows kill a common translation. Offsets on the rejoined links sum to zero. Conservation alone is consistent, by solving on a spanning tree.

For homogeneous changes use independent site sums $`z_i`$ and flux $c$. Write $`a_i,b_i`$ for the short and long changes. The equations are

```math
\begin{aligned}
 b_i&=c-\sum_{j=1}^k z_{i+j},\qquad a_i=z_i-b_i,\\[0pt]
 F_i&:\quad z_i+c=\sum_{j=1}^k z_{i+j},\qquad
 B_i:\quad z_i+c=\sum_{j=1}^k z_{i-j}.
\end{aligned}
```

Choose either $F$ or $B$ at every site. We want two changes at $`c=0`$ whose sums vanish outside one interval, together with a particular solution including all offsets for the very same pattern. Constant sums $u$ with $`c=(k-1)u`$ represent translation.

Take a middle string $P$ of length $m$ starting at position $s$. Set $`c=0`$ and all exterior sums to zero. Call the resulting square matrix of equations $M$. Require nullity two. For general exterior sums at fixed flux, the two compatibility equations of $M$ are obtained by pairing the right side with a basis of the left nullspace. Write $L,R$ for the two matrices of size $`2\times k`$ acting on the left and right exterior windows, nearest first. We require these properties.

* If $`k\not\equiv1\pmod3`$, a column of $L$ and one of $R$ are independent.
* If $`k\equiv1\pmod3`$, the image $`L\mathbf1`$ is nonzero. Either the joint image of $L,R$ has dimension two or the middle equations themselves force $`c=0`$ in homogeneous solutions with arbitrary windows.

Finally require the two original measurements to be independent on the middle nullspace. We first show that these conditions suffice for $`m\le n/2+8`$. We then prove that such a string and placement exist.

### Getting a particular solution

On each side of the middle place one [closed block with zero charge](keeping-an-exterior-colour-while-choosing-a-second-one.md#from-one-relation-to-many), oriented toward the middle. Reflect the right block, swapping the two letters and reversing its charge coefficients. The charge is a dot product with a middle word, so reflection uses those coefficients in reverse order. Each closed block gives one relation compatible with the offsets. Its homogeneous solutions use translation and one further parameter. When $`k\equiv1\pmod3`$ we take the latter to be $c$. Otherwise subtract translation to set $`c=0`$. The inward window of the remaining unit solution is nonstationary.

Reserve $`4k`$ sites at the middle end, then a window of length $`\max(13,4k+3)`$ for finding the closed block's inner string, and then $k$ sites for its outer margin. Its inward margin uses the first $k$ of the intervening gap. The two reservations fit because

```math
 n-m\ \ge\ n/2-8\ \ge\ 2(5k+\max(13,4k+3)).
```

Fill any remaining outer interval by $B$, propagating from the right closed block in the forward cyclic order. Towards the middle propagate from each block by summing the previous $k$ values and subtracting $c$ in that direction. We may change equations inside either gap, staying clear of its first and last $k$ positions. Thus neither closed relation changes. Both middle motions survive.

Here is the needed refinement of the [two-change argument](keeping-an-exterior-colour-while-choosing-a-second-one.md#a-repair-at-one-adjacent-pair). Suppose a nonzero scalar functional on the final window is prescribed. It can also have an extra term proportional to the original unit amplitude. If it already sees that amplitude, keep this gap. Otherwise one can change at most two equations so that setting the scalar to zero forces the original amplitude and every inserted error to vanish. Indeed the unused slack $`p_i`$ on the unit solution is twice the difference of sums $k$ places apart, and has a nonzero term in each allowed stretch of $k$ positions by nonstationarity. The coefficient $`q_i`$ of a unit additive recurrence error in the final scalar has the same nonvanishing property. Errors in $k$ successive positions span the next window by triangularity, and propagation is invertible.

If both are nonzero at $i$, change that equation. The scalar forces the error to vanish, then the changed equation forces the amplitude to vanish. Otherwise choose $`2k\le i\lt3k`$ with $`p_i\ne0`$ and $`i-k\le j\lt i`$ with $`q_j\ne0`$. Change both. Since $`q_i=p_j=0`$, the scalar kills the error at $j$. Its changed equation sees the later error with coefficient equal up to sign to $`2^{j+k-i}`$, from doubling the cumulative sum of the successive impulse terms. Thus both errors vanish and the equation at $i$ kills the amplitude. This elimination is `twoFlips` in Lean. We introduced one unknown and one equation per change. The space with the scalar left free has dimension at least one, so that scalar now parametrizes it.

For $`k\not\equiv1\pmod3`$ use a functional of compatibility space killing the chosen right column but seeing the chosen left column. Apply the refinement at left alone. Its new one-dimensional response is independent of the right column. Apply the refinement at right with a functional killing this new left response. The compatibility equations now force both responses to vanish. It suffices to try four projective functionals at each end and the unchanged choice, hence at most 25 whole linear systems.

For $`k\equiv1\pmod3`$ subtract a common translation. Besides $c$ there remains a mismatch of the two block constants. Its image is $`L\mathbf1`$ since $`(L+R)\mathbf1=0`$. If the middle forces $`c=0`$ the mismatch vanishes without changes. Otherwise take the scalar quotient by this nonzero image. Some window contributes to the quotient. If the unchanged scalar sees $c$, leave the pattern unchanged. If it vanishes, apply the refinement at that window, including the other window's contribution and the flux term in the extra term proportional to $c$. It forces $`c=0`$ and zero errors. Then the mismatch vanishes as well.

Every changed equation lies outside the support of both compact changes and their differences, since even the last $k$ sites of each inward gap retain their original equations. The final homogeneous dimension is three, from translation and the two compact changes. The $n$ chosen equations on $`n+1`$ conserved parameters therefore have exactly two independent relations. We already have two on disjoint closed blocks with zero charge. This proves affine consistency. The program can stop at any successful linear solve. The independent compact changes then supply all nine values from that one solution.


## Finding the two changes

An adjacent change puts ones on two successive sums, zero elsewhere, with zero flux. If two such columns at cyclic distance at least $`2k+2`$ give independent joint responses, choose the shorter arc between them. For $`k\not\equiv1\pmod3`$ put `FB` at each pair. In the intervening gap of length at least $`2k`$ put $`F^k`$ and fill the rest by $B$. The first $`2k`$ of these equations are closed. They have only translation in their full kernel by the [closed block calculation](every-exterior-ternary-value-despite-dense-offsets.md#a-block-with-exactly-one-relation) with empty middle, hence at zero flux all intervening values vanish. Each pair gives one freedom and requires its own outer $`k-1`$ values to sum to zero. This proves the middle conditions.

When $`k\equiv1\pmod3`$, use `1121` on `FBBB` or `1211` on `FFFB`. At the right pair start at its old start or one later. At the left pair use the reflected choices, starting two or three positions earlier. Replacing one column at a time can keep independence by [the four-letter test](keeping-an-exterior-colour-while-choosing-a-second-one.md#when-the-step-is-one-modulo-three). Indeed a functional annihilating all four alternatives also annihilates the old column. The intervening gap still has length at least $`2k`$ and is filled as before. Its closed equations force $`c=0`$ and leave a single common constant. Each four-letter pattern transmits equality of the exterior constants and has exactly one freedom when they agree, by the same earlier calculation. With exterior zero the intervening constant must therefore vanish. With unequal constant windows the middle cannot be solved. This proves both rank conditions in this case.

### When the two departures are separated by at least twice the shorter step plus two

Rotate and exchange the requests so that $e$ leaves zero and $f$ leaves $d$, where $`2k+2\le d\le n/2`$. We show there are independent adjacent changes as above. For a wire $w$ leaving $t$, the coefficient vector $`\alpha(w)`$ on the sums at zero flux is one on $`[t,t+k]`$ for the short step or minus one on $`[t+1,t+k]`$ for the long step, zero elsewhere. Thus its left endpoint is its head minus $k$, and its right endpoint its tail plus $k$. Its adjacent response $`\beta_i(w)=\alpha_i(w)+\alpha_{i+1}(w)`$ has support the interval enlarged by one place on the left. The two requested intervals are disjoint. Denote the first position of the first by $l$ and the last position of the second by $r$.

Suppose no independent pair at the required distance exists. The response columns at $l,r$ lie on a common line off the diagonal, since their coordinate differences are nonzero. At each of the $`k+5`$ positions just before $l$ and just after $r$ the two coordinates are equal and the column is far enough from the opposite end. Hence the column vanishes at all those positions.

Write $`A=\alpha(g)+\alpha(h)`$. The vanishing gives alternation of $A$ on the left run through $l$, and on the right run from $`r+1`$ through $`r+k+6`$. Each run is zero since $A$ has at most four changes. Neither reversed interval starts at $`l+1`$ because that would share the head of $e$. Nor can one end at $l$, since cancellation at $l$ would require the other to cover $l$ as well. Tracing back to the earlier start, which lies inside the zero run, would then force both starts equal. They have different heads. Thus $`A_{l+1}=0`$. Likewise neither ends at $r$ because the tails differ from that of $f$, and an interval starting at $`r+1`$ would force equal ends. Thus $`A_r=0`$. The two columns at $l,r$ now lie on different coordinate axes, a contradiction.

### Nearby departures

It remains to treat $`1\le d\le2k+1`$. We will translate one of the following strings. Reflection reverses the order and interchanges $F,B$.

| Shorter step | Strings |
|---|---|
| 2 | `FBFBFBBBBBFB`, `FBBFBFFBBBFB` |
| 3 | `FBBBFB` |
| 4 | `FBFBBFFBFB` |
| 5 | `FBBBFFFB`, `FBBBBBFB` and the reflection of the latter |
| even $`k\ge6`$ | $`FF\,B^{k-3}\,FBFBB`$ |
| odd $`k\ge7`$ | $`F\,B^{k-2}\,FFFB`$ and its reflection |

For each, the interior nullity is two. Some left and right columns are independent and $`L\mathbf1\ne0`$ when needed. The [finite check](../experiments/checking_the_two_middle_words_at_every_relative_placement.py) computes these statements by elimination. For $`k\ge6`$ the nearest left and right columns already suffice. Bases on the middle sums are as follows. Reverse the digits for a reflected row.

| Parity | First word | Second word |
|---|---|---|
| even | $`10\,(12)^{k/2}\,02`$ | $`01\,(12)^{(k-4)/2}\,110211`$ |
| odd | $`11\,(21)^{(k-3)/2}\,0000`$ | $`0^{k-1}\,1211`$ |

Here is why checking through eleven suffices for the matrix claims. For either parity pass from $k$ to $`k+6`$ by inserting six $B$ positions before index four, starting at zero. Use constant exterior windows with an arbitrary extra trit on the nearest position of each. For an inserted equation, if the running prefix is $x$ and the exterior contribution is $b$, the new entry is $`x+b`$. The next prefix and contribution are $`(2x+b,b-u)`$, where $u$ is the left exterior constant. Six updates restore both values by `insertSix`. The six entries are forced and have zero sum. In every retained backward equation after the insertion the window begins at most at index three, so it includes all six entries. Earlier backward equations add six copies of the left constant. The first forward equations see the six new entries, while the final forward equations gain six copies of the right constant. Thus the old equations are recovered exactly. This preserves the kernel and all the stated compatibility tests on those exterior inputs. In the displayed bases insertion continues the alternating pair, or inserts six zeroes in the odd second word, by the same recurrence.

### Verifying a successful translate

For each wire $w$ let $`\xi_w`$ be the column of its two values on a translated pair of middle words. We need

```math
 \det(\xi_e-\xi_f,\ \xi_e+\xi_g+\xi_h)\ne0 .
```

Indeed the joint columns are $`\xi_e+\xi_g+\xi_h`$ and $`\xi_f+\xi_g+\xi_h`$. Write down for each wire the vector of determinants against $`\xi_e-\xi_f`$ over every string and translate where this difference is nonzero. A failure means the two vectors for $g,h$ sum to the negative of the vector for $e$. The local equality is `collision` in Lean. An invertible change of the chosen basis does not affect this test.

One can work on a line. Let $`m_*`$ be the maximum string length and put $`D=2k+1`$, $`R=k+m_*+2`$. When either requested wire sees a translated string, that string starts between $`1-m_*`$ and $`D+k`$. Any wire seeing the same string must therefore start within $`[3-R,D+R-3]`$. Even adding a step at either end causes no wrap identification because $n$ is large enough. Remote wires with zero vector may be represented by unused long links in the extra three positions at either end of $`[-R,D+R]`$. To see that there is room, the six candidate links have distinct endpoints, disjoint from the two requests, and one further retained link can block at most two of them.

For $`2\le k\le40`$, loop over the two choices of $e$ at zero and the two choices of $f$ at every $`1\le d\le D`$. Skip common endpoints. Compute the above vectors on the padded interval by taking window sums. For each further wire avoiding the requested endpoints, look up the required complementary vector among earlier wires and check that every match shares an endpoint. The check uses exact trit strings as keys. In 2,195,238 lookups there is no disjoint match.

For $`k\ge41`$ consider an alleged failure on the line. Mark the residues modulo $k$ at distance at most four from the four tails. There are at most 36 marked positions in at most four runs. Delete two consecutive unmarked residues in every period and compress, fixing zero. The increasing map $`\phi`$ on retained sites satisfies $`\phi(i+k)=\phi(i)+k-2`$. It preserves all four tails, their next sites and the eight distinct endpoints, interpreting the steps now as $`k-2,k-1`$. The reduced distance is at most $`2(k-2)+1`$ since zero and one were kept.

Every reduced translate lifts by lifting its start. For either word in the table, compare its prefix sum strictly before an endpoint of a summation interval, taking zero before the start and the full sum beyond the end. The relative index is $`u=t-s,t+1-s`$ or $`t+k+1-s`$, where $t$ is a tail. The four positions immediately before and the four starting at each such interval endpoint were retained. Thus for indices within four of zero or $k$ the corresponding distance is unchanged. Beyond the two margins the prefix is empty or full, and full sums agree. For $`4\le u\le k-4`$ the image remains between four and $`(k-2)-4`$, with the same parity because deletions come in pairs. In this range the displayed prefixes depend only on parity for the given word and parity of $k$, also on reflection. Hence every wire has exactly the same two values on the lifted translate. Failure descends by two, contradicting the finite check. This proves the rotation claim and the extension.


## Limits and checks

Number long and short links leaving site $i$ by $`2i,2i+1`$ respectively. At $`k=2,n=8`$ take $`(g,h,e,f)=(3,11,1,9)`$. On the rejoined chart give the long and short arrivals at $i$ offsets $`r_i,-r_i`$, where the trit string is `11120221`. To form the physical chart exchange heads and corresponding offsets of $g,h$ and negate their slopes. The four pairs of endpoints cover exactly the eight vertices.

For independent enumeration set $`z_0=0`$ by translation. Incoming offsets cancel in conservation. Add $`r_i`$ on the left of each $B$ equation above, from the two different arrival offsets. Enumerate $c$ and three more sums, then extend from left to right. When $B$ fails, $F$ determines the next sum. Check the wrapping equations separately. On restoring the two negative slopes, the counts by trit on $e$ then $f$ are

```math
 \begin{pmatrix}9&6&8\\[0pt]5&0&10\\[0pt]4&7&7\end{pmatrix}.
```

These count exterior configurations. The public width-six calculation agrees, retaining one witness per open boundary and pair of partial sums, charging each term at its departure. This test fixes one positive departure to zero, which leaves the two measurement rows unchanged. Of the 56 configurations none realizes the middle pair. All four nonconstant projective directions take every trit. On the two 720-clause signs the missing requests are $`(-392,-339)`$ and $`(-58,-124)`$. Changing only the first digit of the offset string to two gives two exterior configurations at those same requests on each sign. At length 144 the original eight digits repeated eighteen times give all nine pairs at the very same link positions.

We also moved one request inward on the [earlier dense signs](../experiments/testing_two_prescribed_readings_on_the_original_dense_clauses.py). With $`g,h`$ at zero and requests on short departures one and two, the previous placement rule declines all eighteen. Here the two reversals share a departure. In sixteen trials the [original basis](which-independent-ternary-choices-survive-the-last-check.md) and its single changes suffice. For each alternating 3,780-clause sign the counts through radii zero, one, two and three are $`1,6,7,9`$. Even the six already give full linear projections. The width-ten comparison also finds all pairs there. Thus neither a failed placement nor a missing combination in the first changes certifies absence.

The separate [short-step example](one-missing-pair-despite-every-affine-ternary-reading.md) at `52ed658ce` already obstructs a decision by scalar projections. With three permuted destinations the [two-colour reader](../experiments/choosing_two_colours_on_permuted_short_ternary_links.py) at `0cdd53c28` adds an eight-distinct exception even on growing inputs. It also distinguishes nine outcomes on one pattern from nine needing several patterns. Those step-one comparisons are why the conclusion here specifies both the graph and a single pattern.

The signed replay tests 28 more layouts through 50,400 clauses, every one of their nine words against both added literal constraints and the original clauses, and 330 further charts with dense balanced shifts. The Lean file checks local scalar and determinant identities. The interval placement proof uses the finite Python eliminations and the reduction above. No claim of minimal length or bound for lists of nearby requests is made.
