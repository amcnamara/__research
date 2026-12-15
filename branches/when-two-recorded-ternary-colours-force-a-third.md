# When two recorded ternary colours force a third

**A triple of requests on one stretch can have every affine two-dimensional projection full and still force the last choice after the first two.** The three measured links and two reversed links have ten different endpoints. The measured forms are independent on the conserved space. Moving just one reversal one step can free the forced choice, keeping the printed literal names.

[Ordinary reader](../experiments/keeping_a_second_exterior_reading_on_a_short_ternary_cycle.py) · [Permuted reader](../experiments/choosing_two_colours_on_permuted_short_ternary_links.py) · [Tables and physical decisions](../experiments/checking_a_forced_third_colour_on_disjoint_short_links.py) · [Lean implications](../lean/ThirdReadingOnOneTernaryStretch.lean)

The [two-reading test](one-missing-pair-despite-every-affine-ternary-reading.md) already distinguishes a pair from its projections. The three-reading exclusion here survives testing every affine combination of the three in pairs. A fixed-partition real space such as the one in [Traldi, Theorem 5](https://arxiv.org/pdf/1607.04233) does not guarantee a simultaneous ternary lift.

## One changed reversal

Work over $`\mathbb F_3`$. On $`n\ge12`$ sites, with $`3\mid n`$, denote the short and long outgoing trits by $`a_i,b_i`$, going forward one and two steps. Add offsets $`-c_i,c_i`$ to $`a_i,b_{i-1}`$ at their common arrival. The first $`n-5`$ entries of $c$ are zero and the last five one, starting at index zero. At every cell require conservation of the sum, and equality on at least one side.

[Cross and reverse](three-prescribed-ternary-values-without-a-common-centre.md) the two links $`g=b_0,h=a_m`$, moving the offsets with the heads, where $`4\le m\le n-7`$. In the positive description the three original signed readings are

```math
(X,Y,Z)=(b_{-4},b_{-1},b_{-5})+(g+h)(1,1,1).
```

All indices are cyclic. The measured links have six different endpoints and all start in the final stretch. The other four endpoints are $`0,2,m,m+1`$, distinct from these six. At $`m=4`$ the crossed drawing has a pair of opposite links between two and four. It is simple at $`m\ge5`$. It then has edge connectivity four. Indeed before the crossing, a nontrivial cut costs at least six. The number of changes of side in the short cycle is even. Two changes with both parts nonsingleton give four long crossings. Four changes give at least two long crossings, since no long crossings would imply alternation. Removing two links can lower that bound by at most two. All stars retain degree four.

The exact list of omissions uses the digit order $`XYZ`$.

| Residue of $m$ modulo three | Attained triples | Omitted triples | Available $Z$ at $`(X,Y)=(2,1)`$ |
| --- | ---: | --- | --- |
| 0 | 25 | 020, 200 | 0, 1, 2 |
| 1 | 23 | 010, 200, 210, 212 | 1 |
| 2 | 26 | 122 | 0, 1, 2 |

The sets of omissions contain no whole affine line. For the only set of size four, the differences from 210 are independent. Each rank-two affine measurement of three trits has affine lines as fibres, so all nine values occur for **every** such measurement. A dependent list of three conserved readings would have at most nine outcomes. Thus even after linear independence and every pair test, extending the actual earlier choices matters.

## Exact image by the conserved sum

Conservation makes $`t=a_i+b_i+b_{i-1}`$ constant. Translate the positive readings to $`b_0=0`$, preserving the observations and $t$. Define $`u_i=b_i-b_{i-1}+t`$. The exact remaining conditions are

```math
\sum_i u_i=0,\qquad u_i=c_i-t\quad\text{or}\quad u_{i+1}=0.
```

The first follows from $`3\mid n`$ and makes the cyclic reconstruction possible. The second is the choice of equality at cell $`i+1`$. Put $`A=\sum_{i=0}^{m}u_i`$ and $`v_j=u_{n-5+j}`$ for $`0\le j\le4`$. Direct summation gives

```math
Y=(2m+1)t+A+u_0+u_m,\qquad X=Y-v_2-v_3-v_4,\qquad Z=X+t-v_1.
```

* If $`t=0`$, either $`v_1=1`$ giving $`Z=X-1`$, or the last three jumps vanish giving $`X=Y`$.
* If $`t=2`$, every left value $`c_i-t`$ is nonzero. Failure to take one such value propagates zero around the cycle. Taking all of them gives sum five in the field, impossible. Hence all jumps are zero, giving $`X=Y=(2m+1)t`$ and $`Z=X+t`$.
* If $`t=1`$, all first-stretch jumps up to the first deviation are two. After any deviation they are zero, including the next jump at the first site of the final stretch. In particular $`u_0\ne2`$ implies $`u_m=0,A=u_0`$ and $`u_m\ne0`$ implies $`u_0=2,A=2m+u_m`$. If $`u_m\ne2`$, then $`v_0=0`$ and the intervening jumps vanish, giving $`Z=Y+A+1`$ from the sum. When $`u_m=2`$, one only needs $`Y=m+1`$.

For the last case put $`B=2m+1`$. The resulting upper table allows any $X$ and exactly these candidates for the other coordinates.

```math
(Y,Z)\in\{(B,B+1),(B-1,B+1),(-B,1)\}
\ \cup\ \{(r,m+1-r),(m+1,r): r\in\mathbb F_3\}.
```

Taking the union gives the displayed table of omissions. The Lean checks `emptyTail` and `fluxOne` verify propagation and the last finite implication. The checks `missing`, `fixedThird` and `cap` verify the complement, the required change on a prefix and the absence of an omitted line.

For the converse the replay checks the three smallest representatives $`(n,m)=(15,6),(12,4),(12,5)`$. The function `independent` enumerates the trits of three incident links at each vertex, obtains the fourth by conservation, rejects invalid local choices and retains the readings crossing the current cut together with the three accumulated observations and $t$. Entries with the same data have exactly the same continuations. Closing the last cut gives the following sizes and the exact sets above for each $t$.

| Residue | Flux zero | Flux one | Flux two |
| --- | ---: | ---: | ---: |
| 0 | 15 | 21 | 1 |
| 1 | 15 | 18 | 1 |
| 2 | 15 | 24 | 1 |

Every witness extends when three zeros are inserted in the offset list before or after the departure at $m$. Use any gap of the first stretch strictly before $m$, or the gap between $m$ and $`m+1`$. In a gap between $`u_i,u_{i+1}`$ insert three copies of $`-t`$ if $`u_i=-t`$ and three zeros otherwise. In the latter case $`u_{i+1}=0`$. The new relations hold, the sum is unchanged, and reconstruction adds a net zero change to long readings. The first operation increases $m$ by three. The second holds it fixed. Starting at each representative these reach all permitted lengths and positions in the residue class. This proves the exact images. In residue one **both fluxes zero and one realize 211**. The first two readings force the third without forcing a unique flux.

## The same test after three head changes

In the [first permuted placement](one-three-or-five-patterns-for-two-readings-after-moving-three-heads.md#three-placements) take $`n=18k+7`$ with $`k\ge1`$, shifts $`+1,-1`$ on short and long links and marks $`s_0=3k-2,s_1=9k+1,s_2=15k+3`$. Send the two arrivals at $`s_j+2`$ to $`s_{j+1}+2`$ cyclically. Reverse and cross $`g=b_{s_0+2},h=b_{s_1+1}`$. Observe the following three links in stretch zero.

```math
(X,Y,Z)=(b_{s_0+1},b_{s_2+2},b_{s_2+3})+(g+h)(1,1,1).
```

The ten endpoints are distinct. Only 100 is missing. Move the middle mark one step back without changing the named departures, either reversal or the shifts. The ten endpoints remain distinct, all three measured departures remain in stretch zero and **all 27** triples occur.

Here is the exclusion for the first arrangement. In the [endpoint coordinates](one-three-or-five-patterns-for-two-readings-after-moving-three-heads.md#what-the-endpoints-can-do), normalize the three final long readings to $`0,b-y,b-a`$ with fluxes $`y,a,b`$. Each stretch has total increment prescribed by its two ends. Their lengths reduce to $`2,0,2`$ modulo three. At 100 the first two increments of stretch zero are $`d=2+a-b`$ and zero, since the long readings there both equal two. The first increment of stretch one is $`q=1-b+y`$.

At flux $t$ an internal pair of consecutive increments must have first entry $`t-1`$ or second entry $`-t`$. Thus $`d=y-1`$ or $`y=0`$. If $`y=0`$, the zero second entry forces every later one to vanish, so $`d=a-b`$. For stretch one either $`a=2`$, $`q=a-1`$, or every later increment equals $`-a`$, giving $`b-y-q=a`$. At each join require the final increment of stretch $j$ to be its flux minus one or the first increment of stretch $`j-1`$ to be the negative of its flux. When the flux differs from two, a prescribed end propagates all the way to the other end. Check the resulting constant list against the sum and the known first increments. Allow unused restrictions to drop when the flux is two. The predicate `permuted` in Lean implements just these necessary tests. The theorem `excluded` rejects all 27 flux triples.

The direct cut enumeration at $`k=1`$ gives all 26 remaining triples and all 27 for the changed marks. On increasing $k$ by one, insert six increments strictly inside each stretch, preserving the first two and last two increments. At an internal pair repeat the entry witnessing its test six times. This preserves all sums, endpoints and measured values. In the changed placement the second reversed departure is the first site of stretch two, whose first increment was preserved. The proof concerns three separated changes of destination, with no claim on arbitrary permutations.

## Actual pins

The readers now retain a tuple of accumulated readings, including the same offset correction for each after rejoining. The ordered recurrences are linear in length for three measurements. Keeping the full image costs exponential space in the number of measurements if that parameter grows. In particular the [larger-step result for two disjoint measurements](when-two-nearby-ternary-readings-have-eight-distinct-endpoints.md) is a different test. The computation here does not decide general dense lists in polynomial time.

* At 1,080 clauses, $`(530,-551)`$ allows only $`-62`$. The second sign gives $`(-403,123)`$ and only $`-315`$. At 1,350 clauses the first sign keeps $`(787,-753)`$. Moving $m$ from seven to eight replaces the forced $`-401`$ with all three options $`387,-401,-575`$.
* At 2,250 clauses the absent 100 is $`(-289,-112,-83)`$ or $`(-914,144,797)`$. Moving the middle mark makes those same triples feasible. Both signs of the same change also work at 5,490 clauses.

The replay checks 187 ordinary instances, 16 permuted instances and all thirteen possible kernel directions per image. It reads all 594 signed trials over 22 printed files and 324 earlier pairs on the smaller files. Each positive word passes the source clauses and the requested literals. Holding the word and first two requests fixed loses exactly one clause for either wrong last literal. The Lean file verifies the specified implications at trust zero. The enumeration, conversions, growing extensions and physical tests are separate. No complexity-class implication follows.
