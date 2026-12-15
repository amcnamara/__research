# Keeping an exterior colour while choosing a second one

[Reader](../experiments/retaining_one_ternary_reading_while_choosing_another.py) · [Clause trials](../experiments/testing_two_prescribed_readings_on_the_original_dense_clauses.py) · [Finite calculations and propagation in Lean](../lean/TwoTernaryReadings.lean)

**Far pairs.** Use a recovered square transport with two reversed links $g,h$ whose heads can be exchanged to give the positive directed circulant of steps $`k,k+1`$, with $`k\ge2`$. Allow arbitrary shifts. If the departure sites of the requested exterior links $e,f$ have cyclic distance at least $`26k+20`$, all nine ordered pairs occur **except** when the requested links are precisely $g,h$. Then exactly the three pairs with the prescribed sum in the signed frame occur. In either case one pattern of local equalities realizes the entire table. Given the two physical literals one can therefore retain the first and determine every extension to the second, with a checked original word for each success. This need not keep an earlier witness unchanged on the other variables.

**Growing lists.** Say that an adjacent change at $i$ sets the departure sums at $i$ and $`i+1`$ to one and all other sums and the flux to zero. These are homogeneous changes. Given $r$ specified linear measurements on the rejoined chart, suppose $r$ adjacent changes at mutual cyclic distance at least $`12k+8`$ give an invertible matrix of responses. Then one pattern realizes every target vector over the ternary field. Construction of the pattern and of a word for **one** supplied vector is deterministic polynomial time, even for growing $r$. This includes physical requests after the linear conversion below. For example, take the reversed links both leaving zero and requests on arbitrarily many departure sites separated from zero and from one another by that bound. Use the changes starting one position after each requested departure. Only its own change affects each measurement, with a nonzero coefficient.

The code searches the positions for two requests. For a growing list `prescribe` takes the positions and checks the matrix. On signed inputs `read_many` tries the indicated starts, while `signed` builds the full two-link table. Recovery uses the [affine receiver](three-prescribed-ternary-values-without-a-common-centre.md#rejoin-with-offsets) on its domain without a common centre. A failed recognition or a failed sufficient test is a decline. On an already identified chart the construction also covers centred shifts. Outside the distance bounds the code tries a shorter placement and accepts only after a successful solve.

## Coordinates and the two-link criterion

We grant the [dense single measurement](every-exterior-ternary-value-despite-dense-offsets.md), including its difference identity and block calculations, and the [nonstationarity checks](which-interior-colours-survive-two-crossed-ternary-links.md#attaching-a-second-block). The [group connectivity theorem of Brewer Castano, McDonald and Nurse, Theorem 2](https://arxiv.org/pdf/2306.04151v1#page=2) requires a group of order at least six other than seven and does not impose these local choices. The step-one comparison below is why we construct a common pattern.

As in the receiver, positive departures $X$ have offsets $`\delta`$ summing to zero. Restore signed departures by

```math
Y_j=X_j+S+X_g+X_h,\qquad Y_g+Y_h=-S ,
```

where $S$ is the sum of the offsets before exchanging heads. The recovered map from literal colours to these readings is a known affine permutation at each link. Thus the measurement row for link $e$ is the sum of the three coordinates $`e,g,h`$ with repetitions. For the two reversed links alone the displayed sum and the single-link theorem give the exact image.

Write the homogeneous departures in order of increasing step as $`a_i,b_i`$. On the conserved subspace use independent sums $`z_i`$ and flux $c$.

```math
\begin{aligned}
 b_i&=c-\sum_{j=1}^k z_{i+j},\qquad a_i=z_i-b_i,\\[0pt]
 F_i&:\quad z_i+c=\sum_{j=1}^k z_{i+j},\qquad
 B_i:\quad z_i+c=\sum_{j=1}^k z_{i-j}.
\end{aligned}
```

The two choices are equality on departures and on arrivals respectively. A constant sum $u$ with $`c=(k-1)u`$ is a common translation. Flux equals the sum of the homogeneous wires crossing any cut between consecutive positions in the forward order, counting each wire along its forward interval. Indeed the cut after $i$ has sum $`b_{i-k}+\sum_{j=i-k+1}^i z_j=c`$.

Suppose the requested departure sites are far as in the statement. The response of a single wire to adjacent changes is supported from one position before its departure to at most $k$ positions after it. Call the corresponding two disjoint intervals $E,H$. Changes at the two intervals are mutually separated across the intervals by at least $`12k+8`$. On each, at least one response column of the two physical rows is off the diagonal, by subtracting the rows. If no distant pair is independent, all columns on these intervals lie on a common line off the diagonal. Every column outside them is diagonal and far enough from at least one of the two selected columns, since their distance exceeds $`2(12k+8)`$. Thus those other columns vanish.

This would give a nontrivial combination of the two measurement rows vanishing on **all** adjacent changes. Denote its wire coefficients by $`A_i,B_i`$ on the short and long departures. The coefficients on $z$ at zero flux must alternate, hence vanish because the four intervals leave a gap. Cut the circle there, put $`A(x)=\sum A_i x^i`$ and likewise for $B$, and write $`J_m=1+x+\cdots+x^{m-1}`$. The vanishing is the polynomial identity

```math
 A(x)J_{k+1}=xB(x)J_k .
```

There is no wrap through the gap. Since $`J_{k+1}-xJ_k=1`$, we have $`A=xJ_k R`$ and $`B=J_{k+1}R`$. If $`R(1)\ne0`$, each residue class modulo $k$ has nonzero coefficient sum in $A$, and likewise modulo $`k+1`$ in $B$. That needs at least $`2k+1\gt4`$ wires. Hence $`R(1)=0`$, and the coefficient of $c$ also vanishes.

The combination therefore lies in the row span of conservation. A nonzero such row is a potential difference and its support contains the boundary of a nonempty proper level set. Here every cut of size at most four isolates one site. Indeed, invariance under one step would make a nonzero boundary in the other direction repeat at least $`n/(k+1)`$ times. Otherwise each step contributes exactly two crossing edges. Along step $k$ only one orbit can be mixed. If there is more than one orbit, step $`k+1`$ permutes them cyclically and exchanges just one element of the set for one outside. The orbit counts differ by at most one, so the pure orbits force a singleton or its complement. With just one orbit, a proper interval in its order loses one element under the other step. For both sides of size at least two this requires $`k+1\equiv\pm k\pmod n`$, impossible here.

A singleton boundary cannot contain both requested links because of their distance. Both coefficients of the combination must be nonzero, since each row alone has at most three wires and is nonzero. A nonzero conservation row would need all four distinct wires. A formally zero combination is possible only for $`\{e,f\}=\{g,h\}`$, by comparing the coordinates outside the reversed pair. This proves the separated rank condition in every remaining case.


## From one relation to many

Take $`r\ge2`$, since the earlier argument covers one. A [closed block](every-exterior-ternary-value-despite-dense-offsets.md#a-block-with-exactly-one-relation) has $k$ forward equations $F$, a middle pattern $P$ of length $m$, and $k$ backward equations $B$. These equations use just the block sums and $c$. The associated middle word $W$ solves the **opposite** homogeneous equations in the middle at zero exterior and $`c=0`$. We use blocks with a one-dimensional space of such words. Each closed block then has one relation and its homogeneous solution space has dimension two, a translation and one further amplitude.

The relation is compatible exactly when the charge of $W$ vanishes. This dot product of offsets with the departures of the motion can be evaluated on the middle digits using coefficients

```math
 \alpha_i=\delta_{a_i}+\sum_{j=1}^k(\delta_{a_{i-j}}-\delta_{b_{i-j}}).
```

A chosen pattern on the full cycle has as many independent relations as its homogeneous dimension less one, by counting its $n$ rows on $`n+1`$ conserved coordinates. We aim at dimension $`r+1`$ with $r$ disjoint uncharged blocks. Their relations are independent since each is supported on its own block. This suffices for affine consistency since conservation itself is solvable.

Put an **active** middle at each selected start, using the opposite of its listed pattern. The middle word itself gives the desired homogeneous motion. Between successive active middles put an uncharged **closed** block using its listed pattern. Fill from an active middle to the next closed middle with $F$ and from the latter to the next active middle with $B$.

Leave at least $`4k`$ sites between consecutive middles. Ordinarily the active word is `11` with equations `FB`. In one residue class we shift some starts by at most one and increase their length to four. Thus the interval available for an uncharged middle has length at least $`(12k+8)-5-8k=4k+3`$. For $`k=2`$ we keep length two and get fourteen available sites. The selected motions survive all changes below. Their nonzero local differences are confined to the middles and their $k$ neighbours on each side.

### A repair at one adjacent pair

Propagate out of each closed middle through both gaps. In the order of propagation the next sum is the sum of the preceding $k$ values minus $c$. The two equations of an active `11` determine the difference of its sums in two ways. Their compatibility requires the sum of the last $`k-1`$ terms from each side, minus $`2c`$, to vanish. One of the two site sums remains free.

Change equations only in the gap approaching this pair from the left. Its closed source needs a nonstationary right end. This means its nontranslation solution ends with a window other than $k$ equal sums $u$ with $`c=(k-1)u`$. We apply the [two-change calculation](every-exterior-ternary-value-despite-dense-offsets.md#completing-the-pattern-outside-the-block). Suppose the **unchanged** compatibility expression, evaluated before inserting any new errors in this gap, is zero. We can force the amplitude to zero.

Number the gap sites from zero just after the closed middle. On the unit amplitude let $`p_i`$ be the unused equation's slack, twice the difference of the sums at $`i+k`$ and $i$. Let $`q_i`$ be the change in the final test from inserting a unit additive error at $i$ in the recurrence. Both sequences have a nonzero value in every relevant stretch of $k$ sites by invertibility of the recurrence and the reversed response of the last $`k-1`$ sums.

If both coefficients are nonzero at a site away from the first and last $k$ places, replace its equation. The final test forces zero error there, and the new equation forces zero amplitude. Otherwise take $`2k\le i\lt3k`$ with $`p_i\ne0`$ and $`i-k\le j\lt i`$ with $`q_j\ne0`$. Replace both equations. We have $`p_j=q_i=0`$. The final test forces zero error at $j$. Its new equation sees the later error with coefficient $`2^{j+k-i}`$, nonzero since successive cumulative responses double over these steps. The later error therefore vanishes too, and the equation at $i$ kills the amplitude. No other changed gap contributes an error at this active pair.

### When the step is zero or two modulo three

Subtract a translation to set $`c=0`$. Each closed block now has a single amplitude $`x_i`$. For $`k\ge4`$ use the [uncharged placement](every-exterior-ternary-value-despite-dense-offsets.md#placing-the-relation-for-arbitrary-offsets). Both ends of every selected block are nonstationary by the earlier interior calculation. At $`k=2,3`$ allow reflections of the earlier list, interchanging $F,B$ on reversal, and discard stationary right ends. Here are the remaining distinct words.

| Step | Middle words | Length sufficient |
| --- | --- | --- |
| 2 | `11`, `1012022`, `2021011`, `122021011`, `1012021011`, `10122021011` | 13 |
| 3 | `11`, `1211`, `112122`, `221211` | 11 |

Extend a surviving string to the left by each trit, discarding any zero charge at the new start. The Lean checks `small2` and `small3` give empty lists at these lengths.

Number the closed blocks cyclically. The test between blocks $i$ and $`i+1`$ reads

```math
 A_i x_i+B_i x_{i+1}=0.
```

There are only two products in the determinant, one of all the $A$ coefficients and one of all the $B$ coefficients, with signs. If the system is nonsingular we are done. If every $`A_i`$ is nonzero and the system is singular, every $`B_i`$ is also nonzero. The other rows already imply any chosen row. Repair that row from the left. The resulting zero amplitude propagates around the entire cycle.

Otherwise, in the singular case both products vanish. Repair **all** rows with $`A_i=0`$ from the left. Start at an index with $`B_i=0`$. If unchanged, the row forces $`x_i=0`$. If changed, its unchanged test is zero, so repair forces the same fact. Proceed **backwards**. Whenever the next amplitude is zero, an unchanged row forces its own amplitude to vanish, and a changed row has zero unchanged test and forces its amplitude to vanish too. Thus simultaneous repair works even for consecutive changed rows. All errors vanish. The remaining freedoms are translation and one motion per active pair. A solver may keep the original pattern whenever its affine system is already consistent.


## When the step is one modulo three

Here translation leaves $c$ fixed. Two stationary intervals can even have different constants across an active `11`, since $`k-1`$ vanishes. We need two changes to the construction.

First, retain just one active `11`. Replace every other active word in turn by `1121` or `1211` starting at its old start or one site later, with closed patterns `BFFF` or `BBBF` respectively and their opposites active. Preserve the response rank after each replacement. Indeed a functional killing the other columns but seeing the old one exists. If it misses both four-letter words at both starts, its coefficients on five successive sums satisfy

```math
 a+b-c+d=a-b+c+d=b+c-d+e=b-c+d+e=0.
```

Then $`a+b=0`$, contrary to the old response. This is `columns` in Lean.

Second, require each **closed** block to have a solution with nonzero $c$. Then its translation and $c$ are independent parameters, and it has nonstationary ends on a nontranslation solution. We give the details because the earlier uncharged `11` need not have this property.

### Testing a closed block by a change of constant

For an active pattern opposite the closed middle, say it transmits equality if at $`c=0`$ the constants on its two exterior intervals have to agree. This is equivalent to the closed block admitting nonzero flux.

To prove this take a homogeneous conserved word $U$ whose sums are zero to the left, arbitrary on the middle, and one to the right, with $`c=0`$. The two constant stretches extend well beyond the block. Complete the sums arbitrarily on the rest of the circle. On the first $k$ positions of the block the backward equations hold, and on the last $k$ the forward equations hold. For any conserved homogeneous word $V$ write $p,q$ for the arrival and departure differences. By the [difference identity](every-exterior-ternary-value-despite-dense-offsets.md#how-a-dependency-is-represented) restricted to this block,

```math
 \sum_{i\ \mathrm{in\ block}}
 \big(p_i(U)p_i(V)-q_i(U)q_i(V)\big)=-4c(V).
```

Indeed internal products cancel, entering wires of $U$ are zero and exiting wires have value two. Even the long exit from the last site of the middle uses just the next $k$ sums. Conservation gives the outgoing sum of $V$ as its flux. Thus a solution joining distinct constants, normalized to zero and one, forces zero flux on the closed block.

Conversely if the flux vanishes on all solutions of the closed equations, this functional on $V$ is a combination of those equations. Represent the combination in the signed difference form by a vector supported on the chosen coordinates of the block. Subtract it from the differences of $U$ restricted to the block and padded by zeros. The result annihilates the global conserved image, so is itself a conserved difference vector by self-orthogonality. Its representing word is constant on the exterior, which is connected as in the closed-block lemma. Subtract that translation. This word has zero flux from a window in the exterior, zero boundary wires and hence zero sums on the two margins. Subtract it from $U$. The constants on either side are preserved and now the difference vector in the block is supported only on the chosen coordinates. Thus the opposite equations hold and the change of constant is possible. This proves the equivalence.

### Choosing the closed blocks

For $`k\equiv1\pmod3`$, omit `11` from the [earlier list](every-exterior-ternary-value-despite-dense-offsets.md#steps-starting-at-three-or-higher). Its remaining short words all transmit equality. By reflection it suffices to check the middles with closed pattern $`BF B^{m-4}FF`$ and $`4\le m\le k+1`$. Set the left constant to zero, the right one to $v$. In the active equations, sites zero and one have the same value by the second equation. The final two values sum to zero by their backward equations. Writing $`S_i`$ for the suffix starting at $i$, the intervening forward equations give

```math
 S_{m-2}=0,\qquad S_i=2S_{i+1}+(2-m+i)v\quad(2\le i\le m-3).
```

Thus $`S_2=-\lceil(m-4)/2\rceil v`$. At site zero the condition is $`S_2+(2-m)v=0`$. The coefficient is nonzero for either parity of $m$. Hence $`v=0`$. The long word of length $`2k`$ already has a [closed solution of flux two](which-interior-colours-survive-two-crossed-ternary-links.md#attaching-a-second-block).

At $`k=4`$ these words cover every charge string of length twelve by `four` in Lean. For $`k\ge7`$, if there is no pair of successive charges summing to zero, the original placement avoids `11` automatically. Otherwise a length-seven check yields a useful alternative. Any seven letters with such a pair either admit a zero charge among `1121`, `1211`, `11021`, `110021`, `1100021` or alternate one and two throughout. This is `alternate` in Lean. By overlapping windows an uncovered string must therefore alternate everywhere. For even $k$ the long word has zero alternating charge.

For odd $`k\equiv1\pmod3`$, hence $`k\equiv1\pmod6`$, add the following word and pattern. Digits and letters are concatenated, with exponents denoting repetitions.

```math
 W=1111\,(21)^{(k-5)/2}\,10111,\qquad P=B^{k-1}FBFBF.
```

Its alternating charge vanishes, since $`(k-5)/2\equiv1\pmod3`$. A closed solution has $`c=1`$ and sums in the two margins and middle respectively

```math
 0^{k-1}1,\qquad 0^{k-1}21021,\qquad (21)^{(k-5)/2}22001.
```

These satisfy the window recurrence by substitution, using that each complete `21` has sum zero. To check uniqueness of the compact motion at zero exterior, call the last five unknowns $`a,b,c',d,e`$ and their sum $T$. The three backward equations give $a$ equal to the sum before these five, $`c'=2a+b-w_0`$ and $`e=2a+b+c'+d-w_0-w_1-w_2`$. The other two give $`b=c'+d+e`$, $`d=e`$. Working backwards on the prefix, positions three through $`k-2`$ alternate $`T,-T`$ with both endpoints $T$. Then $`w_2=2T-e`$, $`w_1=T`$, $`w_0=-T-c'`$. Summation gives $`a=-c'-e`$ and $`T=c'`$. The last backward equation gives $`c'=e`$, also checked by `long_end`. The displayed nonzero word spans the kernel.

### Completing the cycle at this residue

Every closed block now has its own translation parameter and all have the same flux $c$. Propagate each toward its two neighbours. At the one active `11` the compatibility test depends on $c$ alone, since a translation contributes $`k-1`$ copies of a constant on its side. If this test kills $c$, keep the pattern. Otherwise apply the left repair once, using the solution of nonzero flux at that source. The unchanged test is identically zero, so the repair kills $c$ and all inserted errors.

At zero flux every closed block is constant and propagates that constant. Each of the other active middles transmits equality. They join the cycle minus one edge, so all translations coincide. After subtracting this translation the remaining freedoms are exactly the $r$ compact motions. As before we have the required dimension and affine consistency. In either residue case solve once, then add the linear combination of motions obtained by solving the response system for the requested changes. No enumeration of $`3^r`$ tuples is needed.


## Checks on the printed clauses

The numbered long links come first at each departure in these tests. Requests are rare literals. Every successful returned word is checked on all original clauses, then with both requests encoded, or with the full list encoded. Replacing just the second request in the dense pair tests costs exactly one violated clause with the same extension.

* On the [earlier eighteen signs](every-exterior-ternary-value-despite-dense-offsets.md#physical-trials-and-limits) retain the second site's short link and add the short link half a turn away. The shorter placement succeeds in all 162 cases. At 29,160 clauses the literal lists on seed 37 are $`(4185,662,-9931)`$ and $`(-13727,5689,-13013)`$. Seed 38 gives $`(16853,3786,8799)`$ and $`(-3576,-5307,-13577)`$. With uniform shifts the initial placement fails. Moving the second closed pattern by one position restores consistency. The greedy boundary widths are 10 at 3,780 clauses, 34 at 10,260, 32 at 10,890 and 66 at 29,160. At width ten, keeping both partial sums gives the same nine pairs. The larger layouts exceed that cap. With the earlier [basis coordinates](which-independent-ternary-choices-survive-the-last-check.md), enumerate changed rows on the first basis and test both pinned equations together. On the alternating 3,780 signs the numbers obtained through zero, one, two and three changes are $`1,7,8,9`$. A single change beyond the unmodified basis suffices on all other dense signs. These controls support the uniform proof and give no lower bound against the other searches.
* On both signs for $`(k,n)=(2,152),(4,256),(7,412)`$ exchange and reverse the two long departures half a turn apart. The two reversed links give three pairs, changing just the second to a short link gives nine, and the two short departures one site later also give nine. At 37,080 clauses the three allowed pairs for seed 37 are $`(-21569,-8146),(-14322,3310),(19745,4827)`$. For seed 38 they are $`(-16653,-10770),(7040,-709),(7767,-18127)`$. The negative verdict here comes from the restored sum.
* The fourteen growing-list signs use three through eight requests. On the 23,760-clause sign with seed 37 the eight simultaneous requests are $`(-5724,-12235,100,-8245,-153,-12316,4030,-12087)`$. Five equations were changed. At 44,820 clauses both signs use the new odd-step word on every closed block. One changed equation suffices on each. The separate 882 list tests run all steps two through 22 and list lengths two through eight on six shift assignments per size. The most changes observed was eight. The exceptional residue used a single change in 68 of 294 tests and none otherwise.
* For the [short-step control](../experiments/checking_all_projections_of_two_separate_ternary_pins.py) at `52ed658ce`, replay `separated(2)` at 1,080 clauses. On seed 37 the lists are $`(-243,-340,471)`$ and $`(584,-232,-425)`$, with just $`(-243,-232)`$ missing. On seed 38 just $`(-92,-328)`$ is missing. All sixteen successful words passed the original clauses. Every single linear projection of that eight-point table has its full image. The comparison at steps one and two permits an arbitrarily far missing pair even though the individual readings vary. A span test cannot replace the common affine family above.

The full proof here is mathematical. The Lean 4.19 file checks the short censuses, column replacement, a terminal identity, elimination and zero propagation at trust zero. The Python replay covers the indicated shifts, the public recognition and direct clause scores, selector probes, both shortened 3,144,952 comparisons, heavy refusal, parity and 2,048 host assignments. This is a restricted witness construction. Dense nearby histories and general signed transports remain open.
