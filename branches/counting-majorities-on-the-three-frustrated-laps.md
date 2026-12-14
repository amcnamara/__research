# Exact majority and remainder counts on the three frustrated laps

Fix a stratified order of the all-positive-helper, fully frustrated triangle family in [the whole-lap construction](stationary-flow-of-whole-lap-private-orbits.md). There are $n$ triangle names, three laps of length $n$, and $51n$ original clauses. The [joint-word model](../experiments/four_phase_native_triangle_laps.py) assigns a geometry record $`r_v`$ from four even triples to each name $v$. Taking the bitwise XOR with the alternating slots gives the physical geometry $b$. A private word $h$ has $3n$ bits. Call name $v$ perfect for phase $p$ when $`r_v=p`$ and $`h_i=1-b_i`$ on each of its nonstart slots. The three lap starts are ignored **only for ownership**, including on the printed ring. A phase owns the word when strictly more than half the names are perfect for it. All ties and all other unowned words form the remainder.

**Theorem.** For any such order, any even penalty in bits $`P\ge2`$, and any pins on the records or private bits, all five sector masses can be computed exactly in $`4^n\mathop{\mathrm{poly}}\nolimits(n,P)`$ bit operations and polynomial space. The same bounds hold for exact conditional sampling of any positive sector, in expected bit time. This applies to the printed ring, the three closed laps and the open reference. On the printed ring the usual conditional draw of the common spin root, pads and helpers returns a complete native word. The bounds require no expansion assumption.

## Counting the five masses

Let $`s=\lfloor n/2\rfloor+1`$. For Boolean perfection indicators $`I_v`$ at one fixed phase use the exact threshold polynomial
```math
 {\bf1}_{\sum I_v\ge s}=
 \sum_{j=s}^n(-1)^{j-s}\binom{j-1}{s-1}
 \sum_{|A|=j}\prod_{v\in A} I_v.
```
For a word with $k$ perfect names the right side is the binomial inversion of the length-$`n`$ sequence $`{\bf1}_{k\ge s}`$. Its degree-$`j`$ coefficient equals the partial alternating binomial sum $`\sum_{i=s}^j(-1)^{j-i}\binom ji=(-1)^{j-s}\binom{j-1}{s-1}`$.

In a term indexed by $A$, fix $`r_v=p`$ on $A$. At most $`4^{n-j}`$ geometries survive. For each one pin its nonstart private bits on $A$ to their prescribed values, skipping incompatible evidence. The remaining private weight factors over consecutive private bits. One binary matrix trace sums the printed ring. Three traces sum the closed laps. For the open reference delete the incoming geometry and helper factors at the three starts and the outgoing helper at each start, as prescribed by the native exponents. A trace with its wrap factor removed still sums over both values of its initial bit. At a pinned site zero the column for the excluded value in its incoming matrix.

At each site the geometric factor is one of $`1,2^{-P/2},2^{-P}`$. A present helper multiplies a $00$ pair by $`(1+2^{-P})/2`$. Scaling each matrix by $`2^{2P+1}`$ makes it integral. The product of these scales is the model's `integer_scale`. Every count, signed partial sum, coefficient and conditional rank needs $O(n(P+1))$ bits. The exponentially many terms add only $O(n)$ bits, even before cancellation.

Over a whole phase the number of masked traces is at most
```math
 \sum_{j=s}^n\binom nj4^{n-j}\ \le\ 2^n4^{n/2}=4^n.
```
An additional $4^n$ traces with only the supplied pins give total mass. Subtract the four disjoint majorities using exact integers. The implementation traverses geometries first so that every subset on the same geometry reuses its local matrices. It streams the subsets. All five integers use the same scale.

For a specified positive sector choose a single uniform integer rank below its pinned mass. In order, fix every free record and then every free private bit by counting the same sector with one additional pin and selecting the subinterval containing the rank. Each refinement partitions its parent mass exactly. This gives the original word weights even in a sector whose relative mass is exponentially small. Under printed weights, completing the retained pair by its original conditional preserves the microscopic law. [Counter and unranking implementation](../experiments/four_phase_threshold_counts.py)

## A weaker wall certificate pays for the remainder draw

Here $P=256$. Work in planted units on the open reference, first fixing the three uncharged start-error bits to zero. Write $w$ for the number of nonstart geometry walls and $d$ for the number of private errors on nonstart nonwalls. Suppose the open order has the following two properties for every legal geometry.

- If a record occurs on more than half the names and $u$ names have another record, then $`u\le14w`$.
- If every record occurs at most $n/2$ times, then $`n\le30w`$.

Under these hypotheses the canonical open remainder weighs less than $`4^{-n}`$. For a majority geometry, at least $n/2-u$ of the majority names must suffer a nonstart private error to lose ownership. A wall accounts for at most one such error, giving $`n/2\le u+w+d\le15w+d`$. The diffuse case satisfies the same last inequality. The joint weight is at most $`2^{-128w-256d}`$, since every helper factor is at most one. Extract $`2^{-127(w+d/15)}\le2^{-127n/30}`$. The remaining $`2^{-w}`$ pays for both values at every wall. Summing over the paid private errors costs at most $`(1+2^{-247})^{3n}`$. Thus the integrated canonical remainder in planted units is bounded by
```math
 4^n\,2^{-127n/30}(1+2^{-247})^{3n}<4^{-n}.
```
Every step uses unnormalized positive weights. Restoring the three free start bits costs a factor eight. Restoring all omitted printed factors can only reduce the open weight pointwise. Consequently $`B=8\cdot4^{-n}`$ bounds the printed remainder in the same units. The hypotheses above are sufficient conditions on an order.

A count by wall positions weakens the sufficient hypotheses to $`u\le28w`$ for majority geometries and $`n\le58w`$ for the others. The same damage argument gives $`29w+d\ge n/2`$ on the remainder. The three starting geometry bits and the positions of all the walls uniquely determine $b$, so at most $`8\binom{3n}{w}`$ legal geometries have $w$ walls. There are at most $2^w$ free wall flags and $`\binom{3n}{d}`$ choices of paid errors. With $a=33/8$, multiply each upper bound by $`2^{a(29w+d-n/2)}\ge1`$ before summing. The canonical open remainder weighs at most

```math
 8\left[2^{-a/2}(1+2^{1-128+29a})^3(1+2^{-256+a})^3\right]^n
 < 8\cdot4^{-n}.
```

Indeed $`1-128+29a=-59/8<-7`$ and $`-256+a<-10`$, while $`[(1+2^{-7})(1+2^{-10})]^{48}<2`$. The printed remainder envelope under these weaker hypotheses is $`B=64\cdot4^{-n}`$. Both wall estimates on the layout concern the open, nonstart edges.

In an exact envelope race, select a dummy entry of mass $B$, call the counter there, and accept with probability $`Z_{\rm rem}/B`$. On acceptance return the conditional remainder draw. If the total native mass is $Z$, the expected number of visits to that entry per output is $B/Z$, since selection probability per trial is $B$ divided by the total envelope and mean trials equal total envelope divided by $Z$. The planted printed word gives $`Z\ge1`$ in these units. The $`4^n\mathop{\mathrm{poly}}\nolimits(n)`$ branch therefore contributes polynomial expected time per output. The costs of proposing and selecting the four majority sectors must be accounted for separately.

## Reproduction

Run the [threshold controls](../experiments/check_four_phase_threshold_counts.py) alongside [the original full enumeration](../experiments/check_four_phase_native_triangle_laps.py). The independent tests cover 1,048,576 pairs, 150 pinned sector masses and 192 conditional rank endpoints. The 204-clause fixture at $P=256$ gives printed base-two mass floors $0,-254,-255,-255,-254$ in phase order followed by the remainder. The open floors are $3,3,3,3,-248$ and the closed floors are $0,0,0,0,-504$.
