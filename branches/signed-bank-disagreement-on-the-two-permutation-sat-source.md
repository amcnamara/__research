# How separate signed-bank trims affect the actual SAT words on a stub expander

November 30, 2026. On the numbered two-permutation SAT source of the connected construction, a polynomial-time reader returns two complete passing words on **each sufficiently large accepted regular YES print** when the fraction of designated old clauses satisfies $`\theta\le1/(11u)`$. This covers arbitrary permutations of the two specified third-position occurrence lists. For the published eight-stub Margulis–Gabber–Galil (MGG) ordering at fixed spacing, **$`\theta\le7/(22u)`$** suffices. In either case the two native losses sum to less than $2.78P$, where $P$ is the number of pivots and each word must beat $45P/16$. At the original MGG spacing $32u$ their sum is below $0.19P$. If a single passing word is requested, the cheaper returned orientation works up to $`\theta\le3/(14u)`$ for arbitrary permutations and $`\theta\le3/(4u)`$ on the specified MGG ordering. The fallback has its direct zero-cost pair. The reduction on NO inputs has its existing soundness probability. [Source, completeness and fractional reader](native-words-after-nonlocal-occurrence-exchanges-on-an-expanding-sat-subsource.md) · [Numbering on both promises](retaining-pivot-pairs-in-the-sat-reduction-on-both-promises.md)

The input to the reader is one numbered list of native ternary clauses. It uses the parent full-bank fractional piece fit, scores both completions and minimizes their joint cost across its hypotheses. Home coordinates, permutations, sheets, the old witness and the true replication length enter only in this coverage proof. All limits below have fixed verifier parameters, $`u\ge2`$, the parent's fine positive noise and pointwise rounding precision. The fixed-spacing MGG sequence grows by increasing the square side. The earlier direct ancestry bounds on this source allowed $`\theta\le1/(37u)`$. [Public implementation](../experiments/fractional_pieces_on_contaminated_numbered_sat_quotients.py) · [Ancestry and integer multiplicities](the-signed-comparison-mass-of-nonlocal-sat-clause-exchanges.md)

## A common upper bound for two different trimmed banks

Suppose a finite set of tiles has nonnegative masses $`c_i`$ of sum $s$. Two surviving signed banks have tile masses $`a_i,b_i\le c_i`$, both of total mass $k$. For $k=0$ set the left side below to zero. At $`s>0`$,
```math
     k-\frac{\sum_i a_i b_i}{k}\ \le\ s-\frac{\sum_i c_i^2}{s}. \qquad (1)
```
It is possible to double the disagreement probability *conditional on survival*. For $c=(1,1)$, opposite one-element trims have disagreement one and attain equality in (1).

For a binary split take its smaller side to have mass $`c\le s/2`$. Its two surviving masses $a,b$ range independently in $`[\max(0,k-s+c),\min(k,c)]`$. The unnormalized discrepancy $a+b-2ab/k$ has a maximum at a corner of this square. At equal corners $a=b=x$, the expression $2x(k-x)/k$ is at most $2c(s-c)/s$, since $2vw/(v+w)$ increases with each of $v,w$. At opposite corners with $`k\le c`$ the discrepancy is at most $`k\le c`$. With $`c\le k\le s-c`$ it is $c$. Both bounds are at most $2c(s-c)/s$. Finally take $`k\ge s-c`$, $`k>0`$, and set $d=s-k$. The opposite masses are $c,c-d$; the excess over $2c(s-c)/s$ is
```math
                 d\left(\frac{2c(s-c)}{sk}-1\right)\le0 .
```
Sum the binary bounds for each tile against its complement and divide by two. Each mismatch is counted twice on both sides, proving (1). The $s=0$ case has empty banks throughout.

Fix an old right-domain partition. In every primary bank row both right endpoints have the same unsigned $W$-domain. Label them by the tile of this domain. Conditioning on the left question $U$ and on either sign at $`v=(U,\{f,-f\})`$ gives the *same* original tile distribution $`p_{v,i}`$: the signed left table was independent of the incident clause choices given $U$. In each selected copy these clauses are uniform among the five at its designated variable. Let $`s_v`$ be the pre-deletion mass of one sign. Properness deletion, pointwise relative rounding $`\rho`$, and any legal surplus trims give the two signed banks the common envelope $`c_i=(1+\rho)s_v p_{v,i}`$. Multiple ancestors of the same signed row have the same $W$ and tile. Consequently aggregation before rounding respects this envelope. Apply (1) at each $v$ before normalizing. The total surviving two-sided mass is at least $`(1-\rho)(1-2q)`$, with $q$ the total properness deletion and $`2\sum_v s_v=1`$. [Original sampling and arbitrary trim convention](the-signed-comparison-mass-of-nonlocal-sat-clause-exchanges.md)

Given balanced bank size $`k_v`$ in integer units, each of the 225 ordered address pairs selects independent bank entries in the full ordered tuple list. Its pivot multiplicity $`k_v^{30}\lceil A/k_v^{29}\rceil`$ differs from $`A k_v`$ by a factor in $`[1,1+\eta]`$. Uniform injection into sixty distinct indices changes no domain. Whole-star complementation preserves the tile labels. Every signed-pool placement and switch preserves the type of each physical port. Thus the primary full-bank crossing fraction is bounded by
```math
   D\,{\mathbb P}\{\text{two original independent clause tuples at the same }U
                          \text{ have different tiles}\},\qquad
   D=\frac{(1+\eta)(1+\rho)}{(1-\rho)(1-2q)}. \qquad (2)
```
Here the probability first samples $U$. Signed target and repeated-scope multiplicities are summed at their real counts. On the true recovered quotient every endpoint keeps its corresponding tile even when the common type coordinates have been permuted or gauged. Formula (2) uses all 225 comparisons. For only the cyclic address one may multiply by $`225\lceil L/225\rceil/L`$; on the original consecutive injection intervals the two tile fractions agree exactly. [Full signed decoder and address counts](the-signed-comparison-mass-of-nonlocal-sat-clause-exchanges.md)

## Two incoming occurrences at a third variable

Number the $k$ old cores from zero. Home $i$ contributes five clauses, each containing $`a_i,b_i`$ and some $`c_j`$. The first three slots have $`|j-i|\le1`$, with the endpoint truncations of the path. At $t$ active cores the last two slots send their third occurrences to arbitrary permutations of the active third variables. Write $`\theta=2t/(5k)`$ for the designated clause fraction. When both permutations are fixed-point free this is also the changed clause fraction. Any signing with a witness is allowed. A right scope determines its home by $`a_i,b_i`$, including when several signed clauses share that scope. [Literal five-clause source and exchanges](../experiments/nonlocal_five_clause_exchanges_on_a_stub_expander.py)

In one old copy tile consecutive homes by intervals of length $r$ with a uniform shift. At any selected $`a_i,b_i`$ the two independent incident clause records have identical home. At $`c_i`$, two local choices have homes within two steps and separate with probability at most $2/r$. At an active $`c_i`$, nine ordered pairs choose two of the three ordinary local records. Two more pairs choose the same individual incoming record twice. This leaves at most 14 out of 25 pairs to charge. Averaging over all $3k$ old sites bounds one-coordinate disagreement by
```math
                 \frac{14t}{75k}+\frac{2}{3r}
                        =\frac7{15}\theta+\frac{2}{3r}. \qquad (3)
```
Use independent shifts in distinct copies and order coordinates by the physical copy indices. A primary tile records the copy set and the vector of home tiles. The distinct-copy clause experiments are independent across its coordinates. Averaging (2) over the partitions gives a primary crossing fraction at most $`D[1-(1-7\theta/15)^u]+o(1)`$, as $`r\to\infty`$. A tile has $O(r^u)$ right names at fixed parameters: each coordinate has at most five clause records per home, and chart tables and injection indices have fixed alphabets.

## The two shears along a sheet cost a vanishing fraction

For the published MGG numbering let $s$ be the grid side and $`h\ge2`$ the fixed spacing. There are $8s^2$ active stubs, $k=8hs^2$ old cores and $`\theta=2/(5h)`$. Map home $i$ to the base cell $(x,y)$ whose row-major index is $`\lfloor i/(8h)\rfloor`$. All eight stubs of a rotation occupy one cell. In a fixed sheet $x$, the two matching maps at ports 2 and 3 send $y$ to $y+2x$ and $`y+2x+1\bmod s`$. Ports 6 and 7 implement their inverses. Give the cyclic $y$ coordinate the undirected generators $1,2x$. Each of those four matching moves has length at most two. A radius-$`r`$ ball has at most $(2r+1)^2$ members by the representation $a+2xb$ with $`|a|+|b|\le r`$. The other four ports, $0,1,4,5$, account for exactly half the active third variables. [Actual permutation formulas](../experiments/matching_weighted_expander_interiors.py)

Partition each sheet by assigning a cell to the first center within distance $J$ in a uniform random ordering, where $J$ is uniform from $r$ to $2r-1$. Tile size is $O(r^2)$ cells. For two sites at distance $`\ell\le4`$, their probability of separation given $J$ equals one minus the intersection-to-union ratio of their two balls. It is bounded by
$`\log |B(y,J+\ell)|-\log |B(y,J-\ell)|`$ for $`r\ge4`$, by the triangle inequality and $`1-z\le-\log z`$. Summing these differences over $J$ leaves at most $`2\ell`$ end terms of size $`O(\log r)`$. The separation probability is $`O(\log r/r)`$, uniformly in $x,y,s$. Each cell carries $8h$ homes.

At all ordinary $`c_i`$ except the two flanking each of the $s-1$ row seams, local incoming homes have the same $x$ and are at most one $y$-step from the current cell. Rotation remains in that cell. At ports 2, 3, 6 and 7 the matching sender is at most two steps away in the same sheet. Thus, outside seams, two protected home choices are at distance at most four. At ports 0, 1, 4 and 5 reserve one incoming record for the $x$-changing matching, even if a particular base edge happens to stay in the sheet. Only the eight ordered pairs choosing this record *exactly once* need pay one. The two identical draws land at the same cell. All $`a_i,b_i`$ still give identical homes. The one-coordinate crossing probability is bounded by
```math
       \frac{8(t/2)}{25\cdot3k}+\frac{2(s-1)}{3k}
                       + O(\log r/r)
                 =\frac2{15}\theta+o(1). \qquad (4)
```
Take independent partitions in the distinct copies as before. The primary fraction in (2) is now at most $`D[1-(1-2\theta/15)^u]+o(1)`$. Each product tile has $`O_h(r^{2u})`$ names. The old expanding subgraph, and its measured expansion at fixed precision, persist for each fixed spacing: the cubic graph and measured link construction are the parent's, with $8s^2=k/h$ active stubs. A positive measured cut fraction is compatible with (4). [Expansion and retained signed links](native-words-after-nonlocal-occurrence-exchanges-on-an-expanding-sat-subsource.md)

## Retained pieces and a returned native word

First intersect primary tiles with the original primary components. Cut their omission chain at a uniform residue modulo $r$, join the representative pieces within every uncut run, and attach each link's sixty fresh types to its left piece. A cut link crosses on exactly $2/31$ of its full comparisons when its endpoints stay separate, so the added expected fraction is at most $2/(31r)$. A merged tile contains $`O_h(r^{2u+1})`$ names. Merging cannot increase the primary cost. On the true quotient the parent's degree bound still holds: each right domain admits at most $3^u$ common-variable lists and $5^u$ incident clause tuples per list; every other local alphabet is fixed. Choose $`r\to\infty`$ slowly enough that this tile size fits the reader's connected-piece budget, which grows proportionally to $`\log P`$ at fixed degree. Splitting a tile into its measured connected components keeps every internal measured row. At least one such integral packing pays no more than the averaged cut. [Omission chain and connected support](received-folded-sat-words-from-minor-excluded-old-primals.md) · [Exact omission count](the-signed-comparison-mass-of-nonlocal-sat-clause-exchanges.md)

Write $`\gamma=7/15`$ in (3) and $`\gamma=2/15`$ in (4). For $M=225P$, the fractional packing has normalized deficit $`d\le D[1-(1-\gamma\theta)^u]+1/1024+o(1)`$. Its deterministic first-hit partition cuts at most $f(d)M$, $f(d)=4d/(1+3d)$. Fitting, then pricing the orientations of its pieces, costs at most this additive error over the coherent honest comparison word. The parent full-bank loss inequality charges the sum of the two pivot-optimized native costs at $11/137$ per failed quartet. The accepted true replication length occurs in the polynomial list tried by the reader, and the reported pair minimizes the joint literal cost. A conservative joint price per pivot is therefore bounded by
```math
   \frac{2475}{137(1-\xi)}
     \left[f\left(Du\gamma\theta+\frac1{1024}+o(1)\right)+(1+\xi)2^{-49}\right],
   \qquad \xi=10^{-6},
```
where $`q,\eta,\rho\le2^{-25}`$ and $`225/L\le\xi`$. At $`u\gamma\theta\le7/165`$ the limiting price is below $2.774960$; at $1/600$ it is below $0.189505$. At $`u\gamma\theta\le1/10`$, half the limiting joint price is below $`2.800173<45/16`$. Taking the cheaper of the two actually scored words proves the wider single-word claims. All inequalities used for passage have fixed slack. For example, spacing $`h=\lceil44u/35\rceil`$ satisfies the two-word MGG bound and is smaller than the original $32u$. [Published rounding and price per quartet](native-words-after-nonlocal-occurrence-exchanges-on-an-expanding-sat-subsource.md)

## Literal comparisons on the same raw input

The checker tests 240,674 ordered pairs of distinct or identical feasible trims with up to four tiles, plus original one-coordinate positive-noise bank rows aggregated on their signed names. It tests shifted intervals on the actual paths, counts protected and unprotected pairs from raw MGG incidences, and exhausts the first-center orders on three finite sheet sizes. On a random signed socket layout it checks every signed target on all 36,000 physical comparisons against the base counts before and after 48 distinct switches. Exactly 3,600 comparisons cross its home partition. This controls the socket identity independently of a girth or rank test. [Reproducible signed checker](../experiments/check_scope_tile_disagreement_after_signed_sat_trims.py)

Both public readers below receive the same shuffled clauses. Their two returned assignments were independently evaluated literal by literal on each encoding. The first case is the parent's published side-one, spacing-64, two-stub fixture. Spacing nine produces the identical retained finite packet, which the checker explicitly compares. The last case uses a different underlying signed source at side three and spacing three, with changed fraction $2/15$, including matching edges in both grid directions. It selects the true chart stubs $32,33,34,12,30$ for the producer. Both readers choose full signed banks at candidate length two. The source gauge is 301, the private type gauge 9053, the shuffle 2607, the local weight three and the finite replication four throughout.

| Pivots | Native clauses, bare / decorated | Reader | Charged comparisons | Failed comparisons | Returned losses on either encoding | Individual cutoff |
|---:|---:|---|---:|---:|---:|---:|
| 80 | 45,600 / 60,000 | Measured balls | 18,000 | 120 | 0, 0 | 225 |
| 80 | 45,600 / 60,000 | Fractional pieces | 17,264 | 6,240 | 136, 136 | 225 |
| 232 | 132,240 / 174,000 | Measured balls | 52,200 | 120 | 0, 0 | 652.5 |
| 232 | 132,240 / 174,000 | Fractional pieces | 50,384 | 23,016 | 608, 608 | 652.5 |

The fractional reader has the smaller charged cut in both cases. The measured-ball reader returns the better literal assignments. These are complete finite named inputs from selected actual chart rows. The growing guarantee uses the entire prescribed inventory at fixed verifier strength; its replication size precludes materializing a complete registered print in this replay. An unrestricted constructor for the project's conditional P versus NP objective remains open. [Finite source producer](../experiments/nonlocal_five_clause_exchanges_on_a_stub_expander.py)
