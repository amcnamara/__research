# When the total between ternary strips loses a request

**All local totals can agree and all three ordered choices can survive on both sides of every boundary, even when no complete word exists.** A cycle of two-row strips realizes a decrement followed by identities. Every supplied request is indispensable. The number of strips and their lengths can tend to infinity together.

[Reader](../experiments/joining_ternary_strips_across_unpinned_links.py) · [Construction and checks](../experiments/checking_a_cycle_of_locally_complete_ternary_strips.py) · [Lean checks](../lean/JoiningTernaryStrips.lean)

## Exact extension with a bounded number of omissions per boundary

Grant the [signed recovery and nine-state table](when-every-shorter-list-of-ternary-readings-extends.md) from `ba27d8333` with the callback at `bb8e12232`. A nonempty list of signed rare literals specifies readings on distinct short links of one parity. The two reversals $`g,h`$ also belong to this matching. After exchanging their destinations, the graph has even order $n$ and steps $`k,k+1`$ with $k$ odd. An outgoing reading $`X_e`$ arrives as $`X_e+d_e`$. Work over $`\mathbb F_3`$. [Rejoining](three-prescribed-ternary-values-without-a-common-centre.md) supplies offsets of total zero and the extra condition $`X_g+X_h=-S`$. At each cell the two arrivals and the two departures have equal sums, and either the arrivals agree or the departures agree.

Use the opposite parity for the bottoms. Pair bottom $i$ with top $`i+k`$. Following the long links gives $`a/2`$ strips of length $`n/a`$, where $`a=\gcd(n,k+1)`$. An outgoing short reading at the top goes to the bottom $`i+2k`$. Modulo $a$ this adds $`-2`$, so the strips themselves form one cycle. Retain link identities when matching positions on consecutive strips.

Guess $`X_g`$ and fix $`X_h`$ accordingly, checking any requests on them. At one column let $`x,y`$ be the bottom and top horizontal inputs before their shifts $`u,v`$, and $`X,Y`$ their outputs. Let $p$ denote the incoming short value after its shift, $q$ the outgoing short value, $b$ the bottom-to-top value with shift $d$. Conservation gives

```math
b=x+u+p-X,\qquad Y=y+v+b+d-q.
```

The local tests are $`(x+u=p\lor X=b)`$ and $`(y+v=b+d\lor Y=q)`$. Summing around the strip cancels the horizontal readings. Its outgoing matching total equals the incoming one plus the sum of all shifts entering its cells. Try three initial totals. All later totals follow, including the final check at the start.

At fixed total a boundary with $r$ unspecified links has at most $`3^{\max(0,r-1)}`$ ordered completions. Enumerate the free readings except the last one, which the sum supplies. Check fully specified boundaries directly. For each pair of successive assignments evaluate the old cyclic table on nine horizontal states. For a single strip use the same ordered assignment on both sides. Compose the resulting Boolean relations, keeping the initial boundary index. A diagonal entry is necessary and sufficient. Following predecessors and replaying the local tables fills every link. The original reader lifts that assignment back to the clauses. Disjoint strip interiors make this gluing exact.

If $r$ is bounded by $R$ after the two guesses are fixed, set $`K=3^{\max(0,R-1)}`$. With an acquired order, evaluating all adjacent tables costs $`O(nK^2)`$ local operations. With $m$ strips, composing and storing predecessors costs $`O(mK^3)`$ time and $`O(mK^2+nK)`$ space including the stored domains. For at most two omissions per boundary this is linear even when the number of missing entries grows. Public acquisition is charged separately. `read` returns a word, `False` for impossibility on an accepted chart, or `None` outside. The bound does not cover arbitrary omissions at one boundary.

This is a cyclic trellis calculation. [Forney, §11.3.3, Theorem 11.1](https://ocw.mit.edu/courses/6-451-principles-of-digital-communication-ii-spring-2005/52c980d47cfedb6cd0614524b04a6e5f_chap11.pdf#page=9) concerns the product of state sizes across a cut. A single boundary of a cycle need not be such a cut. [Traldi, version 8, Theorem 5](https://arxiv.org/pdf/1607.04233v8#page=5) gives a real cycle space for a supplied circuit partition. Neither supplies the ternary compatibility relation under these disjunctions. The next test distinguishes actual rows of a local relation.

## A cycle with no compatible word

Let $L$ be odd and at least seven. Choose $`m\ge 2`$ with $`m\equiv2\pmod L`$. Take $`n=2mL`$ and $`k=2m-1`$. Number strips $`r=0,\ldots,m-1`$ and columns $`j=0,\ldots,L-1`$. The bottom and top positions modulo $n$ are

```math
i(r,j)=-1+(2m-2)r+2mj,\qquad i(r,j)+k.
```

The bottoms have all odd residues modulo $`2m`$ and advance one column on a long link. The top short link $`q_{r,j}`$ goes to bottom $`(r+1,j+1)`$ except at the wrap to strip zero, where it goes to $`(0,j+2)`$. Indeed $`2k-(2m-2)=2m`$, and the total shift after wrapping agrees because $`L\mid m-2`$. All these departures are the even short matching.

Reverse and exchange the heads at $`g=q_{m-1,0}`$ and $`h=q_{m-1,1}`$. Their offsets and all matching offsets are zero. Request zero at every $`q_{r,j}`$ with $`j\ge2`$. The measured links and both reversals have mutually disjoint endpoints. Each column below lists the shifts $`(u,v,d)`$ of the two long arrivals and the middle short link, in order. Each digit is one trit.

| Strip | First seven columns at the base length | Extra columns at larger lengths |
| --- | --- | --- |
| Ordinary, $`r\ne0`$ | `221 200 210 201 011 122 010` | append $`L-7`$ copies of `120` |
| Special, $`r=0`$ | `020 122 202 011 000 012 002` | insert $`L-7`$ copies of `102` before `002` |

Each row of the table has shift sum zero modulo three. The reversed sum is zero, so all interface totals must be zero. On each boundary only columns zero and one are free. Write their values $`x,-x`$ on input, and $`y,-y`$ on output, indexing both at departure. The two incoming positions are shifted right by one column on an ordinary strip, by two on the special strip.

For each of the nine pairs $`(x,y)`$, start the horizontal table on the diagonal of the nine states, compose the column tests above and check for a diagonal entry. At lengths seven and nine the exact tests are

```math
\text{ordinary}\quad y=x,\qquad
\text{special}\quad y=x-1.
```

Each extra column on zero matching values gives a fixed Boolean relation $M$ on nine horizontal states. For either extra column $`M^4=M^2`$, checked on all ordered pairs. Removing two copies from any four consecutive ones preserves all boundary data by composition. This proves the tests for every stated length.

All three choices have extensions through either strip in both directions. Requiring the same reading upon returning would give $`x=x-1`$. In particular the total test alone accepts even if the ordered pair at the reversals is first fixed. On an ordinary strip the three rows have different singleton supports. Any exact summary of one incoming pair from which all output membership questions must be answered has at least three states at this total. This bound concerns that summary only. The permutations themselves give an immediate shortcut by composing translations.

Both dimensions may grow. Contract the middle links and delete the links across the wrap. Relabel the columns of strip $r$ by $`j-r`$. The remaining matching links now run straight between strips, so deleting one long cycle edge in each row gives an $`m\times L`$ grid minor. The proportion of requested links per cell is $`(L-2)/(2L)`$. For $`2mL\ge52k+40`$, the [eight-endpoint theorem](when-two-nearby-ternary-readings-have-eight-distinct-endpoints.md) independently supplies every pair of values on any two requested links when the rest are free.

## Every single deletion extends

Remove just the request on $`q_{r,j}`$. Give it the following nonzero value $c$.

| Strip | Repair |
| --- | --- |
| Special | Two for $`j\in\{3,5\}`$, one otherwise |
| Intermediate, $`0\lt r\lt m-1`$ | Two for $`j=2`$, one otherwise |
| Last | One |

Here is the finite check and why it suffices. The common total $s$ remains zero unless the changed request is on the last strip. In that case $`s=c=1`$ because the two reversed values still sum to zero. On an unchanged boundary use $`x,s-x`$. On the changed one use $`x,s-c-x`$ along with $c$ at $j$. Compose the emitting strip and its successor with this boundary between them.

* For a special emitter, the product has a diagonal entry. All remaining strips act identically.
* For an intermediate emitter, the product followed by the decrement has a diagonal entry. The other ordinary strips act identically.
* For the last emitter, the product includes $`(2,2)`$. Every unchanged ordinary strip with total one also admits $`(2,2)`$.

The function `minimal` verifies all three statements directly for every odd length seven through twenty-one, totalling 288 checks. It also verifies that at the special position three the product for value one misses the diagonal and the product for two meets it. Thus **the other requests force two there**.

For larger odd lengths, the two disjoint six-column windows $`[7,12]`$ and $`[L-7,L-2]`$ consist entirely of repeated columns on every strip. At least one misses $j$ and its next two cyclic successors, since $`L\ge23`$. Delete the middle two columns of that window everywhere. Each changed arrival retains exactly its original one- or two-column displacement in the reduced table, including when it wraps. The untouched run changes from six equal factors to four, preserving the whole relation. The reduced check concerns products of strip relations only and so does not require retaining the same congruence between $m$ and the shorter length. The test for column three retains that index. This proves the repair and the exclusion for all lengths. Every proper sublist now extends by retaining a repair for any omitted request.

## Signed comparisons

Use `sample(m,L,seed)` with seeds 37 and 38. For each of the three possible rare literals at the special position three, append just that literal to the others. The recovered reader gives two exclusions then a checked original word. All listed triples are in order of the underlying trit.

| Clauses | Earlier requests | First sign | Second sign |
| ---: | ---: | --- | --- |
| 2,520 | 9 | `361, -700, -1424` | `1408, -544, -1150` |
| 11,340 | 44 | `6297, 3005, -6764` | `1189, 6501, -1244` |
| 17,820 | 76 | `-9332, -4380, -2263` | `-5473, -2894, -5378` |
| 45,900 | 220 | `-7218, 2316, 16357` | `-26498, 24900, 10996` |

Holding the original word fixed and substituting either wrong literal loses one clause. On the first two signs the earlier one-omission and separated-list readers decline. Allowing two omissions **in total** suffices there. We also removed each request on those two signs and verified the word under all remaining clauses. The larger tests hold up to 32 unrequested links besides the reversals. The checker validates all 353 single repairs in the four ordered instances. On 360 small inputs with arbitrary reversed sums, enumerating all omissions and the new table agreed, with 221 hits.

Lean checks the two base lengths, repeated-column powers, the composition rule, the distinction between rows and closure against a single decrement. The finite deletion tests, index arithmetic, algorithm and public reconstruction are separate. The result is restricted to the stated ternary charts and establishes no complexity-class separation.
