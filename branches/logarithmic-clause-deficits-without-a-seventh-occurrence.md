# Logarithmic clause deficits without a seventh occurrence

December 13 UTC. Family 947. [Constructor and two-name reader](../experiments/cliques_on_both_signed_prism_rails_at_six_uses.py) · [Signed checks](../experiments/check_both_signed_prism_rails_at_six_uses.py) · [Lean count](../lean/SixUsePrismDeficit.lean)

**Decision.** Use $n$ primary bits, $m=2n-d$ proper mixed clauses and at most six occurrences per primary. Here each clause has three distinct names. The degree cap implies $`d\ge0`$. Write $W$ for the number of satisfying words. For $`n-d\ge5`$,
```math
 W\ \ge\ \max\{d+2,\ 2\cdot7^{d/12}\}.
```
For arbitrary $d$ the second bound without the factor of two always holds. At $d=o(n)$ the minimum is within an absolute constant factor of $`7^{d/12}`$, even on connected inputs of distinct unsigned scopes with exactly $3d$ names of degree five and all remaining names of degree six. On this range the minimum is exactly $`2\cdot 7^{d/12}`$ when $`12\mid d`$, and exactly $d+2$ for $`0\le d\le12`$, for sufficiently large final $n$.

On the [two measured names](reading-the-guarded-sat-marker-after-both-prism-splits.md) of the signed guard, use zero unconditional padding. For $`d/\log n\to\infty`$, a polynomial-time classical coin attains every fixed inverse-polynomial tolerance eventually. For **each** polynomial-time prescribed integer $`0\le d(n)=O(\log n)`$, availability of arbitrary inverse-polynomial joint accuracy in quantum polynomial time is equivalent to SAT in BQP. The hard direction already holds with the near-regular occurrence counts above. It still needs an actual sampler to imply $P=NP$ under the external premise $P=BQP$. This replaces the [square-root scale with growing occurrences](a-square-root-clause-deficit-at-the-signed-prism-marker.md) by a logarithmic scale at degree six.

## Count both orientations

Use the [two independent-set graphs](the-guarded-prism-when-both-constant-words-satisfy.md#counting-only-dangerous-pairs). Vertex $(i,b)$ means that changing name $i$ from the constant word $b$ is legal. When both initially true literals of a mixed clause are legal changes, join those changes. Keep a simple graph for each $b$, with $`I_b`$ independent sets including the empty set. Write $u$ for the total number of vertices. Each clause forbids just one of the initial $2n$ changes, hence $`u\ge d`$. Each independent set preserves at least one true literal per clause. The constants and their legal singleton changes are all distinct for $`n\ge3`$, giving $`W\ge2+u`$.

A vertex has at most six neighbors. If it has six, every occurrence is in the pair of initially true literals. At the **opposite** constant each of those literals is false. Thus $(i,1-b)$ exists and is isolated. These isolated partners are distinct.

For a graph of maximum degree five on $v$ vertices, its number $I$ of independent sets satisfies $`I^6\ge7^v`$. This is also a case of the [earlier degree product](a-square-root-clause-deficit-at-the-signed-prism-marker.md#count-changes-of-each-size). Here is a proof from the ordered extension count alone. Take six disjoint copies. Their independent $k$-sets, for $`0\le k\le v`$, number at least
```math
 \frac{1}{k!}\prod_{j=0}^{k-1}(6v-6j)=6^k\binom vk.
```
Each set gives a distinct six-tuple by restriction. Sum over $k$.

Drop the $e$ exceptional vertices of degree six and their $e$ isolated partners from the disjoint union. Every independent set of the remainder admits arbitrary choices on the isolated partners while omitting the exceptions. Consequently
```math
 (I_0 I_1)^6\ge 2^{6e}7^{u-2e}\ge 7^u.
```
If some name has neither change, the two families of words differ there and $`W\ge I_0+I_1`$. Squaring the sum gives $`W^{12}\ge2^{12}7^u`$. Otherwise $`u\ge n`$. Even $`W\ge\max(I_0,I_1)`$ gives $`W^{12}\ge7^u`$, enough when $`n-d\ge5`$ since $`7^5>2^{12}`$.

[SixUsePrismDeficit](../lean/SixUsePrismDeficit.lean) proves the finite extension sum at multiples of six, the six-copy injection, deletion with isolated partners, and both arithmetic conclusions. The applications to the clause signs and to the two tagged vertex sets use the argument above.

## Two short redirections

Start with the [49-site controls](two-directed-choices-at-the-six-regular-guarded-prism.md#finite-controls-and-scope) with counts two and 98. Use the [first balanced addition](one-clause-below-the-saturated-guarded-prism.md#avoid-any-seventh-occurrence) at both signs. In the following check number pool and rail sites from zero. Write $`H_b(u;x,y)`$ for the clause requiring $x=b$ or $y=b$ when $u=b$.

* Give the second new name the red head with successors $`Q_0,Q_1`$, the sites left at degree five. In the inactive red heads at $`s_1,s_4,s_6,s_8`$, replace the contacts at $`Q_0,Q_1,Q_2,Q_3`$ respectively with the new name.
* Give the third new name successors $`Q_2,Q_3`$. At $`s_2,s_5,s_7,s_3`$, replace $`Q_5,Q_7,Q_8,Q_6`$ respectively. The last row now demands the first or third new name at the all-one orientation.

At two missing clauses this gives 51 sites, 100 clauses and counts five versus 389. At three, 52 sites and 101 clauses give seven versus 775. There are six and nine sites of degree five respectively, and no others below six. The conflict in the final row removes two all-one extensions. The nonconstant old words in these tests retain all four and eight extensions. The general construction controls these conflicts explicitly.

## Program two graphs and preserve the paths

Start with the [six-regular guard](two-directed-choices-at-the-six-regular-guarded-prism.md) on $n-d$ primary variables. With terminals $AB$ its old constant words are unique at $00$ and $11$. Every other word has $AB=10$. Write $`W_0`$ for the old count.

Use two disjoint simple graphs $`G_0,G_1`$ of maximum degree five whose vertex counts sum to $d$. Each vertex is one new primary. For $`G_b`$ work in color $b$, using only heads on the rail inactive in that color at $AB=10$. This means the $s$ rail with target pool $Q$ for red, the $r$ rail with target pool $P$ for blue. The generator uses these labels. The two-name reader gets none of them.

1. Give each new site $z$ one head $`H_b(z;x,y)`$ leading to two sites of that pool.
2. For each edge $zz'$ replace the two successors of a fresh inactive rail head by $z,z'$.
3. For each vertex of degree $j$ use $`\max(0,4-j)`$ other inactive heads, replacing just their first successor with $z$.

The new site has degree $`1+j+\max(0,4-j)`$, five or six. Here is a deterministic choice that keeps the old degrees within the same limits. On a side with $a$ new sites let $M$ be the number of heads used in steps 2 and 3. Each vertex contributes $`j/2+\max(0,4-j)`$ to $M$, so $`2a\le M\le4a`$.

The [sorted target fill](two-directed-choices-at-the-six-regular-guarded-prism.md#fill-the-four-successor-occurrences) on a pool of length $t$ puts the contacts of the $K$ rail heads first. In pool order each of the first two sites occurs three times and all others twice. The two entries of a head have sorted positions differing by $t+1$, with $`t\ge K-1`$. If $`K\ge2M+4`$, take the first occurrence of pool sites $`0,\ldots,M-1`$. Their sorted positions are $`\min(3j,2j+2)`$ at site $j$, all below $K$. The second entries are disjoint from the first, since their sorted positions are at least $`t+1\ge2M+4`$ and the first $M$ sites occupy at most $2M+2$ positions. These second entries are mutually distinct by spacing at least two outside the first two sites. Thus every lost contact is on a different old site. Use the first $2a$ lost sites in pool order for step 1, pairing consecutively. These are exactly sites $`0,\ldots,2a-1`$. No old degree falls below five.

Every changed clause contains a new site. A head on such a site has two pool successors. A changed rail head contains a rail site and one or two new sites. These types distinguish all new scopes, and old retained scopes stay distinct. All triples are proper and mixed. For either color use the old order to the terminals with the new sites of that color inserted just before the target pool. No external arrow of that color points backwards. Each old site reaches the terminals, each new site joins a pool, and the lock connects the terminals. The number of clauses is $2(n-d)+d=2n-d$, so the sum of the missing occurrences from six is $3d$. Exactly $3d$ sites have degree five.

### The exact word count

At $AB=bb$ the opposite color's paths force all old external sites to $b$, and the lock forces the remaining old bits. The new sites of color $1-b$ are forced to $b$ by their heads. The changes from $b$ on $`G_b`$ are exactly its independent sets. Indeed the single substitutions in step 3 keep an unchanged successor of value $b$. The double substitutions forbid exactly the edges. A new head in color $b$ already has both successors of value $b$.

At $AB=10$ the lock and the active rail arrows still force every $`r_i s_i=10`$. All modified rail heads are inactive. Thus the old projection is valid in both directions provided the new heads are met. In either pool the first bit has the required color by the corresponding path exit. Every consecutive pair then contains that color. Two consecutive failures would propagate back to the first site by the chain clauses. Therefore all $2^d$ extensions work with the consecutive choice above. The lock still excludes $01$. This proves
```math
 W=I(G_0)+I(G_1)+2^d(W_0-2).
```
The legal single changes on side $b$ are exactly the vertices of $`G_b`$. Every old site still has both heads. Only the double substitutions give edges between legal moves.

On short rails the code can reuse old contacts if explicit degree and scope checks pass. It spends distinct pairs first and restores all but at most one lost occurrence at every pool site. Step 1 still uses two distinct successors, which need not be consecutive. All the conclusions for $AB=00,11$ still hold. At $10$ each new bit of color $b$ has two choices if one successor equals $b$ and one choice otherwise. These tests are independent given the old word. Only this product of individual choice counts is used on a short rail.

## Exact size and comparison

Use the [prescribed precursor](a-square-root-clause-deficit-at-the-signed-prism-marker.md#exact-dimensions) with $n-d$ old sites, $`h=\Omega(n)`$ extra SAT variables inside the paths and $`K\ge(n-d)/6`$ rail sites per side. Discard all terminal attachments of the earlier construction. For $d=o(n)$ the condition $`K\ge2M+4`$ holds eventually. Split the $d$ new sites as evenly as possible. On a side of size $6j+k$, $`0\le k<6`$, use $j$ copies of $`K_6`$ and a clique of size $k$. This side contributes $7^j(1+k)$ independent sets. Let $`B_*`$ be the sum of the contributions.

On an unsatisfiable input such as $`(x),(\neg x)`$, the count equals $`B_*`$. At $`12\mid d`$ this gives $`2\cdot7^{d/12}`$. At $`d\le12`$ it gives $d+2$. Rounding the two sides costs at most a constant factor in general. On satisfiable input the count is at least $`B_*+4\cdot2^{h+d}`$ by the [two forced paths](two-directed-choices-at-the-six-regular-guarded-prism.md#distinct-scopes-and-both-directions). This separates the counts even if the extra SAT variables have no original occurrences.

### The measured law

Use the [same numbered input and both offsets](two-directed-choices-at-the-six-regular-guarded-prism.md#transfer-to-the-signed-pair). With $N$ logical spins the XOR bias differs from $W/(W+1)$ by less than $`2^{-13N-217}`$. The fresh default supplies the one in the denominator. The lift multiplicity is independent of the word and the first observed output is fair conditional on the XOR. Either sign of the marked edge works. With the two original splits, no unconditional padding and $`m\le2n`$, the number of final blocks and $N$ are both of order $n$. The [printed bank count](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md#packed-original-rows-and-verifier-control) is $P=(7R+6)N/2$ for $R=2N+31$. There are $30P$ ordinary rows and 19 or 25 clauses per row. Thus the explicit numbered length $S$ is polynomial in $n$ and $`\log S=\Theta(\log n)`$, including the address and measurement lists.

After the [signed recovery](recovering-the-signed-cnf-of-a-guarded-prism-from-its-numbered-rows.md), SixUsePair computes the smallest integer with twelfth power at least $7^u$, multiplied inside the root by $`2^{12}`$ if some site is absent from both graphs. It takes the larger of this and the [prior count](a-square-root-clause-deficit-at-the-signed-prism-marker.md#the-actual-marker). Given this lower bound $B$, the same dyadic midpoint gives joint error strictly below $1/(2(B+1))$. All powers and root comparisons have polynomial bit cost. This short coin attains the claimed eventual accuracy when $`d/\log n\to\infty`$. For a fixed such family and a specified polynomial tolerance one can compute directly on the finitely many exceptional sizes by checking the certificate first. No uniform bound on the last exceptional size is assumed.

For every prescribed $`d(n)=O(\log n)`$ choose polynomial final sizes as in the precursor. Then $`B_*=O(7^{d/12})`$ is polynomial in $S$. With $`g=1/(1+B_*)`$, the true XOR means are within exponentially small errors of $1-g$ on NO and one on YES. A uniform positive inverse-polynomial improvement over joint error $g/2$ separates them by estimating the mean against $1-g/2$. This takes polynomially many independent calls. Conversely the [SAT prefix listing](the-guarded-prism-when-both-constant-words-satisfy.md#the-separating-precision) gives arbitrary inverse-polynomial accuracy assuming SAT in BQP. The two bounds meet at $g/2$ up to inverse-polynomial improvement for the indicated exact minima. This concerns sampling the two names only.

## Replayed checks and limits

The [checker](../experiments/check_both_signed_prism_rails_at_six_uses.py) runs without options with NetworkX, NumPy 2 and Z3. From the clean archive at c28c527e it checked 810 random small signed formulas, including 175 with a move available somewhere on each primary. The new power estimate did not beat the prior certificate on those 810. A separate six-edge star checks a degree-six vertex and its isolated partner. On 209 pairs consisting of an Atlas graph through six sites and its complement, Z3 found no disagreement between the actual clauses and the conditional extension rule. In 119 cases every active extension worked. In 90 a choice failed. All 240 prescribed dimensions passed, and further paired constructions reached 16,384 sites and deficit 196.

The finite counts below use component splitting and memoized Boolean branching on the signed clauses, including any names lost on restriction. They start on the first seven names when unit inference stops. This explicit finite count has exponential worst-case cost. Its restriction step uses the [independent two-path audit](which-prism-guard-words-use-the-same-two-paths.md). The old 121-name pair uses one variable with two unit clauses $(x),(x)$ or $`(x),(\neg x)`$ and one extra variable. Both rails get one clique apiece.

| Sites | Clique size | NO words | YES words | Lost YES extensions from full freedom |
|---:|---:|---:|---:|---:|
| 121 | 0 | 2 | 165,314 | 0 |
| 131 | 5 | 12 | 165,740,556 | 3,538,944 |
| 133 | 6 | 14 | 677,117,966 | 0 |

Both short constructions use the fallback. The five-site cliques show why active freedom needs a check. The six-site controls passed that check by Z3, and direct enumeration confirmed all 14 NO words.

At 133 primary names the actual signed service on each polarity used 42,453 blocks, 14,518,964 logical spins and 45,849,314 measured pairs. There are $`2^{376728952}`$ named lifts per logical word. The requested addresses were $`37{,}447{,}333`$ and $`37{,}447{,}334`$, or $`37{,}445{,}323`$ and $`37{,}445{,}324`$ after inversion. All 68 predecoded representatives passed, including the default and all 14 NO words at each polarity. Each YES replay used the default, the 14 words over the two old constants and four active extensions. The [original private checks on both layouts](two-directed-choices-at-the-six-regular-guarded-prism.md#finite-controls-and-scope) again give verifier loss zero for these representatives. The full repeated clauses are implicit. The probability calculation uses all ground words and the heat bound above.

The earlier one-subcube midpoint has actual error over $1/20$ on NO and $1/9$ on YES. The earlier ordered count already returns 14 on both and matches the new coin below $1/30$. The gain here is the bounded-degree extremal construction and the resulting uniform accuracy threshold. No new empirical advantage over the ordered count is claimed on these controls.

For the formal count, in `lean/` build `PrismDeficit.lean` to `PrismDeficit.olean`, add that directory to `LEAN_PATH` and check `SixUsePrismDeficit.lean`. The clean Lean 4.19 build at mathlib c44e0c8e with `--trust=0` reports only propext, Classical.choice and Quot.sound across the six inherited and new axiom checks. The guard construction and measured transfer are separate mathematical arguments.
