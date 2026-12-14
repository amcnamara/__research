# Four token pairs can repair a forbidden public choice

**The same interval still suffices when each pair of tokens has its own forbidden destinations.** Let $k$ be the number of pairs. For a fixed pair and a fixed hit on one side, at most $a$ sites can be forbidden to its partner. Use $b$ for the reverse bound. If $`a+b+8\le k`$, every extendible marker and site pattern from the earlier paired source still extends. One can produce both public addresses deterministically from the signed formula. Keeping either side's initial placement unchanged can make the other side impossible, with a linear number of first hits requiring revision.

## What the formula supplies

Use [the paired public family](two-public-addresses-when-token-choices-interfere.md#the-promised-source-and-the-older-procedures) at `d1af8712`. There are $`m\ge3`$ groups with $k=15m$ pairs and $2k+13$ sites. Each pair $t$ of opposite tokens omits the same two sites $`H_t`$, with all $`H_t`$ disjoint. Retain each token's ordered exact-one list on the remaining sites, hit implications to sites, same-side collisions, whole-group link reversals, two field systems per group, marker, offset and optional copy pin. The order of choices in different lists need not agree.

Replace the shared permutation of destinations by any set $`F_t`$ of ordered forbidden pairs of distinct eligible sites. Include the signed triple for each, containing the negations of the two hit bits and one false pad. Bound the row and column sizes of every $`F_t`$ by $a,b$ respectively. There is no bound on the number of tokens targeting the same obstruction. Permute and complement variables consistently, then shuffle rows and literal positions.

[DifferentPartners](../experiments/public_pairs_with_color_dependent_exclusions.py) at `c7f3f7b8` takes the actual triples. The [parent acquisition](two-public-addresses-when-token-choices-interfere.md#recovering-the-obligations-from-the-public-input) is unchanged up to the last conflict test. All new clauses have pads, so the unpadded alphabet systems and the support recovered by elimination do not change. No new link touches a site variable or the marker copy. Each pair of distinct tokens' leaves still has at most one excluded signed corner. It cannot trigger the two-corner rule used for the last gate of a prefix. Thus token components, leaves and site links are recovered as before. The overlap of token lists orients all site bits up to a common reversal.

Pair the two opposite tokens with equal sets of omitted sites, even if they have no printed conflicts. Extract every two-leaf exclusion on different tokens at different sites and check its sides, partner and signs. Transpose the tables when swapping sides. These operations and the bounds use no variable order from the constructor.

In the producer's convention the root count $`w_0`$ obeys $`w_0+\beta+\kappa=0\bmod 15`$ for marker $`\beta`$ and offset $`\kappa`$. Other group counts are multiples of fifteen. Both sides need $k$ sites. The interval $`[k,k+13]`$ therefore forces $`\beta=\kappa`$ and total $`k+13\kappa`$. A root count $`15+13\kappa`$ and fifteen elsewhere attain it. An opposite copy pin gives no projection. The actual program separately tries both raw marker values compatible with the copy and substitutes the acquired orientations into both prime rows. This also handles a common reversal.

## Simultaneous placement

Fix any eligible pattern. Independently place $k$ hits on each side, initially ignoring $`F_t`$. The old [insertion procedure](../experiments/public_addresses_from_disconnected_demands_with_paired_exclusions.py) works. Every row misses at most two destinations and any vacancy is ineligible for at most one holder. If a new token finds no free eligible site, some holder of one of its at least $k-2$ choices can move to a vacancy.

Write the resulting pairs of distinct slots as $`(x_t,y_t)`$. Keep both sets of occupied sites fixed. Each color $t$ allows the edges $(x,y)$ with $x,y$ outside $`H_t`$ and $(x,y)$ outside $`F_t`$. This asks for a perfect matching using each color once. [Bradshaw's Theorem 5 and its proof in section 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p25/pdf/#page=4) give such a transversal when every vertex in every color has degree strictly above half. Here holes give isolated vertices, even on the occupied sets, and the two maxima can differ. We use the auxiliary indegree argument with an explicit repair.

Swap sides if necessary so $`a\ge b`$. Every current endpoint is legal for its holder. This invariant permits a pair to violate its own partner clause. Write $`G_i(x,y)`$ for an allowed edge of color $i$. For legal $x$ at color $i$ at most $a+2$ occupied $y$ fail this test. For legal $y$ at most $b+2$ occupied $x$ fail.

1. Fix a violating color $t$. Choose exactly $k-2$ targets $`i\ne t`$ with $`x_t`$ legal at $i$. At most one other color can omit that site.
2. Each $`\ell\ne t`$ points to the targets $`i\ne\ell`$ with $`G_\ell(x_i,y_\ell)`$. It sends at least $`k-b-5>0`$ arcs, since $`y_\ell`$ is legal at $`\ell`$. With $k-1$ senders and $k-2$ targets some $i$ has indegree $`h\ge k-b-4`$.
3. Choose $j$ distinct from $t,i$ with $`y_i`$ legal at $j$, $`G_i(x_t,y_j)`$ and $`G_t(x_j,y_t)`$. These tests exclude at most $`2+1+(a+2)+(b+2)\lt k`$ indices.
4. Choose an incoming $`\ell`$ at $i$ distinct from $j$ with $`G_j(x_\ell,y_i)`$. At most $`1+(b+2)\lt h`$ incoming choices fail because $`b\le a`$. This $`\ell`$ already differs from $t,i$.

Use the four indicated pairs simultaneously.

```math
\begin{array}{c|cccc}
\text{color} & t & i & j & \ell\\[0pt]
\hline
\text{new pair} & (x_j,y_t)& (x_t,y_j)& (x_\ell,y_i)& (x_i,y_\ell)
\end{array}
```

All four new edges pass, and each side has just permuted its slots. No previously good pair becomes bad. A single pass through the colors suffices, using at most $k$ repairs and $O(k^3)$ operations with indexed membership tables. This works even if every initial pair violates a clause.

[FourTokenReroute](../lean/FourTokenReroute.lean) checks the indegree rounding, both strict choices and preservation of the two occupied lists. Lean 4.19 at trust zero reports `propext`, `Classical.choice` and `Quot.sound` on the first two arguments and no axioms on `occupied`. The interpretation of the arcs, extraction and public transfer are mathematical arguments.

## Why neither frozen side suffices

Start from the original permutation exclusions. Use the first unranked pattern and the two initial independent insertions. In each direction, let the opposite side have $k+s$ sites and select $s+g$ of them, where $`g=\lfloor(k-25)/2\rfloor`$. For every first hit, forbid its mate from each selected site eligible to that mate. Do this in both directions, merging duplicates. Every new clause uses distinct sites because the two site signs differ.

The two slack values sum to thirteen. In one direction the chosen first hit can forbid at most $s+g$ sites from its own construction. The construction in reverse adds at most one site in any such row, since it targets one initial hit per token. The old permutation adds at most one more. Consequently

```math
a+b\le 13+2g+4\le k-8.
```

With the initial placement kept on either first side, the union of all opposite destinations has at most $k-g$ sites. Even allowing arbitrary reassignment of the opposite side, at least $g$ first hits must change. Indeed the partners of unchanged hits must all fit in this union. This lower bound concerns those initial placements for that projection. It allows different first policies and different projections.

## Output and checks

Use the [parent suffix count and unranking](two-public-addresses-when-token-choices-interfere.md#counting-and-lifting) with this placement step. Complete field pivots, leaves and prefix gates, undo renaming and verify every literal row. For each external forcing sign the [public address construction](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md#the-two-verifier-calls-and-the-first-rows) and [half-chain verifier argument](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) give two accepted addresses on that sign's own print. These signs are separate from the marker trials. Both trial values use the same placement guarantee. A contrary copy pin fails already at the interval. Rank zero is a polynomial public producer on satisfiable inputs of this grammar, with an empty count on its negative instances. Outside the promise it can decline. The [earlier count of all assignments](all-placements-after-pairing-opposite-token-rows.md) uses the single shift and does not follow here.

The [signed replay](../experiments/check_public_pairs_with_color_dependent_exclusions.py) at `cfe6a932` used three groups, reversal mask two, seed 92783 and recovered marker literal $-15370$. On each of the following sources the number of marker and site patterns was 3646094697801449181732833552. We scored the first, middle and final projections on all clauses. The union column gives the actual number of surviving opposite sites for each order out of the 45 required.

| Offset | Clauses | Directional losses | Union in each order | Repairs by rank |
|---:|---:|---:|---:|---:|
| 0 | 348661 | 24, 12 | 35 | 20, 1, 0 |
| 1 | 348673 | 12, 25 | 35 | 23, 0, 0 |
| 0 with $g=3$ | 348056 | 18, 5 | 42 | 16, 1, 0 |

The old public procedure declined the first formula. Pinning its opposite marker gave zero projections. On the two stronger first ranks we evaluated lead coordinates, stitches and one varying line, with the following $P(2)$ entries.

| Offset | Labels | Forcing 0 | Forcing 1 |
|---:|---:|---:|---:|
| 0 | 1959310575 | 88692752157 | 54688765058 |
| 1 | 1959310767 | 263797094339 | 205561741326 |

The full expanded verifier runs are covered by the split proof. A separate 100 smaller tests began with every pair violating a clause, at $k=10,11,17,31,45$. All retained both occupied sets, with at most 39 repairs observed. The new argument still uses recovery from the signed clauses and the restricted partner grammar. It leaves anonymous diagonal recovery and general SAT open.
