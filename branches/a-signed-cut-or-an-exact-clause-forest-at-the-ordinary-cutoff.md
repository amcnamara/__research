# Six and seven occurrences at the original signed-clause cutoff

Consider a nonempty connected source with $s$ proper ordinary three-literal clauses, $n$ used variables and arbitrary literal signs. Call it pair-linear if two distinct clauses share at most one variable. For every pair-linear source with at most six occurrences per variable and **at least 370 variables**, a deterministic algorithm using only the scopes and the relative signs *within each clause* produces two complementary candidates. One loses strictly fewer than $3s/32$ clauses, for every signing. At smaller sizes the algorithm below returns a passer on every YES. Both original physical printers permit direct decoding and a complete physical word with the verified old loss. There is no girth assumption.

At **seven occurrences** there is a connected pair-linear family of YES inputs on identical signed-pair data where every polynomial menu using those data has exponentially small passing probability for some signing. The whole signed clauses give a perfect word in polynomial time. On the numbered family even a small fraction of individual signs suffices. These statements concern which information constructs a witness. A quantum decision operation on the unrestricted input remains open. [Original verifier](sat-loss-at-five-row-private-junctions.md) · [High-girth Gaussian alternative](gaussian-passing-words-on-signed-clause-trees.md)

## An algorithm for sparse sources with arbitrary short cycles

A source bit pair earns one point if its two literal truths in a clause differ. Write $F$ for the total pair score and $M$ for the number of clauses with three identical literal truths. Exactly $F=2(s-M)$. For either candidate $x$ and its global complement the two ordinary losses sum to $M$. Put
```math
 b=\lceil 3s/32\rceil-1,\qquad Q_0=2(s-2b-1).
```
Then $`F\ge Q_0`$ if and only if $`\lfloor M/2\rfloor\le b`$. We also test both actual losses even when this sufficient score is missed.

Turn each pair into a binary parity preference on the original bits. Distinct pairs give a simple signed graph with $3s$ edges. For a repeated pair retain its first edge directly. Replace each of its $p$ additional occurrences, counted across the whole source, by a two-edge path through a fresh site. The two preferences along the path have XOR equal to the requested parity. An optimal private bit contributes exactly one plus the original satisfaction indicator. Thus the resulting connected simple graph $G$ has $m=3s+p$ edges and $N=n+p$ vertices. A cut with at least $`Q=Q_0+p`$ satisfied edges decodes a sufficient old pair score. Each original clause is still a triangle on its three old sites. This last property is needed for the native fallback when pair coefficients cancel.

For $`k=\max(0,4Q-2m-N+1)`$, apply the constructive signed Max Cut reductions of Crowston, Gutin, Jones and Muciaccia. We use Theorem 4 and Lemmas 5–6 of their April 2013 v2, published in *Theoretical Computer Science*. The reductions on a connected graph have nonnegative integer rewards in quarter units. Each marks at most three times its reward in vertices. Reversing them yields a cut with at least $`(2m+N-1+\sum r_i)/4`$ satisfied edges. Removing all marked vertices from the original graph leaves a forest of cliques, meaning that each biconnected block is complete. The source proof stops with an empty or singleton graph. Our implementation can stop with at most three vertices and optimize them exactly. Their underlying graph is already a forest of cliques and their optimum attains the same baseline. [Signed reduction theorem, §3](https://arxiv.org/pdf/1212.6848v2) · [Journal publication](https://doi.org/10.1016/j.tcs.2013.10.026)

The [implementation](../experiments/signed_cut_or_clique_forest_on_ordinary_triples.py) locates all seven types of reduction on the actual graph. In reverse order each removed region consists of up to three marked bits plus a clique whose internal preferences become disagreements after switching site signs. Enumerate the at most eight choices for the marked bits. Against the fixed exterior every clique site now has two unary scores. With $j$ switched ones the internal score is $j(c-j)$ on a clique of size $c$. Sorting the unary score differences and testing each prefix maximizes the total exactly for any fixed exterior. The code checks the quarter-unit charge of every restored region. This part has polynomial running time even with large cliques.

If both actual orientations miss, then $`\sum r_i\lt k`$. The full marked set $S$ has size at most $3(k-1)$. Take its old vertices $`S_o`$. The old primal graph minus $`S_o`$ is induced in $G-S$ and remains a forest of cliques. Write $`\omega`$ for its maximum clique size, including a singleton as size one. Eliminate its simplicial vertices before $`S_o`$. Every ordinary ternary factor has its sites in a clique of the original primal graph. Eliminating a simplicial site creates at most $`\omega-1+|S_o|`$ neighbors, as any newly added adjacency among unmarked sites already exists in the clique. Ordinary binary min-sum elimination with backtracking therefore finds the exact minimum of the **original signed three-literal losses** in time $`2^{\omega+|S_o|}\mathop{\mathrm{poly}}\nolimits(s)`$. This uses the complete signed rows.

In particular
```math
             k\le\max(0,s/2+p-n+9).
```
Thus logarithmic positive excess of $s/2+p-n$ and logarithmic clique size suffice for a deterministic polynomial verified constructor on every YES, even for unbounded individual occurrence. An achieved small marked set suffices independently of the upper bound on $k$. For a worst-case polynomial cap on all inputs, fix a constant $C$ and perform the fallback only through bag size $`40+C\lceil\log_2(s+1)\rceil`$. The output distinguishes a bag limit from a certified global minimum. On either physical printer, reverse the signed native-name map and use the exact loss-preserving path completion. The code scores every returned physical word. [Shared elimination and backtrace](../experiments/minimizing_planar_fano_bands.py) · [Native path identity](local-degree-transfer-for-five-row-source-loss.md)

## Why a six-occurrence pair-linear source cannot miss at large size

Here $p=0$. Its old primal graph has maximum degree 12, $3s$ edges, and $`d=n-s/2\ge0`$. A miss would imply $`k>0`$ and $`|S|\le3(k-1)\le24-3d`$. The residual $H=G-S$ has total degree deficit
```math
    E=\sum_{v\in H}(12-\deg_H v)\le 12d+12|S|.
```
Indeed the deficit in $G$ is $12n-6s=12d$, and at most $`12|S|`$ edges lead from surviving sites to removed ones. The residual has no $`K_{13}`$ when $`n>13`$: its vertices would already have degree 12 within that clique, forcing it to be the entire connected input.

For a forest of cliques of maximum degree 12 without a $`K_{13}`$, one has $`5|H|\le6E`$. Let $c$ be the number of connected components including isolated vertices, and take the sizes $`j\ge2`$ of the blocks, counting a bridge as a block of size two. Then
```math
       |H|=c+\sum(j-1),\qquad E=12c+\sum(12-j)(j-1).
```
Every edge from a $`K_{12}`$ to the outside is a bridge, since a vertex of the clique has room for at most one further neighbor and every residual block is complete. Its vertices cannot belong to another $`K_{12}`$. After deleting the $a$ bridges each $`K_{12}`$ is a distinct component, so there are at most $a+c$ such blocks. Writing $`U=\sum_{3\le j\le11}(j-1)`$ gives $`|H|\le12c+12a+U`$, while $`E\ge12c+10a+U`$. This proves the inequality, also for an empty residual. A long chain of disjoint $`K_{12}`$ joined by bridges approaches the ratio $6/5$.

Substitution gives
```math
 n\le |S|+\tfrac65(12d+12|S|)
     \le (1848-159d)/5 <370 .
```
Hence above this finite boundary only the signed-pair cut and a comparison of the two original losses are needed. At smaller sizes the exact fallback always fits 40 sites per bag ($`k\le9`$, $`|S|\le24`$, $`\omega\le13`$). This proves the YES guarantee at all sizes. Equivalently a list based on pair data alone can enumerate the finitely many small words, with a much larger fixed cost. The number 370 is a sufficient finite size.

## A degree-seven family hiding its passing words from every pair-only menu

On 13 sites take the translates of $`\{0,1,4\}`$ and $`\{0,2,7\}`$ modulo 13. Their nonzero ordered differences partition the twelve residues. The resulting 26 proper triples partition the edges of $`K_{13}`$ and each site occurs six times. For a word of weight $u$ its cut has $u(13-u)$ edges and the number of monochromatic triples is
```math
                        26-u(13-u)/2\ge5 .
```
Use $t$ disjoint blocks, $t$ odd. Start with the root block. Each new connecting triple uses one unused site in an existing block and one in each of two new blocks. A loose chain of such steps uses $(t-1)/2$ connectors, always with distinct ports, and $s=(53t-1)/2$ clauses. Every site occurs at most seven times. The graph is connected and pair-linear, with six-cycles in its incidence graph.

Give block $i$ a hidden fair bit $`h_i`$, independently. Make every internal literal positive if $`h_i=1`$ and negative otherwise. Give all three literals of each connector the polarity of its parent block. Setting each site in block $i$ to $`h_i`$ satisfies every original clause, including every connector. Every row's signed pair preferences are identical for all choices of $h$. The ordinary signed input itself permits direct reconstruction: recognize the disjoint 13-site complete biconnected blocks and set each internal site to satisfy its internal literal. This prescription also works after arbitrary site switches. It supplies a perfect physical completion. [Block decoder and cap assignment](../experiments/signed_cut_or_clique_forest_on_ordinary_triples.py)

For any fixed candidate let $`m_i\ge5`$ be the number of its monochromatic internal triples in block $i$. The two hidden polarities give complementary failed counts $`a_i,m_i-a_i`$. At $`0\lt z<1`$, convexity in $`a_i`$ gives
```math
   \mathbb E z^{L_i}\le (1+z^{m_i})/2\le (1+z^5)/2 .
```
The internal losses are independent by block. Dropping connector costs can only increase the passing probability. With $`D(x\|1/2)=x\log(2x)+(1-x)\log(2(1-x))`$ in natural units and cutoff $(159t-3)/64$, the Chernoff bound for any one pair-only candidate is at most
```math
                      \exp[-t D(159/320\|1/2)] .
```
A polynomial menu, possibly randomized on the public pair data, has the same exponential obstruction by a union bound and averaging over the hidden bits. This includes adaptive attempts with only a binary pass or fail response, by following the all-failure branch. An exact loss response can convey other information.

On the numbered family this exponent is sharp and the linear read threshold is exact. An indexed ordinary literal sign, including a connector sign, reveals at most one specified block bit. After at most $q$ adaptive queries the unread bits are still independent fair bits in the lower-bound distribution. For $`q/t\to\alpha<1/160`$ the preceding tilt applied conditionally to at least $t-q$ unread blocks gives an upper passing exponent at most
```math
       -(1-\alpha)D\!\left(\frac{159}{320(1-\alpha)}\,\middle\|\,\frac12\right)
```
per block, also for a subexponential menu. This concerns indexed classical signs when all scopes and row positions are public.

For attainment, the six sites $`\{0,1,2,6,9,11\}`$ contain no triple. Their complement contains exactly five. Read the first $q$ blocks in growth order and write their planted bits. At every unread block choose an independent uniform orientation of this six-site cap. Either polarity then costs zero or five, with fair probability for every fixed hidden signing. A cyclic translation preserves that cost and can realize either candidate bit at a single designated upstream port. When the parent is unread, rotate one new child to give its connector port the opposite value to the parent's port. If the parent is read, it satisfies its connector. All connectors therefore pass without querying an unread sign, and the complete old loss has the exact law $`5\,\mathrm{Bin}(t-q,1/2)`$ on every signing. Stirling's formula on the last accepted binomial term gives the matching exponential rate below $1/160$. At $q=t/160+O(1)$ success tends to $1/2$ with the strict rounding included. At each fixed larger fraction it tends to one.

## Why to keep the original ternary factors

There is also an exact boundary example for the sparse solver. Use $t=6j$ disjoint 13-site blocks and $4j$ connecting triples, with $2j-1$ adding two new blocks and $2j+1$ adding one new block and one private site. The result has $n=80j+1$, $s=160j$, and maximum occurrence seven. With all within-row signs equal, every maximum pair cut gives five monochromatic clauses per block and none on connectors. Its complementary mean loss is exactly $15j=3s/32$.

Fix any pair-only tie choice attaining this cut. The polarities of its $30j$ monochromatic clauses can be split to make both candidate orientations fail exactly $15j$. A different satisfying word can be planted simultaneously. Within each 13-site block the cut sides have sizes six and seven. Pick a balanced random two-coloring on each side. A specified triple has monochromatic probability $1/10$ on the side of size six and $1/7$ on the side of size seven. A union bound below one leaves a coloring opposing two sites in each of the five specified triples. All their polarities may now be chosen freely. Orient every remaining row and connector to satisfy that planted word. Another signing of the same pair data makes the original candidate itself pass. At $j=2$ the checker reconstructs the strict failure of both cuts at 30 out of 320, then backtracks an exact zero-loss word at bag size 13 with no marked bits. At eight occurrences the eight forbidden corners of one triple give an actual far NO with optimum one. Reversing one member of each complementary pair gives a perfect YES on the same per-row pair preferences. The private path pricing and ordinary ternary fallback distinguish them.

The [checker](../experiments/check_signed_cut_or_clique_forest_on_ordinary_triples.py) compares 774 connected signed graphs with literal cut optima, tests all seven reversed rule types on 2,048 fixed exteriors and switches, and prices 1,152 duplicate-pair configurations and 131,840 strict thresholds. It checks every 13-site word, exact cap distributions on every five-block signing, and 800 clique-forest deficits. The signed-input block decoder also returns perfect full words on shuffled prints of a 31-block degree-seven tree, scoring 36,124 native rows. The cyclic six-occurrence test at 381 variables returns 15 failures on 762 clauses. Both physical printers are decoded and scored at that size and on the strict-boundary family.
