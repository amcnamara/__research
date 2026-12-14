# Joint parity messages across ordered cold clause windows

The joint average of ordered private windows is exactly computable when each vertex of a spanning forest carries logarithmically many routed feedback bits. The total number of feedback edges can be linear, including overlapping loops. A second algorithm sums the **uncut** law and draws complete native words when a sweep through planar edge blocks keeps logarithmically many private states and each block has logarithmically many marked edges. Both conditions are checkable on the given input and order. On a connected triangle chain, even all exact two-window corrections can increase the cold log-partition error to 75,298 bits against a 27,324-bit budget. A different pair of inputs with identical ordered private matrices and identical laws in every separate window has opposite SAT promises. [Original cold-window deletion bounds](finite-ordered-windows-for-the-cold-clause-decision.md) · [Literal private-cycle decomposition](counting-signed-edge-types-around-a-private-clause-cycle.md)

## From the printed rows to a binary incidence graph

Use the supplied proper-clause decomposition and $`t=2^{-256}`$. From the complete retained clause loss read $`8V=c+\sum_e J_e(-1)^{b_e}`$, with $`b_e`$ a difference of its two spins. A unary term uses a common fixed spin 0. Use the actual nonzero pair graph before triangulating. Its biconnected edge blocks include bridges as one-edge blocks. Within a connected block the geometric differences are precisely the words even on every cycle. Such words of all blocks can be chosen independently because every simple cycle lies in one edge block. Their joint spin lifts have multiplicity $`2^{f+c_G-a}`$, where $f$ counts free original spins, $`c_G`$ counts nonempty connected components of the geometric graph and $a$ indicates the field anchor. This also holds when distinct components are linked by private packets that read only differences.

Write $`u=2^{-32}`$. Give edge $e$ the pair $`(u^{J_e},u^{-J_e})`$. Keep the scalar $u^c$ and the spin multiplicity above. At each private packet $i$ enumerate the two positive state matrices $`K_i^0,K_i^1`$ by summing its actual helper assignments. Remove common denominators from every pair or pair of matrices and carry their scalar factors explicitly.

For the earlier cheap deletion, cut all clauses in a least-cost residue class modulo 22 when the cycle contains at least 22 packets. If $D$ rows are deleted, the original partition $Z$ and the cut partition $U$, with all variables retained, obey
```math
     t^D U\le Z\le U,\qquad
     \left|\log_2 Z-\log_2(2^{-128D}U)\right|\le128D\le128m/22<6m .
```
Each open window contributes the all-entry sum of its ordered matrix product. A retained short cycle contributes the trace. Freed helpers supply $`2^{\sum_{\rm cut}|z_i|}`$. An empty open window has mass two.

Make one vertex for each window and one for each planar core block. A retained mark $i$ is a separate binary incidence edge between its window and its block, even if there are parallel incidences. A core factor is its geometric difference partition jointly pinned at all incident marks. A window factor is its ordered mass at those bits. Summing the product over the incidence bits, with the scalars above, is exactly $U$.

## Tree messages and shared routes

Give each incidence of a vertex a nonnegative binary incoming weight $`\lambda_i`$. At a block multiply the actual pair weight of each marked geometric edge by its incoming pair and perform one pinned planar evaluation. A bridge uses its two-term sum, and a simple cycle uses the even-parity sum $`\big[\prod_e(a_e+b_e)+\prod_e(a_e-b_e)\big]/2`$. Larger planar blocks use the original positive planar matching calculation after triangulation with unit pairs. At a window replace its $i$-th matrix by $`\lambda_i(0)K_i^0+\lambda_i(1)K_i^1`$, and multiply in its printed order. Pinning an outgoing bit to zero or one gives the two entries of the message to a parent. These operations do not enumerate all neighboring incidences. Additional geometric pins are retained inside the planar blocks. [Planar difference partition](planar-pair-histograms-for-the-cold-clause-readout.md)

Choose an actual spanning forest of the incidence multigraph. Route the bit of every nonforest edge along the unique forest path between its ends. For a forest edge $e$, its message is indexed by the bit of $e$ and the bits of chords routed across it. At a vertex enumerate the bits on all chord paths meeting it, including path endpoints. A chord incident to this vertex pins its geometric incidence to that assigned value. For each child the appropriate restriction of these bits selects a binary incoming message on its forest edge. Invoke the block or window operation in the preceding paragraph. Sum the results over the vertex assignments that agree on the parent's routed bits. At a root there is no parent bit. Multiply the masses of the forest components and the recorded scalars.

Deleting a forest edge separates its subtrees except for exactly the chord bits crossing it. Induction from the leaves therefore gives the conditional partial partition in each message. A chord is summed once, at the highest vertex of its route. If $`\ell`$ is the maximum number of chord paths meeting a vertex, the calculation costs $`2^\ell\mathop{\mathrm{poly}}\nolimits(|I|)`$ bit operations on an input $I$. All intermediate nonnegative integer sums count assignments with products of the original cleared weights, so their bit lengths are polynomial. Rational planar pivots also have polynomial bit length. A logarithmic total feedback count suffices. The same time bound holds with arbitrarily many chords when $`\ell=O(\log |I|)`$. The program builds a default forest and checks a supplied alternative.

On the literal linked examples two 21-mark windows share three triangle blocks in each module. This gives a $`K_{2,3}`$ inside the incidence graph, with two distinct cycles sharing a two-edge path. Additional triangles join consecutive modules by incidence bridges. Every other retained incidence is its own geometric bridge. The original core blocks meet along an articulation path. Retained links have the noncommuting thirteen-row matrices. Each designated cut is one proper state/helper clause, so $D=2r$ for $r$ modules. The connected interacting component has feedback rank $2r$ and load two, since all chords stay in their own $`K_{2,3}`$. A constant core spin and alternating compatible private states, with every helper one, give a native YES word. The four-module check sums all 2,956 original clauses. Its cut upper agrees exactly with an independent block sweep. The aggregation contributes zero additional bits to the deletion error.

## An exact uncut sweep through the core blocks

Assign each private packet to the block of its marked edge. Order the core blocks by first occurrence on the printed cycle followed by any unused blocks, or supply another order. At a prefix retain every private state $`h_i`$ whose two neighboring packets lie on different sides of that prefix. To process a block with $`q_B`$ marked edges, enumerate their differences and evaluate the pinned planar block. At these differences, the block's private positions form disjoint cyclic runs. Multiply the matrices inside each run and keep its two end states. If the block owns the entire cycle, take the trace instead. Sum these small tensors against the pinned block masses. Unmarked blocks contribute their geometric scalar.

Multiply the resulting tensor into the prefix table at consistent states and sum the states that have ceased to be shared. Every geometric assignment has been given its planar weight once, every private matrix occurs in the original order on its run, and every state shared between blocks is eventually summed once. Thus the final scalar, with the spin and local normalization factors, is the exact **original** cold partition. Replacing each cut matrix by an all-ones matrix with its freed-helper scalar gives an independent calculation of $U$.

Let $`q=\max_B q_B`$ and let $w$ be the largest size of the union of the incoming prefix states and the current block's exposed states. A run tensor has at most $2q$ terminals. The cost is $`2^{O(q+w)}\mathop{\mathrm{poly}}\nolimits(|I|)`$, including all planar evaluations. This covers arbitrarily large unmarked planar interiors. For exact native sampling, successively pin the differences of an original spanning forest using the same full sums. Choose each geometric component's remaining orientation, fixing the field anchor, and sample free core spins. At their actual boundary use the ordered private cycle's exact conditional to fill every state and helper. This is expected polynomial time under the same width bound. Every external pin on an original retained edge survives the construction.

## Connected overlapping loops and a pair correction of the wrong sign

Take $n=22g$ triangle blocks in an articulation chain. Mark three laps, one edge of each triangle per lap. In the third lap advance the triangle sequence cyclically by two positions. The three lanes have $3g$ open windows after the regular deletion. Every window visits 21 *different* triangles. In chunk $j$, the first two windows share 21 triangle vertices. The third window shares vertices of residues 3 through 21 with its own chunk and residue 1 with the next chunk, including the wrap. All block and window vertices are in one connected component. The incidence graph has $63g$ edges, $25g$ vertices and cycle rank $38g+1$.

In the 207-row family each geometric edge charges its difference $b$. Its 65-row packet charges $16(1-b)$ plus one positive clause on the left state, right state and helper. The two native matrices are $`K^0=t^{16}H,\ K^1=H`$, with $`H=\left(\begin{smallmatrix}1+t&2\\2&2\end{smallmatrix}\right)`$. Whenever two positive native matrices are proportional, their binary scalar can be absorbed into the corresponding planar pair. Keep the common matrix at its original window position, including when other matrices do not commute with it. Here every mark is absorbed. Directly on the *uncut* source,
```math
    Z=2^{3n+1}(t^{48}+3t^{18})^n\,\mathop{\mathrm{tr}}\nolimits(H^{3n}).
```
There are $3n$ free core pads, one global spin and four legal difference patterns per triangle. The $11n+1$ old variables have minimum loss $18n$.

Under the exact core law let $`G(b)=t^{16(1-b)}`$ and let $`\mu_j`$ be the expected product of $G$ on $j$ distinct edges of a triangle. Set $`s=t^{16}`$ and $d=1+3t^2$. Enumeration gives
```math
 \mu_1=[s(1+t^2)+2t^2]/d,\qquad
 \mu_2=[s^2+2t^2s+t^2]/d,\qquad
 \mu_3=[s^3+3t^2s]/d .
```
The ratio $`r=\mu_2/\mu_1^2>1`$, since two edge bits have covariance $`t^2(1-t^2)/d^2>0`$. Let $`U_1`$ multiply all exact single-window means, freed helpers and the core partition. For two particular windows their exact joint-mean to separate-means ratio is $r^k$ if they share $k$ triangles. Thus multiplying any selection of these pair corrections with nonnegative exponents only increases the earlier overestimate. This statement covers the specified products of true window marginals.

In the shifted layout exactly $g$ triangles retain one mark, $g$ retain two, and $20g$ retain three. Including every pair-window ratio once gives $`U_2=U_1r^{61g}`$. The precise remaining correction is
```math
    U=U_2\left(\frac{\mu_3\mu_1^3}{\mu_2^3}\right)^{20g},
    \qquad 2^{-4604}<\frac{\mu_3\mu_1^3}{\mu_2^3}<2^{-4603}
    \quad(t=2^{-256}).
```
The interval follows by direct rational comparison of the displayed three moments. It charges the joint event forbidden by triangle parity. There are $D=195g$ deleted clauses. A single 21-site window has all its marks one with probability at least $`t^{42}`$, and that boundary permits a private filling of weight one. Using $`U_1\ge t^{6n}`$ and $`Z\le 2^{11n+1}t^{18n}`$ shows that even after centering, the product error exceeds $6(207n)$ bits. Exact full-word comparisons are as follows.

| Triangles | Feedback rank | Centered single-window overestimate, floor in bits | Centered all-pair overestimate, floor in bits | Allowed bits |
| ---: | ---: | ---: | ---: | ---: |
| 22 | 39 | 44,188 | 75,298 | 27,324 |
| 44 | 77 | 88,377 | 150,597 | 54,648 |

## Opposite promises with the same signed type on each named edge

For a second family put a complementary-pad pair charging the directed $`1\to0`$ corner on each edge of an oriented triangle. The retained cost is half its disagreement count. At each of the three marked edges of triangle $j$ use thirteen-row type $A=(0,1)$ when $j$ is even and $B=(1,0)$ when $j$ is odd. The core, named per-edge matrix pairs and number $45n$ of proper rows stay the same on both printings. The private conditional minimum at a constant core equals the number of equal consecutive types on the closed private cycle. Indeed each inconsistent shared state costs at least one for every boundary, and at zero differences one is attainable independently at each such state with all helpers one. The simple minimum statistic already decides this particular family. [Earlier proof of the adjacent-conflict statistic](counting-signed-edge-types-around-a-private-clause-cycle.md)

Use $`44\mid n`$. On YES all three laps follow the natural triangle order, with the third shifted by two. On NO put the even triangles before the odd triangles within each consecutive group of 44 and use this same permutation in all laps, again shifting the third lane by two positions in its list. The incidence graphs of the two printings are isomorphic by a relabeling of the triangle blocks, so both are connected with feedback rank $38g+1$. The YES type word alternates. Each NO list has two runs per 44 triangles. The shifted start of the third list is still in its first $A$ run, and accounting for the three seams leaves $6(n/44)$ changes. The native minima are zero and $`3n-6(n/44)>45n/16`$.

In first-occurrence block order, a processed prefix is a cyclic interval in each of three lists. Each list has at most two internal prefix boundaries and there are at most three seams. A block adds at most six incident private states, so the union width is at most 15 uniformly and equals nine in the tested layouts. Each $`q_B=3`$. Thus the sweep gives full cold partitions, complete draws and the joint centered cut score in polynomial time for these genuinely noncommuting matrices. The cut cost is $D=39n/22$. With 88 triangles and 3,960 clauses the true log partitions round down to 529 on YES and $`-63{,}776`$ on NO. The centered cut scores round down to $`-19{,}439`$ and $`-79{,}663`$ respectively. Both use the full joint window average on a connected incidence graph of feedback rank 153. Grouping all evens and then all odds globally instead gives native minimum $3n-2$ and also admits a constant-width state sweep.

## Opposite promises with the same entire ordered window data

Use the same central triangles but put two proper clauses for $`{\rm NAE}(u,v,y_e)`$ on each geometric edge with a fresh retained spin $`y_e`$. Its sum over $`y_e`$ is $1+t$ at equal ends and 2 at unequal ends. Each triangle and its three attached retained sites now form one biconnected planar block with nine interacting pairs. On a mark of preferred difference $p$, charge $`8[b\ne p]`$ by eight copies of the two forbidden corners with a complementary left-state pad. Add the original five-row link with type $A$ or $B$ alternating by position on the printed private cycle. The resulting 37-row matrices genuinely depend on both the state transition and the marked bit. Each formula has $117n$ clauses and $11n+1$ old variables.

At lane index $j$ use preferred bits $`j\bmod2,\ j\bmod2,\ 0`$ on the three respective lanes. In the first printing read triangle $j,j,j+2$ on those lanes, with all indices modulo $n$. In the second read triangle $j,j+1,j+2$. The complete ordered sequence of native matrix pairs is identical, as are the retained clauses. On the first printing each triangle has even preferred parity and the preferences lift to an original core word. On the second every triangle has odd preferred parity. One change on each triangle is necessary and sufficient. Choose all private states and helpers one, which satisfies every five-row link, and choose the NAE auxiliary at each edge to satisfy its two core clauses. This gives exact native minima zero and $`8n>117n/16`$.

Every retained 21-position window visits distinct triangles in both printings. Under the exact core law its difference bits are independent with the same one-probability $8/((1+t)^2+12)$ on every mark. Therefore the entire distribution of each window's boundary, its ordered native matrix list and its exact individual mean agree. The true global log partitions differ by at least $`256\cdot8n-(11n+1)=2037n-1>12(117n)`$. An estimator supplied only those separate summaries and the common core cannot be accurate on both. The two printed attachments distinguish the instances.

In either printing the interiors of each chunk join its three window vertices, and a wrapped mark joins consecutive chunks. At shift pattern $(0,1,2)$ residue 1 belongs to the first window in the current chunk and the third in the previous one. Every triangle has retained incidences. Both graphs have connected feedback rank $38g+1$. The three-lane sweep again has $q=3$ and union width at most 15. It computes the joint cut average with error at most $`128(111n/22)<6(117n)`$ and the exact uncut native mass. At 44 triangles and 5,148 clauses the exact log partitions round down to 167 on YES and $`-89{,}852`$ on NO. These algorithms use the marked attachments as printed.

## Sampling named core words from an unlabeled ordered law

There is also an all-YES test for importance sampling on exactly this 37-row link family. Pair consecutive triangles and choose an independent switch $`\sigma_j`$ on each pair $(2j,2j+1)$. Its permutation $`\pi_\sigma`$ either exchanges the two triangles or fixes them. At private lane position $i$ read triangles $`\pi_\sigma(i),\pi_\sigma(i),\pi_\sigma(i+2)`$ in the three lanes, keeping every printed preference and matrix type at its position. Now the first two preferences of each triangle are equal and its third preference is zero, so every layout is satisfiable. The connected feedback rank stays $38g+1$ and the block order of first occurrence retains the same bounded state width.

Even the **joint target distribution** of the entire ordered sequence of differences and all private cycle states and helpers is independent of the switches when the triangle names are omitted. Under the core law the three-bit geometric difference records are independent, identically distributed even words on the triangles. Switching whole records preserves their product law. The full native packet weights, with the helper values fixed, depend only on the ordered differences and private bits, and are unchanged at each position. Reweighting therefore preserves this invariance. The graph and names of the retained core can be supplied in full. The correspondence between the positions and the named triangles carries additional information.

Consider any list of at most $T$ candidate named first-edge records whose marginal laws do not depend on $`\sigma`$. These laws can have arbitrary dependencies among their bits and among the list entries. They can use the common ordered target distribution just described. After seeing the attachments, allow a choice among candidates, at most $n/16$ changes to its first-edge record, and arbitrary completion. A budget of $n/16$ original bit edits also changes at most this many first-edge differences because those $n$ geometric edges have disjoint endpoints.

The preferred named first-edge record $`b^\sigma`$ consists of one uniform $01$ or $10$ orientation per pair. Let $`A_\sigma`$ be Hamming distance at most $n/16$ from $`b^\sigma`$. Outside $`A_\sigma`$ the eight-copy penalties alone give loss at least $8n/16$. Using the $11n+1$ original bits and $`Z_\sigma\ge1`$ gives $`P_\sigma(A_\sigma)\ge1-2^{1-117n}`$. For any fixed candidate $y$,
```math
 \mathbb E_\sigma 2^{-d(y,b^\sigma)}\le (5/8)^{n/2},\qquad
 \Pr_\sigma[d(y,b^\sigma)\le n/8]\le 2^{n/8}(5/8)^{n/2}<2^{-n/5}.
```
Indeed the factor per pair is $1/2$ for a constant pair and $5/8$ for an opposed pair. The last inequality follows from $`2^{13}(5/8)^{20}<1`$. If an edited report belongs to $`A_\sigma`$, its original candidate lay within $n/8$. Averaging the union bound yields some printed YES layout with $`Q_\sigma(A_\sigma)\le T2^{-n/5}`$. Cauchy–Schwarz on that event gives
```math
     C_{\rm full}\ \ge\ (1-2^{1-117n})^2\,2^{n/5}/T.
```
On this same layout the exact block sweep uses the named attachments and has full moment one. The finite controls include every one of 4,096 candidate/switch distances at eight triangles, sixteen transported full pinned masses, and shifted 22-triangle layouts.

The checker tests pinned masses against full core-spin enumeration, supplied and default forests, rational incoming planar weights and exact complete draws. It also exercises all 4,096 literal words of the original triangle, the dense five-edge block, the linked theta modules and the growing opposite-promise examples. [Joint contraction and sampler](../experiments/joint_parity_messages_for_clause_windows.py) · [Literal and independent controls](../experiments/check_joint_parity_messages_for_clause_windows.py)

    python3 -B experiments/check_joint_parity_messages_for_clause_windows.py
