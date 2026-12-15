# Generating the ternary circulation space after permuting distant heads

[Acquisition and generators](../experiments/spanning_positive_tours_after_permuting_separated_heads.py) · [Signed tests](../experiments/checking_the_permuted_ternary_heads_on_the_original_requests.py) · [Local Lean proofs](../lean/PermutingTernaryHeads.lean)

A transposition in the [cycle of steps one and two](which-three-arc-sums-are-invisible-after-the-heads-are-rejoined.md) can leave a linear observation invisible even though it varies on conserved assignments. The first transposition tested introduced a two-edge cut. Under the spacing hypothesis below, **removing two-edge cuts restores the whole span for every nonidentity permutation**. We can generate it using linearly many actual words. This gives a polynomial search for a single linear reading. The last section uses two compatible words to answer a different, simultaneous request on three reversed links.

## The public test

Use the positive [ternary square equations](one-ternary-equation-per-square-in-a-signed-cover.md). Every vertex has two incoming and two outgoing arcs. Their readings lie in $`\mathbb F_3`$. At each vertex require equal incoming and outgoing sums, and also require that at least one of those pairs has equal readings. Call the linear condition alone conservation.

Follow the [single tour](one-sign-per-active-interval-of-a-ternary-tour.md) pairing the incoming ends to each other and the outgoing ends to each other. Starting on an outgoing pair, label the even visits $i$ in cyclic order. Label the odd visit between $i$ and $`i+1`$ by its vertex $`p_i`$. Each vertex occurs once in each parity. Write $`b_i`$ for the arc from $i$ to $`p_i`$ and $`a_i`$ for the arc from $i$ to $`p_{i-1}`$, also using these letters for their readings. Try both directions.

Assume the graph is simple. Let $`s_0,\ldots,s_{k-1}`$ be the positions where $`p_i\ne i+2`$ modulo $n$. The theorem requires at least one change. The permutation then has the form

```math
p_{s_j}=s_{Q(j)}+2,\qquad
m_j=s_j-s_{j-1}\pmod n,\qquad m_j\ge3.
```

Here $Q$ permutes the $k$ marked positions without fixed points. Use least positive lengths. Subscripts on positions are cyclic modulo $n$ and on stretches modulo $k$. Nothing about the tour, the changes or the cyclic order is required as auxiliary data. The program checks the hypotheses on the recovered drawing. The theorem also assumes no cut of size two. The code may accept additional cases when the same construction works.

Grant the [consecutive-step reader](when-two-ternary-reversals-must-both-move.md) at `eefa8280c` on its own inputs. [Traldi, Theorem 5](https://arxiv.org/pdf/1607.04233#page=5) gives the real cycle space of a touch-graph for a supplied partition. The claimed [compatibility theorem in Ulyanov, version two, Theorem 1.1](https://arxiv.org/pdf/2607.13225v2#page=1) seeks binary-pair colours with even colour classes and different consecutive colours at the specified Euler tour. Here a directed circuit with unit values and all other arcs zero can already fail at each visited vertex, since neither local pair is equal. These results do not furnish the required ternary spanning set. We instead use circuits on a smaller graph and construct the local values.

## Three levels of coordinates

Put $`T_i=a_i+b_i+b_{i-1}`$. At a normal position $i$ conservation says $`T_{i+2}=T_{i+1}`$. The value therefore stays constant on the stretch of vertices

```math
V_j=\{s_{j-1}+2,\ldots,s_j+1\}.
```

Write $`t_j`$ for this value, $`u_j=b_{s_j+1}`$, and $`F(j)=Q(j)+1`$. At changed position $`s_j`$, the incoming sum at $`s_{Q(j)}+2`$ is $`t_j-u_j`$ and the outgoing sum is $`t_{F(j)}-u_{Q(j)}`$. Thus

```math
u_{Q(j)}-u_j=t_{F(j)}-t_j.
```

Take the directed multigraph with one vertex $`[j]`$ per orbit of $Q$, and edge $j$ from $`[j-1]`$ to $`[j]`$. In order the edges form a closed tour, so the graph is connected. Summing the displayed differences around each orbit gives exactly conservation of $t$ on this graph. Conversely, given any such circulation, integrate the differences on each orbit to find $u$, with one additive constant per orbit.

The remaining freedom consists of internal readings on the paths

```math
B_r=b_{s_{j-1}+1+r},\qquad
0\le r\le m_j,\qquad B_0=u_{j-1},\quad B_{m_j}=u_j.
```

Once these are set, recover $`a_i=T_i-b_i-b_{i-1}`$. Thus the three levels are a circulation $t$, the additive constants, and all the internal entries. Their dimensions add to $`n+1`$ as required.

At an internal position $r$ the local test is

```math
B_r-B_{r-1}=t_j\quad\text{or}\quad B_r-B_{r+1}=t_j.
```

At a join the disjunction uses the last backward difference of path $j$ or the first forward-looking difference $`B_0-B_1`$ of path $`F(j)`$, each with its own target. Call these the right and left tests of the respective paths. These identities are checked by `joinStep` in Lean.

## Choosing the quotient circuits

The permutation $F$ maps each edge of the quotient to an outgoing edge at its head. We need a generating set of simple circuit vectors, allowing loops and parallel pairs. Orient a circuit for the traversal, using coefficient one for agreement and minus one for disagreement. Call it exceptional if its support is an entire orbit of $F$. No proper nonempty subset of a simple circuit can be closed under $F$, as that would give a smaller circuit. In particular an exceptional circuit can be traversed consistently with the given edge directions.

Start with a spanning tree and its fundamental circuits. They form a basis because every non-tree edge belongs to just its own basis vector and no nonzero circulation is supported on a tree. If an exceptional circuit shares an edge with another basis circuit, that other circuit cannot be exceptional because distinct orbits are disjoint. Their common edges form a path in the tree. Cancel that path with the appropriate sign. The two remaining paths form a simple circuit containing the first non-tree edge but omitting the shared path, so the new circuit cannot be its $F$-orbit either. Replacing the exceptional circuit by this new vector preserves the span.

Suppose an exceptional basis circuit $C$ shared no edge with any other basis circuit. Then no other simple circuit can meet it in an edge. Indeed every circulation restricts on $C$ to a multiple of its circuit vector, and a simple circuit cannot properly contain another. In the quotient with the edges of $C$ deleted, each component meets just one vertex of $C$. Otherwise a path between distinct vertices, chosen with interior disjoint from $C$, would make another circuit using an edge of $C$. This also covers a loop, which has just one incident vertex. At each such vertex there is at least one remaining edge since the orbit of $Q$ has size at least two and $C$ takes just one incoming edge.

Take the nonempty proper set of edge indices from one such component. It is closed under $F$, since $C$ is a full orbit and $F$ steps between incident edges. It is consecutive in the original cyclic order of the indices. Indeed this order traces every edge once, and can enter or leave the component only through the unique incoming and the unique outgoing edge of $C$ there. Inside the original graph the only arcs between stretches are

* two arcs from the last two cells of $`V_j`$ into the first cell of $`V_{F(j)}`$,
* one arc from the last cell of $`V_j`$ to the second of $`V_{j+1}`$.

Consequently the union of stretches indexed by this set has boundary two. This contradicts the hypothesis. This is the only reason for requiring no two-edge cut. The implementation declines a direction if it finds the isolated exception.

## Actual local words for the three levels

First lift any of the resulting simple circuit vectors $t$. Call paths with $`t_j\ne0`$ active. Inactive paths can meet both endpoint tests and all internal ones regardless of endpoints. Copy the left endpoint once and fill the remaining internal positions from the right endpoint. Length at least three ensures both copies fit.

The active paths form runs along the permutation $F$, since no active orbit was retained. For every join of two active paths, assign its test to one of them, with at most one test per path. Leave any designated active path free. In its run, assign each earlier join to the path on its left and each later join to the one on its right, including the two joins incident to the free path when present. In any other run assign every join to its left path.

A path assigned its right test takes the full ramp from left to right, enforcing $`u_j-u_{j-1}=m_jt_j`$. One assigned its left test takes the opposite ramp, enforcing $`u_j-u_{j-1}=-m_jt_j`$. These constraints on the additive constants are along a proper subset of one simple circuit, hence a forest, and can be solved by propagation. On a free path any split works. Fill internal positions by

```math
B_i=
\begin{cases}
u_{j-1}+i t_j & i\le r,\\[0pt]
u_j+(m_j-i)t_j & i\gt r .
\end{cases}
```

Each position meets the test toward its chosen endpoint. This lifts the generating set at the first level. To cover the second level take $`t=0`$, put one orbit constant at one and the rest at zero, and use the inactive filling.

For the last level work with internal coordinates of one path at a time.

1. With $`t=u=0`$, set any two adjacent internal entries of that path to one and all others to zero. Each internal entry has an equal neighbour. Both ends of the path could now fail their tests, but each is paired with a different path that passes. A self-pairing would be a loop forming an isolated exceptional circuit.
2. Each path index lies on some retained circuit. Indeed the index order is an Euler tour, hence the all-ones vector is a circulation, and the retained vectors span. Lift a circuit containing the desired index with that path free. For $`r=1`$ or $`r=2`$, compare splits $r$ and $`r-1`$. Only internal position $r$ changes, by
   $`u_{j-1}-u_j+(2r-m_j)t_j`$. These two candidate differences differ by $`2t_j\ne0`$. Both positions are internal, so the span contains a unit direction on this path.
3. A row killing every adjacent pair has alternating coefficients. If it kills one unit direction it is zero throughout the path. Thus these lifts generate all internal coordinates.

Steps two and three concern linear combinations in the proof of rank. The code emits the actual solutions on either side of the difference. Lean checks the nonzero alternative and the annihilator induction. Subtracting lifted generators level by level now proves the full-span claim.

There are $`O(n)`$ words, including two per designated free path and at most one additional lift per generating circuit. Even scanning every pair of fundamental circuits and all their coordinates costs $`O(n^3)`$ field and indexing operations. The public measurement routine uses a list of wire coefficients and one requested value. Test each generated word and scale the first nonzero evaluation. A zero target always has the zero solution. Failure on an accepted chart certifies vanishing on the conserved space. This also answers the [three-arc measurement after rejoining two heads](which-three-arc-sums-are-invisible-after-the-heads-are-rejoined.md).

The transposition with two lengths five gives odd visits `7 3 4 5 6 2 8 9 0 1`. The two-edge shore has vertices `0 1 7 8 9`. Enumeration gives 121 words normalized at one arc, of rank eight instead of ten. Permuting three heads cyclically with lengths five gives a simple graph with no nontrivial cut below six and full normalized rank fifteen even by the earlier one-impulse test. Neither passes consecutive-step recognition. On one reproducible choice of lengths from three through six for every derangement of three through seven marks, 974 cases fail simplicity, 525 simple refusals have a two-edge cut, and 675 accepted families give rank $`n+1`$ directly.

## An actual request with three reversals

Use the [three-reversal reader](../experiments/reading_three_unavoidable_reversals_on_a_ternary_chart.py) at `af4207edc`. Try one negative arc $k$ at zero and rejoin the two others $`g,h`$ positively by interchanging their heads. Here $k$ denotes an arc only in the following test. On a positive word $X$ subtract $`X_k`$ everywhere. The remaining tasks before subtracting are

```math
L(X)=X_g+X_h+X_k=0,\qquad M(X)=X_e-X_k=v.
```

These imply that after subtraction the two rejoined tails have opposite values, the third is zero and the requested arc $e$ has value $v$. This is now a simultaneous question. Full span alone only suffices for one measurement.

Two generated words are compatible if at every vertex at least one local equality holds in both. Every linear combination of such a pair is a solution. First try a single word with $`L=0`$ and $`M\ne0`$. Otherwise normalize the words with nonzero $L$ to $`L=1`$. Two compatible words with different $M$ suffice by subtraction and scaling. The code checks compatibility by the two sets of failed equalities. It tries all possible zero tails, with cubic time sufficient on the supplied drawing. A miss declines. In particular this test does not cover a request forcing every negative tail to be nonzero.

### A growing family

For $`d\ge3`$ take $`k=d^2`$ stretches of length five with $`s_j=5j`$ and $`Q(j)=j+d-1`$ modulo $k$. Thus $F$ advances by $d$. Name the forward arc $`b_i`$ by $`2i`$ and $`a_i`$ by $`2i+1`$. Swap the two heads at arcs 6 and 16, negate those two links and also link 26. Request a nonzero reading at 6. All three original long arcs are internal to different stretches and each goes from position one to position three, numbering the vertices of a stretch from zero. They have six distinct endpoints.

In the rejoined chart, take the adjacent pulses on internal positions two and three of each of the first two affected paths. Each gives one at its named arc, zero on the other two. The pulses leave the endpoints satisfied, and their local tests occur in disjoint stretches. They are compatible. Subtract the second pulse from the first and scale to obtain the requested hit with distinct tails. This construction needs only the two local pulses. The general spanning result supplies the separate single-measurement guarantee.

The chart is public up to order and orientation. If the recovered bipartition is exchanged, the positive graph is transposed. Reversing the tour and taking the old odd visits as the new even ones replaces $`p_i`$ by $`-p^{-1}(-i)`$. Its marked positions are $`-s_j-2`$, again equally spaced. The named long arcs with index $`i=s_j+3`$ have new indices $`-i`$, hence are at internal position three rather than two. The same two-entry pulses cover them. The wrong direction of the tour has the regular step $`-1`$ at four fifths of all sites and cannot pass the spacing test. The acquisition of the original square chart and the switchings is granted to the public reader. Once those are available the calculation has no hidden layout input.

### Cuts and the switching minimum

Each stretch induces the square of a path on five vertices. Call the cyclic succession of stretches $A$. Between whole stretches there is one edge along $A$ and two along $F$. Contracting stretches therefore gives a grid minor of order $d$ by taking rows of length $d$ in the index order. The crossed version retains it since deleting the one replaced internal link per affected stretch leaves it connected. Both underlying graphs are simple. The positive graph is outside the circulants. A middle vertex of a stretch lies in three triangles, its last vertex in two, by the inter-stretch description above. No vertex-transitive graph has this property.

First check a cut of size at most four in the positive graph.

* With no split stretch a proper cut crosses at least two $A$ edges. Any $F$ boundary would add at least four. Without it membership is constant on the columns modulo $d$, and the $A$ boundary alone is at least $`2d`$.
* One split stretch uses at least two internal edges. Among the other stretches the $A$ path is connected. If their values differ then at least one $A$ edge crosses. A single crossing of successive $F$ positions would add two more, exceeding the available budget. Otherwise each column is constant off the split stretch, since deleting one position leaves its column connected. Different columns would already cross at least $`2d-2`$ remaining $A$ edges. Thus all other stretches have one value. Any subset of $`r\ge2`$ vertices confined to the split stretch induces at most $`2r-3`$ edges, so has boundary at least six.
* Two split stretches must use exactly two edges each internally with no crossing between stretches. In a path square a two-edge internal split isolates the first or last position. The last cannot be isolated because its last two positions feed one exterior head. Thus every last position agrees with the second position of its own stretch. The $A$ edges force all these values to agree, and the $F$ edges then force agreement at every first position too. Three split stretches exceed the budget.

To lower a proper cut from six to four by interchanging heads, both marked internal links must have crossed. Each affected stretch then already uses at least three internal cut edges, since its link avoids both end vertices. Thus both have internal cost three and all original exterior links stay uncut. For a path square, internal cost is the number of changes in its binary membership string plus the number of changes in the adjacent-change string. At cost three one either separates a prefix and suffix of length at least two each, or isolates the second or penultimate vertex. The two affected stretches lie in different $F$ columns. In each of these columns, the rest of the column forces the first, last and penultimate positions of its one split stretch to agree. Only an isolated second position is possible. But the resulting column values would need exactly two changes along $A$, one at each isolated position, impossible for repeated columns. Thus the crossed graph also has only trivial four-cuts.

Any switching tying or lowering the cost of the displayed three negatives uses a cut of size at most six. A singleton cannot contain two of the marked links. A cut of size six would have to contain all three. Undo the crossing. Either the original cut still contains all three, requiring at least nine internal edges, or it drops to four, incompatible with both crossed links crossing a singleton. Thus the minimum triple is unique up to common reversal.

### Checks and scope

At `d1e213f8d` run with assertions enabled.

```sh
PYTHONPATH=experiments python3.14 -B experiments/checking_the_permuted_ternary_heads_on_the_original_requests.py
(cd lean && lean -t 0 PermutingTernaryHeads.lean)
```

The two signed prints at each size use `K[58]` and seeds 37 and 38. The receiver's table with boundary cap ten declines all the following requests. The two compatible words give verified assignments to the original signed clauses, including the literal.

| Grid order | Clauses | Literals |
| ---: | ---: | --- |
| 3 | 4,050 | $`-1707,-1195`$ |
| 4 | 7,200 | $`-4007,-1771`$ |
| 5 | 11,250 | $`-3813,4633`$ |
| 7 | 22,050 | $`-1871,7312`$ |
| 9 | 36,450 | $`-20712,-327`$ |

An earlier nine-stretch control with lengths eight and $`Q(j)=j+1`$ gives the same decision change on 6,480 clauses at $`-3358,1993`$. The test includes the selector probes on both 4,050-clause signs, the parity and host checks, both shortened calls and the heavy refusal. The computation proves no general lower bound on other searches. The original obstruction from the step-two ring has disappeared on this class, and smaller spacings still require analysis.
