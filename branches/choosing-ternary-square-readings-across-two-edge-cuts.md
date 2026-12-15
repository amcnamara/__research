# Choosing ternary square readings across two-edge cuts

The [independent equation construction](one-ternary-equation-per-square-in-a-signed-cover.md) works on **every connected contraction** of transported squares for an unpinned word. The four-edge connectivity hypothesis drops out. For a single requested rare occurrence there is also an exact deterministic polynomial algorithm when the pieces left by the two-edge cuts have logarithmically many cells. Both results start on the original signed clauses, with the same faithful source promise. They allow an unbounded number of pieces, cuts and nonidentity transports.

[Public solver](../experiments/choosing_signed_squares_on_both_sides_of_a_two_edge_cut.py) · [Terminal and rank checks](../experiments/reading_either_end_of_a_cut_ternary_square_network.py) · [Signed trials](../experiments/lifting_a_signed_reading_over_a_cactus_of_square_pieces.py) · [Boundary of the line search](../experiments/a_prescribed_colour_requiring_many_changes_of_square_line.py) · [Lean checks](../lean/TernaryTerminalPermission.lean)

## The signed rank left at a cut

Use the publicly [recovered partition](when-two-square-partitions-give-different-ternary-choices.md) into squares with a three-cycle around each. The arguments work for any fixed valid partition. Count repeated edges separately. Write $H$ for its connected contraction with $n$ cells, each with two incoming and two outgoing arcs. A loop has one end of each kind. In the normalized ternary frames the incoming colours are $`x,y`$, the outgoing colours are $`z,t`$, and the local rule is
```math
 z+t=x+y+1,\qquad y=x+1\quad\text{or}\quad z=t+1.
```
Each solution of this rule lifts uniquely. Each arc carries an affine permutation between readings. Its multiplier is a sign. Call a connected signed graph balanced if nonzero vertex multipliers can be propagated consistently across all its edges. Write $`\epsilon`$ for the balance indicator of $H$.

The homogeneous conservation kernel has dimension $`n+\epsilon`$. To choose one independent restriction per cell by the [transversal argument](one-ternary-equation-per-square-in-a-signed-cover.md#why-independent-choices-exist), impose both homogeneous alternatives on a subset $S$. We need residual dimension at most $`n+\epsilon-|S|`$. The full and empty sets have the same direct proof as before. Suppose both $S$ and its complement $U$ are nonempty.

Contract each connected component on either side. The crossing graph $B$ is connected, bipartite and Eulerian, with $b$ edges. At an $S$ cell the four increments coincide. Each balanced component there contributes one parameter, each unbalanced component zero. On $U$ the internal arc matrix has one row dependency per balanced component, given by its propagating multiplier. Let $`c_S,c_U`$ count the respective balanced components, and put $`u=|U|`$. There are $`2u-b/2`$ internal arcs of $U$. The residual dimension is
```math
 2u-b/2-u+c_U+c_S-\mathrm{rank}\,C ,
```
where $C$ maps the surviving parameters on $S$ to those row dependencies on $U$. Indeed the parameters must annihilate exactly these obstructions. Once they do, the internal freedom is the nullity on $U$.

For an edge joining two balanced components its matrix entry contribution is the product of its sign and the internal propagating multipliers at both ends, times a direction sign. Use plus for an arc out of $U$, minus for an arc into $U$. This follows by writing outgoing minus incoming at each cell, and using that a sign is its own inverse. Parallel contributions add. To estimate this matrix include all components for a moment.

**Signed matrix bound.** On a connected directed Eulerian bipartite multigraph with $v$ vertices and $b$ edges give each edge a sign. Use the preceding signed biadjacency matrix $M$ with one shore indexing rows. If $e$ indicates balance of the edge signs before multiplying by the direction signs, then
```math
 \mathrm{rank}\,M\ \ge\ v-b/2-e.
```
For a singleton this is immediate. Minimum degree at least four suffices by counting. At a degree-two vertex we may interchange the shores and negate the transpose. Thus suppose the vertex indexes a row. There is one incoming and one outgoing edge.

* With distinct neighbours, use the row as a pivot. The kernel equation equates the two neighbour coordinates up to the product of the signs. Substitute and merge the two columns, changing signs at one of them accordingly. This removes two vertices and two edges and reduces rank by one. Connectivity and equal in- and out-degrees persist. Balance is equivalent in both graphs because the removed two-edge path imposes exactly the chosen ratio for propagation.
* With the same neighbour, delete the degree-two vertex and both edges. Equal signs cancel, leaving rank and balance unchanged. Opposite signs give an unbalanced circuit and a row with one nonzero entry. If the remainder is still unbalanced the inductive bound already suffices. Otherwise the balanced remainder has a right kernel vector nonzero at every column. Propagate the signs, then use equal in- and out-degrees to see cancellation in every row. The deleted row is independent of the remainder, gaining the required one rank.

If all components on both shores were balanced, the effective signs on $B$ have balance indicator $`\epsilon`$ by lifting internal multipliers. Otherwise choose signs at edges incident to omitted vertices so that the extended graph is unbalanced. This is possible because each crossing edge lies on a circuit. Dropping the added rows and columns loses at most their count in rank. In either case
```math
 \mathrm{rank}\,C\ \ge\ c_S+c_U-b/2-\epsilon .
```
This gives exactly the residual bound. The old polynomial matroid intersection and linear solve therefore give a cover on every consistent unpinned instance. Balance still allows translation to any one prescribed colour, and a linear forced choice still suffices. The Lean declaration `project` checks the last dimension calculation. The matrix bound is by hand.

## Opening one link

Separate the endpoints of one indexed macro arc and prescribe a value at just one of them. **One orientation of the equations suffices for every value there.** For either choice of prescribed end, the chosen linear system has a unique solution for each value. The opposite reading is consequently affine. Together the two computed maps contain either a full permutation or all of
```math
 \{(a,y):y\in\mathbb F_3\}\cup\{(x,b):x\in\mathbb F_3\}
```
for some $`a,b`$. Both maps may be constant. The Lean declarations `reverse` and `compress` check this alternative. This statement concerns the opened piece. It does not license fixing both ends independently.

Here is the proof of full rank. Splitting one arc and fixing one end leaves $`2n`$ unknown readings, namely the internal arcs and the free end. The $n$ conservation rows are independent since the opened graph stays connected and the free column has a single nonzero entry. It suffices by the same transversal argument to leave dimension at most $`n-|S|`$ after imposing both homogeneous lines on $S$.

First suppose the closed graph is four-edge-connected, or has one vertex. At all cells together the fixed increment zero propagates throughout. On a proper nonempty subset use the earlier estimate with the **closed** component counts on both shores and the closed boundary size. At most one extra degree needs accounting.

* If the arc was internal to $S$, splitting it increases the component count by at most one, and fixing one end removes the parameter in its component.
* If it was internal to $U$, the free-end column replaces the deleted arc. The number of components increases by at most one and the component with this column has independent rows.
* If the fixed end is on $S$ and the free end on $U$, the extra column is paid for by the lost parameter on $S$. In the other direction the fixed end introduces no column and the free reading on $S$ is already determined by its component.

Thus the earlier estimate using at least four boundary arcs per closed component still gives $`n-|S|`$.

For general $H$, induct on the number of vertices. A two-edge cut has one arc in each direction. Close each side by one new arc connecting its exposed ends. If the distinguished link lies in the cut, the two smaller open problems are in series. Start at the specified end and transmit the computed value along the other crossing arc. The two orientations together determine the unique solution.

Otherwise keep the distinguished opening on its own side. Apply induction in both directions to the other piece opened at its new arc. Include the two crossing transports in its maps. A permutation replaces that piece by an ordinary virtual arc. If both maps are constant, replace the virtual arc by two separate variables and one extra choice of lines, fixing either terminal to its supplied constant. The enlarged conservation kernel on the retained side gains one dimension, since splitting that virtual link adds a variable and the original conservation rows were independent. For any set of old choices the dimension after imposing both lines at each can grow by at most one, because restoring a virtual arc with any nonzero slope adds just one equation. When the new choice is included, imposing both its homogeneous lines sets both terminals to zero, a subspace satisfying that same virtual link. The inductive ranks for the ordinary virtual link thus give the required rank inequalities in both cases. After selection, expand the removed piece using the orientation giving the chosen constant from its other terminal. Its internal solution is unique once that other value is given. This proves existence. The [open reader](../experiments/reading_either_end_of_a_cut_ternary_square_network.py) computes the basis directly on the unsplit system of cells with only the designated arc open, without recursing on virtual choices.

## A terminal permission across arbitrarily many cuts

To preserve the whole relation when a terminal is requested, use the [cactus representation in Certifying 3-Edge-Connectivity, Lemma 11](https://algo.uni-rostock.de/storages/uni-rostock/Alle_IEF/Inf_ALGO/Publications/Mehlhorn2017.pdf#page=16). Contract the classes of vertices inseparable by two edges. Discard loops only in this quotient. If no two-edge cut exists there is one class. Otherwise each crossing arc belongs to exactly one simple cycle, allowing a pair of parallel edges. Cycles are directed consistently because the contraction is Eulerian. One can peel a leaf cycle, whose directions agree through every nonattachment vertex, and repeat. The incidence graph of classes and cycles is a tree.

The implementation computes these classes using the [fundamental cycle signatures](a-named-word-across-a-small-two-edge-cut-of-the-balanced-print.md). Every arc of the connected Eulerian graph lies on a cycle, so the signatures are nonzero. The signatures of two distinct arcs are equal precisely when the two indexed arcs form a cut, by orthogonality to the cycle space. Thus repeated signatures list the edges of each cactus cycle. Deleting each repeated group and recording the resulting component names distinguishes exactly the vertex classes. Indeed a cut pair separates across some group deletion. Conversely two components around one deleted group are separated by two of its arcs. Parallel occurrences retain separate indices.

Grant the [cycle-free factor graph calculation of Kschischang, Frey and Loeliger](https://cba.mit.edu/events/03.11.ASE/docs/Loeliger.pdf#page=2), as well as the local [chain comparison](testing-three-prescribed-edge-colours-on-a-single-bipartite-factorization.md) and the [indexed matching boundary](keeping-the-same-matching-edge-on-both-sides-of-every-tight-cut.md). The remaining issue is to compute messages from the actual ternary cells. Use at most nine keys per tree incidence. A key specifies the **left readings of both arcs** touching the class on this cycle, incoming first. The incoming terminal includes its prescribed affine transport in the local equations. Compose relations through a cycle, identifying the same arc at consecutive pieces. For each surviving key keep a concrete extension. This takes linear work in the number of pieces up to the copying of witnesses.

At a class of $s$ cells with $d$ child cycles, try each combination of their keys. A literal fixes the corresponding outgoing arc at its tail cell. If it specifies an internal edge instead, list the at most 15 compatible local states and require their terminal readings. Select one of the two equations at each cell, solve linearly with all fixed readings and record each feasible parent key. The reverse implication follows by restricting any actual word to its keys and its local alternatives. Induction up the tree therefore gives exact answers at cost
```math
 \sum_{\text{classes}} 2^s 9^{d+1}\,\mathrm{poly}(N)
```
where $N$ is the printed input length. The number of child cycles is at most $`2s`$ by counting incident arcs. The solver first attempts the previous independent construction. On a miss it applies the table calculation with a threshold of $`\lfloor\log_2(15q)\rfloor`$ for $q$ original edge names. Here $`15q`$ is the unpinned clause count. Above this cell threshold it tries both uniform line choices with up to two exceptions. Above this child threshold it declines. An incomplete table can give a verified word but never a negative decision in this implementation. Increasing the threshold by any fixed factor still gives polynomial time. The bound on class size refers to the actual recovered chart. All positive answers are deterministic, including the verified words on the two larger pieces below.

### A missing pair that changes the decision

The [finite comparison](../experiments/reading_either_end_of_a_cut_ternary_square_network.py) uses the five-cell tournament with arcs of offsets one and two. Take `missing()` from the signed replay, the thirteenth chart at seed three. Open arc zero, recording its tail and head readings in their original vertex frames. Among the 32 orientations, two are inconsistent, two give one terminal pair apiece and 28 give three pairs apiece. Their union is every pair **except** $`(1,0)`$. The open table of the preceding width-three reflected grid at its reflected arc is equality. Each direction has all three colours available even on the five-cell piece. At the other two openings 0 and 6 of that grid the full nine pairs occur, including 95 and 32 respective orientations which individually have all nine.

Join the five-cell piece to any positive number of equality pieces in a ring by using the left reading unchanged until the final return, where the reading decreases by one. Then a reading $x$ at arc zero requires exactly $`(x,x-1)`$ in the first table. It extends for zero and two and fails for one. The Lean declaration `miss` checks this last test. The separate projections allow all three, and the affine conservation test cannot exclude the middle value because both others occur. The same construction works on a branching tree. Attach a width-three grid with all external maps identity by exchanging an ordinary arc with an ordinary arc of the new grid. The opened grid realizes equality by conservation and translation. Inductively each such exchange preserves every old answer.

Both 1,260-clause signs exclude literals $`-282`$ and 260 and verify each adjacent hit. The same decisions pass on cycles through nine pieces and trees through seven equality pieces. These indexed permissions are also the input of the r1689 proof comparison. No proof degree claim is needed for the gluing.

### A positive branch beyond the previous construction

On the earlier width-four grid, triple 1, both literals $`-418`$ and 258 now yield verified words. The solver tries pairs of exceptional cells directly on the recovered chart. It does not receive the two indices of the previously supplied lift. Exchanging arc 6 with arc 0 of a second copy keeps the request inside the first piece. Both resulting 2,880-clause requests 1105 and $`-931`$ pass. On the two width-three grids joined at arcs 0 and 6 the crossing requests $`-782`$ and 933 pass after the whole independent reader declines. Both signs also extend over a chain of five such grids.

## How many lines must change

In the [explicit eleven-cell case](../experiments/a_prescribed_colour_requiring_many_changes_of_square_line.py), centre the terminals by subtracting $`(0,1,0,2)`$ from $`(x,y,z,t)`$. Now the ternary relation reads
```math
 X+Y=Z+T,\qquad X=Y\quad\text{or}\quad Z=T.
```
The first 22 edges of `hard(1)` connect outgoing ports to incoming ports with only signs in these centred coordinates. Thus the zero vector is a common solution. The contraction has no two-edge cut and unbalanced signs. Every independent choice has a unique solution, necessarily the common one. On edge 13 this gives the raw colour two.

For either of the other readings, solving the 134 systems with at most two exceptions to either uniform line shows none feasible. The output line at cells 0, 2, 5 and the input line elsewhere give a solution for each reading. Hence every solution has at least three cells forced to the input line alone and three forced to the output line alone. Otherwise choose the uniform line wherever both hold.

Use the series replacement supplied by r1687. Replace each cell by $k$ consecutive cells with two links between each successive pair, adding $`(1,-1)`$ in centred coordinates. This preserves the sum and forbids equality on both sides of a seam. If the initial input is unequal, all outputs must be equal successively. Likewise if the final output is unequal, all inputs must be equal by backward propagation. Conversely any original state extends by using its selected line throughout, propagating forward for an equal output and backward for an equal input. Every solution of either exceptional request therefore requires at least $`3k`$ choices of **each** line.

The contraction still has no two-edge cut. A split series costs at least two crossing arcs. If no others cross, the remaining cells must all lie on one side, since deleting a vertex from the original four-regular four-edge-connected graph leaves a connected graph. Both ends of the split series would have to lie on that same side, requiring at least two split seams. Uniform series project any cut to the old graph. Thus the contraction is still four-edge-connected. A second partition cannot occur since [distinct partitions force a doubled ring](when-two-square-partitions-give-different-ternary-choices.md) and this graph has a single link between some neighbours.

Nor can any independent basis meet either exceptional request after expansion. A feasible line sequence in a series cannot go from output to input at a seam. At an input-to-output change the two intermediate readings can vary by opposite increments, preserving the selected lines on both cells. This contradicts uniqueness of an independent solution. A uniform sequence on each series reduces to an old selection, and every old solution for that selection extends. The common old solution therefore rules out a unique lift with the requested colour.

Both signs at lengths 990, 1,980 and 3,960 confirm this failure and check the positive lifts against the original clauses. The series themselves are visible and contractible. This rules out bounded line changes and independent bases on this partition, without a lower bound on other algorithms.

## Checks

The main comparison used 38 signed trials through 6,930 clauses. Both shortened 3,144,952 checks, the original probes, heavy refusal, odd parity and 2,048 host assignments passed. Independent comparisons on 480 directed fixtures included 404 with cuts and 960 one-ended solves. Both maps computed by the latter procedure were constant in 169 fixtures. This need not describe the full terminal support. On 1,260 direct pins including loops and repeated macro arcs, all 863 hits and 397 exclusions agreed with brute force.

```sh
python3 -B experiments/reading_either_end_of_a_cut_ternary_square_network.py
python3 -B experiments/lifting_a_signed_reading_over_a_cactus_of_square_pieces.py
python3 -B experiments/a_prescribed_colour_requiring_many_changes_of_square_line.py
lean --trust=0 -DwarningAsError=true lean/TernaryTerminalPermission.lean
```

The rank and open-link arguments are by hand with the auxiliary Lean checks identified above. A polynomial decision for every requested colour on arbitrary large pieces remains open. There is no class implication.
