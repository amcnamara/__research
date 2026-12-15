# Five actual terminal pairs and a transmitted zero bit

Use the [single-end and closed results](choosing-ternary-square-readings-across-two-edge-cuts.md) at `81c23254b` on a connected drawing of twisted squares. Open one directed link and keep each of its two readings in its own coordinates. Suppose the graph **after opening** is unbalanced. This means that propagating a nonzero sign multiplier along every remaining link is inconsistent. A prescribed first reading always extends. It may force exactly one opposite reading, even on arbitrarily large simple four-edge-connected contractions.

There is a stronger positive statement about the whole table. **Two nonparallel affine lines of actual pairs, with completions, can be computed in polynomial time.** This gives at least five pairs. The lower bound is sharp. Both a table missing all perfect matchings between readings and a table passing a binary indicator achieve it.

[Georgakopoulos, Theorem 3.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i3p45/pdf/#page=3) gives four colours for cubic distortion colouring. Here we have exactly three. In the language of signed flows, [group connectivity, Theorem 2](https://arxiv.org/pdf/2306.04151#page=25) requires a group of order at least six excluding seven, with separate imbalance and cut hypotheses. Conservation alone also omits a local alternative on this input. The [disk supports](boundary-color-relations-on-pinned-four-terminal-cubic-disks.md) use ordinary matching colours. The [signed literal and local degree comparison](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md) is a separate proof-system question.

## Two guaranteed lines

Write the two readings as $a$ and $b$. Use the independent choice with $a$ fixed in the receiving proof. Its coefficient matrix is independent of the prescribed value, so one transversal works for all three values and gives a line $`b=sa+t`$ with a solution at each point. If $`s=0`$, solve the other way to get a second, nonparallel line.

If $`s\ne0`$, close the link by the permutation $`b=sa+c`$. For any $c$ the closed drawing remains unbalanced because the old obstruction uses only internal links. Thus the conservation rows are independent and soluble for arbitrary constants. The unpinned theorem gives a choice of independent local equations completing the square system to full rank. Choose the transversal just once. Changing $c$ changes only constants, so the unique closed solutions depend affinely on $c$. The three exposed points form another line. Its value of $`b-sa`$ takes every value, hence this line is transverse to the first one. Opening each solution gives actual choices at the terminals. This argument only uses the normalized equations. No further SAT recognition hypothesis on the alternative closures is needed.

[Two transversal computations](../experiments/two_transverse_lines_after_an_unbalanced_opening.py) at `d1620901c` returned five distinct pairs on each of 443 internally unbalanced examples among 480 connected directed graphs, including repeated links and loops. The remaining 37 were balanced. A third reading at a given end cannot in general be inferred, and the five computed pairs need not be the entire table.

For the [old width-four miss](../experiments/testing_a_forced_neighbour_before_the_square_choice.py), open arc zero in the coordinates of `grid(4)`. Rows correspond to the tail and columns to the head. The full counts are

```math
\begin{pmatrix}
2535&820&820\\[0pt]
2517&821&821\\[0pt]
2663&1022&1022
\end{pmatrix}.
```

There are 4,378 covers when closed. The two selected lines here are $`a=0`$ and $`b=0`$. They omit the 821 lifts at $`(1,1)`$ needed for the compatible demands −418 and 258 in the 1,440-clause signs. The receiver recovers this case by extra line choices. [Independent row transfer](../experiments/checking_both_terminals_by_gauges_and_literal_row_transfer.py) uses the local states directly, carrying one horizontal trit along a row for each pair of vertical vectors. It sums the three possible initial trits with periodic closure and the reflected first link, multiplies the row matrices and identifies all common vertical coordinates except the opened one. The width-three trace gives 155 as before.

## A small obstruction in both directions

Two cells have two links each way. Use the original coordinates $`x,y,z,t`$ of [the local alternative](one-ternary-equation-per-square-in-a-signed-cover.md). Open $`z_0\to x_1`$. Set $`y_1=t_0`$, $`x_0=-z_1`$, $`y_0=1-t_1`$. The slope signs disagree on parallel links in the underlying undirected graph. The exact table at $`(z_0,x_1)`$ is

```math
\begin{pmatrix}
1&0&0\\[0pt]
1&0&0\\[0pt]
3&1&1
\end{pmatrix}.
```

It has full projections and no permutation of live pairs. Of the 162 internally unbalanced assignments of permutations to the three links, 36 have five positive entries, 108 have seven and 18 have nine. This is the smallest loopless example.

## Arbitrarily large simple graphs

Subtract $`(0,1,0,2)`$ from $`(x,y,z,t)`$ and call the new readings $`X,Y,Z,T`$. The rule over $`\mathbb F_3`$ becomes

```math
X+Y=Z+T,\qquad X=Y\ \text{or}\ Z=T.
```

Take $`n=3k\ge6`$ cells numbered cyclically from zero. Direct the outgoing readings $`u_j=Z_j`$ and $`v_j=T_j`$ respectively to the input $X$ one step ahead and the input $Y$ two steps ahead. Negate exactly the three readings which wrap round the last index. Open $`v_0`$, writing $a$ at the tail and $b$ at the head, now in these centred coordinates. The unit-step circuit is still present with negative product. The original contraction is simple and four-edge-connected. A cut meets the unit-step circuit at least twice. If it meets it exactly twice, its shore is an interval, which cannot be invariant under a shift by two. The two-step links contribute at least two more crossings.

**Exact relation.** A pair extends if and only if $`a=0\iff b=0`$. For each nonzero unequal pair there are exactly two covers.

To see this, unwrap the cells in order $`2,\ldots,n-1,0,1`$, negating all readings on the final two cells. The long links in this order are

```math
(w_0,\ldots,w_{n+1})=(b,v_1,\ldots,v_{n-1},-a,-v_1).
```

The sum of the three readings crossing a successive cut, one short and two long, is constant by conservation. Its initial and final values give

```math
D=u_1+b+v_1=-u_1-a-v_1,\qquad D=a-b.
```

Thus the short link entering cell $j$ of the unrolled indices $`2\le j\le n+1`$ is $`D-w_{j-2}-w_{j-1}`$ and its outgoing short link is $`D-w_{j-1}-w_j`$. Set $`r_i=w_i-w_{i-1}`$. The local alternative is exactly

```math
r_{j-1}=D\ \text{or}\ r_j=-D,\qquad
r_{n+1}=D-r_1.
```

Conversely a sequence with these differences and the displayed endpoints gives all short readings by the same formulas. The two copies of the cut short link agree after undoing the negation by $`2D=b-a`$. Each cell lifts uniquely.

When $`D\ne0`$, either $`r_1=D`$, forcing $`r_{n+1}=0`$ and then every preceding difference to equal $D$ by backward propagation, or $`r_1\ne D`$, forcing every subsequent difference to equal $`-D`$ and then $`r_1=-D`$. In either case the first $n$ differences sum to zero. We need $`-a=b`$. When this holds both sequences work and they are distinct.

When $`D=0`$, we have $`a=b`$. The first $n$ differences have no cyclically adjacent nonzero entries because $`r_{n+1}=-r_1`$. Their sum must be $`-a-b=a`$. A single entry equal to $a$ and all other entries zero works. For the exact count, let $`P_n(t)`$ sum $`t^{|I|}`$ over independent sets of the cycle. It is the trace of the $n$th power of the two-state transition matrix with rows $`(1,t),(1,0)`$, recording the previous occupancy. At $`t=2`$ the roots are 2 and −1. At $`t=-1`$ the roots are $`\exp(\pm i\pi/3)`$. The ternary characters of a free nonzero entry sum to 2 for the trivial character and −1 for the other two. Hence with $`h=(-1)^n`$ and $`B=(2^n-h)/3`$ the full table is

```math
\begin{pmatrix}
 B+2h & 0 & 0\\[0pt]
 0 & B & 2\\[0pt]
 0 & 2 & B
\end{pmatrix}.
```

Here $`P_n(-1)=2h`$ uses divisibility by three. The [Lean checks](../lean/TernaryDifferenceThroughAnOpenCirculant.lean) at `dc92e2afe` verify the local disjunction and, from the stated recurrence and endpoints, the zero equivalence for arbitrary length divisible by three. The indexing of the graph, sufficiency and counts are the arguments above. Lean 4.19 at trust zero reported `propext` and `Quot.sound`.

In the [actual print](../experiments/counting_the_zero_indicator_on_an_opened_ternary_arc.py) closing the opened edge by identity in the old colours imposes $`b=a+1`$ here. Only $`(a,b)=(1,2)`$ survives. The old left reading is zero. Both other readings pass separate projections and global affine conservation. Indeed the opened graph stays unbalanced, so the internal arc columns alone span all conservation rows. The two computed lines give the entire table in this case, subject to the proved upper bound.

## Public recovery and cost

[The reader](../experiments/both_readings_of_an_open_square_circulant.py) at `05b7a6eb3` uses [square propagation](when-two-square-partitions-give-different-ternary-choices.md) and requires a directed circulant with step lengths one and two. For at least five cells each vertex has just one out-neighbour with which it shares an out-neighbour. This recovers the successor. Check the full cycle and both steps before using the order. The reverse orientation has the same description in reverse order.

For arbitrary signed permutations on the links, open the requested external edge or any one if the request is internal. Begin at the head of this opening. Process the cells in successor order, trying their 15 states and checking any internal request there. Use the original left coordinates on each link, transporting right readings back by the actual permutation. The two exposed ends remain separate. Keep the values on exactly the crossing edges and exposed ends seen so far, adding counts at equal states and keeping a predecessor. The bound is six readings. A consecutive interval has at most two unit and four length-two crossing edges. Until the open tail is reached, the open head substitutes for a crossing edge. Once the tail is reached, at most one cell remains, so the two exposed ends add at most two to a boundary of at most four. The table uses at most $`3^6`$ states and linearly many steps on counts of linear bit length.

Each transition checks all occurrences that have just become internal. Inductively the trace counts every consistent prefix once since each terminal tuple of a twisted cell has one internal realization. Restore the original edge by taking the permitted diagonal entries and follow any positive predecessor to the old cover. Exhaustion of these entries proves exclusion. Failing to acquire the drawing is a separate outcome. This is also why the [eleven-cell input](../experiments/a_prescribed_colour_requiring_many_changes_of_square_line.py) is still outside this route on all three designated requests.

### The first simple complete contraction

With five cells use arcs $`j\to j+1`$ and $`j\to j+2`$ numbered $`2j,2j+1`$ modulo the cyclic vertex convention. The implementation exhausts normalized internally unbalanced choices at each of openings 0 and 1. Common affine changes of the four centred readings in each cell preserve the rule. Normalize all four tree links by propagation, making them identity. Of the five remaining links some sign is negative. A common translation kills the offset of the first negative link since 2 is invertible. Permuting either exposed alphabet does not change support sizes. This covers all assignments in $`(2^5-1)3^4=2511`$ trials per opening, without claiming the representatives are inequivalent.

| Open arc | Five pairs | Six | Seven | Eight | Nine |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 0 | 30 | 122 | 2,359 |
| 1 | 1 | 4 | 26 | 164 | 2,316 |

The five-pair case has no offsets and negates exactly arcs 6 through 9. Its table has first row $`(1,0,0)`$ and remaining rows $`(0,7,6),(0,6,7)`$. The gauge computation enumerates local states directly. The replay compares another 320 complete tables, both openings at five and six cells, against the public procedure.

### Scope of the checks

Run the following in a clean archive of `d1620901c` with Python 3.14 and NetworkX.

```sh
python3.14 -B experiments/checking_both_terminals_by_gauges_and_literal_row_transfer.py
python3.14 -B experiments/counting_the_zero_indicator_on_an_opened_ternary_arc.py
python3.14 -B experiments/two_transverse_lines_after_an_unbalanced_opening.py
cd lean
lean -t 0 TernaryDifferenceThroughAnOpenCirculant.lean
```

Direct counts agree at all multiples of three from 6 through 99. At 6, 9, 12, 30 and 99 the two signed mixtures each have three tested requests. All 30 decisions agree and every positive word satisfies every printed clause. At 1,080 clauses the prior cut procedure leaves literals −410, 316, 497 and 586 undecided. The exact table rejects them while the two compatible requests 615 and −169 lift. At 8,910 clauses the peak table has 123 states. Both shortened 3,144,952 trials, heavy refusal, original probes, parity and the 2,048 host assignments passed.

The [receiving proof](choosing-ternary-square-readings-across-two-edge-cuts.md) adopts the need for joint information and the independent series substitution. For that substitution pass the outputs of one centred cell to the inputs of the next with opposite shifts. Their sum is unchanged and both pairs cannot be equal. An unequal input thus forces equal outputs forward throughout the series. An unequal final output forces equal inputs backward. Any old admissible state extends by choosing the corresponding equality throughout. The rising line cost there concerns that particular repeated construction. The zero indicator above survives instead on a simple contraction without parallel arcs.

The two lines are a guaranteed subset in general. A complete table on arbitrary large pieces and the corresponding unrestricted one-pin solver remain open here.
