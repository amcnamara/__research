# Which ternary response cuts compress the drawing

[Prescribed arc solver](../experiments/choosing_a_prescribed_ternary_arc_by_two_cut_images.py) · [Signed comparisons](../experiments/comparing_signed_macro_cuts_to_ternary_responses.py) · [Tour construction](../experiments/retaining_one_common_cell_across_a_signed_four_cut.py) · [Second construction](../experiments/turning_a_ternary_response_tree_into_a_physical_layout.py) · [Lean](../lean/TernaryResponseCuts.lean)

On a connected ternary square drawing let $w$ be the minimum over binary trees on the cells of the largest sum of the two off-diagonal response ranks. Let $c$ be the analogous minimum for the number of physical arcs crossing the cut. Then

```math
w\le c\le \max(4,8w).
```

Changing the basis of line choices preserves the value of every algebraic cut. A single physical cut can be arbitrarily large while its response rank is zero. The upper bound changes the tree. In particular, logarithmic response width gives an exact polynomial algorithm for an external request, with no asymptotic extension beyond logarithmic physical width.

## Comparison to earlier work

The nearest structural argument is [Barabash, Geelen, McCarty, McFarland and Wollan, Lemmas 69 and 70](https://arxiv.org/pdf/2611.06776#page=78). Grant the binary result, including Bouchet's formula there for a circle graph, the component count and the method of reducing small cuts. In their setting the matrix records the parity of the multiplicity between components, and the rank is over the binary field. Here it records a directed sum of signed labels between **balanced** components in characteristic three. Two parallel occurrences may cancel or reinforce. For the reduction we need a quotient of the local spaces on the actual signed drawing. An induced subgraph of a binary circle graph does not supply those spaces.

Take the [two affine planes](one-ternary-equation-per-square-in-a-signed-cover.md) and the [connected independence theorem](choosing-ternary-square-readings-across-two-edge-cuts.md). The chart has $n$ cells, two incoming and two outgoing arcs at each cell. Keep parallel occurrences distinct. In local coordinates each joining map is affine with slope $`a_e=\pm1`$. We study differences of readings, so only slopes enter the width. Each cell conserves the sum of the incoming readings relative to the outgoing ones up to a fixed shift. Its disjunction requires one of its two affine differences to vanish, one on the incoming pair or one on the outgoing pair. All 15 allowed boundary states have unique interior lifts.

Write $W$ for the vector space of homogeneous conserved readings. A component is balanced if the slope product along every undirected cycle is positive. Put $`\epsilon=1`$ in the balanced case for the entire drawing, zero otherwise. The incidence equations have a row dependence for each independent choice of local switching factors consistent along every wire. Propagation along a tree determines all factors from one, so their rank is $`n-\epsilon`$ and $`\dim W=n+\epsilon`$. Setting both differences to zero at every cell leaves just the $`\epsilon`$ common translation dimensions. Thus all the differences together have rank $n$ in $`W^*`$.

Let $`r(S)`$ be the joint rank of the two linear differences at the cells of $S$. Write $U$ for the complement. Our connectivity function is

```math
\lambda(S)=r(S)+r(U)-n .
```

Choose any independent transversal and use those differences as coordinates modulo common translations. The other differences have matrix $A$. By the [row pair calculation](reading-private-fibers-across-low-rank-cuts.md),

```math
\lambda(S)=\mathrm{rank} A[S,U]+\mathrm{rank} A[U,S].
```

Indeed the selected unit rows eliminate same-side coordinates. This proves invariance even when the new transversal interchanges many options. The two ranks agree by [signed orthogonality](which-independent-ternary-choices-survive-the-last-check.md) and block nullity. More explicitly, $`A^{-1}`$ is a diagonal rescaling of the transpose. The nullity of the block from $S$ to $U$ measures vectors supported on $S$ with image supported there, unchanged on reversing the map. The same sum of ranks is obtained by using columns in place of rows.

## Reading the rank on the graph

Let $b$ count the physical links between $S$ and $U$. Let $`s,u`$ count balanced components of the two induced sides, respectively. Pick compatible switching factors $`k_v`$ on each of these components. Build a matrix $H$ with rows on the $u$ components and columns on the $s$ components. A crossing link between two counted components contributes

```math
a_e k_i k_j
```

for a link from $`i\in S`$ to $`j\in U`$, and the negative for the reverse direction. Add contributions in the ternary field. Write $`h=\dim\mathrm{im} H`$. Then

```math
\lambda(S)= b-2(s+u)+2h+2\epsilon .
```

To see this, kill both differences on $S$. A balanced component there carries one common change transformed by its switching factors. An unbalanced component must carry zero. On $U$ there are $`2|U|-b/2`$ internal wires with incidence rank $`|U|-u`$. For solvability sum the prescribed inflows minus outflows against each balanced switching vector. For an arc leaving $U$, convert its prescribed value at the far end back by the inverse slope, equal to the same sign. These are exactly the $H$ equations on the $s$ constants. Thus the dimension after killing both differences on $S$ is

```math
s+|U|-b/2+u-h .
```

Exchange the two shores, using $`-H^\top`$, and subtract the dimensions as in the definition of $`\lambda`$. This proves the formula. It gives $`\lambda\le b`$ since $`h\le\min(s,u)`$, with both counts positive on a proper cut in a balanced graph.

## Turning the tree into a physical layout

First suppose all proper cuts cost at least four and a four-cut isolates a single vertex. For a cut with at least two vertices on each side put $`t=b-2(s+u)`$. Twice $t$ is the sum of the component degrees across the cut, charging four less for each balanced component. All terms are nonnegative. Components other than balanced degree-four ones together have degree at most $`6t`$. In fact a balanced component of degree $`d\ge 6`$ has $`d\le 3(d-4)`$, and an unbalanced one pays its whole degree.

The remaining components are single vertices. Two joined by parallel edges would produce a cut of cost at most four around those two, impossible here. Thus every remaining link gives a separate nonzero entry in the corresponding submatrix of $H$. Each row and column has support at most four. At most $h$ basis rows cover all nonzero columns, at most $`4h`$ of them, so at most $`16h`$ links remain. This gives

```math
b\le 6t+16h\le 8\lambda(S).
```

Singleton cuts cost at most four. Any supplied tree therefore works in this case.

**Suppression.** Take a directed Euler tour. Whenever a cell is discarded, pair its two incoming ports with outgoing ones by the two visits in this tour. Impose that the paired values agree, in homogeneous coordinates. By conservation this costs just the difference or the sum of the two local difference forms, according to the pairing. The factor two is invertible. Following each resulting path multiplies its link signs. With at least one retained cell, the tour breaks into paths between retained visits. Their values extend and restrict bijectively, including a path whose two ends coincide.

In the dual this is quotienting by a sum of spaces each contained in one discarded cell's span, then deleting those cells. For a cut of the original layout quotient first by such a subspace on one side. The rank of that side and the joint rank fall equally. The other rank cannot increase. Repeat, then delete, which can only shrink intersections of spans. Every cut of the tree restricted to retained leaves comes from an old cut. Consequently suppression never raises the width of the restricted tree.

**Two or four wires.** For a two-cut the tour passes through the opposite side in a single run. Retain each side separately and suppress the other, giving one virtual arc per side. Recursively get the two physical layouts. Attach the trees to each other at the leaf edges for chosen ends of the two virtual arcs, subdividing there. For an old cut the opposite side sits with the chosen endpoint, so the two physical links in place of a virtual arc have the same total crossing count as that arc. The new cuts separate a singleton or the two whole shores. For a one-cell shore simply attach its leaf. For two singleton shores use the single leaf edge.

When no two-cut remains, take any nonsingleton four-cut with at least two cells on both sides. Each shore is connected, since otherwise its components would need at least eight wires in total. The two incoming and two outgoing links split the omitted side into two runs of the tour. They share a vertex. Otherwise the two disjoint runs partition the side without a connecting internal edge, since every such edge lies in a run. Keep one shared vertex with the opposite shore. Its two visits are one in each run. Suppressing all other vertices of the omitted side now gives exactly a contraction to that single vertex in the physical drawing, with the four incident signs transported. In particular, no choice of a sign at a contracted site is assumed.

Do this in both directions. Glue the two layout trees at the temporary leaves representing the opposite sides, removing those leaves. The new joining cut has width four. Every inherited cut simply expands a temporary leaf to the whole other side and preserves its physical cost. By induction the result has physical width at most $`\max(4,8w)`$ if the supplied tree has response width $w$. Two-cut children partition the size, and four-cut children partition size minus two with each child strictly smaller. For example, the positive integer measure $`\max(1,2n-4)`$ decreases additively except on at most three vertices, which can be dealt with directly. All steps are polynomial. To test a small cut, enumerate the one or two outgoing links and take forward closure after deleting them. Seed the tails and, for two links with a common tail, try each second vertex inside the desired shore. The result stays inside that shore and has at most as many outgoing links. The second seed is essential on a doubled directed cycle.

**Direct alternative.** The second construction linked above also works without reducing four-cuts. After handling two-cuts, for each subtree build a separate partial layout for every induced connected component. Each such component has at most $`L=4+2w`$ exterior links by the formula for $t$, or none at the root. To combine child components from sets $`X,Y`$ within one parent component, set aside the links incident with components of $Y$ touching the exterior of that parent. There are at most $L$ such components, of total degree at most $`4L+2w`$ by the cut for $Y$. Remaining components of $Y$ in this parent are components of the complement of $X$. In the cut for $X$ at most $`6t+16h\le 8w`$ further links either touch an unbalanced or higher-degree component or are single links between degree-four balanced components. The same sparse matrix count applies to the single links, even with other entries present.

Thus keeping **all** bundles of multiplicity at least two between child components of degree four drops at most $`4L+10w`$ links in this parent. The retained simple support consists of paths, cycles and isolates. Traverse each consecutively and join the child layouts in that order. Any new prefix crosses at most two retained bundles, each of size at most four, and possibly all dropped and exterior links. The resulting bound is $`8+5L+10w=28+20w`$.

## What crosses for one requested colour

On an unbalanced chart, after an affine choice of origin the equations are

```math
y=Ax+b_0,\qquad x_i y_i=0,\qquad p x+d=0
```

where the last equation prescribes one exterior reading. Keep the linear sum of the columns contributed by each part,

```math
u_S=A[:,S]x_S-\sum_{i\in S}y_i e_i ,
```

and one more trit $`p_S x_S`$. There are five choices at a leaf, counting the intersection of both lines once. At every node discard a sum unless $`u_S+b_0`$ lies in the span of the remaining columns and unit vectors. The survivors are in an affine translate of the intersection of both spans, of dimension $`\lambda(S)`$. Their coordinates outside $S$ are precisely the outgoing response, and inside $S$ they record the required incoming response up to sign and shift.

Add child keys, multiplying counts and keeping one attaining assignment for each result. At the root use $`(-b_0,-d)`$. Equal keys have exactly the same possible exterior completions because each internal product has already been enforced. Solving for the basis readings and lifting each square gives a word on the original signed input. At most $`3^{w+1}`$ keys occur per node, and even testing every pair takes $`3^{2w+2}`$ times polynomial work. Counts have linear bit length and refer to exterior configurations, before any extra choices in the signed encoding. On a balanced chart check conservation first. A common translation then sets any exterior reading of a solution to the requested value. One solution is available by independent line selection.

For fixed width use [Jeong, Kim and Oum, Theorem 1.1](https://arxiv.org/pdf/1711.01381#page=2) on the two-generator spaces. For logarithmic width the [Oum–Seymour approximation in Korhonen and Oum, Theorem 5.3](https://arxiv.org/pdf/2601.04756#page=9) suffices. Our connectivity function is symmetric submodular by the dimension formula and has singleton bound two. Thus a proposed bound $k$ gives a width at most $`3k+2`$ or a correct rejection of the bound in $`2^{3k+2}`$ times polynomial work. This presumes a square chart. The executable tries [public recovery](when-two-square-partitions-give-different-ternary-choices.md) followed by fast greedy joins and a width cap. A decline on this path makes no exclusion.

The extra trit matters even if both cross matrices vanish. On a directed doubled cycle send the two outputs $`(u_i,v_i)`$ to $`(u_i,-v_i+t_i)`$ at the next site in centred coordinates. Write $`x_i,y_i`$ for the incoming and outgoing differences, first minus second, and $`s_i`$ for their conserved pair sum. Then $`x_{i+1}=s_i-t_i`$ and $`s_{i+1}=y_i+t_i`$. On two cells with successive shifts zero and one this gives

```math
y_0=x_0+1,\qquad y_1=x_1-1,\qquad u_0=(x_0+x_1+1)/2 .
```

The two response images are constant. The four solutions give counts $`(1,1,2)`$ for the three values of $`u_0`$. Keeping an arbitrary representative of an image would lose a possible request. For even length the cut by parity has zero response width and all links crossing. Ordering each parity class consecutively along the cycle and joining the two paths gives rank width two on that tree, since the response is a shift by two up to constants. In cyclic order the physical width is four.

## Checks and limits

Both recovered signs on [the 2,430 clauses](why-zeroing-an-alternating-circuit-can-separate-two-arcs.md) have response width eight and physical width ten on the greedy trees. Peak key counts are 6,353 and 5,077. On the same two centred inputs the three reading counts are 448,579, 92,474 and 92,474. Verified requests $`629,-1366`$ each use one of the smaller classes. The circuit solver and three basis changes already find words here. Both 1,530 signs also verify.

At 3,960 clauses on [the repeated eleven cells](choosing-ternary-square-readings-across-two-edge-cuts.md) the selected trees have both widths four. Each noncentral reading has 5,104 configurations while the central one has 1,977,450,175. Three changes fail, as expected from the series construction. The earlier series compression remains available. Both 1,980 signs also give hits. At 900 clauses direct enumeration confirms 107, 10 and 10, and at 720 it confirms 47, zero and zero. The latter two signed exclusions survive the two-image calculation even though the search with three changes declines. Both 1,260 negative and 1,440 positive controls agree as well.

Direct homogeneous elimination on 20,440 cuts, including balanced, loop and parallel cases, agrees with the signed matrix formula. The solver comparisons also exchange all basis choices for the complementary ones. The tour conversion ran on 448 random layouts with 495 two-cut and 1,110 four-cut splits, plus the doubled cycles. The alternative conversion reduced physical width 256 to four on 128 cells. Lean 4.19 at trust zero checks the pairing identity, quotient arithmetic, width inequalities and the two-cell pin with standard axioms. The graph and rank arguments above are mathematical. Clean replays include 16 signed inputs, original probes, parity, the 2,048-assignment host, two shortened 3,144,952 runs and the heavy refusal. These comparisons leave the cost of an unbounded-width request open.
