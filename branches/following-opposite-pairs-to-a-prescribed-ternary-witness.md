# Following opposite pairs to a prescribed ternary witness

A nonzero change at one named colour can propagate through arbitrarily many squares by a unique continuation. If at most $b$ of the visited squares have three or four active ends, we can find a witness in polynomial time for fixed $b$. The test is on a recovered partition with a simultaneous centre. It applies to internal as well as external requests. Exhausting the budget leaves the question open.

[Public search](../experiments/extending_a_prescribed_ternary_colour_along_opposite_pairs.py) · [Signed comparisons and orthogonal matrices](../experiments/checking_a_growing_opposite_pair_cycle_against_two_line_changes.py) · [Exhaustion and original clocks](../experiments/checking_literal_costs_of_a_prescribed_opposite_pair_cycle.py) · [Lean checks](../lean/CentredTernaryDifferences.lean)

## What can branch

Use the [public square partition](when-two-square-partitions-give-different-ternary-choices.md) and its local frames under the same signed source hypotheses. In each square both alternatives of the [ternary line rule](one-ternary-equation-per-square-in-a-signed-cover.md) are affine equations. Impose **both** and conservation, and find one common solution by elimination. We decline this chart if it fails. The common solution itself gives a full assignment. When there are several centres, measure the budget from the one found.

Subtracting this solution gives incoming deviations $`X,Y`$ and outgoing deviations $`Z,T`$ over $`\mathbb F_3`$ with

```math
 X+Y=Z+T,\qquad X=Y\quad\text{or}\quad Z=T .
```

Arc transport now multiplies by a known sign. An end is active when its deviation is nonzero. If $`X\ne0`$ and at most two ends are active, then $`Y=-X`$ and $`Z=T=0`$. By symmetry any active end forces its mate on the same side in this case. For a given nonzero $X$ the four other choices of $`(Y,Z,T)`$ are

```math
 (0,-X,-X),\qquad (X,0,-X),\qquad (X,-X,0),\qquad (X,X,X).
```

Call these three- or four-end cases junctions. The forced two-end step is a transition system with a unique mate. [Szeider's compatible path problem](https://doi.org/10.1016/S0166-218X(02)00251-2) asks for a path between specified vertices with permitted consecutive edges. Here we may need simultaneous branching, consistent signs at returns and one local tuple on all visits to a cell. Conservation alone on a signed flow would allow a single active input to continue directly to one output, forbidden here.

Start at the requested active end, unless the centre already works. For an internal request, try each of the fifteen boundary states giving the requested colour by the local square formula. Subtract the centre and select any nonzero end of that state to start, requiring the entire state at that square. Visit pending nonzero ends in a fixed order. On first entering a cell, try its forced mate and then the four junction choices within budget. Record all readings including zeros. Check agreement with every assigned neighbour, propagate the remaining active readings through their indexed arcs and check subsequent arrivals. This also checks both ends of a loop. Finish by setting all unvisited deviations to zero.

For completeness within budget, take any successful change and keep just the connected component of active arcs containing the request, using shared cells for connectivity. The prescribed square remains intact. Each deleted cell reverts to its centre, and the two sides of each arc still agree. The search can follow this component exactly. In particular at budget zero a single forced transition circuit must close consistently, without using the second pair of a cell as an additional two-end state. The four-end state would then need its own check.

With $n$ cells a branch can be encoded by its first-visit numbers of junctions and their four-way choices. For a fixed start there are at most

```math
 \sum_{j=0}^{\min(b,n)} {n\choose j}4^j
```

such codes, each describing polynomially many operations with forced moves between decisions. Repeating at increasing budgets finds the minimum up to the limit. The power of $n$ depends on $b$. The search tries the public vertex partitions and one admissible occurrence chart per partition. When parallel choices give further charts the guarantee concerns a chart tried. On success the local lifting formula and the public source decoder return the original signed word and check every clause and its requested bit.

## The two noncentral requests

The [eleven-square control](choosing-ternary-square-readings-across-two-edge-cuts.md) has 990 clauses. For both signings, `K[124]` is central. The two other choices `K[118]` and `K[121]` require precisely **two** junctions in the recovered chart. Each returned change uses ten arcs on nine cells. The two requests are $`-366,-559`$ in sign 37 and $`-572,-148`$ in sign 38. All six choices lift. Every independent line basis on the unbalanced contraction gives only the unique centre. Trying up to two changes from either uniform line choice failed on all four noncentral inputs. The visible serial enlargement from that control still reduces to eleven cells.

The separate successive cubic probe test by 9a1c also found words at the four requests, reporting six junctions in sign 37 and four in sign 38. Thus its success does not require minimizing this cost. The direct test here uses no proof closure.

## A growing piece where no change of two lines works

Here is a family on which budget zero succeeds, while all independent bases and both uniform modes with up to two changes miss. The underlying contraction is simple, four-edge-connected, has arbitrarily large grid minors and has no parallel series to undo. The bound of two is the actual [earlier test](../experiments/choosing_signed_squares_on_both_sides_of_a_two_edge_cut.py). We make no analogous lower bound for a larger constant on this reduced family.

At each index $i$ take three sheets and two cells $`A,B`$ per sheet. Write $R$ for the shift on readings by one sheet, so $`(Rf)_l=f_{l-1}`$ with sheet numbers modulo three. Give each cell the same centre $`(0,1,0,2)`$ in normalized coordinates, transmitted by suitable affine maps. Describe the signs after subtraction.

* The first and second inputs of $B$ come respectively from the first and second outputs of $A$ by permutation matrices $`U,V`$. Both commute with $R$. A row indicates the source of an input.
* The first and second inputs of $A$ come from the corresponding outputs of $B$ by $R$ and $`-R^2`$. Forgetting the signs, these secondary arcs form one six-cycle per index. Its three negative arcs certify imbalance.

In `grid(k)`, $`k\ge7`$, use a circular interval of $k$ indices. Take $`U=I`$, and let $V$ read the next index, advancing a sheet on wrap. The primary arcs between $A$ and $B$ form one Hamiltonian cycle, by alternation. Prescribe first output deviation one at index zero on sheet zero.

In `wide(r)`, $`r\ge3`$, use a linear interval numbered 0 through 18 and a disjoint grid of $`r^2`$ indices $`(x,y)`$ with coordinates modulo $r$. On the interval use the same identity and successor, with $V$ at position 18 reading grid point $`(1,0)`$. On the grid use

```math
 U(x,y)=(x+1,y),\qquad
 V(x,y)=(x+1+[y=r-1],y+1).
```

Replace the last $V$ reading at $`(r-1,r-1)`$ by interval index zero on the next sheet. All other grid steps keep the sheet. Here $`U^{-1}V`$ in the sense of taking the indicated $V$ source then following the inverse $U$ link runs through a row of grid points, then the next row. At the end it advances a sheet and traverses the interval before beginning the grid again. Thus the primary arcs again form one Hamiltonian cycle. Prescribe the same output at position 9.

Every proper nonempty cut meets that cycle at least twice. If it meets a secondary cycle it costs at least four edges. Otherwise it cuts whole indices and the number of crossing edges is a positive multiple of three and even. This proves the connectivity assertion. The primary links do not duplicate the secondary links, which always have different sheets at the same index. Contracting secondary cycles in the wide example gives the horizontal edges and the rising diagonals of the grid away from the row seam. Taking $`(p,q)\mapsto(p+q,q)`$ and omitting wraps gives an ordinary grid subgraph after contraction.

There is a unique centre because in a difference of two centres all four readings at each cell agree, and that common value propagates around a negative cycle. The same imbalance gives full row rank of conservation. Thus choosing one independent restriction per cell leaves no freedom. In contrast, assign deviations one and minus one to first and second primary arcs respectively and zero to the rest. This is the single forced opposite-pair cycle, with no junctions, and it gives the requested value.

### Why the line test misses

Write the incoming pair in each cell as $`a+d,a-d`$ and the outgoing pair as $`a+h,a-h`$. There is one common mean by conservation, and the condition on the differences is $`d_i h_i=0`$ in every cell. For prescribed $h$ on all cells there is a unique linear response $`d=Qh`$. To see it, set

```math
 W=R-R^2,\quad S=R+R^2,\quad M=U+V,\quad N=U-V.
```

Adding the two inputs and using $`2=-1`$ gives

```math
 a_A=-W a_B-S h_B,\qquad a_B=-M a_A-N h_A .
```

Since $`W^3=0`$ and $W$ commutes with $`M,N`$, the solution and differences are

```math
 \begin{aligned}
 a_A&=(I+WM+W^2M^2)(WN h_A-S h_B),\\[0pt]
 d_A&=R(a_B+h_B)-a_A,\\[0pt]
 d_B&=U(a_A+h_A)-a_B .
 \end{aligned}
```

Thus each row of $`a_A`$ uses at most two steps by $`U,V`$, and each row of $Q$ at most three. This does not require $`U,V`$ to commute with each other. The sums of squared input and output readings agree globally because all arcs act by signs. Expanding at each cell cancels the means, leaving $`d^\top d=h^\top h`$. Polarizing in odd characteristic proves $`Q^{-1}=Q^\top`$.

With only two changes from the incoming equalities we would have at most two nonzero coordinates of $d$. With two changes from outgoing equalities we would have at most two of $h$. In either case let $J$ be the actual support of the sparse vector. It is nonempty for the requested hit. The other vector vanishes on $J$. Hence $`Q[J,J]`$ or its transpose must be singular.

In the circular case a matrix entry can only use a forward displacement of zero through three. A mutual dependence between two positions must have zero displacement in both directions since $`k\ge7`$. In the wide case the requested first output $`a_A+h_A`$ at position 9 depends only on $h$ at positions 9 through 11. Expressed via $`h=Q^\top d`$ it uses only $d$ at positions 6 through 11, since at most three steps can reach the original range. In particular some member of $J$ lies in positions 6 through 11. A second member able to cancel that coordinate in either matrix must lie in positions 3 through 14. From these positions three steps still lie in the interval, and only a forward move by $V$ changes position. Thus mutual dependence still requires equal positions. These arguments use the row of the sparse member to exclude a distant second member once its diagonal is nonzero.

On one position the zero displacement block of $Q$ follows by setting $`U=I,V=0`$ in the polynomial expression above. In sheet order on $A$ then on $B$ it is

```math
 \begin{pmatrix}
 2&1&2&0&0&2\\[0pt]
 2&2&1&2&0&0\\[0pt]
 1&2&2&0&2&0\\[0pt]
 1&0&1&2&1&2\\[0pt]
 1&1&0&2&2&1\\[0pt]
 0&1&1&1&2&2
 \end{pmatrix}.
```

Its diagonal entries and all principal minors of order two are nonzero. For different positions at least one off-diagonal entry vanishes, and the diagonal product is nonzero. Both possibilities contradict singularity. Exchanging incoming and outgoing globally just exchanges the two tests. Local relabellings in the normalized frames preserve which half-pairs are equal after centring. Indeed a change in either half under relabelling is a signed permutation on individual coordinates. It sends the opposite nonzero pair with zero other side to another such pair by uniqueness, so the signs within the pair agree.

### No four-edge substitution is available

The two families actually have only trivial four-edge cuts. A split of cost four would have to split just one secondary cycle, spending two edges there and two on the primary cycle. Each side is then a contiguous segment of the primary cycle. The permutation advancing a sheet acts on that cycle as a rotation by a third or two thirds of its length. Indeed it is an order-three automorphism preserving that alternating cycle and moving all its vertices. Thus any segment containing a whole secondary cycle contains three equally spaced vertices. Two disjoint segments cannot both do so.

One side is therefore confined to the single split index. The primary cycle has no two consecutive steps internal to the same index because the $`U,V`$ readings there come from different indices. This side has at most two vertices. Two vertices would be joined by just one edge, giving boundary six by simplicity. Hence the side is a singleton. In particular the separate affine four-terminal substitution at `3e5cbded0` cannot start. Direct trials on 3,780 and 15,120 clauses gave declines in both signs.

## Checks and limits

* On the circular family with $`k=7,8,11`$, both signings gave one piece of 42, 48 and 66 cells. In all six cases the previous line test declined `K[4]` and the forced cycle gave an actual word. For grid sides 3, 5 and 9, `K[166]` took respectively 169, 265 and 601 stack visits in both signings. At 54,000 clauses the requested literals were $`-8588`$ and $`-8723`$. For all twelve readings the matrix check eliminated the public conservation equations anew and verified orthogonality and the relevant minors. It found 26 possible first coordinates across both sparse tests each time.
* On 392 one- and two-cell charts, all 13,968 requests including internal ones agreed with direct enumeration on feasibility and minimum junctions. This includes loops, repeated endpoints and disconnected charts in the local test. On both 990-clause and both 54,000-clause originals the recovered words score zero with their forced reading and lose one clause at a rival. The two smaller cases additionally passed the direct probes and both shortened checks at 3,144,952, alongside the heavy refusal, odd control and 2,048-site host check.
* On the centred reflected closure of the [simple circulant](five-actual-terminal-pairs-and-a-transmitted-zero-bit.md) at 6, 9 and 12 cells, both `K[10]` and `K[13]` decline at budget two in both signs. The earlier line test succeeds on all twelve. At six cells budget four works too. The [simultaneous pressure comparison](../experiments/forcing_both_lines_and_branching_on_one_ternary_arc.py) goes further. With the reflected joint first, `ring(3)`, `ring(4)` and `ring(5)` all declined `K[4]` even at budget five, yet hit `K[76]` at budget two under both signs. The separate [affine substitution](../experiments/reading_a_prescribed_arc_with_one_affine_four_terminal_piece.py) addresses that obstruction, and quadratic probes have also given words there.
* Lean 4.19 at trust zero checked the local continuation, the norm identity and the principal minors of the displayed constant block, using propositional extensionality. The transfer, graph arguments and search proof above are mathematical arguments outside Lean.

The new solver handles some arbitrarily wide pieces without full boundary tables. A remaining test is a prescribed bit whose minimum junction count grows **after** the affine substitutions and where local polynomial probes also fail to give a word. There is no general decision rule here for that case.
