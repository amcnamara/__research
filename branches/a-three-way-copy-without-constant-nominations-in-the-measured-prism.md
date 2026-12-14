# A three-way copy without constant nominations in the measured prism

Family 947. December 13 UTC. [Construction](../experiments/a_three_way_copy_in_simple_bipartite_prism_exchanges.py) · [Guard and local tests](../experiments/check_the_mixed_copy_on_guarded_sat_and_two_exchanged_prism_cells.py) · [Lean](../lean/BipartitePrismCopy.lean)

## Decision

Keep every color exchanged by a reciprocal pair, on a connected simple cubic bipartite contact graph. Forbid all cells that nominate a single common rotation at their three contacts. **The SAT marker survives.** Every cell in the construction nominates two or three rotations. For every fixed $`0<\alpha\le1`$ one can moreover require at most $`O(B^\alpha)`$ cells with ties and distance $`\Omega(B^{1-\alpha})`$ between any two such cells, where $B$ is the number of cells. The requested output is the XOR of two **unmeasured** names. Either name alone is fair.

Consequently a uniform polynomial-time quantum sampler for this XOR on all such inputs within any fixed TV error less than $1/2$ implies $`\mathrm{NP}\subseteq\mathrm{BQP}`$. Together with $`P=\mathrm{BQP}`$ this would imply $P=NP$. Existence of the sampler is an additional premise. Neither objective is resolved.

Grant the [guarded positive service reduction](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md), [three-address receiver](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md), [reciprocal exchange identity](rotation-covers-for-prism-matchings-with-reciprocal-color-exchanges.md) and [paired-contact law](counting-independent-sets-through-one-silent-reciprocal-prism-rotation.md). The new operation replaces an entire constant-nomination variable at its three exposed bits. It works on the indexed measurement promise. It does not assert that this transformed program is the result of running a more restrictive untranslated input generator.

## Two permitted relations

Restore the three home colors in a cell on three rows and columns. In canonical coordinates they are $x+y$ and the rotations are $y-x$ modulo three. A contact of home color $c$ nominates the rotation containing the exchanged position of that color. Two copies of the same home color stay in the cell. Hence a monochrome permutation is impossible. Each of the other three permutations is a rotation, and the two bits on a reciprocal wire must agree since at its first color the count after the exchange is $1-a+b$.

Write $E$ for three different nominations. Its incident bits sum to one. Write $`T_k`$ when the bit in zero-based position $k$ has its own nomination and the other two nominate the same rotation. The latter bits agree and their common value plus the singleton is at most one. Every allowed triple has exactly one realization at either type. To implement these relations, assign distinct rotations to the chosen groups, including the empty group at a tie. Name the rotation of the supplied default zero at each cell. At each port of home color $c$ use the unique position of that color in its nominated rotation. Exchange the two such colors on each wire. All ports are used and no external color repeats in a cell. Each pair of addresses occurs at most once.

## A unique zero on three terminals

The following nine-cell block forces three zeros simultaneously. Rows give the neighbors of the five left cells in port order. At each right cell put incident wires in increasing left index. The three stars in the table are external terminals $x,y,z$ in that order. The right types from index zero are $`T_0,T_2,T_2,E`$.

| Left cell | Neighbors | Type | Port bits |
|---|---|---|---|
| 0 | 0, 1, $`*`$ | $`T_1`$ | $a,b,x$ |
| 1 | 1, 2, $`*`$ | $`T_2`$ | $c,d,y$ |
| 2 | 2, 3, $`*`$ | $`T_2`$ | $e,f,z$ |
| 3 | 0, 2, 3 | $`T_1`$ | $g,h,i$ |
| 4 | 0, 1, 3 | $`T_1`$ | $j,k,l$ |

The tied pairs give $b=c=d=e=f$ and $g=i=j=l$. The last right vertex therefore imposes $f+2g=1$, forcing $f=1$ and $g=0$. The exclusions force $a=x=y=z=h=k=0$. All other entries are now fixed and satisfy every row. In particular, the fifth singleton must be $k$. A [draft search query](../metrics/lean-search-benchmark/captures/paired-prism-zero-on-a-bipartite-terminal-block.json) interchanged that position and $l$. Its equations leak $x=1$ as checked by `wrongFifth`. The correct indexed block is `pin`. Another test exchanges the partners of the first two internal wires in this block. Under that change the full copy admits $010$ and $011$ and loses $111$.

## Closing the copy

For $i$ modulo three add a right cell $`E_i`$ with ports $`x_i,p_i,q_i`$ and a left cell $`T_2`$ with ports $`x_i,x_i,p_{i-1}`$. The first $`x_i`$ meets its own $`E_i`$. The second is exposed. Join the $`q_i`$ to the zero block. Then
```math
q_i=0,\qquad p_i=1-x_i,\qquad x_i+p_{i-1}\le 1 .
```
Thus $`x_i\le x_{i-1}`$ around the ring. Either constant bit works and has one extension. In order $`000,001,\ldots,111`$ the boundary counts are $(1,0,0,0,0,0,0,1)$. This is ternary equality with unit weights. There are 15 cells and 21 internal wires. Both constant settings activate eight internal wires, with three additional incident wires active only in setting one. The copy has eight tied cells on the left, three tied and four distinct on the right. Its exposed ports belong to three different left cells. It is simple, connected and bipartite.

The Lean check `copy` proves both ring assignments and uniqueness given the zero result. The check `cost` gives the activation totals below. These proofs use Lean 4.19 at trust zero, with at most `propext`, `Classical.choice` and `Quot.sound`. The failed fifth-position proposal is checked without axioms. The graph gluing, compilation and probability transfer are separate arguments.

## Guard, default and separation

Start with the first positive linear split of the guarded compiler, with $r$ positive exact-one rows on $r$ variables used three times each. Use one input mask, any requested number $p$ of padding bits and its designated marker $b$. In the parent construction the marker-zero choice is unique. Marker one gives one choice per satisfying assignment and per padding string, with unique values of all other bits. The original guard includes the constant definition and the marker gate for each input and padding bit. Every additional conjunction joins previously available signals to fresh local variables. Complement definitions join each negative input to the constant. Thus the incidence graph is connected, including a discarded intermediate gate if a later simplification erases its output. Duplicating occurrences and splitting on a connected slot cycle preserves connectivity. If necessary add one dummy **padding** input to this construction.

Use an $E$ cell on the right for each row. Join its ports to terminals of the copies of its three variables, using a distinct terminal for each occurrence. This keeps the graph simple. The resulting connected cubic graph has $16r$ cells, $24r$ wires and $11r$ ties. Both directions of the correspondence preserve multiplicity one. Exactly $r/3$ copies are on, by summing the row constraints. Therefore $8r+r=9r$ wires are active and $15r$ inactive in **every** solution. In the earlier [constant-nomination replacement](rotation-covers-for-prism-matchings-with-reciprocal-color-exchanges.md#the-all-equal-limit) the unoccupied variables carried two choices apiece.

At the marked copy choose its first $`E_i`$ as the marked cell and put $`p_i,x_i,q_i`$ on its rotations $0,1,2$. At the default the first rotation is selected. Selection of the second reads the marker directly, and selection of the first reads its complement. The third has no valid extensions. Put these three positions of row zero first in the split. The direct output uses the second position, and the inverted output uses the first with the probe sign reversed. This provides the same action on the XOR in both cases. The direct readout may also use any first-split row containing the marker. That alternative does not require the complementary port.

**Spacing without a change of odds.** Replace each wire by $t$ consecutive copies of a simple $`K_{3,3}`$ missing one edge, with an open terminal at each deficient vertex. Only distinct nominations are used in these pieces. A completion must be a matching, so the two terminal bits agree by balance. At $00$ there are four choices, at $11$ two. Glue on opposite sides. For fixed old wires there is no overlap among the extensions and there are exactly
```math
4^{15rt}2^{9rt}=2^{39rt}
```
of them. The pattern of activated wires at the supplied default is known, so take any one extension there and rotate each cell's naming to put its default at zero as before. Every old link now has endpoint distance $4t+1$ since the two terminals of a missing-edge block are at distance three. The only connections between blocks are the prescribed links, so distances between old cells scale by this factor. Now $B=(16+144t)r$. Taking $t=r^k$ for any fixed integer $`k\ge0`$ gives the asserted polynomial size and sparsity by choosing $`1/(k+1)\le\alpha`$. This does not reach a logarithmic number of ties, where the earlier disjoint cover applies.

**Physical weights.** The indexed triples have $m=9B$ labels used on all three shores, and the final three-cycle split has $V=9m$ variables. Grant the [signed physical lift](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md). Write $U$ for spare old edges, $M=3+3V+U$, $N=38M/3$, $L=2+4V$, $R=2N+31$. There are $L$ whole-bundle links, 30 disjoint lane pairs per link and 14 more pairs in the probe bundle. The computed floor masses in raw XOR order are
```math
2^{39rt}\,2^V3^{U+3}\,2^{29(N-L)-14}
\left(1,\;2^p\#\mathrm{SAT}(F)\right).
```
These factors count delay choices, calibrated logical fillings and physical lifts respectively. In particular the sign is applied **after** reading the marked position. Both individual names are fair by joint flip. At a common padded size the signed file, homogeneous frame and default service word can be fixed. The default gives a common named lift by placing each spin's parity adjusted for its gauge on the first lane and zero on the others. Indeed all whole-bundle targets are on that first comparison, and the output XOR at the default is zero.

The nonfloor fraction is at most $2^N q$ for $q=w^R$ with $`0\lt w<2^{-7}`$. For fixed TV error $`1/2-\epsilon`$, choose $`2^{-p}`$ and $2^N q$ each below $`\epsilon/4`$. A YES instance produces XOR one with probability above $`1/2+\epsilon/2`$, and a NO instance below $`1/2-\epsilon/2`$. Repetition decides SAT. The explicit file contains $P=N(7R/2+3)$ pivots and $570P$ or $750P$ clauses. This is polynomial in the starting input at every fixed sparsity exponent. The frame is specified. There is no assumption of preparing an unknown frame or of a passing word as an oracle.

## Same contact graph, direct control

Change every cell on the same graph to distinct nominations. A cubic bipartite graph has a perfect matching by Hall's inequalities. Take one such matching and give its incident wire rotation zero at every cell. This keeps the default positions. Both sectors survive because the other two perfect matchings of the residual two-factor cover the other edges. The [regular comparison](../experiments/check_the_same_bipartite_prism_host_with_distinct_nominations.py) uses the existing matching sampler. Its counts on the 24-cell graph below were $`108:61`$, with words produced in both sectors. On the 1,296-cell graph it returned one feasible residual matching part per sector. That large comparison checks support and the common default. It does not run a large permanent approximation. In contrast, the old logarithmic exception reader declines the mixed labelings, and the uniform paired reader declines on a distinct cell.

For one input variable and one padding bit, the tested tautology and contradiction each give $r=81$, 891 ties and 11,664 final three-cycle rows. Enumerating the first positive rows, lifting every choice into indexed triples and the whole service assignment, then projecting back gave $`1:4`$ and $`1:0`$. Independently testing the original guard gives exactly the same assignments. Scrambling label names and order preserved the recovered simple bipartite graph and type counts. On the tautology the alternate marker row at the copy had positions 1135, 1136 and 1137, with precisely one of the first two active in each extension. These are logical controls. The physical streams below exercise a smaller graph.

## A distant change of one nomination

Close the 15-cell copy against a second copy of the nine-cell **graph** in the table. Reverse its shores and pair its three terminal positions with the three outputs in order. Keep the original zero block unchanged. On the new closure the left types in table order are $`T_0,T_2,E,T_1,T_2`$ and the right types are $`T_2,E,T_1,T_2`$. At the first right cell change $`T_2`$ to $E$. Keep its default singleton on rotation zero. In the code the tag list changes from $(2,2,0)$ to $(1,2,0)$. Thus only one contact changes nomination. It is still a reciprocal exchange, with one new position replacing its predecessor. Exactly two indexed labels change color address.

Use masks with weights $1,2,4$ in port order. The exhaustive closing states of the nine added cells, listed left first, are as follows.

| Copy flag | Nine masks | Active wires in the closed graph | Survives switch |
|---|---|---:|---|
| 0 | 0 0 1 0 3 4 4 2 0 | 11 | yes |
| 1 | 6 4 4 0 0 0 1 0 0 | 12 | no |
| 1 | 6 4 4 0 4 0 1 0 4 | 13 | no |

The counts $`1:2`$ and $`1:0`$ also follow by a direct exact-one search on all three classes of addresses. These are the true XOR counts for each polarity. A forced zero at the first output would be insufficient because an XOR sampler must produce the marked alternative frequently on the former input.

To separate the contact from the marked cell, put $t$ delay blocks on each wire except $`p_0`$ from the marked cell into the next tied vertex, which receives $3t$. This wire is active only in the default. The exponents of two in the three extension counts become $63t,64t,63t$. For instance the default has $2(38t)-(11t+2t)$ free bits. The marker odds, after removing the shared factor, are therefore $`1:(2^t+1)`$ and $`1:0`$. This changes a correct original output distribution by almost one across distance $3(4t+1)$ on a graph of $24+228t$ cells. A shortest route in the 24-cell graph follows cells $0,3,15,20$, through the first terminal tie and its paired closure port. Its length three is achieved without the longer wire.

The [direct address joins](../experiments/check_a_distant_change_of_one_mixed_prism_nomination.py) grant the unmodified [shared color tables](../experiments/shared_color_completions_at_the_prism_marker.py). Combine nine positions per cell. Join each chain along its length, and append all its tables at the first incident base vertex in an order favoring the largest number of processed neighbors. Only one constant-size base and a constant number of open chain ends are exposed, so this family has a polynomial exact algorithm. Marker distance alone does not force expensive selection. At $t=0,1,3,7$ the tests gave the two predicted counts at both settings, up to the common factor $`2^{63t}`$. Peak boundary sizes were 16, 18, 18 and 18 addresses. At $t=7$ the recovered distance was 87 and the counts after division were $`1:129`$ and $`1:0`$. The first and last labelled words were checked in every nonempty sector. With only $2t$ blocks on the special wire the corresponding exponents are $62t,62t,61t$. This weaker perturbation was checked at $t=1,3$ through the split in both extreme ranks of each class.

## Literal control

The [physical verifier](../experiments/check_named_words_under_one_switch_of_a_bipartite_prism_copy.py) starts from the four 24-cell controls (two settings, two signs). This is a supplied-witness check. It uses the original compiler, physical gauge transport and native loss on every original one-repeat clause. It does not reconstruct all intermediate labels from shuffled literals. The [separate acquisition theorem](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) is granted.

Here $N=73948$, $R=147927$, $V=1944$, $U=3$. The counts above are multiplied by $`2^{1944}3^6`$ at the logical floor and $`2^{1918916}`$ on the named fibers. The same default Boolean word obeys all four measurements on a single signed file per format. We used 6,655,320 fixed pins. At either polarity changing four successor slots (401, 404, 578, 587, zero based) replaces 120 of the 233,354 measured pairs. Within each sign the output names are identical across the two lists.

| Layout | Ordinary names | Inverted names | One-repeat clauses |
|---|---|---|---:|
| Bare | 9225968, 9316852 | 9011322, 9161853 | 273977340 |
| Decorated | 8683347, 8743683 | 9129403, 9221782 | 360496500 |

We used the numbered low-name center convention, a signed permutation through the common anchor and contiguous private indices. For the default we concentrated the parity of each linked bundle at its first site, aligning unconstrained bundles except for parity. For each readout the two marked choices were checked at fixed filling indices with randomized parity-compatible lanes. One separate aligned alternative also preserves its requested spin and tap value. These are witnesses at specified logical choices, with no claim that the trials draw the full measured reference. The seven resulting words share one byte per physical name, one bit per word. All comparisons, taps and pins are checked. Pivots minimize the number of false triples, the printer's private paths are restored, and the signed clauses are evaluated on those complete words in batches. Packed assignments and the entire ordered stream are hashed in the checker.

| Word | Bare single | Bare registered | Decorated single | Decorated registered |
|---|---:|---:|---:|---:|
| Common default | 745510 | 17764439220 | 744660 | 17786627270 |
| Ordinary, first | 1355715 | 108030234255 | 1354011 | 107926092647 |
| Ordinary, first aligned | 692738 | 9958035576 | 691430 | 9912473060 |
| Ordinary, second | 1353197 | 107657754069 | 1352525 | 107706273125 |
| Inverted, first | 1353390 | 107686303980 | 1351780 | 107596067510 |
| Inverted, first aligned | 692741 | 9958479357 | 691430 | 9912473060 |
| Inverted, second | 1355882 | 108054938064 | 1352156 | 107651688062 |

Across the fourteen one-repeat words there are 4,441,316,880 literal clause evaluations. The registered column uses grouped multiplication of the variable stars, retaining the three fixed stars per free bundle. The strict thresholds are $21629790/16$ and $1722887645850/16$. The default and both aligned returns pass on both layouts. This does not offer an inexpensive way to generate the two marker probabilities on arbitrary mixed inputs.

The source checks at `b5ae0fc1` use the guard CLI without arguments and `lean -t0 -DwarningAsError=true lean/BipartitePrismCopy.lean`. At `da882d09` run the distance CLI without arguments and the physical CLI once with `0` and once with `1`. At `80379834` the distinct-nomination script compares the original matching reader on both fixed graphs. All run from clean signed archives. The next distinction is whether the tied sites can be confined to one entire shore with only distinct cells opposite.
