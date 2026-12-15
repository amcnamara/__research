# One late colour on a satisfiable switch prefix

December 15, 2026. Family 947. Working proof for `propagating-a-single-request-through-an-arbitrary-four-terminal-ternary-network`.

## Decisions on the same signed source

Use the [recovered signed square charts](one-ternary-equation-per-square-in-a-signed-cover.md). We identify a class built from a five-cell wheel. Its effective graph has two inputs and two outputs at each vertex, with a common colour frame. A request specifies the colour of a link between wheels by one original rare literal. Even the names of the links and the common frame can be recovered from the clauses. The requested literals are additional conditions on the input word.

* Any list using **at most two colours** has a deterministic polynomial-time decision and witness algorithm. In particular the empty input and every single request on this class are easy.
* With a growing list, **one more request of the third colour** makes extension NP-complete. This holds when the zero requests form a perfect matching of a simple four-edge-connected effective graph, followed by a single 1 and a single 2. Every sublist obtained by omitting any one colour can come with a correct full word, including a word for the prefix before the last request. The two exceptional requests by themselves need no search.
* Counting **all** colours, let $p$ be the sum of the positive imbalances created by the prescribed links, separately at each vertex and colour. There is a reduction to Eulerian edge-disjoint paths with $p$ demands. Under [Cavallaro, Kawarabayashi and Kreutzer, February 21, 2024, preprint, Theorem 1.2](https://arxiv.org/pdf/2402.13716v1#page=4), this gives an algorithm of time $f(p)$ times a polynomial, including finding the word. The first two results do not use this preprint.

Here the colours are the values in the common frame, up to a global permutation. Their names can differ from the physical signs or the local colour labels printed at different edges. The NP-completeness concerns a supplied history. A procedure starting with no restrictions can avoid that history altogether.

[Reader](../experiments/switches_for_a_late_third_colour_in_the_signed_clauses.py) · [Signed transfer](../experiments/a_known_word_before_asking_for_a_third_switch_colour.py) · [Boundary tables](../experiments/which_four_ternary_terminals_can_pass_a_colour.py) · [Imbalance checks](../experiments/balancing_every_prescribed_colour_before_routing.py) · [Lean](../lean/FiveSquaresForASwitch.lean)

## Five possible positive four-terminal relations

Work over the field of three elements. Subtract the port offsets $(0,1,0,2)$ in the input, input, output, output order of a normalized square. The cell accepts exactly

```math
 x+y=z+t,\qquad x=y\ \text{or}\ z=t.                              \qquad (1)
```

Every common affine change of the four readings preserves it. Take any weakly connected directed assembly with two external inputs and two external outputs in total, all internal links transmitting the same value at both ends. Loops and parallel links are allowed. Summing gives (1)'s conservation law at the boundary. Common translations and nonzero scalings preserve admissibility. The possible nonconstant boundary tuples are therefore a union of projective lines in the two coordinates $a=x-y$, $b=z-t$, together with all choices of the common sum. Denote the axes by $H,V$, and the two diagonals by $+,-$. Each line gives six nonconstant tuples. The three constant tuples always work.

**Complementation.** Fix one equality choice in every cell, and let $L$ be the resulting linear space on the four terminals. Reversing every choice gives exactly its orthogonal complement for the bilinear form with diagonal $(1,1,-1,-1)$. Locally the two planes in (1) are orthogonal by conservation and both have dimension two. For the assembly, take the direct sum $U$ of the local planes on all ports, with the direct sum form. Write $B$ for the external coordinates, $J$ for the internal ones and $T\subseteq J$ for the space equating each internal link's two ends. It is its own orthogonal complement in $J$, since each link has opposite signs at its ends. Then

```math
 L=\mathrm{proj}_B(U\cap(B\oplus T)).
```

A terminal test $v$ vanishes on $L$ under the boundary form precisely when $(v,0)$ belongs to $`U^\perp+(0\oplus T)`$. Equivalently $`(v,w)\in U^\perp`$ for some $w\in T$. This proves equality even with internal degrees of freedom.

Each $L$ contains the constants, the radical of the form on the conservation space. On the difference coordinates the induced form is proportional to $\mathrm{diag}(1,-1)$. Hence complementation exchanges the two axes, fixes each diagonal and exchanges the zero and full quotient spaces. If either axis is present so is the other.

**Separation.** Any one input and any one output can be specified together. For instance prescribe $x,z$ and join the remaining output $t$ to the remaining input $y$ by $y=t+z-x$. This is a legal affine link of the [one-ended open problem](choosing-ternary-square-readings-across-two-edge-cuts.md#opening-one-link). Apply that result with just $x$ given, closing and splitting the distinguished opening in the formal description. The connectedness hypothesis holds because the original assembly is connected. Summing the equations forces the requested $z$. Interchange the outputs to prescribe $x,t$. Thus neither a singleton diagonal nor just the constants suffice.

The exact possibilities for the set of nonconstant lines are

```math
 \{H,V\},\quad\{H,V,+\},\quad\{H,V,-\},\quad
 \{H,V,+,-\},\quad\{+,-\}.                                     \qquad (2)
```

One can **construct a whole cell or a whole switch as a subrelation** in polynomial time without classifying a large assembly first. Ask for $x=0,z=1$ and separately $x=0,t=1$. For each successful orientation solve also with every choice reversed. Use linear algebra to obtain the feasible boundary lines of these four systems. If either axis appears, both appear. Otherwise both diagonals appear by the two different demands. Fixed lifts and their translates and multiples cover the promised subrelation. This procedure need not expose every extra allowed line.

## The five-cell switch

Number the sending slots by $0,\ldots,2n-1$ in pairs by cell. Number the external input sources $2n,2n+1$. Give the ordered sender IDs arriving at the $2n$ receiving slots followed by the two external output IDs. The first four sets in (2) are realized respectively by

* $(2,3,0,1)$
* $(5,3,1,4,0,2)$
* $(5,3,1,4,2,0)$
* $(4,5,1,0,3,2)$.

The fifth is realized by the wheel

```math
 (4,11,6,1,7,3,10,9,0,2,5,8).                                 \qquad (3)
```

It gives precisely $(z,t)=(x,y)$ or $(z,t)=(y,x)$. To check it label the ten outgoing slots in order $a,b,c,d,e,z,f,g,t,h$. Conservation gives

```math
 e=a+b-y,\quad f=c+d-b,\quad g=e+z-d,\quad h=a+c-t.
```

Substitute these in all five cells. Over the $`3^8`$ assignments to the other eight names, only equal unordered pairs survive. Conversely set $a=b=c=d=-x-y$ and use the displayed formulas for either permutation. [Lean](../lean/FiveSquaresForASwitch.lean) verifies necessity, both lifts, local orthogonality and the four projective alternatives by finite calculation.

The [small census](../experiments/which_four_ternary_terminals_can_pass_a_colour.py) also establishes minimality. For each $n$ list every multiset of $2n-2$ ordered pairs of vertices. Keep connected choices of internal indegrees and outdegrees at most two. Quotient by vertex permutations. Fill the four deficits by terminals. Local port orders are irrelevant by (1), and reversing an external pair only interchanges diagonals. The numbers of shapes at $n=1,2,3,4$ are $1,4,21,130$. Direct linear elimination for all orientations finds no switch. The program checks complementation for each orientation and both separation trials on each shape, then checks the five displayed tables against the local states.

## Recovering a network from signed clauses

Take a loopless, connected directed graph with two arcs entering and two leaving each vertex, and substitute (3). Replace each cell by the four inner edges of the [normalized square](one-ternary-equation-per-square-in-a-signed-cover.md), all transports identity except a shift by one on its first inner edge. From outgoing slot $i$ to incoming slot $j$, apply the translation by $(j\bmod 2)-2(i\bmod 2)$ on the original edge. Subtracting the offsets gives the required positive link.

Each edge of the resulting bipartite cubic graph gives three triples, one for each permitted left and right colour pair and the edge name. A cover chooses exactly one pair on every edge and uses the three colours exactly once at each endpoint. Use [the compact signed encoding](../experiments/rainbow_matchings_in_the_compact_sat_source.py), with arbitrary permutations and variable sign switches. For completeness, in the original frames each triple's three private rows allow the rare bit off with any majority bits or the rare bit on with both majority bits off. The three cyclic rows of a colour class then prohibit adjacent rare bits both on, hence any two in that class. The two shores' positive rare rows require at least as many selected triples as there are classes. So each class has one, and each shore row has one. Conversely put both majority bits on at each unselected triple and off at selected ones, obtaining every required clause. The requested positive rare choice is one signed literal after the input switches.

For acquisition use [the three incidence lists](finding-one-cover-when-colour-choices-grow-exponentially.md#find-the-transport-from-the-clauses) and [the square partitions](when-two-square-partitions-give-different-ternary-choices.md). The cubic graph is simple and the square contraction is simple as an undirected graph. Its inter-cell edges form a matching on the original bipartite vertices. Any additional square using them would require two joining the same cells. Thus the intended squares are recovered. The rare-row graph is connected because every normalized inner square carries a transitive three-cycle in the colour lift and the base graph is connected.

Normalize each square, subtract the offsets and propagate a common affine frame along the links. To justify this also after port renaming, each new local reading is an affine bijection of its old reading at the corresponding port. This follows because all permutations on three letters are affine. Each of these four maps must agree on every constant old tuple. Indeed a tuple admitting both local lines is characterized intrinsically by being in the intersection of the two maximal linear planes through the origin, or equivalently by belonging to both maximal affine planes in the union. Any affine plane covered by these two lies in one since two proper affine lines cover at most six of its nine points. Thus constants map to constants, proving agreement. A reversal of both shores reverses every arc and preserves the choice between the two permutations. Connected propagation now recovers a common frame up to global permutation.

The wheel centers are exactly the vertices whose four neighbours induce a four-cycle. At a rim vertex its external neighbour has no further neighbour among the other three. The reader checks disjoint coverage and the exact switch table for every wheel. It accepts requests on the links between them. In the other direction a consistent colouring gives the five local lifts, the inner square lifts, the cover, and then a word checked on every physical clause and request. There are 30 cubic edges, 90 triples and 450 clauses per switch. This recognition and reconstruction uses polynomial time.

## A circulation for two colours

Given prescribed colours $a,b$, mark the arcs coloured $a$. They form a unit-capacity circulation with the prescribed $a$ arcs required and the prescribed $b$ arcs forbidden. This is necessary even for a completion that uses a third colour. Conversely colour the complement $b$. It also balances at every vertex, so the two incoming colours agree as a multiset with the outgoing ones. Every switch lifts. With just one colour a constant suffices. Contradictory prescriptions on the same arc are rejected first.

Use integral maximum flow on the unused arcs, adding a supersource to supply each prescribed excess of $a$ inflow, and a supersink for each deficit. Saturating all supplies is equivalent to the required circulation. The reader distinguishes parallel occurrences and uses Edmonds–Karp. Costs include reading the original input, even when the answer is negative.

## One more colour

Grant the theorem of Fortune, Hopcroft and Wyllie on the directed vertex-disjoint two-path problem, as stated in [Bang-Jensen and Gutin, Theorem 9.2.3](https://www.cs.rhul.ac.uk/books/dbook/main.pdf#page=496). The input specifies two pairs of distinct terminals $`s_i,t_i`$ with all four different. The question is whether disjoint directed paths join the designated pairs. This supplies our source of hardness. [Fiala, Theorem 3.4](https://kam.mff.cuni.cz/~fiala/papers/dis.pdf#page=50) concerns extension of ordinary proper edge colourings on bipartite graphs. Here there are prescribed transported colours, a structured wheel graph and explicit witnesses for all two-colour deletions.

Delete loops and repeated directed arcs. First test each reachability avoiding the other two terminals. If either fails substitute a fixed negative example with individual paths through a single common interior vertex. Add all arcs to the sources and from the sinks, suppressing repeats and loops. These cannot change the joint decision since a pair of disjoint simple paths uses none of them. Designate $`t_i\to s_i`$ as the two returns. Each vertex now has indegree and outdegree at least two, by the individual path tests at the terminals. The underlying graph remains connected after deleting any two vertices, as at least two universal terminals remain.

For each vertex use a binary merging tree from its incoming arcs, then one directed bottleneck arc, then a binary splitting tree to its outgoing arcs. An incoming port is one input slot of a merge vertex, and similarly for the output slots of the splitters. Use $`d^--1`$ merges and $`d^+-1`$ splits. The result so far is a simple undirected cubic graph when directions are forgotten. Its two types have equally many vertices $`m=|E|-|V|`$. Here $E,V$ refer to the augmented digraph. There are at least six of each type since even the four terminals have eight compulsory arcs among them, both paths need an exit from their respective source to a non-source, and each extra vertex supplies four more compulsory arcs.

Each merge lacks one outgoing arc and each splitter lacks one incoming arc. Add a perfect matching between these sets, directed from merges to splitters, avoiding all previous adjacencies. Each vertex forbids at most three partners. Minimum allowed degree at least $m/2$ gives Hall's condition, by considering subsets of size at most $m/2$ and observing that every larger subset meets every neighbourhood. Prescribe zero on this matching.

**Connectivity check.** The cubic graph before matching has no cut of size at most two. With no tree split, this follows from the vertex connectivity just proved. With one tree split, all untouched trees must be on the same shore, since the graph on the other original vertices remains two-connected and at most one more edge can cross. With two trees split, all untouched trees are still on the same shore by connectivity after deleting two vertices. On the opposite shore each nonempty tree fragment with $k$ vertices contributes at least $k+2$ edges leaving the fragment, by cubic degree and acyclicity. Between two fragments from different trees there are at most two edges, as the original ordered arcs were simple. Subtract twice that number from the sum. To get a cut of size at most two with two fragments, both would have to be singletons with two edges between them, impossible in the split graph. Three split trees would already require three cut edges. Adding the matching makes all cuts even, proving four-edge connectivity.

Prescribe 1 on the first return and 2 on the second. Each colour must circulate. Deleting its own return leaves a directed path for the corresponding pair, possibly with unused cycles. Neither path can use the other return or any matching arc. Both must traverse the bottleneck of every original vertex visited, including terminals. Thus they are vertex-disjoint on contraction. Conversely close two disjoint paths by their returns, colour the two cycles 1 and 2 and put zero everywhere else. This proves the equivalence.

With the matching and just one return prescribed, close the corresponding individual path and colour everything else zero. With just the two returns prescribed, close the first individual path and colour its complement 2. It avoids the other return by the initial reachability check. Lift these three full words before posing the joint decision. Thus even with all three witnesses supplied, deciding whether to allow the requested new choice is NP-hard. Membership in NP is immediate by checking a word. The matching grows with the instance. The case does not impose an NP-hard task on a solver free to choose its own history.

## The effect of the whole prescription

For **each** colour, at each vertex, subtract prescribed outgoing count from prescribed incoming count. Delete all prescribed links. Each positive unit needs an outgoing path in the remaining graph, ending at a negative unit of the same colour. Try all pairings within colours, at most $p!$ choices in total. One needs edge-disjoint directed paths with these ends. Necessity follows by decomposing each residual colour flow. Conversely assign the path colours. All leftover arcs balance jointly at each vertex, so colour them all zero. Even when most arcs were originally prescribed zero, the imbalances of zero must be included for the next invocation.

In each pairing, adding an arc **backwards** along each demand restores Euler balance. If the theorem requires distinct terminal vertices, add a fresh source with one arc to the old source, and a fresh sink reached by one arc from the old sink, per demand. Use the new terminals and add their reversed demands for the balance check. Subdivision removes parallel occurrences. These modifications do not change the disjoint paths decision. Thus the parameter in [Theorem 1.2](https://arxiv.org/pdf/2402.13716v1#page=4) is $p$. To recover the paths from a positive decision, advance one source along a possible first edge, deleting that occurrence and retaining the new source exactly when another decision succeeds. This preserves balance with the revised demands. Remove a coincident source and sink at zero cost. There are at most linearly many successful advances. This is a reduction to the preprint result, whose algorithm is not implemented here.

For example, with a supplied decomposition one may cut away $b$ unrestricted cells in a switch drawing, enumerating their $`15^b`$ local states. A link bearing an exceptional transport can similarly be cut by specifying one end and inferring the other. At a remaining switch treat an exposed port value as part of its prescribed incidence count. Check direct joins on the removed part, then the signed totals per colour for consistency on the residual part. The same demand reduction applies, with at most a constant extra number of units per removed cell or exceptional link. This does not acquire a suitable small exceptional set.

## Controls

* [The independent comparison](../experiments/a_known_word_before_asking_for_a_third_switch_colour.py) on five original vertices keeps 100 small inputs with the two individual paths. The direct path check and the switch construction agree on 96 positive and four negative inputs. It checks the cubic and completed connectivities. The [imbalance replay](../experiments/balancing_every_prescribed_colour_before_routing.py) uses an exponential decision routine solely for comparison. All 12,288 partial assignments on three small graphs agree with direct word enumeration, with 3,690 admitting an extension. The 1,202-pin balanced example and its one-hole version cost zero and one demand respectively.
* The two bow-tie closures at 14,400 clauses each have 16 matching pins. At seed 37 the exceptional requests are 1753 and 5633, with the alternative −2531 in the background colour on the second link. At seed 38 the requests are 5788 and 1827, with alternative −7896. Changing the exit of the second route available to the first pair changes the joint answer while retaining these literal numbers. The longer examples at 68,400 clauses have 76 matching pins. Both signs retain all three two-colour witnesses and the alternative. The three-colour diagnostic enumerates simple first paths with a reachability check for the second, declining at its budget if unfinished. This is distinct from the polynomial two-colour routine.
* At 25,200 and 75,600 clauses the two demands run west to east and north to south in a directed square grid with the two extreme rows and columns available. In the source, half on each extreme row and half on each extreme column meets every unit vertex capacity. Going through the merge and split trees respects all unit arc capacities as well. The complement supplies a fractional background circulation. Exchanging the targets even gives disjoint whole paths. With the requested pairing the planar paths must meet, since the four terminal attachments alternate on the outer face. The augmented arcs touching terminals cannot fix this for vertex-disjoint paths. The direct search on both signs rejects all four trials. A first check for the exchanged pairing used the wrong corner of the grid and failed the adjacency assertion. The corrected paths use the bottom-left corner and the right column.

The [physical solver](../experiments/switches_for_a_late_third_colour_in_the_signed_clauses.py) verifies the original signed rows on every positive return. The small controls use Python with NetworkX. The four [Lean 4.19 checks](../lean/FiveSquaresForASwitch.lean) use trust level zero and only propositional extensionality. The classification, linkage reduction and parameter accounting are by hand. No complexity class separation or lower bound for a solver choosing an unrestricted initial word follows.
