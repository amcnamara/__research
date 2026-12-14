# Choosing opposite literal pairs by clause matching

A maximum matching in the signed ternary NAE incidence graph splits the original word-search problem into a core and a part that can be optimized exactly. The algorithm compiles a signed-copy extension of **every** core assignment. The extension always incurs the same outside cost, the least possible even given that assignment. In particular, if the clauses have distinct incident representatives, a deterministic polynomial algorithm minimizes any nonnegative rational weighted sum of their failures, without an initial word. The matching uses just the incidences. The optimization uses the printed literal signs.

This provides a way to select the variable incidence weights in the positive balance construction. A row that the extension guarantees to pass gets a designated pair of opposite literals. A single comparison with its third literal selects which port to double. [Positive incidence balances](positive-incidence-balances-for-nae-words.md)

## A signed directed cycle test on the matched rows

Let each row be a triple of distinct sites, let its cost be $`w_c\geq0`$, and write $`e_{ci}\in\{-1,+1\}`$ for its literal signs. First suppose that each clause $c$ has a distinct representative, called its head $i$. Some headless sites may have prescribed spins. From $i$ to each of the other two sites $j$ draw an arc with sign
```math
t_{ij}=-e_{ci}e_{cj}.
```
For a full word $s$, row $c$ passes exactly when at least one of its two arcs satisfies $`s_i=t_{ij}s_j`$. A binary row has one outgoing arc and a wider row has one for each other literal. The same criterion applies after a signed pair prefix creates binary rows. [Extension test and loss certificate](extending-opposed-pairs-at-three-occurrences.md)

A terminal strongly connected component has no outgoing arc to its complement. Call it bad if all its sites are heads and it contains no simple directed cycle of sign product $+1$. The exact minimum loss of the matched system for any values of the prescribed headless spins is
```math
L=\sum_{T\ {\rm bad}}\min_{i\in T}w_{c(i)} .
```

Indeed, if all rows headed in a bad component passed, choosing a successful arc at each head would give a directed cycle there with telescoping sign product $+1$. Each bad component must lose at least its cheapest row.

For the upper bound, mark a terminal singleton with no head as a root. In each bad component mark a cheapest head as a root and release its row. In every other terminal component choose one positive simple cycle and mark its vertices. Give that cycle a root and propagate its relative signs. Every unmarked vertex can reach a mark, by first reaching a terminal component. Select an outgoing arc decreasing distance to the set of marks. Set the head spin to the specified signed copy of its successor. This constructs the formula $`s_v=\sigma_v s_{r(v)}`$ at every site with $`\sigma_v\in\{-1,+1\}`$ and a single root $r(v)$. Keep every prescribed root spin and assign all other root spins freely. Every selected arc certifies its row, so the lower bound is attained. In a bad component, its released row must fail even when its cost is zero. Otherwise every row there would pass.

Positive simple cycles are deterministically detectable in polynomial time. Replace every positive arc by its own two-arc directed path and leave each negative arc at length one. The simple directed cycles of the subdivision project to simple directed cycles, and their length is even exactly for positive sign product. Apply the polynomial algorithm for an even directed circuit. A decision implementation suffices to obtain a cycle by deleting arcs while a positive cycle survives. Treating an even-length closed walk as a substitute would give an incorrect answer, since traversing a negative cycle twice always gives positive product. The underlying even-circuit and sign-nonsingularity connection is classical. [Robertson, Seymour and Thomas, *Permanents, Pfaffian orientations, and even directed circuits*](https://annals.math.princeton.edu/1999/150-3/p05)

## An optimal extension that works simultaneously on every core word

In an arbitrary source compute a maximum-cardinality matching from rows to incident sites. Starting from unmatched rows, visit all sites of a reached row and the matched row of a reached site. Let $C$ be the reached rows and $U$ the reached sites. No reached site is unmatched, since an alternating path would augment the matching. Every row in $C$ uses only sites in $U$. Every row outside $C$ has its own matched head outside $U$, since a reached matched head would have reached its row.

Construct the directed system on the outside rows with $U$ treated as headless sites. For any core assignment $`x\in\{-1,+1\}^U`$, keep these root values and use the signed-copy extension above. Writing $`V_C(x)`$ for the weighted core loss gives the fiber identity
```math
\min_{s:s_U=x}V(s)=V_C(x)+L .
```
The outside failing rows and all signed copies can be selected before receiving $x$. For each certified outside row let $i,j$ be its marked opposite literal pair and $k$ its other site. If $`e_{ck}s_k=e_{ci}s_i`$, double the positive incidence weight at $j$. Otherwise double it at $i$. Together with the two unit weights this gives an exact scalar balance on that row. The test uses the parity of at most two root spins after substitution. If the core search returns an optimum, the extension is globally optimal. On YES, $L=0$, so every core word extends with exactly its own loss.

Three consequences give distinct ways to use the original rejection budget.

* With unit costs a core of $b$ rows admits an explicit extension of loss at most $L+b/4$ by conditional expectations of independent fair core spins. Costs replace $b$ by total core weight. A core of $`O(\log n)`$ sites permits exact enumeration.
* Even if the alternating core is large, take a *maximum-weight* partial incidence matching and solve the covered subformula. If $D$ is the total cost of uncovered rows, the resulting word costs at most $`\min_s V(s)+D`$ on the full input, because restricting to the covered subformula can only reduce the minimum. On YES, $D$ strictly below the original budget suffices. For unit costs $D$ is the deficiency $`m-|M|`$.
* If every site has degree at most three, a set of $k$ proper ternary rows touches at least $k$ sites by counting incidences. Hall's theorem matches every row, and the exact weighted solver applies. Conversely at minimum site degree at least four, every nonempty set $S$ of sites has $`|N(S)|\geq4|S|/3>|S|`$. A maximum matching saturates the sites. If any were unreached, their incident rows would all be unreached and there is exactly one unreached matched row per unreached site. This contradicts strict expansion of that set. Thus the entire formula enters the core. The residual can include every clause of an NP-complete class even for linear positive, four-occurrence inputs. The cited hardness concerns exact satisfiability. [Darmann and Döcker, *On simplified NP-complete variants of Not-All-Equal 3-Sat and 3-Sat*](https://arxiv.org/abs/1908.04198)

## Pinning owned sites in an acyclic matching

A further exact algorithm handles pins even at sites that own clauses when the chosen directed arcs form a DAG. This gives a polynomial solver at constant matching deficiency on this recognized subclass. More precisely, provide a partial matching covering all but $k$ rows and check both outgoing arcs of every matched head against a topological order. The runtime is $`n^{O(k+1)}`$ for $n$ sites. Finding a favorable matching is a separate issue. One can also try the algorithm on the matching already computed.

Enumerate signs at the at most $3k$ sites of the uncovered rows. Their own loss is now fixed. For the matched subsystem, start with one pending requirement $`(v,s_v)`$ per pinned site. At every step process the least pending vertex in topological order. Remove a headless vertex at no cost. At a head either pay its row cost and stop propagating from that head, or choose an outgoing $`v\to j`$ and require $`s_j=t_{vj}s_v`$. Equal requirements at a site merge. Discard a conflicting transition. Memoize the minimum remaining cost on the pending signed set, whose size never exceeds the initial number of pins. There are at most $`\sum_{d\leq3k}\binom nd2^d`$ states, with constant branching. The number of states suffices for each outer pin assignment.

For any optimal extension, follow a passing arc whenever a pending row passes on that extension and pay whenever it fails. This run costs at most the extension's matched loss. Conversely record the signs used on a minimum-cost run. Each processed site has a single recorded sign, since every new requirement lies later. A head processed without payment already has a certified successor with a recorded sign. Fill unvisited sites in reverse topological order. An unvisited head can satisfy either one of its outgoing arcs by choosing its spin, and an unvisited headless site can take either value. So all matched rows pass except possibly the paid rows. These two inequalities prove exactness and recover a word by tracing a minimizing run. The guarantee permits extensive numbers of matched clauses and arbitrary costs at fixed $k$.

If a set of $h$ heads meets every directed cycle, omit their $h$ owned rows from the matching. This deletes their outgoing arcs and leaves a DAG, with $k+h$ uncovered rows. The same exact algorithm takes $`n^{O(k+h+1)}`$ time. For fixed $h$, enumeration finds such a set whenever it exists for the supplied matching.

## Two small signed-weight calibrations

On four sites take all four positive triples, printed in increasing site order. There are six satisfying words, with two signs of each kind. Giving first, second and third ports the same respective weights $a,b,c$ across all rows yields determinant $-abc(a+b+c)$ in lexicographic triple order, hence full rank for every $`a,b,c>0`$. The distinct-head algorithm nevertheless constructs a perfect word and the corresponding independent row weights. Disjoint repetition makes the common-weight residual extensive. This calibration concerns exact kernels.

On the cyclic Fano plane take seven positive rows $`\{i,i+1,i+3\}`$ modulo seven. No two-coloring passes every line. To see this, a color class of size at least five contains a line since its ten pairs would otherwise need distinct lines. For a four-site class with no line, its six pairs occupy distinct lines. Counting its twelve incidences shows those six lines each contain two class sites, so the remaining line lies in the three-site complement. Conversely the complement of any one line meets every other line in two sites. Thus arbitrary nonnegative line weights yield minimum loss equal to the cheapest line. This provides a terminal penalty even with a complete row matching.

The finite checker compares signed-copy extensions against enumeration, with arbitrary core pins and positive integer costs. It separately checks the tetrahedral determinant, the Fano loss, and the arbitrary-pin DAG recurrence. It uses simple-cycle enumeration on its tiny digraphs. The polynomial theorem above uses the even-directed-circuit algorithm. The remaining unrestricted construction is to obtain a passing word on a possibly extensive overconstrained core. [Finite controls](../experiments/selecting_opposite_pairs_by_clause_matching.py)
