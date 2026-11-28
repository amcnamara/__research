# A wall barrier for the all-frustrated triangle heat bath

There are connected simple six-regular expander orders on which the collapsed one-site private-state heat bath has exponentially small conductance. Every triangle is frustrated and the original native minimum on the displayed signing is \(9n/2\) of \(51n\) printed clauses, a genuine gap-NO. From a specified private word, any polynomial-time report of a visited private word has exponential full native importance cost, even with arbitrary completion. The construction complements exact sampling and relative counting for a positive density of separated frustrated locations. [Four-record sampler and native row inventory](three-frustrated-defect-locations-on-cold-euler-orders.md)

## An exact wall energy

Take \(4\mid n\), the articulation path of \(n\) frustrated triangles, and the original thirteen-row links with preference \(A=(0,1)\) at every private position. Write \(l=3n\). A geometric word \(b\) has even parity on the three positions of each triangle. Its original core loss is \(l-|b|\), since each equal edge costs one. At fixed private bits \(h\) the mismatch count on position \(i\) is \(u_i=h_i+1-h_{i+1}\). Summing the helpers gives the joint mass of \((b,h)\), including every spin orientation and pad, as
\[
 2^{3n+1}\,t^{l-|b|+\sum_i(1+b_i)u_i}
 \prod_i H(h_i,h_{i+1}),\qquad
 H=\begin{pmatrix}1+t&2\\2&2\end{pmatrix}.
\]
Indices are cyclic. Define \(z_i=b_i\oplus(i\bmod2)\). Its wall count \(w\) is the number of places where adjacent \(z\)'s differ, equivalently the number where \(b_{i-1}=b_i\). At an equal adjacent pair either value of \(h_i\) minimizes its two endpoint penalties. At an unequal pair the unique minimizer is \(h_i=1-b_i\) and the alternative costs exactly one more. Let \(k\) count these suboptimal choices at unequal pairs. Then the exponent in the display is exactly
\[
 \frac{9n}{2}+\frac w2+k. \tag{1}
\]
Indeed the private minimum at fixed geometry is \(l+\sum b_{i-1}b_i\). The difference \(|b|-\sum b_{i-1}b_i\) equals half the number of unequal adjacent pairs on a cycle. Setting every helper to one attains the displayed loss in the original clauses.

## Three laps with four feasible low-wall words

Give each triangle \(v\) one of four equally frequent labels \(P(v)\in\{000,011,101,110\}\). Print three laps of the triangle names, using a different edge of each triangle on each lap. Within lap \(j\), place the names with \(P_j=0\) in even slots and the others in odd slots. Independently shuffle each of these six lists. The named triangle therefore receives an even geometric record precisely when its three corresponding \(z\) values are even. All four words in which each lap has a constant \(z\) value and the three constants have even parity are feasible. Their cyclic wall counts are zero or two. For each such \(b\), choosing \(h_i=1-b_i\) gives \(k=0\). At most two helper matrices then see \(00\), since the private word alternates except at the walls.

With probability \(1-\exp[-\Omega(n)]\), **every** feasible word whose first lap has between \(n/3\) and \(2n/3\) ones in \(z\) has more than \(n/128\) walls. Here is a direct counting proof. Let \(Z\) denote the three \(z\) values at a uniform triangle and use base-two entropies. There are at most \((n+1)^{16}\) joint type tables of \((P,Z)\). For a fixed table the number of named assignments is at most \(2^{nH(Z\mid P)}\). Each individual lap word of the right composition has probability at most a polynomial times \(2^{-nH(Z_j\mid P_j)}\) under its two independent shuffles. This follows by counting the subsets of occupied slots on each side of the parity split. The three laps are independent given the named assignment.

A triple of binary lap words with at most \(n/128\) internal switches has at most \(8\cdot2^{3n H_2(1/384)}\) choices, by choosing three first bits and all internal switch positions. If lap one is balanced, comparing its disjoint adjacent even-odd slot pairs bounds the difference between its two counts of ones by the number of switches. Each of its two conditional frequencies thus lies between \(1/3-1/128\) and \(2/3+1/128\). This gives \(H(Z_1\mid P_1)\ge H_2(1/4)>3/4\). Feasibility makes \(Z\) determined by any two of its coordinates, so
\[
 H(Z\mid P)\le \tfrac23\sum_{j=1}^3 H(Z_j\mid P)
 \le \tfrac23\sum_{j=1}^3 H(Z_j\mid P_j).
\]
The entropy loss in the union bound is at least \(1/4\) per triangle, while \(3H_2(1/384)\le\log_2(384e)/128<11/128\). This proves the claim for the complete native support.

## The Euler host expands

Consecutive names on the entire circular order give a connected six-regular multigraph. With probability tending to one it has edge expansion at least \(h=1/256\). For a fixed subset of \(s\le n/2\) triangles, a cut of size at most \(hs\) gives at most \(hs\) internal switches in its three membership words. In each lap either parity class then has at most \((1+h)s/2\) members of the subset, by the adjacent-pair comparison. The two binomial coefficients counting a lap's possible membership words have product at least \((n/((1+h)s))^s\), from \(\binom ab\ge(a/b)^b\). The six slot shuffles are independent. Bounding the three initial bits, all switch positions and the \(\binom ns\) named subsets gives the upper probability
\[
 8\left[e(1+h)^3(3e/h)^h(s/n)^{2-h}\right]^s .
\]
The bracket at \(s=n/2\) is below \(4/5\). For each fixed \(s\) it tends to zero with \(n\), giving a vanishing sum by geometric domination. Connectivity already excludes a zero cut. The finite checker verifies the constants using \(e<3\).

One can take simple hosts. At the three joins, a coincident pair of names at cyclic distance one or two has probability \(O(1/n)\). All names in each individual lap are distinct. Each particular interior undirected edge occurs in one lap with probability at most \(4/n\). Independence across laps bounds the expected number of repeated interior edges, counted in excess of their first copies, by 24. Adding three joins increases this excess by at most three. There is therefore positive probability uniformly for all large \(n\) of the two preceding expansion and wall properties, distinct names at distances one and two, and at most \(B=1024\) excess edges.

For any repeated edge, choose one of its positions and exchange its name with a same-parity position of the same lap. The two neighbors of the chosen position are distinct. Require the same at the donor, keep the positions farther than four apart, and choose the donor so that all four replacement edges were absent before. Only a bounded number of donors are excluded. Each neighbor of the chosen position has degree six, each name occurs once in the donor lap, and each forbidden neighbor of the moved name occurs beside at most two interior donor slots. The joins add only a constant number of exceptions. Avoiding coincidences at distance two in the new order imposes the same kind of bounded exclusions. The four replacements are distinct and remove at least one copy of a repeated edge. After at most \(B\) exchanges the graph is simple and the planted parity signs still match their slots.

Each exchange changes at most four cut incidences, and at most four switches for any fixed named \(Z\). For all sufficiently large \(n\), a balanced first lap still forces \(w\ge n/192\). First-lap counts are preserved by all the exchanges. Every set of size at least \(8B/h\) retains expansion at least \(h/2\). Smaller nonempty sets have at least one crossing by connectivity. This gives a fixed positive expansion constant for the simple family. The argument here certifies edge expansion directly. [Printer, bounded switches and literal matrix evaluator](../experiments/walls_on_three_frustrated_triangle_laps.py)

## Conductance after every geometric bit has been summed

Use the stationary marginal on \(h\), with all \(b\), original spins, pads and helpers integrated. Its conditional one-site heat bath is well defined by positive weights. Let \(g_i=(1-h_i)\oplus(i\bmod2)\) and split the states according to whether the number of ones in its first lap is below \(n/2\). A one-site move between the two sets requires a first-lap count within one of \(n/2\). When \(w<n/192\) and \(k<n/12\), the words \(g\) and \(z\) differ at at most \(w+k\) sites. For all large \(n\) a private word on this boundary would therefore have a feasible \(z\) with balanced first lap and \(w<n/192\), which was excluded above.

Let \(W_* = 2^{3n+1}2^{3n}t^{9n/2}\), the actual contribution of the fixed planted pair at \(z=0,h=1-b\). For a fixed \(b\) with \(w\) walls, there are \(2^w\binom{3n-w}{k}\) state words at excess \(k\). Every helper factor is at most two. There are at most \(2\binom{3n}{w}\) geometric words of that wall count, counting also words outside the true parity support. In particular the full partition obeys
\[
 Z/W_*\le 2(1+t)^{3n}(1+2\sqrt t)^{3n}\le 2^{1+n/4096}.
\]
For \(w\ge n/192\), use \(\binom{3n}{w}\le(576e)^w<2^{11w}\). The contribution in units of \(W_*\) is at most \(4(1+t)^{3n}2^{-116n/192}\). For \(k\ge n/12\), the inequality \(\binom{3n}{k}<(2^7)^k\) bounds the contribution by \(4(1+2\sqrt t)^{3n}2^{-249n/12}\). Thus the total unnormalized boundary mass is at most \(W_*2^{-3n/5}\) for all sufficiently large \(n\).

The basin with first-lap \(g=0\) contains the displayed word of weight at least \(W_*\). The other contains the planted lane constants \((1,1,0)\), with a private word of mass at least \(t W_*/4\) using its two walls and at most two reduced helper entries. The flux of the collapsed one-site heat bath across the cut is bounded by its stationary boundary probability. Hence its conductance is at most \((4/t)2^{-3n/5}\) for all sufficiently large sizes.

The same calculation prices a sampler from the explicit alternating private word on the first side. At stationarity the probability of visiting the boundary by time \(T\) is at most \((T+1)\pi(\partial)\). Divide by the initial atom probability, at least \(W_*/Z\), to bound the crossing probability from that very word by \((T+1)2^{-3n/5}\). This works for any prescribed sequence of invariant kernels changing at most one private bit. The other side has target probability at least \(t2^{-1-n/4096}/4\). For a reported visited word and any completion of the remaining native variables, Cauchy–Schwarz on this event gives
\[
 C_{\rm native}\ge 2^{n/2}/(T+1)
\]
for all sufficiently large \(n\). The restriction to named one-site private moves matters here.

Both signed packet types can also be present. Change one contiguous run to \((1,0)\), complementing the private reference coordinate throughout the run. The two endpoint-preference costs at the joins change the total exponent by at most four for any word. All helper factors remain at most two and only a bounded number of additional planted helper entries can decrease at the joins. The same bounds acquire size-independent multiplicative factors, and the full native minimum is at least \(9n/2-4>51n/16\) at growing sizes.

## An exact four-word jump between the two sides

On the all-\(A\) printing, group the four private words \(h^\alpha=1-b^\alpha\) of the constant even lap phases into one heat-bath cell and give all other words singleton cells. The relative weight of any member of the four-word cell can be evaluated by reading the triangle names at the two affected joins.

At a fixed \(h\), \(\sum_i u_i=3n\). Apart from a common scalar and the helper factors, each triangle has weight
\[
 t^2+\sum_{\{i,j\}\subset B}t^{u_i+u_j}.
\]
In the ideal alternating interior use \(u_i=2h_i\) everywhere. Each planted phase permutes the four equally large label classes. Exactly one fourth of triangles have ideal exponents \((2,2,2)\) and the rest have permutations of \((0,0,2)\), so the ideal product is common. The zero phase is entirely ideal. Each of the other three phases changes exactly one terminal exponent \(0\to1\) and one \(2\to1\). Exactly one helper pair becomes \(00\), contributing the ratio \((1+t)/2\).

Put \(a=(1+t)^2/(1+3t^2)\). A \(0\to1\) change in a \((0,0,2)\) triangle multiplies its weight by \(ta\). A \(2\to1\) change alone multiplies either type by \(a\). If both changes are in the same triangle its weight ratio is \(2t(1+t)/(1+3t^2)\). Thus the full private atom relative to the zero phase is exactly
\[
 t a\quad\hbox{for coincident join owners},\qquad
 (1+t)t a^2/2\quad\hbox{for distinct owners}.
\]
Since \(1\le a\le4/3\), a draw from this cell selects every specified nonzero phase with probability at least \(t/[2(1+16t/3)]\), of order \(t\) uniformly in \(n\). The transition is invariant for the actual collapsed target and crosses the one-site cut in one step from the specified start. A process confined to these four words has support on just those private states. The executable compared all four ratios to exact native atom scores on eleven orders through 64 triangles, including both join cases.

The finite checker compared (1) on all 1,048,576 legal geometry/private pairs of a 204-clause fixture, tested 256 literal completions and summed all 4,096 collapsed private weights against an independent exact partition. Direct rounding certified the actual one-site conductance of that fixture between \(2^{-8}\) and \(2^{-7}\) at the original activity. The short support of the 20-triangle fixture had 114 legal words with at most four walls and zero with balanced first lap. Seven exchanges made the separate 512-triangle control simple. The entropy argument supplies the growing conductance bound. [Exact loss, original masses, flow and wall checks](../experiments/check_walls_on_three_frustrated_triangle_laps.py)
