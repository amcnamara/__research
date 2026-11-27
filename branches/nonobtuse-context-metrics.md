# A rank-ten squared-Euclidean relaxation on every marked input

There is a polynomial SAT reduction to signed NAE triples with the all-zero seed and a marked pair $O,I$. A satisfying word separating the pair exists exactly on YES. On **every** input the reduction also prints vectors with rational matrix entries, Gram rank at most ten, squared mark distance one, and a right angle (possibly degenerate) for each prescribed betweenness equality. All squared distances on the complete label set satisfy the triangle inequalities. Thus global negative type, the full set of metric inequalities and all the prescribed equalities can hold together on NO. The labels in this construction can have identical coordinates. A separate 21-point strict metric already forbids separating its marked endpoints. [Marked metric formulation](marked-geodesic-splits.md)

## Why all squared distances satisfy triangles

Use the six commuting contexts of the real two-qubit Mermin–Peres square. The four joint atoms of each basis correspond to the four three-bit words of the required parity. Take all sums of subsets of atoms in each basis, including $0$ and the identity $I$. The resulting set has 68 distinct real symmetric projectors. Write $\tau(M)=\operatorname{tr}(M)/4$ and give them the squared distances $d(P,Q)=\tau((P-Q)^2)$. Coordinates $P/2$ in the Frobenius inner product are rational and lie in the ten-dimensional space of symmetric matrices. The endpoints have $d(0,I)=1$. [Square matrices and parity convention](planar-contextual-exact-one.md#a-parsimonious-contextual-source-before-imposing-planarity)

For atoms in one context, the trace pair law is obtained by a shared uniform four-atom draw. For two different rows, or two different columns, it is independent uniform. For a row and a column it is uniform on pairs agreeing at their shared observable. Indeed each context atom has the expansion $E=(I+\sum_{j=1}^3 s_jM_j)/4$. Distinct nonidentity square observables are trace orthogonal, each has squared trace norm one in the normalized inner product, and the signs have the prescribed product in their context. Thus $\tau(EF)$ is $1/16$ for disjoint contexts and $(1+s_js'_j)/16$ when one observable is shared.

For any three contexts these three pair laws have a joint realization. Three distinct contexts form either three disjoint scopes, or a path of length two in the bipartite row–column intersection graph. In the latter case draw a uniform atom at the middle context and complete each outer atom independently conditional on the appropriate shared sign. The two shared signs at the middle are independent fair bits by the four-atom parity law, so the disjoint outer contexts also have their correct independent marginal. Reuse the same draw if a context is repeated. Consequently any three subset projectors have a joint law of three Boolean indicators whose pairwise disagreements are exactly $\tau(P)+\tau(Q)-2\tau(PQ)=d(P,Q)$. Ordinary Boolean disagreements satisfy each triangle inequality pointwise. Taking expectations proves every squared-distance triangle inequality, including across contexts with noncommuting observables.

## The complete family of labeled triangles

Before the planar routing step of the guarded exact-one construction, every SAT input has a proper positive exact-one program with named guard $t$. A solution with $t=1$ exists exactly on YES. The explicit operator assignment with $t=I$ is available on every input. It evaluates each original Boolean clause on fixed scalar bits and introduces a private square for its conditional contradiction. Every nonconstant auxiliary belongs to a Boolean function of a single square context. All the squares can reuse the same matrices. Each old row therefore gives three orthogonal projectors $P,Q,R$ summing to $I$, and their pair sum is $I-R$, again one of the 68 projectors. Using the construction before drawing its wire crossings retains this common list of projectors. [Full source and local assignments](planar-contextual-exact-one.md#a-parsimonious-contextual-source-before-imposing-planarity)

Write $B(m;a,b)$ for the relation $f_m\in\{f_a,f_b\}$, equivalently the signed triple $\operatorname{NAE}(\neg f_m,f_a,f_b)$. For an addition of two disjoint bits $a,b$ into $c$ use four distinct labels $O,a,b,c$ and impose
$$
 B(a;O,c),\quad B(b;O,c),\quad B(O;a,b),\quad B(c;a,b).
$$
When $f_O=0$, the first two rules force each true input to imply $f_c=1$, the third prohibits two true inputs, and the fourth forces $f_c=0$ if both inputs are zero. These rules give precisely $f_c=f_a+f_b$. For orthogonal projector values $A,B$ and $C=A+B$ the four squared-distance equalities hold on this rectangle, since its generating vectors have zero inner product. This proof includes a zero side of the rectangle.

Use fresh endpoint labels $O,I$ and a private $u$ for every old proper row $(p,q,r)$. Impose its two rectangles for $p+q=u$ and $u+r=I$, using the same origin $O$. Add the proper triple $B(I;t,O)$. When the endpoints have different bits this forces $t=I$ as Boolean labels. All logical labels within each ternary test are distinct, even when their printed projectors coincide. The all-zero assignment is a common seed. For a separating word orient it by simultaneous complement so that $f_O=0,f_I=1$. The old bits then solve all exact-one rows with $t=1$. Conversely any such word extends with those endpoint values and the integer partial sums. Set the vectors at the two endpoints to the zero and identity projectors and at each $u$ to $P+Q$. The preceding facts prove all announced properties on the new complete image.

Only 68 distinct locations occur even on growing instances. Merging all labels at an equal location can discard Boolean solutions that assign different bits to those labels. The result concerns feasibility of this geometric relaxation for the specified triples on the full named label set. An algorithm producing a Boolean separating word on every marked YES would give SAT in BQP if implemented uniformly in bounded-error quantum polynomial time. P=NP would then use the external premise P=BQP.

## Strict finite metrics

On all 68 distinct locations, impose every tight triangle. Restricted to the 16 subset projectors of a context the metric is a scaled four-dimensional Hamming cube. A cut of that cube separating its empty and full vertices selects exactly one coordinate: a crossed graph edge fixes every vertex to the side of the nearer endpoint by its tight triangle. Thus such a cut on all 68 points would select one atom from each basis. Its values on the nine shared single-observable events then give a single sign per observable satisfying all six context parities. Multiplying the six signs of these parity requirements gives $-1$, although every observable sign occurs twice. Hence even this strict squared-Euclidean metric has no ordinary split separating $0,I$. [Cube cut criterion](marked-geodesic-splits.md#a-polynomial-test-on-metrics-with-few-unresolved-labels-per-triangle-cover)

There is also an inclusion-minimal 21-point subexample for the same mark. Number contexts in row order then column order starting at zero, and order their legal three-bit parity strings lexicographically. In a four-bit mask the least significant position denotes the first atom. Take $0,I$ and the following subset masks at each context.

| Context | Masks in decimal |
|---|---|
| 0 | 12, 10, 9, 4, 13 |
| 1 | 1, 4, 7 |
| 2 | 12, 6, 5, 13, 14 |
| 3 | 8, 13 |
| 4 | 1, 4 |
| 5 | 1, 11 |

These 21 matrices are distinct. Their 202 tight triangles on three distinct labels exclude all $2^{19}=524,288$ marked words in orientation $0,I$. Deleting any of the 19 unmarked labels permits a separating word. This certifies inclusion minimality for this particular set. Across all 68 locations the checker tested all 150,348 triangle inequalities with distinct vertices and found 6,996 tight. It independently verified 960 pair probabilities from the three-context laws and 232 prescribed right triangles on the existing exact-one square control. [Exact checker](../experiments/nonobtuse_context_metrics.py)
