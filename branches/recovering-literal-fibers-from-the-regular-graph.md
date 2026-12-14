# Recovering the literal signs and variable fibers from the regular graph

For an allowed fixed choice of the consistency weight $W$, the [logarithmic-girth cut compiler](gluing-high-girth-expanders-on-cut-edges.md) is invertible at the level of its native quadratic objective. An algorithm given only the unlabelled physical graph recovers the full partition into source variables and the distinction between their two literal rails, up to variable permutation and independent choices of polarity. It uses a polynomial of degree $`O(\log N)`$ in the adjacency matrix, where $N$ is the number of physical vertices. No clause labels, cloud partition, signs, samples or candidate witness are required. In the private-leaf triple presentation each physical graph edge is identified by dropping the unique degree-one site of its triple.

Take $`W\ge512D_0`$, still divisible by the required occurrence degrees, where $`D_0`$ is their fixed upper bound. Take normalized template second singular value $`\delta<1/2`$ and the usual larger degree if needed by the thermal constants. Each of the $`2d_i`$ occurrence clouds of variable $i$ has size $K$. A variable fiber includes both rails and has size $`2d_iK`$. Let $U$ be the space of functions constant on each occurrence cloud; it is used only in the analysis. Each template is biregular, so $U$ and $`U^\perp`$ are invariant under normalized physical adjacency $A$, and under normalized consistency-only adjacency $`A_0`$. The latter uses degree $WT$ and the former $(W+2)T$.

On $`U^\perp`$ both operators have norm at most $`\delta`$. Indeed for each batch apply its singular-value bound on the two zero-mean cloud vectors. Bound twice the product of their norms by the sum of their squared norms and add over batches. Each cloud occurs the same number of times in the relevant adjacency normalization. On $U$, $`A_0`$ is a union of normalized complete bipartite graphs on $`d_i+d_i`$ sites. Its eigenvalues belong to $`\{-1,0,1\}`$. The eigenspace at $-1$ has one normalized signed indicator per variable fiber. Its projector $`P_0`$ therefore has entries zero across fibers and $`\pm1/(2d_iK)`$ inside, with sign the product of the two rail polarities.

## A projector with resolvable entries

The normalized adjacency for triangle edges has norm at most one. Thus $`\|A-A_0\|\le e=4/(W+2)`$. Restricted to $U$, exactly the old number of negative modes lie below $-1/2$, their eigenvalues belong to $`[-1,-1+e]`$, and all remaining eigenvalues are at least $-e$, by the variational eigenvalue bound. No eigenvalue on $`U^\perp`$ crosses the threshold. Write $P$ for the resulting bottom projector. For $x$ in its image one has $`\|(I+A_0)x\|\le2e\|x\|`$; on the complement of $`P_0`$ in $U$ this operator has eigenvalues at least one. Conversely for $x$ in the image of $`P_0`$, $`\|(I+A)x\|\le e\|x\|`$, and on the complement of $P$ in $U$ its eigenvalues are at least $1-e$. Decomposing $`P-P_0=(I-P_0)P-P_0(I-P)`$ gives $`\|P-P_0\|\le4e`$.

Crucially, both projectors vanish on $`U^\perp`$. The projection of a coordinate unit vector into $U$ has norm $`1/\sqrt K`$. Thus the error in **each entry** is at most $4e/K$, even in a graph whose variable indicators have support growing polynomially with its size. Merely bounding the operator norm without the invariant subspace would lose this factor.

For an explicit rational computation put $H=(I-A)/2$ and use the polynomial
```math
 Q_L=\sum_{j=\lceil 7L/8\rceil}^{L}\binom Lj H^j(I-H)^{L-j}.
```
On the desired eigenmodes the parameter of this binomial tail is at least $1-e/2$. On all others it is at most $3/4$. Elementary binomial concentration therefore gives $`\|Q_L-P\|\le e^{-cL}`$ for an absolute $`c>0`$. For example, take $L$ divisible by eight and $c=1/128$ under our weight bound. Choose $L$ so this error is at most $`1/(32D_0 N)`$. Rational polynomial evaluation has polynomial bit and time complexity at fixed degree of the graph. Each row of $`Q_L`$ has support inside graph distance $L$.

Together the entry errors from $`P_0`$ are less than $`1/(16D_0K)`$. For any root $u$, the sites $v$ with $`|(Q_L)_{uv}|>(Q_L)_{uu}/2`$ are exactly its variable fiber. The sign of each retained entry gives the relative rail polarity. Indeed the ideal diagonal is at least $`1/(2D_0K)`$, and a within-fiber entry has this same magnitude as its own root diagonal; all other entries are zero. The strict comparisons have spare margin. Use one root in each recovered fiber to give labels $`r_v\in\{\pm1\}`$.

## What becomes computable from the bare graph

For signs $`s_i`$ of the recovered variables score the vertex word $`r_v s_{i(v)}`$ directly on graph edges, writing $f(s)$ for its cut fraction. Its exact normalized source violation count in the recovered gauge is
```math
      V(s)/m=[3W+4-3(W+2) f(s)]/4 .
```
This is the [synchronized-cut identity](thermal-cuts-on-regular-graphs-of-growing-girth.md) since each logical edge has exactly $TK$ physical copies. Tallying the edge products also recovers the full quadratic polynomial by its coefficients. Every low-loss source constructor using this polynomial can therefore run on the bare graph. Optimizing it on all instances still contains the original gap problem. The result establishes recoverability of the unknown variable and polarity partition, including on NO inputs.

## Recovering every clause and occurrence cloud

There is more information in the remaining physical edges. Delete every edge whose endpoints belong to the same recovered variable fiber. Properness of the native triples means this deletes exactly the consistency edges. In what remains, each occurrence cloud belongs to just one of the two signed triangles for its own clause. Each inter-cloud template is connected: otherwise the normalized bipartite biadjacency would have a second singular value one. Hence the three clouds of each triangle form a connected component, and distinct triangles have no edges between them. Intersecting such a component with each of its three variable fibers recovers its individual occurrence clouds. All vertices in each intersection have the same recovered rail sign.

Record each component's unordered triple of recovered variable labels and rail signs, identifying a triple with its simultaneous sign complement. Every native clause contributed exactly two components of this type. Halving the multiplicities reconstructs the entire native signed NAE instance, up to variable permutation, independent variable switches, clause order, and clause complement. Duplicate clauses introduce no ambiguity in this multiset. In particular, isomorphic bare physical graphs can come only from equivalent native instances under these symmetries for the specified compiler constants. This permits signed-source algorithms that use the individual scopes as well as those that use only the pair energy.

The [finite control](../experiments/recovering_literal_fibers_from_the_regular_graph.py) evaluates the binomial matrix polynomial using integer arithmetic on unlabelled regular examples, checks every recovered pair, and compares every synchronized cut with direct signed-clause scoring. Its small graph fixtures use short cycles and separately exercise the subspace argument. A connected-batch fixture also recovers all clauses and their occurrence clouds after relabeling.
