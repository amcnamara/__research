# Low bits from two flattenings of the clause tensor

## AC-SIGNAL

Use the fixed three-state cycle with local weights $A$ and $A+1$ from HT-CYCLE. For a CNF on $n$ bits and $m$ cycle edges its ordinary integer partition is $Z=2^n(3A+1)^m-N$, where $N$ is its model count. When $A=341$, the first $n+1$ bits of $-Z$ give $N$ exactly. The following algorithm computes those bits from recognizable structure in the original clauses. [Cycle construction](high-temperature-euler-signal.md)

First consider the proposed ultrametric contraction directly. Allow edge-dependent positive integer weights $`A_i`$ and $`A_i+\delta_i`$. The same proper-marginal expansion gives exactly

```math
Z=2^n\prod_i(3A_i+\delta_i)-N\prod_i\delta_i.
```

If the two local weights agree modulo $`2^{s_i}`$, the correction is divisible by $`2^{\sum_i s_i}`$. With finite nonzero differences put $`s=\sum_i v_2(\delta_i)`$. At precision $s+n+1$, subtract the explicitly known baseline, shift by $s$, and invert the remaining odd product modulo $`2^{n+1}`$ to recover $N$. At precision $`k\le s`$ even a unique witness gives exactly the empty-instance residue. A vanishing difference erases the correction identically. Thus paying for congruent local weights in this interpolation delays the signal by exactly the available order of contraction. The fixed model has $`\delta_i=1`$ at every site.

The failure can be seen before tracing the transfer. At a satisfied clause, the fixed matrix is $`341J+P_i`$ on three states, where $`P_i`$ implements the shift $`d_i`$. Over $`\mathbb Z/2^k`$ the constant line splits from the coordinate-sum-zero plane since 3 is a unit. On that plane the matrix is exactly the permutation $`P_i`$, an isometry for the 2-adic sup norm at every precision. At a false clause the matrix has identical columns and annihilates that plane. An arbitrarily long chain of satisfied clauses thus preserves a full unit channel until the first false clause. Real zero-freeness does not give decay of this channel.

## AC-DECISION

Orient each width-three clause into three ordered literal roles. Pad shorter clauses by always-active violation features. The feature of a literal is one exactly when the literal is false. A marked triple $(i,j,h)$ forbids simultaneous activity of its three features. Remove exact duplicate triples before constructing the binary tensor $`T_{ijh}`$ of their presence. Empty clauses and tautologies can alternatively be processed directly. A role can contain the same underlying variable or literal as another role.

Let $r$ be the binary rank of the first flattening $`i\mid(j,h)`$. Gaussian elimination gives label vectors $`a_i\in\mathbb F_2^r`$ and column vectors $`d_{jh}`$ with $`T_{ijh}=a_i\cdot d_{jh}`$. Given an assignment, let $`U_0`$ be the span of labels of its active first-role features. Enumerate linear subspaces $`U\le\mathbb F_2^r`$. For each $U$ require all first-role features with $`a_i\notin U`$ inactive. For every $j,h$ for which $`d_{jh}`$ does not annihilate $U$, prohibit simultaneous activity of $j,h$. These are unit clauses and ordinary 2-clauses. Accept if one of the resulting 2-CNFs has a solution, returning the same word as a witness.

For a satisfying word take $`U=U_0`$. If an active pair violated the new condition, a nonzero functional on a span would be nonzero on at least one active generating vector, contradicting the original clause. In the other direction a word passing the test at $U$ has $`U_0\subseteq U`$, and every active pair annihilates all active first-role labels. Thus no forbidden triple is active. Row-reduced echelon bases enumerate the subspaces at polynomial overhead per space. The Gaussian binomial bound gives at most $`2^{r^2/4+O(\log(r+2))}`$ subspaces. The bit-time bound is this quantity times a polynomial in the explicit formula length $L$. This already constructs a witness in polynomial time when $`r=O(\sqrt{\log L})`$.

Even rank one in this **one** flattening permits exact counting hardness. Gate every clause of a monotone 2-CNF $G$ by the same new literal $t$. Put $t$ in the first role. The resulting count is $`2^n+\#G`$. Counting models of monotone 2-CNF is #P-complete under polynomial-time counting reductions, so computing sufficiently many low bits to recover the gated count gives the same hardness. [Valiant, 1979](https://epubs.siam.org/doi/abs/10.1137/0208032)

There is a direct low-bit version even for **positive, three-partite** clauses with this gate. Given any original 3-CNF $F$ and $`k\le n+1`$, make a graph $G$ with an adjacent true/false pair for each variable. Add $k$ independent guards per variable, adjacent to both vertices of its pair. Add $k$ independent guards per clause, adjacent to all vertices for literals making that clause true. Guards have no edges among themselves. Given an independent choice of literal vertices, a missing variable or an unhit clause enables a free group of $k$ guards. Such partial words have zero contribution modulo $2^k$. Each satisfying assignment has exactly one extension, with every guard absent. Therefore $`\#\mathrm{IS}(G)\equiv\# F\pmod{2^k}`$.

Make a bipartite graph $H$ with one left vertex per vertex of $G$ and $k$ fresh right vertices per edge of $G$, each joined to both its endpoints. A left subset has $`2^{k e}`$ extensions, where $e$ is its number of uncovered edges in $G$. Only vertex covers survive modulo $2^k$, and vertex covers of $G$ are complementary to its independent sets. Form the all-positive gated clause $`t\vee x_u\vee y_v`$ for each edge of $H$. With $t=0$ the count is the number of vertex covers of $H$, and with $t=1$ it is $`2^{|V(H)|}`$. On nontrivial inputs $`|V(H)|\ge k`$, and the resulting count equals $`\#F`$ modulo $2^k$. The graph size is $O(k^2(n+m))$ for width three. At $k=1$ this proves parity-P-completeness, including membership by direct guessing. At $k=n+1$ it recovers the entire source count. Every target formula in this reduction is satisfiable. Therefore even deciding one specific low bit on a gate of first-mode rank one goes beyond determining its ordinary satisfiability. The corresponding low bit of the fixed-weight positive cycle is the same parity.

## AC-BITS

Let the second flattening $`j\mid(i,h)`$ have binary rank $s$. The tensor can be expressed as

```math
T_{ijh}=a_i^t M_h b_j,\qquad b_j\in\mathbb F_2^s.
```

For example choose independent rows of the first flattening and independent rows of the second. Express every first and second row in their respective bases. The restriction of slice $h$ to the chosen rows and columns is $`M_h`$. The two linear expansions commute. All normalizations and ranks can be constructed in polynomial time, even by writing the three-dimensional table explicitly.

For $`U\le\mathbb F_2^r`$ and $`V\le\mathbb F_2^s`$ define $C(U,V)$ to be the third-role features $h$ with $`u^tM_h v\ne0`$ for some $`u\in U,v\in V`$. Testing the basis pairs suffices. For $`P\le U,Q\le V`$, let $`H(P,Q;U,V)`$ be the number of words forcing the following features to zero.

* First-role features with $`a_i\notin P`$.
* Second-role features with $`b_j\notin Q`$.
* Third-role features in $C(U,V)$.

These are unary pins on the original word. The same calculation permits arbitrary shared affine features over a supplied affine domain, where Gaussian elimination replaces unary pinning. Write $H=0$ for inconsistent restrictions and $H=2^d$ otherwise, with $d$ the remaining dimension. Define $`c=\dim U-\dim P`$, $`e=\dim V-\dim Q`$. Then

```math
N=\sum_{P\le U,\,Q\le V}(-1)^{c+e}2^{\binom c2+\binom e2}H(P,Q;U,V).
```

**Proof.** Partition the satisfying words by their exact spans of active first-role and second-role labels. For a fixed pair $U,V$ a word of those exact spans is valid precisely when all third-role features in $C(U,V)$ are inactive. The quantity $`H(P,Q;U,V)`$ holds this last condition fixed and asks that the actual spans be contained in $P,Q$. Möbius inversion in the two subspace lattices extracts exact spans. An interval of codimension $c$ has Möbius value $`(-1)^c2^{\binom c2}`$. This follows from the finite Gaussian binomial expansion of $`\prod_{i=0}^{c-1}(1-2^i t)`$ evaluated at $t=1$, which gives the defining Möbius recurrence. [Rota, theory of Möbius functions](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/rota1.pdf)

**Bit cost.** At precision $k$, skip every inconsistent term and every term with $`d+\binom c2+\binom e2\ge k`$. Each surviving term adds or subtracts one bit-shifted unit modulo $2^k$. If the two codimension contributions already reach $k$, even the affine pin solve can be omitted. The number of flags $`P\le U\le\mathbb F_2^r`$ is at most $`2^{r^2/3+O(\log(r+2))}`$. Indeed for dimensions $a,b,c$ of the three flag increments, the Gaussian multinomial is bounded by an absolute constant times $`2^{ab+bc+ca}`$ and $a+b+c=r$. Enumerating the two flags and performing polynomially many elementary operations per pair costs

```math
2^{(r^2+s^2)/3}\mathop{\mathrm{poly}}\nolimits(L,k).
```

One may enumerate inner subspaces by codimension only up to the precision bound. Outer spaces still cost up to $`2^{r^2/4+s^2/4}`$ times polynomial factors. At $k=n+1$ this gives the actual full count and cyclic residue in polynomial time for $`r,s=O(\sqrt{\log L})`$. One may instead take the better of direct word enumeration and the rank algorithm on unrestricted inputs. The previously registered fixed-width counting algorithm is another available unrestricted comparison. [Project baseline](deformation.md)

## AC-SCOPE

On all $t^3$ triples $`x_i\vee y_j\vee z_h`$ the two tested ranks are one. An assignment works if one entire shore consists of ones, so the count is $`3\cdot2^{2t}-3\cdot2^t+1`$. The primal graph contains $`K_{t,t}`$. Its incidence graph contains a subdivision of $`K_{t,t}`$ by selecting the $t^2$ clauses with a fixed third variable and discarding that variable. Both ordinary treewidths grow. The algorithm also permits arbitrary signed reuse of variables between roles. Structural model-counting work using projections along a branch decomposition takes a different input parameter. [Sæther, Telle and Vatshelle](https://arxiv.org/abs/1402.6485)

Construction costs include choosing the role order. Sorting within each clause yields a canonical polynomial-time test, and one can test supplied choices or global permutations. The bounds above do not include optimizing independent clause orientations. Even allowing the best orientation cannot make the raw parameter small for arbitrary formulas. Start from any exact-width-three CNF with three distinct variables per clause, $`m_0`$ clauses. Give each literal occurrence its own variable. For each original variable having at least two occurrences, add the cyclic copy implications. If it has just two occurrences, insert one extra copy in the cycle. Keep unused variables free. This is a parsimonious linear-size transformation to clauses of width at most three. Pad the implications by one constant feature; choose any ordering of every triple. In each flattening, restrict to the rows containing the selected-role literal of each original clause and the columns containing its other two occurrence literals. The diagonal entries equal one. Different original clauses have disjoint occurrence variables, and an implication connects only copies of a single original variable. Hence no implication can occupy a selected column, and all off-diagonal entries vanish. Every flattening has rank at least $`m_0`$ in **every** orientation. This separates seeing a compact description from constructing an advantageous equivalent presentation. It also applies after the bounded-occurrence compilation used for the strictly positive cycle.

The rank increase caused by copy implications can also be detected and reversed from the bounded-occurrence input itself. In the two-literal clauses build the usual implication digraph on signed literals. Literals in one strongly connected component agree on every satisfying assignment. A component containing complementary literals certifies inconsistency. Otherwise quotient by component pairs related by complementation, substitute the representative signed bit throughout every clause, and remove tautologies. Each assignment of the quotient has a unique lift to the identified variables. Declared unused variables remain free. This is a polynomial-time parsimonious preprocessing, and the pure copy cycles above recover their source variables even when the source has no binary clauses. Applying it to the split complete-tripartite family recovers the rank-one tensor. Its bounded-occurrence incidence graphs still have unbounded treewidth: contracting each connected copy network in the incidence graph and retaining the original clause vertices yields the source incidence graph as a minor. Thus the positive class also occurs within the degree bound of the Dobrushin construction. The arithmetic baseline of the positive cycle uses the original supplied site and variable counts before quotienting; the quotient computes its correction $N$.

A polynomial-time equisatisfiable compilation to a polynomial-size oriented ordinary formula with one flattening of rank $`O(\sqrt{\log L})`$ would imply P=NP by AC-DECISION. A parsimonious compilation with two such flattenings would put #SAT in FP by AC-BITS. The second conclusion is stronger than the decision requirement. No such general compiler follows from local 2-adic contraction or from the rank recognition above.


The checker compares the decisions and exact counts of 56 small CNFs with exhaustive enumeration, including 196 truncated residue comparisons and eight rank profiles. It checks 56 edge-specific positive spin sums directly, and all 216 orientations of three main clauses at each of three flattenings with varied orientations of their copy clauses. Eight complete small rank-one graph compilations compare both independent-set sums and the final gated count modulo the requested powers of two. [Finite checker](../experiments/adic_clause_flattenings.py)
