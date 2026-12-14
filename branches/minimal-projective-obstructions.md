# Four- and six-vertex deletion tests for a minimal quaternary discrepancy

## MP-BORDER. A nonzero pairing on every feasible inverse restriction

Work over $`k=\mathbb F_4`$. Let $E$ be an inclusion-minimal discrepancy between two alternating matrices differing by rank two, after restricting both to $E$. Write $`C_0=C_1+u\wedge v`$, where $`C_1`$ is nonsingular and $`C_0`$ is singular. Define $`B=C_1^{-1}`$, $r=Bu$, $s=Bv$, and $d=1+u^TBv$. For any even deletion $`D\subseteq E`$,
```math
 \frac{\mathop{\mathrm{Pf}}\nolimits C_1[E-D]}{\mathop{\mathrm{Pf}}\nolimits C_1[E]}
   =\mathop{\mathrm{Pf}}\nolimits B[D],\qquad
 \frac{\mathop{\mathrm{Pf}}\nolimits C_0[E-D]}{\mathop{\mathrm{Pf}}\nolimits C_1[E]}
   =\mathop{\mathrm{Pf}}\nolimits\begin{pmatrix}B[D]&r_D&s_D\\r_D^T&0&d\\s_D^T&d&0\end{pmatrix}.
```
For the second identity border $`C_1`$ by $u,v$ with mutual coupling one. Its Pfaffian on the retained ordinary set with both borders equals the updated Pfaffian, by the rank-two expansion. Pivoting on $E$ gives the displayed inverse chart with border coupling $d$, by Pfaffian complementation. Signs are trivial in characteristic two. The identity holds with either value of the full-set discrepancy. [Jacobi identity for Pfaffians](https://doi.org/10.1016/S0021-9800(66)80055-8) · [Project terminal reduction and rank-two expansion](terminal-pfaffian-minors.md)

At a discrepant $E$ one has $d=0$. The two columns $r,s$ are a basis for the two-dimensional radical of $`C_0`$, by direct multiplication and the rank-two difference. Minimality is equivalent to the following condition on every nonempty $D$ for which $`B[D]`$ is invertible:
```math
                   h(D)=r_D^TB[D]^{-1}s_D\ne0.
```
For a pair $i,j$ with $`B_{ij}\ne0`$, this is precisely independence of $`(r_i,s_i),(r_j,s_j)`$. Since $B$ has no zero row, every response row is nonzero and its projective direction is defined. The support of $B$ has at most five independent vertex classes, the lines in $k^2$. The quantity $h$ adds across induced direct sums. In particular an induced matching in this support has at most two edges. Its edge values would otherwise be three vectors in a two-dimensional binary space, with a nonempty zero-sum submatching. This also bounds the number of connected components of the inverse support by two. Over $`\mathbb F_{2^k}`$ the same argument gives $k$ edges.

## MP-THREE. Three vertices suffice to generate each union of neighbors of a fixed field value

Scale coordinate $i$ of the response and apply the same diagonal congruence to $B$, so the response is a fixed vector on each projective class. This preserves all zero tests for $h$. Take any two different classes as shores, so the two fixed response vectors have nonzero determinant. Write $H$ for their normalized cross-block. On a deletion using only these classes the two diagonal blocks of $`B[D]`$ vanish. A nonsingular deletion selects equal numbers from the two shores and an invertible square submatrix $K$ of $H$. Its $h$ equals the nonzero determinant of the two class vectors times $`\mathbf1^T K^{-1}\mathbf1`$. Thus every positive-order square submatrix obeys
```math
              \det K\ne0\quad\Longrightarrow\quad
              \det(K+J)\ne\det K, \qquad J=\mathbf1\mathbf1^T.
```
The determinant of $K+tJ$ is affine in $t$; its slope is $`\mathbf1^T\mathop{\mathrm{adj}}\nolimits(K)\mathbf1`$. A violation is a **nonzero constant** determinant polynomial. This criterion is invariant under replacing $H$ by $H+aJ$ for any field element, and under scaling and field conjugation. On two rows and two columns it implies that $a+b+c+d=0$ in a block with rows $(a,b),(c,d)$ forces $ad+bc=0$.

**Sharp bound.** For any $`a\in k`$ consider the bipartite graph containing exactly the entries of $H$ equal to $a$. It has no induced matching of size four. The statement includes the zero value. It holds already if only the necessary deletion conditions of sizes four and six are used. It applies to every minimal discrepancy of the three-readout pencil, since the proof uses only the restricted rank-two relation.

Here is a finite proof with reproducible case counts. On a putative matching shift $a$ to zero, ordering corresponding rows and columns alike. A $`4\times4`$ block would have zero diagonal and nonzero off-diagonal entries. For each unordered index pair $i,j$, the two opposite off-diagonal entries must be distinct, since the $`2\times2`$ determinant would otherwise be a nonzero constant under the shift by $tJ$. There are six ordered choices for that pair of entries. At every extension test every square submatrix of orders two and three for a nonzero constant determinant. Simultaneous row/column permutations preserve the test. So does every permutation of the three nonzero field elements, as all six arise by multiplication by a unit and an optional Frobenius conjugation. Canonicalize under these operations. The entire calculation fits the following table.

| Old order | Canonical old blocks | Extensions tested | Canonical survivors |
|---:|---:|---:|---:|
| 1 | 1 | 6 | 1 |
| 2 | 1 | 36 | 3 |
| 3 | 3 | 648 | 0 |

In the notation $`2=\omega,3=\omega^2`$, the three survivors of order three have rows $011,202,330$; $012,201,120$; and $012,302,310$. Each attempted extension adds a new row and column by independently choosing one of the six ordered pairs for each old index. The [checker](../experiments/minimal_projective_obstructions.py) also exhausts all $6^6=46,656$ order-four blocks without symmetry reduction. This independent pass tests invertibility and vanishing border with two actual field Pfaffians.

There is a separate, enumeration-free constant bound. Color each pair of matching indices $`i\lt j`$ by $`(H_{ij},H_{ji})`$ after shifting the matching value to zero. A monochromatic triangle has off-diagonal constants $b$ above and $c$ below its diagonal, where $b,c$ are nonzero and distinct. Its determinant after shifting by $tJ$ is
```math
   \big((b+t)c^3+(c+t)b^3\big)/(b+c)=1 .
```
The determinant formula follows by subtracting successive rows, which leaves two adjacent nonzero entries $c,b$ in each differenced row and gives the displayed expression by expansion; equivalently expand the six terms directly. Hence an induced matching has size less than the six-color triangle Ramsey number. The small enumeration sharpens this qualitative conclusion to three.

**Attainment.** Let $`H=H_0+J`$ where $`H_0`$ has rows $0110,2020,3303,0010$ in the same field notation. Set $B$ to the bipartite alternating matrix with cross-block $H$, and $`C_1=B^{-1}`$. With $r,s$ the all-ones indicators of the left and right shore respectively, take $`C_0=C_1+\omega^2(C_1r)\wedge(C_1s)`$. Testing all 256 subsets gives the single discrepancy $E$. No diagonal binary descent of $`C_0`$ exists, as verified by the exponent equations modulo three. The top-left $`3\times3`$ block of $H$ has diagonal one and no other ones, attaining the bound for a nonzero value. This is an example in the general rank-two model.

**Consequence for cuts.** Across an arbitrary cut fix the class on each side and the requested field value. For any union of neighborhoods from the left, take an inclusion-minimal set of generating vertices. Each generator has a private neighbor. These pairs form an induced matching in the fixed-value bipartite graph, hence at most three generators suffice. For a fixed pair of distinct classes and phase there are at most $`\sum_{j=0}^3\binom{n}{j}`$ attainable unions. Across all ordered class pairs and four values there are at most 80 such records per cut; same-class entries are identically zero. Thus the joint collection of these Boolean unions has polynomially many distinct states at **every** cut of the normalized inverse of a minimal witness. Each record can be found from its proposed union-generating input vertices in polynomial time by computing their union and removing redundant generators. These summaries do not give multiplicities or field sums. The unknown minimal support and its radical classes are an additional search cost. A global algorithm would need an operation on the original input that finds a candidate support or transports the summaries through restriction.

## MP-TWO. An exact test for a two-valued inverse cross-block

For a supplied full ground with invertible numerator, compute $B,r,s,d$ as in MP-BORDER without assuming that the ground is a discrepancy. Suppose there are exactly two distinct response lines, no zero row, and no nonzero $B$ entry within either class. Normalize each response class to a single vector and let $`\gamma\ne0`$ be the determinant of these two vectors. Suppose the cross-block $H$ takes at most two values $a,b$. All these conditions are recognizable by field elimination, coordinate scaling, and one scan. Rescaling representatives multiplies every cross entry by the same scalar.

A discrepancy exists **if and only if** it occurs at the full ground or after deleting one index from each shore. Indeed a nonempty feasible deletion $D$ has invertible square cross-block $V$. For distinct $a,b$ write $V=(a+b)K+aJ$ with $K$ binary. In order $m$,
```math
 \det(V+tJ)=(a+b)^m\det K+(a+t)(a+b)^{m-1}q,
 \qquad q=\mathbf1^T\mathop{\mathrm{adj}}\nolimits(K)\mathbf1\in\mathbb F_2.
```
Therefore $`\mathbf1^TV^{-1}\mathbf1`$ is either zero, $1/a$ or $1/b$, excluding any zero denominator. When $q=1$ the value is $1/a$ for singular $K$, or $1/b$ for invertible $K$. A nonzero value is reached by deleting just a pair of the corresponding nonzero entry value. The zero value is already available at the empty deletion. With a constant cross-block, invertibility allows only one vertex per shore. Multiplying by $`\gamma`$ and testing $d+h(D)=0$ proves the criterion. Forming the inverse costs $O(n^3)$ field operations and pair tests via MP-BORDER then cost $O(n^2)$.

For a full-ground discrepancy in this class, minimality has an even shorter test. The binary matrix marking the $b$ entries must have nested row supports, equivalently there is no $`2\times2`$ subblock with alternating $a,b$. Such an alternating rectangle gives nonzero constant determinant $(a+b)^2$. Conversely, nested row supports are inherited by every submatrix. An invertible nonempty square binary matrix with nested row supports has a column of all ones (the smallest row is nonempty), so its $q$ is one. If $K$ is singular and $q=0$, then $V$ is singular as well. These are all possibilities, proving sufficiency for minimality.

For example, take $a=0,b=1$ and let $H$ be the upper triangular all-ones binary matrix of order $m$. Its full shore cut in $B$ has rank $m$ and one vertex generates each nonempty union for either value in either direction. Taking update scalar one gives a full minimal discrepancy, by the preceding criterion and $`\mathbf1^TH^{-1}\mathbf1=1`$. This separates the linear rank cost of the specified cut from its nonlinear union cost. The width of an optimal decomposition is a distinct quantity.

The two-valued test concerns general rank-two pencils. In a full-rank three-readout input the TP denominator contains a triangle made from the apex and two different nonzero homogeneous types. On the full ground the special bipartite chart of MP-TWO forces both original matrices to be bipartite: invertibility preserves bipartiteness with balanced shores, and the normalized rank-two update still runs between the shores. Thus MP-TWO alone supplies no algorithm for full-rank three-readout inputs. MP-THREE applies to their minimal discrepant principal restrictions without that hypothesis.

The checker additionally compared 6,404 complementary Pfaffian identities with direct principal Pfaffians, including twelve full minimal examples. In 94 sampled invertible two-valued pencils it found 45 positives and 14 minimal full grounds, in agreement with the two short tests. The unrestricted noninclusion problem remains open.
