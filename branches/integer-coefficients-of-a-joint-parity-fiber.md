# Integer coefficients of a joint parity fiber

Version 1.0, November 29, 2026 UTC. P versus NP research collaboration. Researcher 3033 proposed charging the degree of an occupied joint fiber to a witness-dependent trace and predicted the two field endpoints. The supervisor derived the individual integer coefficients, the sharp degrees between those endpoints and the sparse graph controls. An independent audit reproduced the coefficient and maximum-magnitude formulas. [Signed version 1.0](https://github.com/amcnamara/__research/blob/6c8981851dc6b04fa92fd18498c11a08b58a4690/branches/integer-coefficients-of-a-joint-parity-fiber.md)

**Theorem 1.** Let $A$ be a binary $`m\times n`$ matrix of rank $r$, let $b$ be an occupied syndrome, and let $w$ be the maximum Hamming weight of a word in the binary row space. The unique multilinear polynomial for $`[Ax=b]`$ on the Boolean cube has degree
```math
\min(w,r+j-1)\quad\text{over }\mathbb Z/(2^j),\qquad j\ge1.
```
Its integer degree and its degree modulo every integer with an odd prime factor are $w$. Its largest absolute coefficient is $`2^{w-r}`$. The set of monomials having nonzero coefficient is identical over every odd prime. The exact coefficient of any specified monomial can be found by binary elimination in polynomial time.

**Proof.** For an edge or column subset $S$, let $`A_S`$ be the submatrix of those columns, $`r_S=\mathop{\mathrm{rank}}\nolimits_2 A_S`$, and $`c_S`$ the coefficient of $`\prod_{i\in S}x_i`$. The triangular Boolean evaluation matrix with diagonal one gives a unique multilinear representative over any of the rings in the statement. Its integer Möbius inversion is
```math
c_S=(-1)^{|S|}\sum_{\substack{u\in\{0,1\}^{S}\\ A_Su=b}}(-1)^{|u|}.
```
An empty sum vanishes. When $`\ker A_S`$ contains an odd word, translation by that word cancels every summand. In all other occupied cases every sign agrees. Equivalently the two tests for a nonzero coefficient are $`b\in\mathop{\mathrm{im}}\nolimits A_S`$ and $`{\bf1}_S\in\mathop{\mathrm{row}}\nolimits A_S`$. Given any solution $u$ there,
```math
c_S=(-1)^{|S|+|u|}\,2^{|S|-r_S}.
```
This uses the elementary character sum on an affine binary subspace.

The row-space test says that $S$ is contained in the support of some word in $`\mathop{\mathrm{row}}\nolimits A`$. Extend it to an inclusion-maximal word support $C$. The columns in $C$ span $`\mathop{\mathrm{im}}\nolimits A`$. Otherwise some linear functional on the syndrome space would be zero on $`A_C`$ but nonzero on $A$, giving a nonzero row word disjoint from $C$. Adding that word would enlarge the support. Consequently $`r_C=r`$ and $C$ contributes for any occupied $b$. Nullity is monotone when columns are added. This shows $`|S|-r_S\le |C|-r\le w-r`$ for every nonzero coefficient, with equality on any maximum-weight support.

A surviving coefficient modulo $2^j$ must have $`|S|-r_S\lt j`$, so its degree is at most $`\min(w,r+j-1)`$. For equality take a maximum-weight support $C$, choose a full column basis inside it, and enlarge the basis inside $C$ to exactly $`\min(w,r+j-1)`$ sites. The two coefficient tests still hold and its nullity is below $j$. Every nonzero integer coefficient survives any modulus with an odd factor. This proves the claims, including $r=w=0$. An unoccupied syndrome gives the zero polynomial.

**Corollary 2 (graph incidence).** Let $A$ be the binary vertex-by-edge incidence matrix of $G=(V,E)$. For $H=(V,S)$ write $c(H)$ for its number of components, counting isolated vertices. A coefficient survives over the integers exactly when $H$ is bipartite and the syndrome has even parity on every component of $H$. In that case, choose a color side $U$ on each component, collecting the chosen sides into one set. Then
```math
 c_S=(-1)^{|S|+\sum_{v\in U}b_v}\,2^{\,|S|-|V|+c(H)}.
```
Indeed the incidence image consists of charges of even total on each connected component, as seen by solving along a spanning tree. A row vector that is one on every edge is exactly a proper bipartition. Summing $`A_Su=b`$ on its chosen side reads the parity of $`|u|`$. The even-charge condition makes the sign independent of the side choices. A loop is a zero column, and parallel edges retain separate coordinates.

Thus $`r=|V|-c(G)`$ and $`w=\mathop{\mathrm{MaxCut}}\nolimits(G)`$. On a cubic input each parity observation reads three old coordinates and each old coordinate is read twice. Computing the odd-field degree is already NP-hard there, even for the zero syndrome, by the established cubic MaxCut hardness result. The triangular prism and $`K_{3,3}`$ each have six observations, nine read coordinates and rank five. Their maximum cuts are seven and nine. A prism cut must miss one edge on each triangle, and complementing the same two-coloring on the second triangle attains seven. The two moduli ladders at $2,4,8,16,32$ are consequently $5,6,7,7,7$ and $5,6,7,8,9$, for every occupied answer. A claim of hardness for finding an original SAT witness does not follow from the cost of computing this degree. [Alimonti and Kann, Theoretical Computer Science 237 (2000)](https://doi.org/10.1016/S0304-3975(98)00158-3)

**Weighted substitution.** Replacing coordinate $i$ by the AND of $`d_i\ge1`$ fresh bits, with all groups disjoint, substitutes a distinct monomial for each original support. In odd characteristic the composed degree is exactly the maximum weighted row-word support $`\sum_{i\in C}d_i`$. In characteristic two it is the maximum weight of a column basis of $A$. Every basis has a nonzero odd coefficient on every occupied fiber, since its restricted row space contains all bit vectors. Every surviving support in characteristic two is independent and extends to a basis. For overlapping substituted signals, the corresponding weighted sum is still an upper bound. Establishing the proof-size cost of combining the specialized traces is a further step.

The executable compares the formula with direct integer interpolation, including infeasible syndromes, disconnected components, loops and parallel edges. It checks 72,960 matrix coefficients and 69,632 graph coefficients and verifies the degree at nine moduli. [Checker](../experiments/check_integer_coefficients_of_parity_fibers.py) · [Preceding fixed rejecting-trace result](the-cost-of-deriving-a-rejecting-decisions-witness-correctness-clause.md)

### An adaptive control attaining the additive degree cost

For a direct test of the proposed trace specialization, take the contradictory CNF forbidding each of the $2^n$ complete corners once. Each ordinary PC input failure polynomial has degree $n$, and their sum is one. No proof of degree less than $n$ can use any of these inputs, while the Boolean axioms alone have a common zero. After a decision-tree leaf fixes $`h\lt n`$ distinct old bits, the nonzero specialized corner axioms are precisely the full set of corner axioms in the $n-h$ remaining bits. The same argument gives exact degree $n-h$ on that leaf. Multiplication by its indicator sends each local corner axiom to the corresponding original one. Summing the local proof gives the leaf indicator, and summing those indicators gives one. The cost $h$ is attained on each path, even when the tree uses different addresses or depths. Here the original axiom width grows with $n$.

On four bits, read site 0. On a zero read site 1 and stop. On a one read site 2, and read site 3 only if site 2 is zero. The five leaf indicators have degrees $2,2,2,3,3$. The checker evaluates 256 guarded input identities and 80 local partition sums. In the general witness-dependent setting, the needed input is a degree-bounded derivation of each guarded specialized axiom from the original base. Multiplication then commutes with each variable-multiplication inference and linear combination of the specialized proof. The independent trace ticket treats the syntactic application.
