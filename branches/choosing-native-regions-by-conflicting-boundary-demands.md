# Choosing native regions by their conflicting boundary demands

An occurrence test on the printed signed ternary NAE instance can identify regions whose exact boundary feasibility reduces to avoiding explicit pairs of opposite demands. This gives a deterministic satisfying assignment on every signing of the family below. Its ordinary one-row local-lemma test fails for every choice of certificate weights, and exact gluing of the detected regions has residual rank growing linearly. For low-loss search, the number of native failures incurred by omitting regional checks is governed by complete bipartite subgraphs among the omitted checks.

## Recovering regions and their exact boundary loss

Use any collection of disjoint low-occurrence tree contractions, for instance the [projection onto the sites of occurrence at least three](choosing-copy-orientations-after-nae-tree-projection.md). The projection actually preserves the minimum *number* of failed unit-cost native clauses conditional on the surviving variables. For a shared variable appearing oppositely in two rows, the minimum over it of the sum of their failure indicators is the failure indicator of the joined row:
```math
 \min_z\{1[\mathop{\mathrm{NAE}}\nolimits(L,z)\text{ fails}]
             +1[\mathop{\mathrm{NAE}}\nolimits(\neg z,R)\text{ fails}]\}
                 =1[\mathop{\mathrm{NAE}}\nolimits(L,R)\text{ fails}].
```
Only monochromatic lists with the same color give incompatible requirements. In that case exactly one row fails for either value of $z$. Complementing whole rows supplies the opposite occurrences along any chosen tree. Low-use variables left over in a component after contraction can make its joined row true for every kept assignment as in the projection proof. Store the contraction operations to recover a minimizing native word. Coalesce repeated literals *within* a row and discard tautologies, retaining distinct row indices when counting loss.

In the resulting signed rows choose sites called centers, at most one per row. The choice is checkable on the printed incidences. One uniform rule tries each occurring degree and uses all sites of that degree whenever no two share a row. A fixed-order greedy independent set of candidate sites is another admissible choice. A region comprises all rows at one center and their private contraction trees. Keep uncentered rows as additional tests. Normalize the signs by complementing whole rows so the center literal is $z$ in all its rows $`\mathop{\mathrm{NAE}}\nolimits(z,L_i)`$. Here the lists are nonempty. Unary impossible rows, if present, charge one constant failure before this step.

For a fixed boundary assignment let $`I_0`$ and $`I_1`$ index the lists monochromatic in colors zero and one respectively. A nonmonochromatic list creates no demand on $z$. The minimum regional loss is
```math
                    \min(|I_0|,|I_1|).
```
Hence exact feasibility is the conjunction over $`i\lt j`$ of
```math
                         \mathop{\mathrm{NAE}}\nolimits(L_i,\neg L_j),
```
where the negation flips every literal in the second list. A pair test fails exactly for one index of each color. These are the two complementary Boolean resolvents written as one NAE. The calculation applies when boundary lists reuse sites or occurrences. If the result contains opposing literals it is tautological, and repeated identical literals coalesce. In particular the uniform independent boundary law fails each nontrivial projected row on $k$ distinct sites with probability $`2^{1-k}`$.

Apply the constructive local lemma to these pair tests and the uncentered tests. Use their actual intersection graph on the surviving random variables. A feasible assignment lifts by choosing each center against the more numerous monochromatic color and then undoing the tree contractions. With fixed maximum event degree, constant multiplicative slack and the usual product inequalities, the deterministic algorithm is polynomial. Conditional failure probabilities are obtained by counting the at most two forbidden orientations compatible with the current pins. All center pairs can be listed in polynomial time, even for unbounded center degree. [Moser and Tardos, Theorems 1.2 and 1.4 (2009)](https://arxiv.org/pdf/0903.0544)

## Exact conditional loss on any public affine law

For an arbitrary nonempty public affine flat given by binary equations, one can construct a word of loss at most the **exact expected regional minimum**, without counting private fillings. If a center has $d$ incident lists, index a table by $`\{0,1,*\}^d`$. For every entry require precisely the listed zero and one demands, leaving stars temporarily unrestricted. These requirements are only individual signed-bit pins on the public affine flat, however many sites occur in a list. Gaussian elimination returns their exact probability as zero or a power of one half. Along each index in turn subtract the two fixed-color entries from the unrestricted entry, keeping the fixed-color entries. The resulting table is the exact joint law of the monochromatic zeros, monochromatic ones and nonmonochromatic lists. This is finite Möbius inversion, using $O(d3^d)$ arithmetic after the rank tests.

Weight each entry by the smaller number of its two fixed colors. For uncentered rows, add their probabilities of being constant. Linearity gives the expected optimum conditional on the public word, summed over all regions. One can choose the public bits deterministically by repeating this evaluation on each feasible child of the current prefix and keeping a minimum. The final native word has at most the initial expected loss. The cost is $`3^{\max d}\mathop{\mathrm{poly}}\nolimits(L)`$, independent of the number of boundary sites per row, the codimension of the global flat and the number of private fillings. Thus logarithmic center degree suffices for a deterministic gap-word certificate on any such flat. The flat may be the entire cube, or the output of a separate computation of jointly feasible parities. On disjoint unbiased lists of length six at one degree-three center, each of its two demands has probability $p=1/64$. Their mixtures create minimum loss one with probability $1-2(1-p)^3+(1-2p)^3=6p^2(1-p)$, and minimum zero otherwise. For the family below this gives a deterministic bound of $63/655360$ failures per printed native clause solely by conditional means.

## How many omitted checks can cost one failed native row?

At a center, omit a graph $D$ of pair tests on the row indices. Let $b(D)$ be the largest $k$ such that $D$ contains a complete bipartite subgraph $`K_{k,k}`$, taking zero for the edgeless graph. For an assignment passing the retained checks, every pair between $`I_0`$ and $`I_1`$ must belong to $D$. The exact local minimum therefore satisfies
```math
                         \min(|I_0|,|I_1|)\le b(D).
```
If the boundary lists have disjoint site sets and each contains at least two distinct independently assignable literals, the worst-case loss on the retained tests is exactly $b(D)$ for lists with no repeated site. Choose the lists on the two shores of a maximal balanced biclique monochromatically in opposite colors, and make every other list nonmonochromatic. Further constraints outside this region can decrease the realized maximum.

Thus under that local independence hypothesis one failure suffices exactly for $`C_4`$-free omissions (with zero sufficing for the empty graph). This permits order $`d^{3/2}`$ omitted checks at one center of degree $d$. In a $`C_4`$-free graph a vertex pair has at most one common neighbor. Summing neighbor pairs and using convexity gives
```math
 |E(D)|\le d(1+\sqrt{4d-3})/4.
```
For prime $p$, take $p^2$ points and the $p^2$ lines $y=ax+b$ over $`\mathbb F_p`$. Joining incident pairs gives $p^3$ edges on $2p^2$ sites, and any two points lie on at most one of the listed lines. This shows the order of the bound along an infinite family. On arbitrary lists the upper certificate still applies. Detecting four-cycles is polynomial even when the degree grows. An explicit upper bound for larger $b(D)$ can use a maximum matching, or enumerate both shores at bounded degree. If the retained projected tests have a constructive certificate and the sum of regional allowances is below the native NO budget, the lifted word beats that budget. Tree contraction in the first section makes the allowance a bound on the original ternary failures.

## A family recognized directly from the ternary clauses

Fix a prime $`q>11`$. Index centers by $(a,b)$, with integer $`0\le a\le10`$ and $`b\in\mathbb F_q`$. For each center print three width-seven rows indexed by $h=0,1,2$. Beside the center, row $(a,b,h)$ uses the six public sites
```math
                   (h,j,b+ja),\qquad j=0,\ldots,5 .
```
Expand each wide row into a chain of five proper ternary rows using four private twice-used sites. Give the **native ternary occurrences arbitrary literal signs**. After variable relabeling and clause permutation, degree-two contraction recovers width-seven rows with some signed literals, possibly complemented rowwise. The resulting degree-three sites are exactly the centers and never occur together. The public sites have degree eleven. The construction of a witness needs none of the displayed coordinates. Every native scope is distinct. There are $165q$ native rows and $11q+18q+132q=161q$ variables, so at least $4q$ rows lack distinct site representatives in any matching.

Before removing the centers the intersection graph on width-seven rows is regular of degree $62$. Every row has two more rows at its center. In its own layer it meets ten other rows at each of six public variables. Distinct affine functions agree in at most one evaluation position, so none of these neighbors is double counted. Uniform independent spins fail each row with probability $1/64$. If asymmetric product weights $`x_i`$ certified this test, multiplying all inequalities and taking the geometric mean would give
```math
 1/64\le\max_{0\le x\le1} x(1-x)^{62}
                = (62/63)^{62}/63 <1/64.
```
Thus the ordinary product criterion on that intersection graph fails.

After center elimination every pair row has twelve distinct public sites, since its two lists belong to different layers. Each public site occurs in $22$ pair rows, so a pair event has at most $12(22-1)=252$ neighbors. Its probability is $1/2048$. With $x=1/253$, the local-lemma right side is at least $`x(1-x)^{252}>1/(253e)>2/2048`$. The deterministic theorem thus constructs a perfect native word for every signing, with slack at least one half.

For the same partition, one center region exposes eighteen boundary bits and its support has full affine hull. Take each of its three lists nonmonochromatic with at least two entries of each color. All single-site flips of this point still pass. Its projection onto any two lists misses exactly the two opposite monochromatic-demand patterns, since the third list can be made nonmonochromatic. A translation preserving the support must therefore be zero or simultaneous complement on every pair of lists, hence on the entire region. The count function has the same period group, since simultaneous complement always preserves the number of native fillings. The center interaction graph is connected. At position $j=0$ all slopes at a given intercept meet, and at position $j=1$ consecutive intercepts connect through slopes zero and one. The $18(11q)-18q$ copy equations have full rank on the unrestricted region boundaries. The independent regional complement directions have image of rank $11q-1$. The residual rank for exact count gluing on these measured boundary laws is therefore $169q+1$. The local search bypasses this rank for finding a word. Its proof uses existence and reconstructs an actual filling for each chosen boundary. Exact counting and arbitrary native sign systems remain separate. [Regional period calculation](finding-boundary-periods-by-doubling-native-spin-regions.md) · [Finite controls](../experiments/choosing_native_regions_by_conflicting_boundary_demands.py)
