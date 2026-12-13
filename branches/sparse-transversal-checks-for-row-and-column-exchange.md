# Sparse exact-one checks for row and column exchange

On an \(r\times r\) Boolean matrix, a permutation check accepts when precisely one of its \(r\) cells is selected. For every \(r\ge2\) an explicit family of \(O(r\log r)\) distinct permutation checks has exactly \(2r\) accepted matrices: the full rows and the full columns. Every cell occurs in the same \(O(\log r)\) number of checks. A separate independent-uniform family of the same asymptotic size rejects a fraction proportional to the Hamming distance from these solutions, capped at a constant. The latter conclusion also controls approximate intermediate words through arbitrarily many parent exchanges.

## Deterministic checks with equal incidence

Work modulo \(r\). Include the cyclic diagonals \(D_k=\{(i,i+k):i\in\mathbb Z_r\}\). Any solution contains one cell \((x_k,x_k+k)\) of each. For each \(k\) we will enforce \(x_{k+1}\in\{x_k,x_k-1\}\).

Properly color the cycle on the row indices with at most three colors. In each color class index the names by binary addresses. Use as reserved sets \(J\) the class itself and each slice on which a single address bit has a prescribed value. Every \(J\) is an independent set in the cycle. For each \(j\notin\{i,i-1\}\) some \(J\) contains \(j\) and neither \(i\) nor \(i-1\). At most one of the latter two has the color of \(j\), and one address bit separates it when needed.

Swap every pair \(j,j+1\) with \(j\in J\), then shift all images by \(k\). This is a permutation because the swaps are disjoint. If \(x_k=i\) and \(x_{k+1}=j\notin\{i,i-1\}\), the corresponding check contains both selected cells. On the resulting cyclic walk all increments are zero or minus one, and their sum is zero modulo \(r\). Either every increment vanishes, giving a row, or all are minus one, giving a column. Conversely each such word meets every permutation once.

The templates give at most \(r[1+3(1+2\lceil\log_2r\rceil)]\) checks. Deduplication retains complete orbits under column shifts. Every orbit has size \(r\) and uses every cell exactly once. The construction takes polynomial time and uses no auxiliary Boolean variables. [Explicit builder and exact cube checks](../experiments/check_sparse_transversal_controls.py)

## Soundness on every Boolean matrix

Draw \(m=\lceil12880r\log r\rceil\) independent uniform permutations, with natural logarithms. With probability tending to one, every cell occurs at most \(2m/r\) times and, simultaneously for every selected set \(S\),
```math
 \frac{\#\text{ failed checks}}m\ \ge\ \frac1{320}\min\{1,d(S)/r\}.
```
Here \(d(S)\) is the least symmetric-difference distance to a full row or column. At growing \(r\) all sampled permutations are distinct with probability tending to one by the birthday bound against \(r!\).

Write \(s=|S|\), \(h\) for the largest line occupancy, and \(t=s-h\). Then \(d=r-s+2t\). Let \(X\) be the number of selected cells hit by one uniform permutation. The number \(K\) of compatible unordered selected pairs (different rows and different columns) is at least \(st/4\). Indeed the heaviest line and the outside cells give \(K\ge(h-1)t\). Each cell has at most \(2h-2\) incompatible partners, giving \(K\ge s(s+1-2h)/2\). For \(s\ge4\), the first estimate suffices when \(h\ge s/4+1\) and the second when \(h\le (s+2)/3\) and these ranges cover every \(h\). For \(s\le3\) the bound follows by listing \(h=0,1,2,3\) in the same estimates.

If \(r/2\le s\le 2r\), condition on a given compatible pair being hit. Its probability is \(1/[r(r-1)]\). The conditional mean of \(X\) is at most \(2+(2r-2)/(r-2)\le5\) for \(r\ge6\) and for smaller \(r\) use \(X\le5\). The function \(1/\binom{x}{2}\) is convex and decreasing for \(x\ge2\). Sum the Jensen bound over hit pairs, weighting each pair by the reciprocal of the number of pairs hit. This gives
\[
 \Pr(X\ge2)\ \ge\ \frac{K}{10r(r-1)}\ \ge\ \frac{t}{80r}.
\]
The disjoint event \(X=0\) has probability at least \((r-s)_+/r\) by the first moment. Adding shows \(\Pr(X\ne1)\ge d/(160r)\). For \(s<r/2\) the zero-hit probability alone exceeds \(1/2\). At \(s=2r\), the stronger two-hit bound is at least \(1/20\) because \(K\ge r^2/2\). Any larger set inherits every two-hit violation from any one of its \(2r\)-subsets.

For a fixed set, falling below half the proved mean number of failures costs at most \(e^{-m p/8}\), with \(p\) the applicable lower probability. For \(1\le d<r\), there are at most \(2r(r^2)^d\) choices and their summed failure bound is at most \(2r\sum_{d\ge1}r^{-8d}\). For \(d\ge r,\ s\le2r\), use the bound \((r^2+1)^{2r}\le r^{6r}\) for all sets and a union failure bound of \(r^{-4r}\). At \(s=2r\) use the two-hit event itself, covering the larger sets without another union bound. A binomial upper-tail bound at twice the mean, unioned over the cells, proves the incidence claim.

The order \(r\log r\) is necessary for independent uniform checks even for exact solutions. Any unread cell can be removed from its full row to give a spurious solution. With \(m\le(2-\epsilon)r\log r\) for fixed \(0<\epsilon<2\), the expected number of unread cells is \(E=r^2(1-1/r)^m\to\infty\). Two distinct cells on a line have nonpositive unread covariance. For cells on different rows and columns the joint unread probability relative to the product is \([1+(r-1)^{-3}]^m\). Consequently the variance divided by \(E^2\) is at most \(1/E+[1+(r-1)^{-3}]^m-1=o(1)\). This lower bound uses the independent sampling assumption. [Exact small-cube, compatible-pair and coupon checks](../experiments/check_soundness_of_sampled_transversal_constraints.py)

## Consequence for parent exchange

Suppose each new selected support must lie in the union of at most \(a\) parent supports, allowing up to \(j\) extra selected cells outside that union. The initial bank consists of rows. On the exact solutions a previously absent column needs at least \(r-a\) extra cells when \(a\le r\). This is attained by taking one cell from each of \(a\) different row parents and adding the other cells of the desired column. With no extras the minimum arity for the first column is exactly \(r\).

On a sound random family, require every intermediate to violate at most \(b<m/320\) checks. Each lies within \(w=\lfloor320rb/m\rfloor\) of a full line. A parent within \(w\) of a row can supply at most \(1+w\) points to a fixed column. A word within \(w\) of a column needs at least \(r-w\) such points. Thus whenever \(a(1+w)+j<r-w\), no new column neighborhood is reachable, at any round, even with a history-dependent choice of parents and extra cells. The argument concerns the selected logical cells and the exact-one violation count. A reduction that changes how either is scored must price that change separately.

The finite suite exhausts the entire Boolean cube through \(r=5\). At five, 40 deterministic checks read each cell eight times and leave all ten intended words. For weight-five matrices at distances 0, 2, 4, 6 and 8, the respective minimum numbers of violations are 0, 8, 8, 13 and 20.

## Exact loss in proper ternary clauses

Fix any list of \(m\) permutation checks. There is a proper ternary source with \(s=(12r+9)m\) clauses and \(r^2+(3r+3)m\) named bits for which the minimum loss at **each fixed matrix** is precisely its number of failed checks. The same equality holds on minimizing over all remaining names in either of the original junction printers, even with their common anchor fixed. Thus every complete physical word of absolute loss at most \(b\) satisfies the logical distance guarantee above on the sound family. The tolerance here is an absolute number of checks. In particular \(m/s=1/(12r+9)\), so this construction does not supply a constant fractional source gap as \(r\) grows.

For each check introduce its own three Boolean constants. Seven clauses on their three names exclude all patterns except 000. Start two flags \(u,v\) at the first two constants. After reading each cell \(x\) in row order compute three new outputs
\[
    u'=u\lor x,\qquad c=u\land x,\qquad v'=v\lor c .
\]
Four clauses on the two inputs and output of a gate exclude its four incorrect truth-table entries. At the end require \(u=1\) and \(v=0\) with one clause each, padding each by the two distinct positive initial constants. Every clause uses three different names. A zero-loss completion forces the constants and all outputs, hence exists uniquely exactly when the selected count is one. Otherwise the deterministic gate values violate just one final clause. The auxiliaries are private by check, so the minima add. Each cell has eight literal occurrences per incident check, and each auxiliary occurs at most seventeen times. Keeping one gate chain per check gives \(O(r^2\log r)\) clauses in the explicit construction.

For the native equality, fix the matrix and a completion of the source flags. The existing junction identity attains the corresponding ordinary source loss for either anchor value and lower-bounds every native completion by that same loss. Minimizing over the flags proves the assertion for both printers. A restriction on how many logical cells may be imported from outside a parent union still needs to be enforced on those named cells. [Original junction identity](sat-loss-at-five-row-private-junctions.md)

The executable checks enumerate all 34,816 local flag completions at sides two and three. Deterministic and sampled check lists at sides three through five exercise 105,711 source rows and 464,376 literal rows in complete native lifts. [Ternary construction](../experiments/transversal_violations_as_ternary_source_loss.py) · [Exact checks](../experiments/check_transversal_violations_as_ternary_source_loss.py)
