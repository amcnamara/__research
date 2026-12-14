# A smallest unsplit rejecting core with both nonplanar matroid minors

**MLM-CYCLE.** For every $`n\ge5`$ there is a strict, unsplit deficiency-one core on $m=n+1$ binary sites that rejects, with completed local-normal matroid containing all four minors $`M(K_{3,3}), M^*(K_{3,3}), F_7, F_7^*`$. Six sites is the smallest possible for the simultaneous $`K_{3,3}`$ minors in a strict core. The restricted alternating rank tends to infinity.

Let $`e_0,\ldots,e_{n-1}`$ denote binary coordinate vectors, indices cyclic. Require $`y_i=0`$ or $`y_{i+1}=1`$ at every cycle site. Add one site requiring $`(p^T y,q_n^T y)\ne(0,0)`$, where
```math
 p=e_0+e_2,\qquad q_n=\mathbf1_n+(n\bmod2)e_2.
```
Both masks have even weight and their supports cover every coordinate. The implications leave only $`0,\mathbf1_n`$, and the readout rejects both. This specializes the even-length construction of OM and extends it to odd lengths. [Cycle construction and offset classification](offset-markings.md)

A nonempty proper selection $J$ of the cycle sites has rank $`|J|+c(J)`$ where $c(J)$ is its number of cyclic intervals. If the readout is included and $`1\le|J|\le n-2`$, two intervals already supply rank at least $`|J|+2`$. For one interval its coordinate union has size $`|J|+1\lt n`$, and at least one readout mask lies outside that coordinate span because the masks cover all coordinates. The readout alone has rank two. Therefore every nonempty subset of at most $m-2$ sites has rank at least its size plus one. Deleting any one site leaves rank $n$, as does the full set. This proves strict deficiency one and the absence of any usable tight subset. The restricted alternating form is the cycle adjacency plus $`pq_n^T+q_np^T`$. The adjacency has nullity one at odd $n$ and two at even $n$ by the period-two recurrence. The readout changes rank by at most two, so the alternating rank is at least $n-4$.

The completed columns are the spokes $`e_i`$, the rims $`e_i+e_{i+1}`$, and $`p,q_n,p+q_n`$, identifying repeats. Write their matroid as $`M_n`$. For $`n\ge6`$ contract $`e_2+e_3`$, thereby identifying $`e_3`$ with $`e_2`$, and shift later indices down by one. The spokes and rims simplify to those of length $n-1$, $p$ maps to itself, and $`\mathbf1_n`$ maps to $`\mathbf1_{n-1}+e_2`$. Thus $`q_n`$ maps to $`q_{n-1}`$ and the simplification of the contraction is $`M_{n-1}`$. It suffices to certify the rank-five seed.

## Exact certificate at six sites

Use integer masks with bit 0 equal to $`e_0`$. The completed ground set at $n=5$ is
```math
 \{1,2,3,4,5,6,8,12,16,17,24,27,30\}.
```
In each row contract the listed set, retain the ordered columns shown, and delete all other columns.

| Target | Contract | Retain |
| --- | --- | --- |
| $`M(K_{3,3})`$ | empty | $`1,2,8,\ 5,6,12,\ 24,27,17`$ |
| $`M^*(K_{3,3})`$ | $2$ | $`3,6,5,\ 16,12,30,\ 17,8,27`$ |
| $`F_7`$ | $1,12$ | $3,8,6,17,24,27,30$ |
| $`F_7^*`$ | $1$ | $3,6,8,12,17,27,30$ |

For the first row take the two vertex classes to be $`\{1,2,8\}`$ and $`\{0,4,25\}`$ labelled by vectors. Their pairwise sums, in right-vertex-major order, are the nine listed columns. The five nonzero vertex vectors are linearly independent, giving the ordinary reduced incidence representation of $`K_{3,3}`$.

For the second row, remove bit 1 in the quotient by column 2. The three triples become
```math
 (1,4,5),\quad(16,12,28),\quad(17,8,25).
```
The third row of this $3$-by-$`3`$ grid is the XOR of the first two; each row and column sums to zero. Its rank is four because $1,4,16,12$ are independent. Thus its evaluation row space is the full four-dimensional even-subgraph space of $`K_{3,3}`$ on these nine labelled edges, giving the cographic representation.

For the third row the seven retained columns have distinct nonzero images in the three-dimensional quotient, giving the Fano plane. For the fourth row quotient by bit 0. The seven images are distinct and all have dot product one with mask $26$. In dimension four these are an affine hyperplane with one point missing. Every such punctured affine hyperplane represents $`F_7^*`$. Indeed the matrix with columns $(1,v)$ for the seven nonzero $`v\in\mathbb F_2^3`$ has rank four, and its rows are orthogonal to the rows of the matrix of Fano columns $v$, since single coordinates have four ones and pairs of distinct coordinates have two common ones. An affine relabelling of the hyperplane extends to a linear change of ambient coordinates.

The rank of $`M(K_{3,3})`$ is five, whereas the rank of the full completed matroid of any strict deficiency-one core on $m$ sites is $m-1$. Hence the six-site seed achieves the minimum. These four minor certificates exclude the graphic, cographic and regular promises simultaneously. Every member and every offset in the displayed family is still decidable in $O(n)$ Boolean state transitions: fix $`y_0`$, scan around the cycle checking each adjacent allowed pair, and retain the previous bit and two running readout parities. Check the closing pair and readout at the end. Retaining predecessors recovers a witness. Because the displayed offset rejects, the unique rejecting offset coset is also known by the general classification. [Graphic solver](graphic-local-normals.md) · [Cographic solver](cographic-local-normals.md) · [Offset cosets](affine-offsets.md)

The [independent checker](../experiments/mixed_local_minors.py) compares every subset rank in the two nine-edge certificates with a graph and its dual, checks the two Fano certificates by dependencies, tests the contraction recurrence, and exhausts all nonempty site-subset ranks and assignments for $`5\le n\le12`$. It verified 1,280 minor subset ranks, 95 contraction steps through $n=100$, 16,312 site-subset ranks and 8,160 assignments.

**The active objective at the rejecting offset.** The i-th implication hole has four times its indicator equal to $`1-\chi_{e_i}+\chi_{e_{i+1}}-\chi_{e_i+e_{i+1}}`$. The singleton frequencies telescope. The extra site contributes $`1+\chi_p+\chi_q+\chi_{p+q}`$. Thus only the n rim frequencies and the three probe frequencies are needed. All belong to the even-weight normal space; the rims alone span it and have rank n−1. Even if one retains repeated coordinates, the evaluation code on this list has codimension four. Binary elimination gives four checks. A sixteen-state minimum-cost syndrome table finds the optimum over this code in O(n) state updates after the checks have been computed. Translations change phases but preserve the frequency list and the same computation. Hence the four forbidden minors in the completed normals can coexist with only four constraints on the *active objective* at every rejecting offset, independently of n. This calculation uses [CLN-ENERGY](cographic-local-normals.md) and does not claim all accepted offsets have the same cancellation.

Removing the final two-readout site leaves a planar wheel as a graphic realization: spokes have normals $`e_i`$ and rim edges have normals $`e_i+e_{i+1}`$. A planar graphic matroid is cographic by planar duality. Thus the family also tests the strength of allowing one completely unrestricted extra site over a cographic base. The optimal-parity algorithm recovers all-offset feasibility by this general route. [One arbitrary site via parity](cographic-parity.md)
