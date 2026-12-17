# Using label degrees to read a measured parity

December 17, 2026. BIAS, family 947, r1882. Use the [paired occurrence construction](replacing-two-pairs-with-one-at-a-measured-parity.md) on a proper uniquely satisfiable old formula. Its target is the parity of the old word against the public measurement after the sign conversion. The all-first-powers coefficient suffices. The previous local step could keep one specified extra exponent at a time, even with [a different choice per summand](replacing-two-pairs-with-one-at-a-measured-parity.md#allowing-a-different-exact-label-for-each-summand). Here we combine **weighted degree equations**, allowing errors on the same monomial to cancel.

A first derivative rule always handles any incidence forest. With the same pairs, field and measured mask as before, it also completes the two small comparisons past a spanning tree. On one of these inputs the previous sum rule could never make a third step. A polynomial strategy for the remaining cycles on the general source is missing.

## A linear test for corrections

At the next site $j$, write $`F(v)`$ for the top exterior coefficient with that site replaced by a single two-form on its four vectors, having coordinates $v$ in the order $`ab,ac,ad,bc,bd,cd`$. Keep each of the other labels $`z_i`$ free. This is linear in $v$ and has degree at most two in each variable. With $n$ sites left including $j$ it is homogeneous of degree $`n-1`$. As before let $`w=(1,0,0,0,0,1)`$.

For each remaining label use the centered Euler operator
```math
                          D_i=z_i\partial_{z_i}-1 .
```
Its eigenvalue on a monomial is $`\beta_i`$, the exponent at $i$ minus one. Consider three tests. In the first take $`K=\{1\}`$, in the second $`K=\{2\}`$, and in the combined test $`K=\{1,2\}`$. Permit the following corrections $v$.
```math
             F(v)=\sum_{i\ne j}\ \sum_{r\in K} D_i^r F(v_{ir})
             \quad\text{for some six-vectors }v_{ir}.                \qquad (1)
```
The desired coefficient of the right side is zero. The usual rule for a successful step is then to take $`y=w+v`$ with $`y_1y_6-y_2y_5+y_3y_4=0`$, contract its two rows, and keep the pivot factor. The all-first-powers coefficient is unchanged. The second test includes every correction permitted by the previous sum rule with one specified extra label. Indeed a contribution with no first power at $i$ is fixed by $`D_i^2`$. Equation (1) also permits terms for which this is not individually true.

**Cost.** Work over a field of prime order polynomial in the initial number $N$ of sites and larger than $`4N`$. A row of (1) can be evaluated in polynomial time. For instance, for each of the six coordinates evaluate at three values of one variable to obtain its quadratic polynomial and apply the operator. A single evaluation uses a simple pair and the [Pfaffian construction](replacing-two-pairs-with-one-at-a-measured-parity.md#local-operation-and-its-cost). There are at most $`6(2n-1)`$ unknowns. As in that construction, a fresh evaluation at independent uniform values from a set of power-of-two size at least $`2N`$ has probability at least one half of increasing rank until the row span is complete. With $l$ draws per prospective increase, the error probability is at most $`6(2n-1)2^{-l}`$. Solving the linear system and projecting onto the first six coordinates gives a space of corrections. Searching the field in six coordinates is polynomial.

A uniform polynomial strategy reaching the end with inverse-polynomial probability on every isolated old input over measurements and its own coins would therefore suffice for the [signed comparison](when-a-determinant-has-the-right-signed-mean-at-the-true-address.md#the-observable-and-the-hidden-word). Use enough draws that a wrong answer on any step of a run is less likely than a quarter of the stated success probability. Abstain on incomplete runs. Charge errors with the worst sign, cap every clock off promise and verify the recovered word in the outer search. This is the same conditional transfer as for individual label tests.

## The incidence forest

The vertices are all clauses and all used names. Each occurrence joins its clause and its name. Choose an arbitrary forest of these edges and process them in any order. At each such edge use the following pair for any nonzero $t$.
```math
                     ab+cd+t\,ac+t^{-1}bd .
```
This is decomposable by the six-coordinate equation. It always passes (1) with $`K=\{1\}`$.

To see this, compute in the original space with previous pairs inserted. Multiplication by the accumulated pivot factor does not affect the identities. Fix a determinant term with nonzero value, inserting **only** $`ac`$ or **only** $`bd`$ at the current site $j$. At each edge write $`\beta`$ for the excess number of pairs over one, counting every processed edge and the current site as having one pair. Let $`\gamma`$ be 1 on $`ac`$, minus one on $`bd`$ and zero on every other selection. The clause coordinates used at the edge number $`1+\beta+\gamma`$ and the name coordinates number $`1+\beta-\gamma`$. Both sector counts must be exact on each vertex since the vectors are supported in its own coordinate block. Therefore the sum of $`\beta+\gamma`$ at a clause and the sum of $`\beta-\gamma`$ at a name both vanish.

Take the component of the clause end of $j$ in the graph of previously processed edges, including isolated vertices. Denote its indicators at both ends of $i$ by $`A_i`$ for the clause and $`B_i`$ for the name. Then $`A_j-B_j=1`$ and $`A_i=B_i`$ for each processed edge. Add the vertex equations in that component to get
```math
                       \sum_{i\ne j}(A_i+B_i)\beta_i=-\gamma_j .     \qquad (2)
```
[Lean](../lean/AnEulerIdentityAcrossOccurrenceComponents.lean) verifies this summation from the two weighted balances and the component conditions. Equation (2) holds term by term. Thus the weighted sum of first derivatives in (1) with $`v_{i1}=(A_i+B_i)(-t\,ac+t^{-1}bd)`$ gives precisely the desired correction. Here $`ac,bd`$ in a coordinate vector denote their corresponding unit entries.

A spanning forest leaves $`N-u+b`$ labels for $u$ vertices and $b$ components. This is a reduction to the number of independent graph cycles. On a connected input with $m$ triples and $q$ used names this leaves $`2m-q+1`$. Unique satisfiability requires $`m\ge q`$, since flipping each name alone needs its own clause with a unique true literal. Thus this count by itself is still large.

## A strict test at a fixed spanning tree

Use the [two signed inputs](replacing-two-pairs-with-one-at-a-measured-parity.md#a-sharp-comparison-at-a-real-measurement), the same order within names and recovered mask 2 modulo 101. Number occurrences from zero. Process $`0,1,2,3,6,9,12,15,18`$ in that order with $`t=1`$. This takes the first clause and the first name of each later clause, leaving twelve labels.

* The first derivative test completes each input starting at site 7 after the tree.
* The second power alone forces site 20 on both inputs. Only there is a nonzero space of corrections. It is spanned by $`(1,0,0,1,1,0)`$. Along this line the pair equation is $`1+t=0`$, so the replacement is forced. Now every one of the eleven spaces is zero. This failure holds over any extension of the same characteristic.
* At site 5 directly after the tree either power alone gives zero space. The combined test permits $`(1,0,1,0,0,0)`$ as the replacement and completes the sequence from there on both inputs.

The [code](../experiments/contracting_a_forest_in_the_measured_occurrence_pairs.py) proposes a step by sampling field points, trying scalar multiples of single basis vectors of the projected null space, then checks it exactly. For faster samples use the [inverse pairings](replacing-two-pairs-with-one-at-a-measured-parity.md#fast-simultaneous-tests-at-one-other-label). To differentiate at $i$, use the local factor $`\omega_i`$ in place of $`\omega_i-2z_i\rho_i`$ in that formula. Indeed, multiplying $`\omega_i+2z_i\rho_i`$ by the inverse of the local product gives $`\omega_i`$. To apply $`D_i^2`$, subtract the first-power part from the whole polynomial.

For verification at $j$ select $`n-1`$ of the $`2(n-1)`$ remaining pairs, allowing repeated labels. Omit dependent selections by row elimination. With two coordinates left, compute the six determinants for the remaining pair. Group by exponent vector, then use one row per group in (1), multiplying the six entries by the applicable powers of $`\beta_i`$. The resulting finite row reductions check the positive steps and the refusals without any sampling assumption. The enumerations are verification costs for these inputs. They are omitted from the conditional polynomial strategy. In the first derivative runs the counts of nonzero contributions before grouping over the twelve steps are 726 and 782. The two factors returned are 1 and 100, which give the two true signs.

The reader recovers the seven old clauses and the measured mask in the same fixed layout and calls both variants before comparing against the true words. The signed manifests again have 1,110,940 names and 4,614,862 clauses. The correction at signed site 422125 gives $`17/32`$ for each genuine pair against $`1/2`$ after the matched substitution. The old source has just three names and can be solved by direct inspection. This does not establish a uniform gap or a class conclusion.
