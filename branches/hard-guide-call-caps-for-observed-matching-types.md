# Hard guide-call caps for observed matching types

Consider independent calibrated guide draws with type probabilities $`\mu`$ and a desired law with type probabilities $`u`$. Every positive-mass target type is indexed. There is one freely generatable type (a collection of free types can be pooled). A nonfree type can be reported only if it occurs among at most $`T`$ draws. Once a type is available, allow an exact draw from its target conditional law. This applies in particular when an observed guide sample already has that conditional law. Both probability vectors are known. For $`T\ge 1`$, positive target masses, and positive guide mass on each nonfree type, the optimum full reverse second moment and an exact optimizing rule follow from a single lower convex envelope. Arbitrary stopping, stored parents and randomization are allowed.

## Which reports are possible

Pad early stops to $`T`$ independent draws. For a set A of nonfree types, its availability probability is
```math
 c(A)=1-(1-\mu(A))^T.
```
A report law $`q`$ is possible precisely when $`q`$ is a probability vector and $`q(A)\le c(A)`$ for every such $`A`$. To prove sufficiency, make a node for each observed mask with supply its probability. Connect it to its available types, including the free type. Type demands are $`q`$. The finite flow cut inequalities are exactly the displayed bounds, since every mask can supply a set containing the free type. A flow samples the report conditionally on its mask. Equivalently, the feasible polytope is the convex hull of the priority-order policies that output the first available type. For every linear objective one such order maximizes the reward separately on each mask. At $`h`$ types, at most $`h`$ priority orders suffice for any one feasible law.

Sort the nonfree types by decreasing $`u_{i}/\mu_{i}`$, breaking ties arbitrarily, and denote the cumulative guide and target masses by $`M_{j}`$ and $`U_{j}`$. Exact target reporting is possible iff every nonfree prefix satisfies $`U_{j}\le 1-(1-M_{j})^{T}`$. Indeed, for fixed fractional guide mass, the largest obtainable target mass lies on the linear polygon of sorted prefixes (fill by decreasing ratio). The capacity as a function of guide mass is concave, hence dominates that polygon if it dominates its vertices. Thus the minimum hard cap is the smallest integer satisfying these prefix inequalities. A nonfree type with zero guide and positive target mass makes the reverse cost infinite for every finite cap.

## Optimal full moment when exact reporting is impossible

Plot (0,0), then $`(U_{j},c_{j})`$ for each nonfree prefix, where $`c_{j}=1-(1-M_{j})^{T}`$, and finally (1,1). On each consecutive block of the lower convex envelope let $`a`$ be its slope and set $`q_{i}=a`$ $`u_{i}`$, including the free type in the last block. The optimal reverse moment is
```math
 C_{\min}=\sum_i u_i^2/q_i=\sum_{\text{blocks }B}u(B)/a_B.
```
The same report optimizes all divergences with objective $`\sum`$ $`u_{i}`$ $`\varphi(q_{i}/u_{i})`$ for convex $`\varphi`$ finite on positive arguments.

For feasibility, the constructed prefix masses lie below their capacities, with equality at each hull vertex. Within a block $`q_{i}/\mu_{i}`$ decreases in the sorted order. Across a tight boundary $`j`$ before another nonfree type,
```math
 \frac{q_j}{\mu_j}\ge\frac{c_j-c_{j-1}}{\mu_j}
 \ge\frac{c_{j+1}-c_j}{\mu_{j+1}}\ge\frac{q_{j+1}}{\mu_{j+1}} .
```
The middle comparison is concavity. The sorted-prefix argument now applies to $`q`$ itself and proves all cuts. For optimality choose one subgradient of $`\varphi`$ at each distinct block slope. These subgradients increase along the hull. For any feasible $`q'`$ the dot product of these subgradients with $`q'-q`$ is nonnegative by summation by parts, since every strict increase is at a tight prefix where $`q'`$ has at most the mass of $`q`$. Convexity proves the claim. Coarse graining a full word by its type gives the type cost as a lower bound by Cauchy–Schwarz. Exact conditional filling attains equality. These claims require the specified calibrated finite interface. The rational algorithm uses polynomially many arithmetic operations in the type count for the envelope. Its mask-flow implementation enumerates masks and its rational powers may have bit length proportional to $`T`$.

## A rare sector despite complete edge coverage

Use the three coarse sites of a directed cycle cover, with all six stretched off-diagonal arcs and one private optional $`k`$-diamond excursion at each site. A fixed site has $`B=1+2^{k}`$ choices. A transposition has $`B`$ choices and each of the two oriented three-cycles has one. There are $`M=B^{3}+3B+2`$ covers. A physical offspring assembled from two parents can use a coarse off-diagonal arc only when a parent uses that entire arc (the private subdivision vertices have their loops and path edges). It can fix a coarse site only when a parent fixes it, since this requires the self-loop or the entrance to its private excursion. The induced coarse permutation thus belongs to the union of the two parent permutations. In $`S3`$ every two distinct permutations differ on a single nontrivial alternating cycle, so the only such permutations are the parents themselves. This persists through an unlimited number of two-parent exchanges.

The free parents are the identity with no excursions, two identities taking all excursions using complementary diamond routes, and the two coarse three-cycles. They cover all edges. They generate every identity decoration: switch individual diamond choices between the fully routed parents, then exchange a whole private excursion with the empty parent independently at each site. Thus the uniform conditional even law is available for free. Grant the guide odd mass $`e=k\delta^{2}`$, split evenly across the three odd types, with the uniform conditional witness within each type, where $`\delta=3B/M`$. The common part can have the uniform conditional even law. The first observed odd witness has its exact target conditional law given oddness. Put
```math
 h=1-(1-e)^T,\qquad z=\min(\delta,h).
```
Then the best full *witness* moment is exactly
```math
 1+\frac{(\delta-z)^2}{z(1-z)}.
```
Every output with odd mass $`q\le h`$ pays at least the two-sector cost. For attainment keep the first odd draw, outputting it with probability $`z/h`$ if one appeared. Otherwise sample the free even law. In particular the minimum exact cap is the least $`T`$ with $`(1-e)^{T}\le 1-\delta`$, asymptotic to $`1/(k\delta)`$. Already at $`T=1`$ the excess moment is asymptotic to $`1/k`$. Conditional filling gives the identical statement for a joint law with these specified sector masses. The balanced physical compiler uses independent uniform witnesses inside a further random acceptance procedure; a cap for one uniform witness does not assert the same hard cap for that complete procedure.

The verifier constructs the proper ternary matching encoding of the single-diamond graph, exhausts its 38 witnesses and prices the conditional fills exactly. It checks arbitrary unequal guide/target laws through six types using the gradient against every priority vertex, alongside an independent exact flow for the claimed report. [Cap optimizer](../experiments/hard_caps_on_observed_matching_types.py) · [Rational selector](../experiments/selecting_observed_matching_types.py) · [Reproducer](../experiments/check_hard_caps_on_observed_matching_types.py) · [Matching encoding](../experiments/alternating_cycles_on_diamond_matching_guides.py)
