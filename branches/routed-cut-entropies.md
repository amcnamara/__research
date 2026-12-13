# A hard Ising posterior when every source word attains the same minimum

In a signed cut energy, regard positive edges as capacities and negative edges as demands. A simultaneous routing of each demand along positive edges, respecting capacities, certifies nonnegative energy on every cut. Even with explicit private length-two routings and a constructive minimum extension of **every** source word, a posterior bit can encode SAT. The finite-temperature statement holds on a planar graph with fields, or in zero field with a reference whose deletion restores planarity. The associated homogeneous square-noise instances also give a hard bit among uniformly chosen minimum-Hamming physical errors. Their *projections* need not be uniform over the source inputs.

## A tight path and its effective terminal interaction

Write \(\delta_{xy}=1[x\ne y]\). For two data terminals and a private center use the three-edge cell
\[
 E(x,c,y)=\delta_{xc}+\delta_{cy}-\delta_{xy}.
\]
Its negative edge has an explicit route along its two positive unit edges. Its cost is two precisely when the terminals agree and the center is opposite. All other costs are zero. In particular \(c=x\) attains zero for all terminal choices. At inverse temperature \(\beta>0\) put \(t=e^{-\beta}\). Summing the center gives terminal weight \(1+t^2\) for equal bits and 2 for unequal bits. Write \(Q=2/(1+t^2)>1\). Join two copies in series with one additional private intermediate terminal. Summing all three hidden bits gives equal-to-unequal terminal weight ratio
\[
                     B=\frac{1+Q^2}{2Q},\qquad 1<B<Q .
\]
Every endpoint pair of the series also admits an explicit zero-cost filling. At \(t=0\) the weights are counts of minimum fillings, with primitive weights \(1,2\) and series weights \(5,4\), respectively.

## A planar clause program with equal terminal minima

Take the guarded positive planar exact-one instance with \(d\) source variables, \(m\) triples, and marked bit \(g\). The guard-zero sector contains one satisfying word. The guard-one sector contains $`2^q\#\mathrm{SAT}(F)`$ satisfying words. Its satisfying dummy is supplied. [Parsimonious planar source and guard](polyhedral-dimer-completion.md)

In a clause on \(x,y,z\), put one tight cell on each of its three pairs. For each of its three occurrences put one two-cell series between the variable and a zero reference. All internal sites are private. Use \(R\) independent copies of each such cell or series, sharing only the named data variables and, optionally, one reference. Replacing each embedded clause star by its triangle preserves planarity: use two close tracks along each incidence and connect the three pairs around the former clause site. Parallel copies and their private centers fit in the corresponding narrow bands. Each unary series with its own reference fits at a variable. Three versions of this statement have different input formats.

* Distinct zero-pinned reference endpoints preserve planarity of the *whole* graph. They may also be given finite identical fields of strength \(h>0\) favoring zero, using a new endpoint per series copy. After summing it the series bias is \(B_h=(B+e^{-\beta h})/(1+B e^{-\beta h})\), which lies strictly between one and \(B\). All microscopic field terms are nonnegative and their preferred values have zero cost for every input.
* Identifying the reference endpoints to a single unpinned site \(r\) gives a zero-field signed cut graph with a planar graph after deleting \(r\). Read source bits relative to \(r\). The two simultaneous complements have equal weight. No planar embedding of the identified graph is required.
* In either version the route certificate is explicit, including for all parallel copies. Each negative occurrence uses its own center and two private positive spokes. Gauging any chosen zero-cost lift to the all-zero state only moves the negative side of each triangle: a zero-cost local labeling produces exactly one negative and two positive unit signs. The routing continues within that same triangle. For fixed repeated endpoints all parallel copies of their direct edge have the same sign under the gauge.

For the pinned or relative versions, if the clause has \(k\) true data bits, its one-copy effective weight up to a common positive factor is
\[
                         Q^{k(3-k)} B^{3-k}.
\]
Replace \(B\) by \(B_h\) for private finite fields. The \(k=1\) weight exceeds each competing weight by a factor of at least \(B\), or \(B_h\) respectively. In particular every satisfying source assignment has exactly the same weight. The total weight of all nonsatisfying source assignments divided by that of a single satisfying assignment is at most \(2^dB^{-R}\). The guard marginal differs from
```math
       \frac{2^q\#\mathrm{SAT}(F)}{1+2^q\#\mathrm{SAT}(F)}
```
by at most this quantity. Any fixed \(0<t<1\) and target error \(2^{-q-4}\) require only \(R=O(d+q)\), with a constant depending on the local parameters. Yet for **every** one of the \(2^d\) data assignments, choose all finite-field references zero, all series middle terminals zero, and every private triangle center equal to its first endpoint. The resulting energy is zero, the global minimum.

At \(t=0\) the unnormalized minimum-filling counts per clause for occupancies \(0,1,2,3\) are \(125,400,320,64\). The clause spectrum follows by multiplying the direct weights 1 or 2 and the series weights 5 or 4. Thus the same decision gap holds under the uniform law on complete minimum states. More strongly, if \(2^d(4/5)^R<1/2\), division of the total minimum-state count by \(400^{Rm}\) and rounding to the nearest integer recovers the exact number of satisfying terminal assignments. Divide by an additional factor of two if a single unpinned reference was used. The count and divisor have polynomial bit length. Source feasibility at minimum is trivial on these inputs, while its multiplicity depends on the source word.

## Transfer to the actual square errors

Use the relative version with one reference and print its signed pair terms using the all-ones-star square construction. A positive unit edge gives a reward for equal phases and a negative one for unequal phases. The score is a constant minus \(E\), the sum of the tight-cell energies. No signed Ising field is needed in this pair program. The extra reference loop, repeated \(T\) times, chooses the absolute reporting convention without changing the microscopic minimum. The balanced event pairs, bracket spectators, odd routing and independent lightest-rim completions are those in the [physical square-noise proof](uniform-star-square-noise.md).

Explicitly, with \(\rho=p/(1-p)\), \(K=(1+\rho^4)/(2\rho^2)\) and \(\eta=(1+\rho^4)/2\), the marginal law on the signed-network data and private centers in relative coordinates, together with \(z_r\), has unnormalized weight
\[
                         K^{-E}\eta^{Tz_r}.
\]
Each unit reward costs two event crossings, with minimum cost smaller by two when earned. Consequently, after minimizing spectators and physical rims, the conditional minimum Hamming weight is a constant plus \(2E\). The reference loop contributes the same microscopic minimum for either orientation. Thus **every original source assignment**, including those violating clauses, has a constructible full physical minimum-Hamming lift. This conclusion concerns existence, with the signed-network hidden bits chosen as above. It does not supply a uniform draw from the complete set of physical minima.

At \(p=1/3\) use \(t=1/K=8/17\), giving \(Q=578/353\) and \(B=458693/408068\). Choose \(R\) with \(2^dB^{-R}\le2^{-q-4}\) and \(T\) with \((17/32)^T\le2^{-q-4}\). Then the absolute physical \(g\)-strand query differs from the displayed guard fraction by at most \(2^{-q-3}\). As in the cited physical proof, the squares cover all sites of a simple cubic polyhedron, have homogeneous noise, and all star checks are one.

Now hold the printed graph, face observations, \(R\), and \(T\) fixed and take \(p\downarrow0\). A finite conditioned word law proportional to \(\rho^{|w|}\) converges exactly to the uniform distribution on the minimum-Hamming compatible **physical** words. At the same time \(K\to\infty\) and \(\eta\to1/2\) in the exact marginal. The relative signed-network law therefore becomes uniform on its full zero-energy states, and the wrong reference probability becomes \(1/(1+2^T)\). After projection to just the original source variables the occupancy weights are precisely the minimum-filling counts \(125,400,320,64\), raised to \(R\) and multiplied across clauses. The previous choices suffice since \(5/4>B(8/17)\). Hence estimating that one physical error bit to additive \(1/4\) under uniform minimum-Hamming sampling on every such supplied-minimum input puts SAT in BQP for a uniform bounded-error quantum estimator. The same implication holds at the original fixed \(p=1/3\). Neither estimator has been constructed on the full image.

## Equality components and a constructive temperature boundary

For an unpinned zero-field spin law, a dummy-aligned equality-component representation first selects a random partition, then assigns independent fair bits to its blocks, in coordinates gauged by the dummy. Equivalently its weight is a nonnegative combination of indicators for respecting the within-block equalities; the normalization of each partition can be absorbed into its coefficient. Pinning the reference afterwards gives the corresponding relative-bit law. The reference is included among the partition sites.

The all-zero word respects every partition. The other maximizers must respect every partition with positive coefficient. They are therefore exactly the unions of blocks of the join of these partitions. In particular the maximizers form a binary linear space after the dummy gauge. Moreover any specified relative bit disagrees with its dummy value with probability at most one half: it never changes if the two sites share a block and otherwise is fair. Both properties hold for arbitrary correlated choices of the random partition.

On the routed hard graph, choose distinct terminal values in a direct cell and fill the full word at zero energy. Changing only its private center leaves the energy zero. The XOR of these two words flips only this center from the global all-zero configuration and costs two. The zero-energy set contains zero and fails linear closure, so no translate of it is linear. This rules out every such microscopic signed-spin mixture in every ground gauge at each positive inverse temperature, on YES and NO. Projecting away private sites can erase this support obstruction. Nevertheless on YES the marked *source* change has probability \(1-o(1)\) for growing padding and the supplied satisfying dummy, so projected laws from dummy-aligned equality components still have total variation error at least \(1/2-o(1)\). This is a statement about the signed spins and their indicated marginals, without imposing an unproved partition interpretation on all physical qubits.

A signed routed triangle can itself admit an exact nonnegative expansion. Give the two spokes strengths \(a,b>0\) and the negative demand \(d\in[0,\min(a,b)]\). Relative to trivial-cut weight one, the weights of singleton cuts at its two terminals and its center are
\[
 U=e^{-\beta(a-d)},\qquad V=e^{-\beta(b-d)},\qquad C=e^{-\beta(a+b)}.
\]
There is an equality-component expansion **exactly when** \(U+V\le1+C\). Necessity follows from nonnegative correlation of the terminal spins, whose numerator is \(1+C-U-V\). For sufficiency assign coefficients \(C,U-C,V-C,1-U-V+C\) to the partitions respectively free, isolating the first site, isolating the second site, and joining all three. They reproduce every weight and are nonnegative.

For \(d>0\) and both spokes strictly stronger than the demand, put \(A=a-d,\ D=b-d\). The condition is
\[
             (e^{\beta A}-1)(e^{\beta D}-1)\ \ge\ 1-e^{-2\beta d}.
\]
The left side is strictly convex, starts with zero derivative and grows without bound. The right side is strictly concave with positive initial derivative and bounded above. There is exactly one positive critical inverse temperature and the representation holds from that point onward. If even one spoke is tight, it fails at all finite positive inverse temperatures. At \(d=0\) it holds at all temperatures.

A product of factors possessing these expansions also has one: multiply the indicators by joining their partitions. A tractable terminal inference rule is available even if some individual cells fail the test. Sum every private center first, producing equal/unequal terminal weights \(1+C,\ U+V\), and multiply parallel effective interactions. Signed changes of terminal coordinates make all the summed bonds attractive precisely when the relative preferred signs are consistent on cycles; find such a gauge by graph traversal. In the homogeneous fixed-strength zero-field case this gives the ordinary ferromagnetic Ising approximate sampler on arbitrary-width graphs, and an exact local draw restores each center conditional on the sampled endpoints. A reference spin can be set to zero by global complementation. On a terminal tree, arbitrary signs and rational weights give exact conditionals directly: choose a fair root and draw children successively in their actual equal/unequal weight ratios; the free subtree partition is independent of the parent orientation. These algorithms concern the terminal factor graph. They permit negative microscopic edges and do not require a dummy-aligned representation of the entire microscopic distribution. [Guo and Jerrum, *Random Cluster Dynamics for the Ising Model Is Rapidly Mixing*](https://arxiv.org/abs/1605.00139)

Run the finite controls with the following command.

    python3 experiments/routed_cut_entropies.py
