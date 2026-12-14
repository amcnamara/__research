# Uniform measurement probabilities in a clause subspace

A proper 3CNF with $`m>0`$ clauses gives a real matrix with entries in $`\{0,1,-1\}`$ and at most four entries per row. Regard its kernel $S$ over the complex numbers. Its ambient dimension is $N=480m$. On every input one can construct a **rank-at-most-two density matrix** supported in $S$ with all computational-basis probabilities $1/N$. On YES a pure state in $S$ has those probabilities, and can have entirely real signs as amplitudes times $`1/\sqrt N`$. On a gap-NO with at least $`\gamma m`$ unsatisfied clauses, every complex pure state in $S$ has measurement distribution at total variation distance at least $`(\gamma/960)^2`$ from uniform.

The distinction is between keeping and discarding one purifying qubit. The ambient space, its orthogonal projector and an exact purification of the mixed solution are available on both input classes. The constructor for a suitable pure state on every YES remains open.

## Sparse equations with a real three-dimensional solution

A binary sum gate $a+b=c$ uses bits and ordinary integer addition. Use shared zero and one names $O,I$. For each old clause print eight flags, one for each assignment to its three distinct variables. Sum them to $I$ using seven binary gates. For each variable sum the four flags with its bit set to its shared old name, using three more gates. Let $g$ denote the flag for the unique false pattern.

Within each clause use a private copy of Peres's 33 real rays. Take signed coordinate permutations of $`(0,0,1),(0,1,1),(0,1,\sqrt2),(1,1,\sqrt2)`$ modulo sign and scale. With one bit per ray, require at most one bit in every orthogonal pair and exactly $g$ bits in every orthogonal triad. Use one binary gate to sum each of the 72 pairs to a fresh bit, and two binary gates to sum each of the 16 triads to $g$. At $g=0$ every private bit may be zero. At $g=1$ there is no assignment by the Peres theorem. Thus every violated original clause forces a failed gate for any extension of its raw bits. Conversely every satisfying assignment extends. The count is $16+72+32=120$ binary gates per clause. The finite checker also verifies the incidence counts and excludes all colorings by Boolean propagation and exhaustive branching. [Peres, *Two simple proofs of the Kochen–Specker theorem*, 1991](https://doi.org/10.1088/0305-4470/24/4/003)

Use four different coordinates for the occurrences in each gate and the homogeneous row
```math
                      v_a+v_b-v_c-v_O=0 .
```
For each name chain all its occurrences by two-entry equality rows. Using one occurrence each, impose $`v_I+v_O=0`$. This defines $S$ and counts every gate occurrence once in the ambient norm. The sign of a Boolean bit relative to the origin satisfies these linear relations on every true gate. In particular a Boolean solution gives the claimed flat pure state.

There is an explicit real unit vector $`u_i\in\mathbb R^3`$ for each coordinate such that each of the three columns of these vectors lies in $S$. Choose any raw assignment and one real unit vector $e$, for example the third coordinate axis. At a scalar bit $b$ take $u=(1-2b)e$. When $g=1$, give each private ray its orthogonal projector $P$ and set $`u=(I_3-2P)e`$. At an intermediate sum use the sum of its orthogonal projectors, which is again a projector. A full orthogonal triad sums to $`I_3`$. When $g=0$ take the zero projector throughout that private guard. Every displayed linear relation now holds and the lengths are one. All entries can be computed in the fixed number field $`\mathbb Q(\sqrt2)`$ for the specified $e$.

Write the three columns as $x,y,z$. The two-column complex matrix $`A=[x+iy,\ z]/\sqrt N`$ gives the density matrix $`AA^*`$ and the promised one-qubit purification by reading its two columns as the two ancilla amplitudes. Its squared row norms are exactly $1/N$. Dimension and precision for preparation on ordinary qubits are polynomial; a non-power-of-two register uses the first $N$ basis states. This explicit construction uses no original witness.

## What one angular rounding of a pure state preserves

For a pair of unit complex numbers $u,v$, write $p=(u+v)/2$ in the unit disk. Round every phase in a word by its sign on the same random oriented diameter. For this pair let $`f_p`$ be half the sum of the two rounded signs. The unordered pair of endpoints is determined by its midpoint when $`p\ne0`$, and $`f_0=0`$ almost surely for any antipodal pair. Writing $`r=|p|`$, the function takes values $+1$ and $-1$ on opposite arcs of test directions centered at $`\arg p`$ and $`\arg p+\pi`$, each of half-width $`\arcsin r`$. It is zero elsewhere.

For two midpoints $p,q$,
```math
                 \Pr[f_p\ne f_q]\le 4\sqrt{|p-q|}.
```
To verify this let $`h=|p-q|\le1`$ and shrink the larger radius to the smaller $r$. The change in probability is at most $`2|\arcsin |p|-\arcsin |q||/\pi\le4\sqrt h/\pi`$ by integrating $`(1-s)^{-1/2}`$. If $`r\le\sqrt h`$, the union of the two remaining nonzero sets has probability at most $`2r\le2\sqrt h`$. Otherwise the angular displacement $`\alpha`$ satisfies $`h\ge2r\sin(\alpha/2)\ge2r\alpha/\pi`$. Moving the two arcs by that angle changes their values on a fraction at most $`2\alpha/\pi\le\sqrt h`$. For $`h>1`$ the bound is immediate. This estimate uses planarity of the complex phases.

Let $`v=\sqrt N\,\psi`$ for a normalized pure state $`\psi\in S`$ and let $`\delta`$ be the total variation distance of its squared amplitudes from uniform. Replace each coordinate by its phase $`z_i`$, using one consistent choice on zero copies and opposite choices for the two marks if zero. Since $`||v_i|-1|\le||v_i|^2-1|`$, the mean radial correction is at most $`2\delta`$. On a gate, compare the midpoints of $`(z_a,z_b)`$ and $`(z_c,z_O)`$. Their distance is at most half the sum of its four radial corrections by the linear row. Averaging over the $120m$ gates gives mean distance at most $`4\delta`$ **including the actual multiplicities of the marks**. The preceding inequality and concavity give expected failed-gate fraction at most $`8\sqrt\delta`$. The marks round oppositely, and orienting the sign at $O$ makes sign-sum equality exactly the Boolean gate. Each raw violation costs one or more failures in its own clause, proving
```math
       \mathbb E[\#\text{ raw violations}]/m\ \le\ 960\sqrt\delta .
```
Given the complex vector explicitly, inspect the at most $2N$ open intervals between sign changes of the test direction and return the best decoded word. No random direction is needed by this decoder.

For a uniform quantum constructor, sufficiently accurate repeated preparations of the same pure state suffice. The state has polynomial dimension, so ordinary tomography of its entries to inverse-polynomial error followed by classical projection onto $S$ recovers a nearby pure vector up to global phase. For instance pairwise real and imaginary interference measurements estimate the density matrix, and its top eigenvector is stable at a pure state. Rounding depends only on direction intervals and can be implemented with rational approximations after the projection. Approximating the state in trace distance perturbs its measurement distribution by at most that distance. A constructor on every YES with $`\delta\le(\gamma/1920)^2`$ leaves constant slack for a perfect-completeness fixed-gap source. On NO verify the returned raw word against the original gap. This would put SAT in BQP and imply P=NP under the external premise P=BQP. Measuring the supplied mixed solution cannot establish the needed purity.

Equivalently, for the computable projector $`\Pi_S`$, the maximum of $`\|\Pi_S z\|_2/\sqrt N`$ over all unit-modulus coordinate vectors equals $`\max_{\psi\in S,\,\|\psi\|=1}\|\psi\|_1/\sqrt N`$ by duality. The latter is the classical fidelity to uniform of the squared amplitudes. On YES this is one. On gap-NO it is at most $`\sqrt{1-(\gamma/960)^4}`$ by Cauchy–Schwarz applied to the differences and sums of square roots of the probabilities. Thus a decision procedure estimating this optimum to sufficiently small fixed additive error also suffices. The reduction supplies a rank-three *real* unit-vector relaxation on all inputs and excludes even rank two on NO.

The [finite checks](../experiments/pure_clause_subspaces.py) generated all 33 rays, verified the exact three-dimensional gate equations in quadratic-field arithmetic, excluded all Boolean colorings in 31 search nodes, and tested 22,155 angular rounding comparisons.
