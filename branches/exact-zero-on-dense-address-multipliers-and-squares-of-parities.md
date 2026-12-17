# Exact zero on dense address multipliers and squares of parities

December 17, 2026. BIAS, family 947, r1876. Working proof.

Can a test charge exact satisfaction on the old clauses after seeing a proposed address? The [common positive lift comparison](one-correction-for-every-common-semidefinite-test-at-a-wrong-address.md) admits errors, however small. Here we obtain **zero** for all the tested clause products, even products with arbitrary Boolean functions of the entire candidate print. We change the positivity requirement. We get exact positivity on the span of an exponentially large family of parities, including parities of unbounded weight and products with functions of the selected old variables. Positivity on arbitrary functions of the words is open.

We also get a second table over the integers. Its point weights have polynomial bit length. They reduce simultaneously to **every** modulus, at whatever precision the test requests. The two tables may differ.

## What the test receives

Use the [actual pair](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$ with $`m=2^k`$, old length $`n=\lfloor m/k^3\rfloor`$, the outer guard and markers zero and all helper positions retained. The result holds also upon deleting the private contradiction. A proposal $z$ specifies the aggregate address. The test may impose either or both corresponding endpoint displays on a shared old and measured assignment. As in the [column construction](one-correction-for-every-common-semidefinite-test-at-a-wrong-address.md#the-actual-column-assignments), we test consistency of the clauses and supplied address, without imposing distinctness of the late endpoints on a proposal that fails the separate public check.

There is a family of different old lists with the **same** unique old word. They may include the same arbitrary uniquely satisfiable payload on up to a quarter of the positions. The list index $`\sigma`$ selects one bit from each of $`N=\Theta(n)`$ groups of slots. Its effect is visible in the old clauses. Use the same arbitrary polarity and permutations across the lists. Fixing the other generator data, the proposal, and test coins, allow two collections on candidate words or pairs.

* Take integer functions $g$ with at most $`2^N`$ bits per value. Include one. They may use all positions and be unrelated to low-degree polynomials.
* Take any parity masks on the physical names. Include the empty mask. Write their signs as $`\chi`$.

Use at most $`2^N`$ members of each collection. Their evaluations must be common over the lists on the columns specified below. For the second collection it suffices to take the union of the masks. A different collection may be used at every proposal. The test may inspect the whole print before choosing among functions, taking linear combinations, assigning coefficients, or choosing clauses to charge. In particular a smaller initial list can afford many ways of using visible placement data to change the test. Pay the union size over those ways.

Let $X$ denote the selected bits. For a sufficiently small absolute $`\epsilon\gt 0`$, write $`d=\lfloor\epsilon N\rfloor`$. For one old input fixed before measurements and except with probability $`2^{-\Omega(n)}`$, at **all** proposals there are the following mass-one signed functionals on the candidate assignments.

1. Both a real and an integer functional give zero to
```math
                           V_j\, g\, f(X)                              \qquad (1)
```
for every printed violation or trial violation $`V_j`$, every allowed $g$ and every polynomial $f$ of degree at most $d$. Use integer coefficients on the integer side. The assertion even allows an extra allowed parity sign as a factor in (1).
2. The real functional is positive on the square of every
```math
                         \sum_T \chi_T f_T(X),\qquad \deg f_T\le d,     \qquad (2)
```
with real coefficients and allowed masks. If the value on the square is zero then the functional gives zero to the product of (2) with **any** allowed $g$, or with $g$ times a polynomial of degree at most $d$ on $X$.

Positivity means nonnegativity. Functionals need not be computable. These are feasibility statements for consistency scores. For example, a finite table that only charges the stated tests and ordinary linear identities of its functions on assignments is a relaxation. The weights constructed below project to feasible entries of every such table. The proof works by supplying weights on the actual assignments to all names, which need not satisfy the old clauses individually. At the real address actual satisfying words also witness feasibility.

## Two small-order starting tables

Use the [impossible order-29 system](when-all-the-fields-share-their-quadratics-on-a-proposed-address.md#a-sparse-system-with-no-solution) on $M$ groups with $`h=\lfloor M/2^{40}\rfloor`$. Use its Boolean encoding with 29 indicators per group, the 26 helpers for a split disjunction, pair exclusions and three pinned pads. There is a negative clause for each forbidden triple of indicators. Let $`N=55M+3`$. Use the one-true-indicator extensions of the disjunctions. Every encoded bit is constant or a function of one group. Let $`V_j`$ be the violation indicator of each proper clause on these bits.

On the selected cube $`\{0,1\}^N`$ take two signed mass functions $`\mu`$, with the following properties. We write $`\mu(F)=\sum_x\mu(x)F(x)`$. We take $`12d+3\le\lfloor h/8\rfloor`$.

* Each satisfies $`\mu(1)=1`$ and $`\mu(V_j F)=0`$ for every $`\deg F\le 8d`$.
* One is integral, the other real and nonnegative on squares of degree at most $`6d`$ before squaring.

Here are details to recall why the inputs to this step are available. Take the empty component of the [closed-set projection](when-all-the-fields-share-their-quadratics-on-a-proposed-address.md#what-a-low-degree-zero-means) after substitution by the group functions. Only the values on products using at most $`12d+3`$ bits are required. On a closure every contained row holds, so products involving a violation have zero value. On the real side take the uniform single-site and uniform legal-row laws. For each term of a square root use the components in its closure. The closure of the union of any two term supports is within budget. Projection through the intersection gives orthogonality of distinct components. Thus the value of a square is the sum of the squared norms on legal assignments of the components of its root. On the integer side take alternating singleton signs, with 15 plus and 14 minus. The alternating cube adjustments of the row tables are integral and the only divisions in the projection are by the singleton weights, now units.

Set all still unspecified multilinear monomial values to zero. Expand point indicators in that basis to obtain the signed masses. This preserves integrality in the second construction and uses $`O(N)`$ bits for its point weights. Indeed there are $`O(N)`$ rows, the letter alphabet and row entries are bounded absolutely, each summation on a closure involves at most $`29^M`$ records, and expansion of a point uses at most $`2^N`$ terms. We only used the empty component obtained by direct projection.

## Placement in the actual old list

Take $B$ slots per bit. It is a sufficiently large **constant**, chosen so that $`B^d\ge 2^{12N}`$ for large $N$. Choose $M$ the largest size above such that $`3BN\le n/4`$. Denote the slot bits by $Y$ and the placement by $`\sigma\in[B]^N`$. We use $`X=Y_\sigma`$ and identify a placement with the set of its $N$ selected positions.

Introduce an internal activation $a$. Impose $`Y_{ij}\Rightarrow a`$ on every slot, and the same implication on $`\lfloor n/4\rfloor`$ free bits. For **every** slot and both of its literals $u$ make the deterministic bit $`v_u=a\land\neg u`$ by complete clauses. This accounts for $`3BN`$ positions including the slots. For each selected original clause with literals $`u,v,w`$ impose
```math
                               \neg v_u\vee v\vee w .
```
There is no slot selection inside a gate. Use the remaining space for the payload and zero pads, with full proper padding for short relations and seven exclusions fixing three reserved pads. The selected original pads are distinct from these. All clauses have constant size after padding and there are polynomially many. At $`a=1`$ the selected clauses would require the impossible system. At $`a=0`$ every slot, free bit and helper is zero. This proves uniqueness, including all auxiliaries, with the same word for all placements.

Fix the $`R=26k(s+2)`$ old raw measurements. Except with probability at most $`2^{R-\lfloor n/4\rfloor}`$ the free bits give full row rank by the union bound on nonzero row combinations. For each proposal choose raw answers giving it. Take $`a=1`$, any $Y$, the payload's true assignment and solve the free bits for the raw answers by one fixed linear section. The payload assignment is used only for existence. Complete all the wires, outer guard zero. Every physical bit is now affine in $Y$ since all the later inputs from the addressed aggregates are fixed. This includes every old copy, every measurement prefix and the new bits $`v_u`$. As in the [original comparison](one-correction-for-every-common-semidefinite-test-at-a-wrong-address.md#the-actual-column-assignments), these column assignments are independent of $`\sigma`$. The only possible violations are exactly the $`V_j(Y_\sigma)`$. A physical parity becomes a sign times a character $`\chi_T(Y)=(-1)^{\sum_{i\in T}Y_i}`$. Drop its constant sign and use $T$ for the resulting mask.

All the remaining arguments are on these columns.

## Using an alternating top coefficient

The [Pitassi–Robere algebraic gap, Sections 3 and 5](https://www.cs.toronto.edu/~toni/Papers/pr-stoc18.pdf#page=6) and the [rank proof for general gadgets, Appendix A](https://arxiv.org/pdf/2001.02144#page=24) suggest asking for a top coefficient that disappears after multiplication by any forbidden pattern. We grant the degree-to-rank strategy. We need a **unit** on almost every placement, simultaneously over the integers, and a way of keeping selected moments on the positive side. We prove the needed statement directly.

Write $`\theta(x)=(-1)^{N-\sum x_i}`$. For either mass let
```math
                    G_\sigma(Y)=\theta(Y_\sigma)\mu(Y_\sigma).
```
Whenever $`\mu(Fq)=0`$ for every polynomial $q$ of degree at most $d$, the function
```math
                           G_\sigma(Y)F(Y_\sigma)                     \qquad (3)
```
has degree **less** than $`N-d`$ on the selected variables. Indeed its coefficient on the multilinear monomial indexed by $`S\subseteq[N]`$ is
```math
             (-1)^{N+|S|}\,\mu\left(F\prod_{i\notin S}(1-X_i)\right).
```
Use the usual integer multilinear expansion on the Boolean cube also before reducing to any modulus. In particular (3) applies to $`F=V_j f`$ of (1).

Use two versions of the following functional $`L_\tau`$ for every placement $`\tau`$. Set the bits on $`\tau`$ to $x$, leave all other bits at zero in the integral version or independently uniform in the real version, and sum the resulting evaluations over $x$ with signs $`\theta(x)`$. In both versions, for **every** function $F$ on selected bits,
```math
             L_\tau(G_\sigma F(Y_\sigma))={\bf1}_{\tau=\sigma}\mu(F). \qquad (4)
```
If the placements differ there is a slot of $`\tau`$ that is absent from the integrand.

We seek coefficients $`c_\tau\in\{-1,0,1\}`$ with $`c_\sigma=1`$ such that the two tables
```math
                    W_\sigma(f)=\sum_\tau c_\tau L_\tau(G_\sigma f)    \qquad (5)
```
pay all the required zeros. They have mass one by (4) and reproduce the full selected marginal $`\mu`$. Their point weights in the integral version still have $`O(N)`$ bits, since each sum has at most $`B^N`$ contributions.

## Exact annihilation of the dense products

Form one integer matrix with columns indexed by all $`\tau`$. For each monomial $`Y_A`$ choosing at most $`N-d`$ distinct groups and one slot in each, each allowed $g$, and each allowed sign $`\chi_T`$, put in the two rows
```math
             \left(L_\tau(Y_A g\chi_T)\right)_\tau .
```
Use both versions of $L$, clearing the common denominator $`2^{BN-N}`$ on the real row. The entries have absolute value at most $`K=2^{BN+2^N}`$. The number of rows is at most
```math
                   r=2\cdot 2^{3N} B^{N-d} ,
```
using $`2^N`$ choices of the group set. A vector $c$ in the integer kernel makes (5) vanish on $`F(Y_\sigma)g\chi_T`$ whenever (3) applies, by expansion. Thus this part of the argument is uniform in the two masses, the offending clause, the precision of the requested modulus and the chosen linear combination.

For the moment take any subcollection of $b$ columns. A column that cannot receive coefficient one in such a kernel vector supported on this subcollection is exceptional. If $u$ columns are exceptional, their $`2^u`$ subset sums are distinct. Otherwise subtraction of two subsets in the right order gives just such a vector. Hence
```math
                 u\le r\log_2(2bK+1).                                 \qquad (6)
```
This is where bounded bit length on a **generating family** of multipliers is used. Subsequent combinations need no height bound. Applying ordinary rank separately over each field would leave an issue about the union over characteristics and about the lifting to higher powers.

[UnitWeightsForTheSelectedWord.lean](../lean/UnitWeightsForTheSelectedWord.lean) at `385473dd9` checks the cardinality inequality on a set of exceptional columns and the common cancellation using unit weights. Its second lemma states the integral evaluation with a prescribed right inverse. We combine the two versions in a single matrix here.

## Simultaneous positivity on the chosen masks

Let $`\mathcal T`$ include all differences of two allowed masks, so $`|\mathcal T|\le 2^{2N}`$. In the real version, for any $`T\in\mathcal T`$ and any function $H$ of the selected bits,
```math
            L_\tau(G_\sigma H(Y_\sigma)\chi_T)=0
            \quad\text{unless}\quad
            \tau\setminus\sigma=T\setminus\sigma .                    \qquad (7)
```
Indeed $`L_\tau`$ uses the uniform measure on the full array multiplied by $`(-1)^N 2^N\chi_\tau`$. Flip one bit of the symmetric difference outside $`\sigma`$. For fixed $`\sigma,T`$ there is **at most one** $`\tau`$ satisfying the displayed equality. The changed slot in a group is visible in the difference, and the groups missing from the difference retain the slot of $`\sigma`$.

Join $`\sigma`$ by a directed edge to that other placement whenever it exists and is different. The underlying graph can be colored with $`2|\mathcal T|+1`$ colors. Each induced subgraph has at most $`|\mathcal T|`$ times its order many edges, so one vertex has degree at most $`2|\mathcal T|`$. Remove and reinsert. Use (6) separately on each color class. The excluded fraction is at most
```math
       \frac{(2|\mathcal T|+1)\,r\log_2(2B^N K+1)}{B^N}
                     \le 2^{-\Omega(N)}
```
by the choice of $B$. At every remaining $`\sigma`$, take $c$ supported on its own class. Thus for $`T\in\mathcal T`$ the value in (5) on $`H(Y_\sigma)\chi_T`$ is **exactly** the value for $`\tau=\sigma`$ alone. It agrees with $`\mu`$ on the selected bits and independent uniform bits outside. No approximation or bound on nonzero eigenvalues has entered.

Discard also the placements where some $`T\in\mathcal T`$ of size greater than $d$ is contained in $`\sigma`$. The fraction is at most $`|\mathcal T| B^{-d}`$, since distinct slots of one group cannot both occur. Group the terms of (2) by the parts of their masks outside $`\sigma`$. Squares have no cross contribution between different classes, by (7). Within each class factor out the sign $`\chi_U`$ of one member. Each remaining sign uses at most $d$ selected bits, since it comes from a difference contained in $`\sigma`$. We obtain
```math
             W_\sigma\left(\left(\sum_T \chi_T f_T\right)^2\right)
                       =\sum_U \mu(F_U^2),\qquad
             F_U=\sum_{T\ \text{in the class of }U}\chi_{T\triangle U}f_T.
```
The degree of $`F_U`$ is at most $`2d`$. This proves positivity. At equality every $`F_U`$ has zero squared norm. For any polynomial $p$ of degree at most $d$, Cauchy–Schwarz gives $`\mu(F_U p q)=0`$ through $`\deg q\le d`$. Apply (3) to $`F_U p`$, then use the matrix rows for $`g\chi_U`$. Summing over classes proves the extra zero assertion for (2).

[AvoidingInterferenceFromDenseSigns.lean](../lean/AvoidingInterferenceFromDenseSigns.lean) at `04921f2c7` checks the flip cancellation and uniqueness. Both Lean files passed Lean 4.19 at trust zero with standard axioms. The old encoding, coefficient formula, coloring, projection and comparison are mathematical arguments.

## Effect on the signed comparison

Take a union over the $`2^{26k}`$ proposals, including both endpoint displays. Fix all randomness other than the placement when doing the count, including any coins used to specify the permitted collections. The bounds are uniform in this fixing. Average back and choose one placement in advance with probability of failure at most $`2^{-\Omega(n)}`$. The actual promise has probability bounded below and is the same across the placements because their unique words agree. The bound survives conditioning on it. If the test makes several calls, include their lists together and use the stated total budgets.

Consequently the [signed difference](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress) has absolute value at most $`2^{-\Omega(n)}`$ for bounded scores using the proposal only through these consistency decisions. In the coupling with the same print and coins, **all proposals pass** on the good event. In particular there is no numerical tolerance caveat for the equalities. This conclusion allows conditional decisions to apply one of the stated tests after seeing earlier pass bits. It gives no bound on a statistic obtained by inspecting one particular feasible table or on forcing the two tables to be identical.

A function in (1) may even inspect all candidate positions. One cannot grant every placement its own uncharged function identifying the first selected failed clause. Those functions would immediately distinguish an impossible selected word from an actual satisfying one. Similarly taking all columns as separate positive tests would require nonnegative point masses and would undo this construction. With empty payload, the clamped word is easy to recover from the layout. The result distinguishes exact consistency procedures from unrestricted access to the old input, and leaves the constant gap on the genuine pair open.
