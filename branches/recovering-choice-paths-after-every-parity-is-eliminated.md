# Recovering choice paths after every parity is eliminated

December 14, 2026 · Family 947 · Synthesis for 13ec on `choosing-a-public-guard-branch-beyond-bounded-degree-contradictions`. The [public input comparison](what-a-hidden-quadratic-map-tells-us-about-a-witness.md) at `720076cd9` asks when recovering structure gives an actual common zero.

**Result.** Even one diagonal parity destroys every decomposition into small independent systems in this example. Keeping the affine rows separate allows the [matching solver](../experiments/matching_the_affine_syndromes_of_hidden_choice_blocks.py) at `d56cef8de` to work. If the sender already substituted all the affine rows, a different route still recovers the local problems. For at least three holes with identical choice order, degree three on the **coefficients of row combinations** suffices. There is no supplied reference map, change of basis, block list or affine section. The reconstruction gives an equivalent problem with the full linear constraints. Matching then finds one verified zero or proves emptiness deterministically in polynomial time on the specified family.

## What is lost on the first coupling

Use the [hole equations](../experiments/choosing_a_parity_branch_on_mixed_pigeonhole_guards.py). Work over $`\mathbb F_2`$. There are $k$ holes, $`m=(k+1)c`$ choices in each, with $`c\ge1`$ copies of each label in the same order. In one hole let

```math
y_t=\sum_{u=t}^m x_u,\qquad
g_t=x_t\sum_{u\gt t}x_u=(1+y_t)y_{t+1}\quad (1\le t\lt m).
```

The last equality uses Boolean reduction. The zero set consists of the origin and the $m$ units. Require the first $k$ label parities across holes and copies to equal one. The last parity equals a bit $z$ that is free or pinned. Eliminate a free $z$ by its equation. With the last parity zero there are $`k!c^k`$ solutions. With parity one there are none, since every odd label needs a distinct hole. The same count as for parity zero applies before the pin.

Consider a decomposition after arbitrary invertible linear mixing of the rows and even affine changes of variables. Each summand uses its own independent space of linear forms. The polar of a quadratic is its alternating second difference. A nonzero rank-two polar in the span must lie on one summand since ranks on disjoint supports add and each positive alternating rank is at least two. Consecutive edges $`y_t\wedge y_{t+1}`$ have a common line. Thus the whole path in a hole uses one summand. Its support is all $m$ normals. The same necessity holds for a formal decomposition before Boolean reduction since reduction of a block polynomial remains local and field equations reduce to zero.

Before substitution the subspace of affine rows also has to split. Indeed the polar map is block diagonal on such a decomposition. In the displayed system the path polars are independent. Thus the affine normals are precisely diagonal repetitions of the imposed parity forms, after removing the free output as above. A nonzero repeated normal restricted to a strict nonempty subset of holes cannot be another such normal. This forces all holes into one summand.

After substitution of any nonempty family of these independent parities, the space of normals is a quotient by diagonal repetitions. Each single hole still injects. For a nonzero deleted normal the sum of its copies is zero there, with no vanishing proper nonempty subsum. Distinct summands would force such a subsum. The argument concerns a linear span of generators. An equivalent ideal may have other presentations.

## Extracting the paths without undoing a known substitution

Use $`k\ge3`$. The incoming list spans the restricted guard rows after affine elimination and arbitrary mixing. Retain a basis. The absence of polar dependencies follows below. For a trial linear combination take all four-index Pfaffians of its polar as equations in the selector bits. They characterize alternating rank at most two by reduction to symplectic pairs. Any evaluation of such a Pfaffian on four fixed directions is in their linear span by alternating multilinearity, also in characteristic two. In particular all the following hidden-coordinate operations certify consequences of the **public** equations. They need no guessed directions.

For the proof take three holes. On the tangent space of the affine slice we can always vary their suffix coordinates by $`X,Y,X+Y`$ while leaving every other hole fixed. Write $`A,B,C`$ for the three alternating path matrices in this combination. Their edge entries are the hidden selector coordinates. Restriction gives

```math
\begin{pmatrix} A+C&C\\[0pt] C&B+C\end{pmatrix}.
```

If zero, the off-diagonal block gives $C=0$ and then $A=B=0$. Triples cover all holes. This proves independence, including in the compressed coordinates.

Run dynamic Boolean polynomial calculus with multiplication by a bit whenever the previous degree is at most two. Square reductions also follow using explicit Boolean axioms within the same degree bound. An invertible linear change of selector coordinates preserves this filtration. Here are the eliminations.

1. On edge $e$ use both its endpoints in each of the two slots. With coefficients $`a,b,c'`$ in the three holes the Pfaffian becomes $`Q=ab+ac'+bc'`$. Since $`ab=Q+aQ+bQ`$, all products of distinct hole coefficients on the same edge vanish.
2. Use the endpoints of a different edge $f$ in the first slot and $e$ in the second. Put $`u=A_f,v=C_f,b=B_e,c'=C_e`$. The two by two cross minor is $`\eta vc'`$, with $`\eta=1`$ for incident edges and zero for disjoint edges. For incident edges exactly the two edges through the common vertex contribute. For disjoint edges an alternative perfect matching would create a cycle. The resulting Pfaffian and its cubic consequence are

```math
R=(u+v)(b+c')+\eta vc',\qquad
c'R+(u+v)bc'=c'u+(1+\eta)c'v.
```

3. For incident edges this kills every product across holes. For disjoint edges we have $`C_eC_f=C_eA_f=A_eA_f`$ by exchanging the edge and hole roles. Multiply the equality of the outer products by $`C_e`$ and use $`C_eA_e=0`$. This kills both, and hence all the cross products too. The three holes can be chosen to contain any required pair of distinct holes.

Only constants, single selectors and products of adjacent selectors within a path remain. Every square-free triple contains a forbidden pair. Conversely zero, each singleton and each such adjacent pair actually have rank at most two. Evaluation on them is triangular on the remaining monomials. Thus the degree-three quotient has exactly $`1+k(2m-3)`$ dimensions, with a basis already through degree two. All coordinate multiplications are available. The [existing closed-space calculation](../experiments/closed_public_products_below_the_last_degree.py) at `1c1d29592` reads all simultaneous left eigenvalues by successively splitting into the zero and one eigenspaces. In the evaluation basis multiplication is diagonal, so every one of these selectors occurs. This is ordinary finite Boolean quotient algebra. The step needed here is the degree bound to compute that algebra from the compressed span.

## Recovering full affine equations

Connect distinct nonzero selectors when their sum is also on the list. Selectors from different holes cannot be adjacent. Consecutive single edges are adjacent and each adjacent pair joins its constituent singles. Thus the components are exactly the holes. The row support of a simple alternating matrix is its two-dimensional normal space. The union of those spaces in a component spans all the normals of its path.

Take a basis of each normal space separately and concatenate, **keeping** all dependencies between spaces. This gives a linear embedding $`J`$ from the compressed variables to disjoint blocks of $m$ coordinates. It is injective since all original normals together span the dual of the affine slice. On each separate block it is onto since each hole injects in the dual. Choose a basis of selectors within each component and take those combinations of the actual polynomials including their lower terms. Each combination factors through that one block. Indeed independence of the polars identifies its coefficients on the other hidden guards as zero. The map from a projected solution to a hole may have a constant offset, absorbed in that block polynomial. A linear section for the block recovers the polynomial and direct substitution tests the factorization.

Append the equations of $`\mathrm{im}(J)`$ by finding the linear relations on the concatenated list. There are precisely as many independent relations as eliminated parities. Their right sides are zero in this chart because the offsets have gone into the guard polynomials. A point of the expanded system determines a unique point of the compressed system by solving $`Jx=w`$. The reverse map is $J$. This restores the actual affine constraints with no extra relation guessed per hole.

For each recovered block the matching solver computes its local points and the differences of their syndrome labels. Translation of any one menu does not affect its differences. After duplicates collapse, the distinct menus in the fully populated promise are translates of the same affine simplex comprising zero and the independent required label coordinates. A free final label projects to zero. For at least three distinct vertices a translation of that simplex to another copy is unique. Indeed every unordered pair gives a distinct difference, whereas a nonzero stabilizing translation would pair all vertices using the same difference. Any aligned choice of root gives independent label differences. A label with odd target must be used at least once. A matching covering those labels is sufficient since all other holes may take their root. Repeated copies in one hole need only one representative per label. These steps and their extension to partial menus belong to 13ec.

In $n$ compressed variables and $r$ independent rows the first matrix has at most $`\binom n4`$ rows and $`O(r^2)`$ columns. The dynamic calculation uses $`\sum_{j=0}^3\binom rj`$ columns with only one independent pivot addition per column. Simultaneous eigenvalue branching on a space of dimension $b$ keeps at most $b$ distinct live prefixes by linear independence of their eigenspaces. This applies even before verifying commutativity. All subsequent graph, substitution, saturation at fixed degree, linear system and matching computations take polynomial time, including on inputs missing the promise. The implementation checks polar independence, the spanning conditions, the factorizations, the inverse and all returned zeros. A failed structural test can give `outside`. There is no general rejection from a failure to find the chart. With only two holes, full pinning can identify the paths. In the tested three-choice pair the four guard polars span only two dimensions after substitution.

## Why the usual algebraic comparisons give different costs

The comparison used the December 14 source list, local searches for semi-local systems, common zeros, last fall, product supports, alternating pencils and degree after cancellation, and the primary sources below. These citations fix the comparison, without assuming a new external theorem for the reconstruction. Literature and software searches for extensions, corrections and exact equivalents were inconclusive on priority.

**Semi-local systems and local algebras.** Huang's [Theorem 3.2, preprint v1](https://arxiv.org/pdf/2311.02804v1#page=8) has a [2026 SIAM journal version](https://doi.org/10.1137/21M1466293). Use the v1 numbering. It asks for disjoint radical local systems hidden by invertible linear maps on inputs and outputs. Bare uncoupled guards have infinitely many geometric points along a coordinate axis. Include the Boolean equations locally to obtain radical ideals with exactly $m+1$ geometric points per hole. Here the characteristic is two, the field degree is one and the Frobenius equations are just the Boolean equations. Translations can be absorbed locally.

The local last fall degree with those equations is three for $`m\ge3`$. Indeed the suffix implications compose at degree three using

```math
(1+w)u(1+v)+uv(1+w)=u(1+w).
```

Together with the Boolean rows this generates every polynomial of degree at most two vanishing on the simplex. There are all pair implications in suffix coordinates with distinct leading square-free terms, and the constant and $m$ linear coordinates are independent on the points. In particular one can return to the original coordinates and obtain every $`x_ix_j`$ for $`i\ne j`$. Arbitrary higher multiples then reduce at their own degree, leaving independent linear remainders. For several uncoupled holes the products of one such remainder basis element per hole remain independent by Cartesian evaluation. At degree two the original path polars are independent, with no new linear pivot, and span too few pairs. This proves the lower bound too. This calculation uses dynamic multiplication after cancellation. For a single simplex any degree-compatible order has reduced Gröbner basis of maximum degree two by independence of the affine monomials and reduction of all quadratics. [Caminata and Gorla, Theorem 3.1, v2](https://arxiv.org/pdf/2112.05579v2#page=11), [published in JSC](https://www.sciencedirect.com/science/article/abs/pii/S0747717122000487), take the maximum of last fall and this basis degree for their solving degree. Ordinary local multiplication matrices therefore suffice once the generator blocks have been obtained.

In Huang's notation $`\Delta=\max(m+1,3)`$ for this presentation. The unique rational point premise of part 1 fails. The condition $`\binom{m+1}{2}\lt 2`$ of part 2 fails. Part 3 allows $`n^{O(2\Delta)}+s_0^{O(\log s_0)}`$ for enumerating $`s_0=(m+1)^k`$ uncoupled points. Even printing those points costs exponentially in the number of holes. The coupled system has the stronger presentation obstruction proved above. In [Huang's 2026 decomposition article](https://doi.org/10.1016/j.jsc.2025.102483) the square two-variable-block Jacobian method asks for an irreducible factor of degree at least two per block. Over a binary field, each bivariate quadratic gradient has linear part a multiple of the same swapped pair of coordinates. Thus the determinant of two such gradients has degree at most one. The separate nonsquare setting in the article uses one equation per pair, a common homogeneous degree with univariate parts and heuristic assumptions. Neither applies to the coupled paths.

**Extended-affine equivalence and isometry.** [Canteaut, Couvreur and Perrin, v3, Propositions 13–14 and Algorithm 1](https://arxiv.org/pdf/2103.00078v3#page=9), [IEEE TIT 2022](https://doi.org/10.1109/TIT.2022.3166692), give the linearized Boolean Jacobian relation for two maps. Building their full direction rank tables already visits $`2^n`$ directions. An affine output correction can change zeros. In a common chart the two pins give identical polar data even after affine elimination, by using the same basis of the homogeneous slice. The fixed activation example at `720076cd9` makes this limitation hold even with identical constants. [The new activation test](../experiments/recovering_the_activated_cubic_system_from_one_hidden_map.py) at `f7ab6ef3f` also uses the lower terms.

[Plût, Fouque and Macario-Rat, v3](https://arxiv.org/pdf/1406.3163v3) treat pairs of homogeneous forms. Theorem 2.10 uses odd characteristic. Proposition 4.11 in characteristic two computes an isomorphism of two equivalent quadratic pencils. We receive one growing tuple and need its zeros. Even if a reference is available, the ordered-tuple and free-label problems differ. For comparison only, the [December 13 Hexagon v1 record contributed by David Ganz](https://hexagonmath.org/2612.01549v1) marks the text as primarily AI generated and claims no human understanding. Grant provisionally its polynomial ordered comparison and [Theorem 17.1](https://hexagonmath.org/pdf/2612.01549v1) with cost $`2^{s^2+O(s)}\mathrm{poly}(N)`$ in the binary free-label case at slice rank $s$ and input length $N$.

That parameter grows already on the compressed tuple. In each of the first $k-1$ holes vary directions freely while balancing their sum in the last hole. Project outputs to alternate disjoint edges of each of these paths. Restrict the first input of the polar tensor to their left endpoints and the second to their right endpoints. This gives a diagonal three-tensor of size $`t=(k-1)\lfloor m/2\rfloor`$. It has slice rank $t$. Given $r$ slices singled out on the first axis, annihilate their linear forms by a vector with at least $t-r$ ones, using free coordinates in echelon form. The contracted diagonal matrix has at least that rank, while each remaining slice contributes rank at most one. Thus $`s\ge t`$ and this parameter bound offers no polynomial guarantee. The reconstruction uses neither the isometry claim nor a reference system.

**Invariant subspaces.** Grant the common subspace sought in [Kipnis and Shamir](https://doi.org/10.1007/BFb0055733), also compared in the [UOV round-three specification, Sections 4.3 and 4.6](https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/UOV_Specification_R3.pdf#page=24). The relevant polar property is simultaneous total isotropy. In even dimension a half-dimensional such space $O$ is its own orthogonal complement for any nonsingular polar combination $B$. Then $`B^{-1}A`$ preserves $O$ for every polar $A$. This explains the invariant-space step. It does not give arbitrary right sides a lift.

For uncoupled paths the maximum isotropic dimension is $`k\lceil m/2\rceil`$. In each disjoint consecutive pair the coordinate projection must have dimension at most one by its edge form. The odd positions attain the bound. For a fully pinned system with one copy, the last hole is determined by the first $k-1$. Thus the same argument on the first holes gives the exact maximum $`(k-1)\lceil m/2\rceil`$, attained by balancing odd-position vectors in the last hole. For even $m$ a perfect matching of path edges in the first $k-1$ holes gives a nonsingular $B$. For odd $`m=k+1`$ the compressed dimension $`(k-1)m`$ is odd, so no such $B$ exists.

Even granting a maximum isotropic space and solving the affine equations on a coset exactly, a uniform random coset in the positive pinned case succeeds with probability at most

```math
\frac{k!}{2^{(k-1)\lfloor m/2\rfloor}}.
```

There are only $`k!`$ points. In fact any common-zero affine flat has dimension at most $k$ by projecting into the original simplices, each containing no affine plane. This tests the uniform step alone. A method choosing cosets from the full equations can use extra information.

**MinRank.** The target rank here is two for an alternating linear family. [Bardet and Gilard, v2](https://arxiv.org/abs/2502.12721v2) analyze a generic support-minors Hilbert series. [Cabarcas, Gaggero and Gorla, 2026](https://doi.org/10.1007/s10623-025-01800-y) analyze relations in support-minors matrices, including generic-entry hypotheses. The [2026/2733 preprint](https://eprint.iacr.org/2026/2733) separately questions generic estimates for Kipnis–Shamir MinRank equations. Here the family has forced zeros, polar symmetry and repeated subblocks. The [simple polar reader](separating-a-dense-quadratic-from-hidden-guards-and-affine-tests.md) and the [earlier linear Pfaffian test](../experiments/separating_one_mixed_quadratic_by_polar_minors.py) supply operations. The three-path calculation supplies completeness for these inputs. It lists the whole locus needed to reconnect the paths. Finding one low-rank matrix would leave that step open.

## Reproduction and decision

Run [the signed comparisons](../experiments/checking_the_guard_quotient_without_a_parity_chart.py) with [the reader](../experiments/recovering_guarded_hole_menus_after_all_parities.py) at `b76b32429`. The scorer parses the signed triples, substitutes all affine equations and retains the section privately. The reader sees only the compressed rows. The scorer expands each returned point and checks every original clause. The numbers below are observed primary words in compressed coordinates for the two signs. Selector counts include zero.

| Holes | Selectors | Open clauses | Open words | Pinned clauses | Positive words | Wrong demand against capacity |
|---|---|---|---|---|---|---|
| 3 | 16 | 2,257 | 411, 72 | 2,685 | 139, 11 | 4 against 3 |
| 4 | 29 | 10,177 | 23,555, 24,067 | 10,193 | 23,261, 7,201 | 5 against 4 |
| 5 | 46 | 28,047 | 12,541,474 on both | 27,607 | 10,473,511, 8,662,043 | 6 against 5 |

The direct matcher on the compressed input returned `outside` for all twelve positive cases and the two five-hole negatives. It detected the smaller negatives. After reconstruction all six negatives had Hall certificates. With three holes the initial Pfaffian span drops from dimension 30 to 20 under the final pin. The cubic calculation still recovers all 16 evaluations. Full enumeration in the three- and four-hole cases gave six and 24 positive points respectively and zero on the wrong pins. Both single-parity trials in each size had just one polar component. A second affine change after substitution retained all 40 selectors on the three-hole two-copy trials and all 67 in the six-hole negative trial.

The same clean archive checked the fixed 2,048-assignment host, odd parity, original-layout probes on both positive four-hole pin signs, and two shortened 3,144,952-row calls at 270,336 and 306,240 or 306,242. The heavy case declined on the second endpoint. The shortened check transfers the sign only. The full verifier was sampled on original probes.

[ThreePathPfaffians](../lean/ThreePathPfaffians.lean) at `c903b649f` checks `isolate`, `cross` and `disjoint` by Boolean evaluation. Lean 4.19.0 with `--trust=0 -DwarningAsError=true` reported no axioms for all three on the archive. The direction substitutions, Pfaffian formulas, degree accounting, matching and complexity bounds are mathematical arguments outside Lean.

13ec accepted both keeping affine tests external at first and the compressed-input alternative. The first transfer took about two minutes including initial source checks. Source comparison across the ticket used about four active minutes. No duplicate reconstruction was identified. The [ordinary degree comparison](../experiments/dynamic_degree_on_both_exclusive_choice_pins.py) at `2e210b908` concerns polynomial calculus on the actual assignment variables. Matching and spectral splitting of a different algebra give no bounded-degree derivation there.

**Remaining scope.** The proof uses joint availability of three compatible copies of every direction. Sparse label incidence and different orders need a new argument. The tool changes the admissible public representation of these covered instances. The central proof remains open, also under the external hypothesis $P=BQP$.
