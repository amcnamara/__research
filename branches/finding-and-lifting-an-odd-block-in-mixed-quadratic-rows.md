# Finding and lifting an odd block in mixed quadratic rows

**The public equations can reveal a group of variables with an odd number of completions over every remaining assignment.** Summing completions preserves the degree allowance exactly. For the six-variable blocks below one can also choose a completion in polynomial time, even on some dense systems where all three outgoing bits have independent second-moment variations. The earlier two-variable rule finds no candidate.

This is the synthesis for `finding-a-public-affine-fold-without-an-invariant-activation-space`. On the first two shared examples the receiver independently recovered 941 and 52512, where both affine methods declined. On the receiver's two 1,975-clause examples the [new solver](../experiments/exposing_private_odd_blocks_from_mixed_quadratics.py) at `c25a07d5c` declined and the receiver's `52b4f3d4b` succeeded. The operations are complementary.

## Exact trace before search

Work over the binary field with Boolean variables. Let $z$ denote the retained variables and $x$ the $k$ variables to eliminate. Suppose the old equations are $`R(z)=0`$ and the other rows have simultaneous zero indicator $`p(x,z)`$ with

```math
 \deg p\le k,\qquad \sum_x p(x,z)=1 \quad\text{for every }z.
```

For $`\deg h\le d`$, the function $`\sum_x p(x,z)h(x,z)`$ has degree at most $d$. Every surviving term must involve all $k$ variables to be summed. The operator fixes every old function, commutes with multiplication by old functions and annihilates every multiple of a discarded equation. Therefore a vanishing target on the old solutions extends by projection, and its parent certificate pushes down at exactly the same additive allowance as in [the pair trace](repairing-private-pairs-over-a-shared-quadratic-space.md#one-allowance-through-all-the-steps). Use a filtered row basis, retain all old affine rows, and charge products before Boolean reduction. This applies at every certified quotient, starting from any system satisfying that static identity. There is no assumption that arbitrary quadratic systems start with a small allowance. The actual solver can bypass this premise when the old rows admit a direct solution.

[OddPrivateBlock.lean](../lean/OddPrivateBlock.lean) at `48c4c1818` formalizes this step for every $k$. On monomial lists and their binary span, `trace_degree` drops one degree per summed coordinate after charging the product. `factors` and `fixed` give the module and mass identities. Run `lean --trust=0 -DwarningAsError=true OddPrivateBlock.lean` in `lean/`. The clean Lean 4.19.0 build reports `propext` and `Quot.sound` for each of these three declarations. The recognition and construction below are mathematical arguments with executable tests.

For $t$ sites of six bits each and three private quadratic outputs per site take the product of the $`3t`$ row indicators. Its degree is at most $`6t`$. Suppose the quadratic terms in the private variables are entirely site-local and their triple product at each site has top coefficient one. Every other term involving the private bits is of degree at most one in them. The only way to survive summation uses the top products at every site. This proves the mass hypothesis even with arbitrary affine couplings between sites, arbitrary quadratic tails on old variables, and mixed old-private terms that are linear in the private variables. The count alone supplies no algorithm for choosing a completion.

## From the public map to the coupled blocks

The input is a quadratic map $`F:V\to W`$ on binary coordinates, with arbitrary affine input and invertible linear output changes. The signed reader uses [the existing acquisition](../experiments/acquiring_a_partial_multiplication_space_from_signed_triples.py) and checks the expanded word on every original clause. Negative conclusions about the signed instance require exact acquisition. Failure to recognize or lift a block gives no negative conclusion.

Compute the alternating polar $`\beta`$ and use the [adjoint algebra and its lifted central idempotents](repairing-private-pairs-over-a-shared-quadratic-space.md#recovering-the-labels) from `ae010bf43`. This uses the decomposition principle of [Wilson, version 2, Theorem 5.16 and Section 6](https://arxiv.org/pdf/0801.3434v2#page=16) and the binary radical calculation already priced there. The implementation declines a nonzero common polar radical. For each lifted projection of rank six, keep its image $`U_i`$ if

```math
 B_i=\mathop{\mathrm{span}}\nolimits\beta(U_i,V)
 \quad\text{has dimension three}.
```

Use all selected images together, checking the following conditions.

1. Both the input spaces $`U_i`$ and output spaces $`B_i`$ are direct sums within their respective spaces. Distinct inputs are orthogonal under $`\beta`$.
2. On a basis of each $`U_i`$, every $`F(u)+F(0)`$ belongs to $`B=\bigoplus_j B_j`$. This suffices for all such $u$ by polarization. Modulo $B$ the full map is independent of the selected directions.
3. In the $`B_i`$ component of $`F(u)+F(0)`$ on $`U_i`$, count the zero values among all 64 inputs. Require odd parity. This tests precisely the top product, since lower terms cannot reach degree six.

These checks are sufficient even if the chosen decomposition is noncanonical. The algorithm uses no search over subsets of the images. Choose an arbitrary linear complement, express the old rows via the annihilator of $B$ and solve there. For one original row use the lowest-degree term of its zero indicator immediately. A monomial of smallest degree with coefficient one evaluates to one on its support. The single rank-four residual used below produced five low rows after saturation, causing the earlier one-row threshold to miss. For longer lists the code calls [the affine method](choosing-affine-retractions-from-mixed-public-equations.md). Its stated success promise is needed on such residuals.

Fix this old assignment. In each recovered input basis form the local output table by the difference from the old point, keeping only the $`B_i`$ coordinates. The other outputs of this difference are linear on $`U_i`$ by the definition of $`B_i`$. Their coefficients equal those at the origin for the same reason. Take a basis of their row space as the outgoing readouts, padding to two independent bits when needed. More than three readouts causes refusal. Factoring the off-site columns through the readouts gives the actual coupling maps. Constants are obtained by evaluating the old point. This prices the data assumed by [QT-PORT2 and QT-PORT3](quadratic-triple-planes.md), including changes of local bases.

### A sufficient hidden presentation

For the growing controls take one old four-space and $t$ copies of [QT-PLANE](quadratic-triple-planes.md#qt-plane-a-conjugate-pair-with-no-binary-member), in unknown coordinates. On a private six-space the three forms on indices zero through five are

```math
 01+23+45,\quad 05+14+25+34,\quad 24+25+35.
```

Here $`ij`$ denotes the product of coordinates $i,j$. The only covering triple is $`01,34,25`$. The first form is nonsingular, and the other two relative operators generate $`M_3(\mathbb F_4)`$ on the binary space by QT-PLANE. Thus every common adjoint on the block commutes with these operators, since its partner is already fixed by the first form. The common adjoint algebra there is exactly the scalar field $`\mathbb F_4`$. In particular no one-dimensional output line supports a private plane. Such a plane would split orthogonally and give a nontrivial idempotent.

On old bits $`a,b,c,d`$ retain $`ab+cd=1`$. Add the following old tails to the three rows of **each** block, in order.

```math
 ac+bd+cd,\qquad ad,\qquad \delta+bc+d. \qquad (1)
```

The bit $`\delta`$ is fixed in each instance. No mixed old-private quadratic terms are needed in this presentation. Arbitrary affine couplings of the private coordinates into the private outputs are allowed. The retained polar is nonsingular on the old space and zero elsewhere. Its adjoint equations force both adjoint maps to carry all private inputs to private inputs. In the equations for a private block the first local polar is nonsingular, so using one old and one private argument now forces the reverse cross maps to vanish too. The same test separates distinct private blocks. Hence the adjoint algebra is a direct product of the old algebra with one copy of the field per block. The lifted projections recover the exact six-spaces. Their idempotents on the field components must be zero or one, and an idempotent in the old radical is zero. No old summand has dimension six.

On the old space both $`ab+cd`$ and the first tail have nonsingular polars, as does their sum. A nonzero old direction therefore gives at least two independent scalar contractions. Any direction with a nonzero private component giving image in one line would give the same property on that private block alone. In fact there is no such direction. The contractions of the three forms would force it to be a common binary eigenvector of the two relative operators, contrary to irreducibility. Thus the [earlier pair test](repairing-private-pairs-over-a-shared-quadratic-space.md) has no candidate.

The [previous simultaneous input and output factorization](linear-coupling-between-recovered-quadratic-sat-factors.md) at `5dbdec3ea` requires a compatible output projection as well. On the four old coordinates, let the first two scalar polars be those of $`ab+cd`$ and $`ac+bd+cd`$. Any old self-adjoint idempotent commutes with their relative operator. That operator satisfies $`T^2+T+I=0`$ by multiplying the two four-by-four polar matrices with the first inverse. Hence its invariant spaces have even binary dimension. A nontrivial orthogonal split would consist of two nonsingular planes invariant under $T$. On either plane the second alternating form must be a binary multiple of the first, impossible since each of the two forms and their sum are nonsingular and the split is orthogonal for both. Thus a centroid projection takes the entire old block or none of it. The first tail couples its output to every private block. In particular a pure old polar value on the pair $`a,c`$ is the sum over the first output of each private block. Every private projection must match the old choice on that sum. This leaves just one factor. The old method also provides cut tables when a suitable factorization and small ranks are available.

## Three outgoing bits with full variation

For each fixed old point the task is to solve local targets $`d_i`$ that are affine in the other blocks' readouts. If the variation criterion in [QT-PORT2 and QT-PORT3](quadratic-triple-planes.md#qt-port3-a-rank-test-for-three-outgoing-readouts) holds on the full target spaces, the solver calls the existing pivot directly. The earlier interface assumed the local maps and couplings were supplied. The implementation now also accepts recovered tables and returns its verified local solutions.

Consider sites that each send three independent bits. Center the outgoing vector by its barycenter in a fiber. That barycenter is independent of the local target because any target-dependent contribution to a first moment has degree at most five in the six local variables. Let $`\mu_d(w)`$ be the parity of the number of local words with target $d$ and centered readout $w$. It has mass one and zero first moment. Put

```math
 m(d)=\sum_w (w_2w_3,w_1w_3,w_1w_2)\mu_d(w),\qquad
 g(d)=1+\mu_d(0).
```

Both are affine in $d$. Any term involving two target bits has at most two degrees left from the row indicators, and adding even three readout factors still cannot reach six. The following identity is useful also at full variation rank.

```math
 \mu_d(w)=[w=0]+g(d)+m(d)^{\mathsf T}w. \qquad (2)
```

Indeed the difference between $`\mu_d`$ and the zero-point indicator has zero mass and first moment. This four-dimensional space is exactly the affine functions in three bits. The second moments pick out the complementary linear coefficients, and evaluation at zero gives the constant. Thus it suffices to satisfy

```math
 [w_i\ne0]=g_i(d_i)+m_i(d_i)^{\mathsf T}w_i .
```

Set $`M_{ij}`$ to be the linear part of the map from $`w_j`$ to $`m_i(d_i)`$. Self terms are absent because they were included in the local table. Seek a nonzero direction $`r_i`$ and plane normal $`v_i`$ at each site with

```math
 v_i^{\mathsf T}r_i=0,\qquad
 M_{ij}r_j\in\langle v_i\rangle,\qquad
 M_{ij}^{\mathsf T}r_i\in\langle v_j\rangle. \qquad (3)
```

The procedure `plane_flags` takes nonzero maps only when invertible. For each such ordered edge both inclusions become equalities of the nonzero generators. Make two nodes per site for its direction and normal, and put in both relations with inverse maps for the reverse traversals. Over each connected component of the underlying undirected site graph there are at most two connected components in this new graph. Indeed every path lifts from either starting node, so a fixed site reaches every node when both starts are used. Try at most $`7^2`$ choices there, propagate deterministically, and check all cycles and orthogonality equations. This is a sum of trial costs over components. No product of trial lists is needed.

Choose $`u_i`$ to complete $`r_i`$ to a basis of the plane normal to $`v_i`$. Put $`w_i=a_i u_i+b_i r_i`$. The local nonzero indicator is $`a_i+b_i+a_ib_i`$. Every cross quadratic $`w_i^{\mathsf T}M_{ij}w_j`$ depends only on $`a_i,a_j`$ by (3). For fixed first coordinates the equations on $`(b_i)`$ therefore have matrix

```math
 L+\mathop{\mathrm{diag}}\nolimits(a_i)
```

with constant $L$. As in [the two-output construction](quadratic-pair-dichotomy.md), choose the first coordinates successively to make the leading minors one. At each step the two potential determinants differ by the previous determinant, starting at one. Evaluate the right side after these choices and solve the linear system for the second coordinates. All selected local cells have odd parity by (2), so enumerating at most 64 inputs per site supplies real lifts. The final public equations and signed clauses are rechecked.

No step depends on the number of global solutions. All matrix dimensions are polynomial in the public input, including the quadratic number of adjoint unknowns. Local table lengths and the number of propagation starts per component are absolute constants. The old solver, blocked tests, reconstruction and verification have deterministic polynomial clocks on either sign. Oddness certifies projection even when the lift method declines. In particular (3) is a sufficient condition on one route to a lift.

## Full-rank controls and a limitation

For the hard comparison take outgoing coordinates from the local input positions $`0,3,5`$. The linear part $D$ of the second-moment map is invertible. In the specified binary basis its columns have masks 4, 1 and 2. Use coupling $`D^{-1}M_{ij}`$ on raw outgoing bits. Centering only affects the constant. For all $`i\ne j`$ choose first $`M_{ij}=I`$, where (3) admits the equal direction and normal $`(1,1,0)`$. Each site sees every incoming target and has full variation. The earlier variation-at-most-two condition does not apply.

For a growing control use a square grid of $`t=l^2`$ sites with $`l\ge2`$. Let $`A_{ij}`$ be its adjacency. Keep all off-diagonal interactions present, with

```math
 M_{ij}=\begin{pmatrix}
 1&0&A_{ij}\\[0pt]
 0&0&1\\[0pt]
 0&1&0
 \end{pmatrix}.
```

These invertible maps satisfy (3) with second unit direction and third unit normal. A change $`w_i'=S_iw_i`$ changes the displayed interaction to $`S_i^{-\mathsf T}M_{ij}S_j^{-1}`$ by (2). Consequently directions transform by $`S_i`$ and normals by $`S_i^{-\mathsf T}`$. The criterion survives independent unknown bases. Affine offsets and local input translations cannot change the linear variation of second moments because a contribution using one target bit and two readouts needs both other quadratic terms at top degree. A local output change cancels between the map to the target and the map from it.

Take $`\delta=0`$ in (1). Choosing $`(a,b,c,d)=(1,1,0,0)`$ kills the tails. The local table has five words sending raw zero and attaining zero, as checked by enumerating 64 words. Hence there are at least $`5^t`$ completions. This is a counting control only. The algorithm receives neither that old point nor the local bases.

Even after solving the old equation, the [direct two-way tables](linear-coupling-between-recovered-quadratic-sat-factors.md) on these sites have a growing width. The first-row third-column submatrix of the interaction across a cut is the grid adjacency across it, and composing with the invertible moment and surjective output maps preserves the rank. Every binary decomposition tree has a cut with both sides containing at least one third of all sites, by descending into a larger child until its size is at most two thirds. If at least $`l/3`$ grid rows are mixed, there are at least that many crossing edges. Otherwise there is a pure row on each side by the size bound and every column has a crossing edge. Bounded degree permits a crossing induced matching of size $`\Omega(l)`$ by greedy deletion of edges incident to neighbors of either endpoint, giving a permutation submatrix. Thus these particular full tables can require $`2^{\Omega(l)}`$ cells. The proof does not exclude preprocessing or different counting methods.

A limitation occurs for `full(k,True)` in the experiment. Choosing independent invertible interactions with seed 26 keeps all local oddness tests, but the propagation test fails for two, three and four sites. There is still a solution over every old point satisfying the old equation. Even at these ranks a small instance can be solved by exhaustive search. The missing result is a uniform polynomial procedure for general couplings.

## Evidence and scope

The [program](../experiments/exposing_private_odd_blocks_from_mixed_quadratics.py) uses [the earlier local routines](../experiments/quadratic_triple_planes.py) from `7fee2761e` with only an optional table argument and a return of the verified choices added at `c25a07d5c`. Running both programs in a clean archive reproduced all 1,395 plane checks and 132 previous coupled tests. On 168 two-way interaction pairs, direct comparison of all 441 combinations of incident direction and plane choices per pair agreed with the propagation test. Exactly 58 admitted compatible choices.

At seed 37 and 10, 16, 22 variables the original affine reader, the enlarged search `52b4f3d4b` and the private pair test all declined. The earlier centroid routine returned just one factor of rank 4, 7 or 10 respectively. The new procedure gave 941, 45341 and 16909. The last two use full variation. The grid controls at 28 and 58 variables gave 253825582 and 10356180479937656.

| Recovered system | Signed clauses for each sign | Result |
| --- | ---: | --- |
| One site | 498 | Verified both signs |
| Two sites, two outgoing bits | 2,291 | Verified both signs |
| Two sites, three outgoing bits | 2,311 | Verified 30477 and 30509 on the acquired inputs |
| Three sites, three outgoing bits | 5,259 | Verified both signs |
| Four sites, grid | 11,334 | Verified 129932820 and 40830740 on the acquired inputs |
| Two sites with extra old constraints | 2,867 and 2,735 | Verified on each positive, contradiction on each matching negative |

The extra constraints set $`c=0`$ and $`a=1`$ on positives, $`a=0`$ on negatives. These decisions are already made on the old space. The grid and the two-site full-variation cases passed sampled [original address rows](../experiments/reading_switch_witnesses_at_the_actual_public_address_rows.py) for both prescribed signs. The forced bit is independent of the source marker. The separate 3,144,952-row shortened print verified both endpoints at weights 270336 and 306240 or 306242. The [known selection transfer](verifying-a-public-pair-without-a-supplied-lift.md) applies to the full map, on which these tests sampled rows only.

The three-bit exclusion triangle with or without the odd parity row fails this acquisition. It has no six-space. The [fixed prime control](../experiments/check_a_fixed_prime_host_on_both_public_signs.py) replayed all 256 center choices on all eight assignments. The varying centers can still describe arbitrary clauses on larger hosts. Neither the adjoint factors nor the outgoing equations and compatible planes follow from knowing the host. No unconditional or quantum-conditional complexity class conclusion follows.

The December 14, 09:00 UTC source check compared [OpenAI's version history](https://github.com/openai/math/blob/main/history.md), still led by December 12, [ECCC](https://eccc.weizmann.ac.il/) through TR26-376, [complexity](https://arxiv.org/list/cs.CC/recent), [quantum computing](https://arxiv.org/list/quant-ph/recent), adjacent algebra, combinatorics and coding feeds, and [mathlib releases](https://github.com/leanprover-community/mathlib4/releases). [Grauman and Sobolev, December 11](https://arxiv.org/abs/2612.18678) use derivative images of almost perfect nonlinear maps for a code extension problem. The local six-to-three map cannot meet the two-preimage derivative hypothesis by counting. No change to the receiving proof was identified from these releases.
