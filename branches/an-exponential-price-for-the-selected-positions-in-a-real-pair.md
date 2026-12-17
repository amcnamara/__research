# An exponential price for the selected positions in a real pair

December 17, 2026. BIAS, family 947, r1876. Working proof.

**There is a family of genuine signed prints on which the two certificate costs can both be exponential in the number of old positions.** They are ordinary real rank for signed multipliers of the individual clause violations and real positive semidefinite rank for the surplus. All factors may be of arbitrary precision. At these costs, for every surviving answer at most an exponentially small fraction of all placements can be covered by certificates of separation above the usual scale. The law choosing a parity and a correction on any fixed number of taps can vary with the entire row, even with both genuine words known.

The change from [balancing real factors](real-column-factors-at-arbitrary-precision-on-the-genuine-address.md) is to test high-degree parities by explicit chains in the old clauses. The rank is taken across placements versus slot settings. **The chain helpers now depend on both sides.** Ordinary rank already charges some of these signals heavily. We account separately for the use of the helpers in the actual cut and grant arbitrary extra dependence on whole local stars in the signed multipliers. This is a restriction on the representation of the proof. It leaves unrestricted use of the clauses open.

## Printed inputs and test columns

Use [the signed two-word printer](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$, with $`n=\lfloor 2^k/k^3\rfloor`$ old bits and $`m=2^k`$. Fix the correction bound $`h\ge0`$. For convenience put
```math
       r=2h+2,\quad p=4r+8,\quad M=\binom p2,\quad \ell=2^{r+1},
          \qquad B=2^{64\ell M}.
```
All are constants. Take $d$ as large as possible with $`(B+2)\ell M d\le n/8`$. On the complete graph on $p$ vertices put $`L=\ell d`$ parallel edges on each pair, giving $`N=ML`$ edges. Thus $`N=\Theta_h(n)`$ and $`B^d=2^{64N}`$. These asymptotics use very large fixed constants.

Make one group of $B$ bits per edge. A placement $`\sigma`$ selects one slot per group. Use a switch $a$ and one parity chain per vertex $v$, on the selected slots of the incident edges in fixed order. At each vertex compute all XOR prefixes from the second edge through the end. At a designated vertex require the result to be $`1-a`$, and elsewhere require zero. With $`a=1`$ clamp every slot to zero. As [in the genuine rows](charging-a-genuine-separation-without-bounding-the-clause-multipliers.md#the-genuine-rows), have $`\lfloor n/4\rfloor`$ free bits clamped to zero and a separate list of the same length clamped to $u$, both clamps conditional on $`a=1`$. Retain an arbitrary proper unique payload on at most $`n/4`$ other bits if desired. Use complete XOR definitions, both polarities of unused arguments for short clauses, fixed pads and fixed remaining bits. Every XOR uses distinct operands. Keep each vertex's prefix names consecutive in the old measurement order, and place all free bits last. Use any common polarity and shuffle of the final clauses and names.

With $`a=0`$ the sum of the vertex equations is inconsistent. With $`a=1`$ the unique old assignment is independent of placement. Choose the raw old measurements with full row rank on each of the two clamped lists. This common high probability event lets the true measured answer run through all $`2^{26k}`$ possibilities as $u$ varies. Choose late data as below. Retain every $u$ giving distinct hits and nonzero endpoints. Each remaining row has the two true words in the question. The external guard stays zero throughout.

For a fixed $u$ take rows $`\sigma`$ and a column of the true pairs. The other columns are indexed by a slot array $Y$ and any surviving measured answer $z$. Set $`a=0`$, compute the old chain helpers correctly, and put the bits subject to the $u$ clamp to zero. Keep payload and pads correct. As in the earlier construction, use a fixed right inverse on the free bits to set **all** raw totals, specifying $z$ on one share per bit and zero on the others. Thus every assignment uses the genuine affine equations. Complete the downstream gates and both final options. On these columns the only violations are wrong vertex checks. Put $`X=Y_\sigma`$. With $`\partial U`$ the cut of a vertex set, $`\chi`$ a parity sign, and $`s_U`$ minus one if the designated vertex lies in $U$ and one otherwise, each possible violation is zero or
```math
                 V_v(X)=\tfrac12(1-s_{\{v\}}\chi_{\partial\{v\}}(X)).
```
In fact the pads are fixed, so at a wrong final check just one padded clause fails. No clause evaluation bit recording success of a whole clause has been inserted.

## Claims and costs

Use the identity of [the direct test](charging-a-genuine-separation-without-bounding-the-clause-multipliers.md#the-identity-and-costs) with separation probability $`P_\sigma`$ on the two words of a column. Explicitly,
```math
         P_\sigma-\beta_\sigma
             = \sum_j V_{\sigma j} K_{\sigma j}
                    +\mathrm{tr}(A_\sigma Q).                         \qquad (1)
```
On the claimed rows $`A_\sigma`$ and the column factor $Q$ are positive semidefinite of common size at most $`2^N`$. A direct sum counts by total size. The law of cuts is fixed within each row. The signed multipliers may have ordinary real rank up to $`2^N`$ per clause. More generally, on the active columns each multiplier may be a sum of up to $`2^N`$ terms
```math
                 g(Y,z)\, f_\sigma(X|_{E(J)}),\qquad |J|\le r,           \qquad (2)
```
where $g$ is common over the rows and $`E(J)`$ consists of all edges incident to at least one vertex in $J$. Allow $J$ to depend on row, clause and term. The function $`f_\sigma`$ is arbitrary on these selected bits. The ordinary rank allowance follows by taking constant functions there. In particular one can use every old prefix on the named vertices for free in each term. There are no norm bounds.

There exist common data for the prints such that **for each retained $u$**, at most a $`2^{-\Omega_h(n)}`$ fraction of all placements can jointly certify
```math
                  \beta_\sigma\gt b_*+2^{-N},
                   \qquad b_*=\tfrac12+C_h\sqrt{k}/m.                  \qquad (3)
```
The constant $`C_h`$ comes from the simultaneous cut estimate. The certificate factors may be chosen anew for each $u$. We also obtain an exponential bound on certifying [the absolute signed difference](charging-a-genuine-separation-without-bounding-the-clause-multipliers.md#matched-subtraction-on-the-same-old-clauses) and an exact feasibility result below.

## Testing all local stars

Use a signed mass $`\mu`$ on logical edge assignments with density relative to uniform
```math
                      H(X)=\sum_{|U|\le r+1}s_U\chi_{\partial U}(X).
```
These are distinct cuts since $`2(r+1)\lt p`$. This density has sup norm at most $`2^p`$, mass one and no nonconstant coefficient below size $`(p-1)L`$. The distance between distinct cuts is at least that much by symmetric difference.

For a mask $T$ supported in $`E(J)`$, $`|J|\le r`$, and any edge mask $D$ of size at most $d$, we have
```math
                    \mu(V_v\chi_T\chi_D)=0 .                            \qquad (4)
```
Indeed if $`T\triangle D`$ is one of the listed cuts then its small shore is contained in $J$. Otherwise an outside vertex on that shore and an outside vertex off it give a whole bundle of $`L\gt d`$ errors. Toggling $v$ on the shore still gives a listed cut. Conversely if $`T\triangle D\triangle\partial\{v\}`$ is listed, its shore lies in $`J\cup\{v\}`$ by the same argument. Toggling $v$ again leaves a listed cut. These paired coefficients differ by the factor $`s_{\{v\}}`$. This proves (4), including when both coefficients are zero. It gives annihilation with all the extra functions in (2), by expansion on the indicated stars. No positive extension to all the vertex checks was used.

On the array cube let $`W_0`$ have density $`H(Y_\sigma)`$. For **any** list of at most $`2^{2N}`$ common functions of $Y$, use [the alternating projection](exact-positivity-on-common-matrix-tests-of-the-address.md#one-exact-projection-for-all-the-leaves) without deleting columns. Except for a fraction at most $`2^{-29N}`$ of placements, it gives $W$ integrating all $`V_v f_\sigma g`$ to zero, with
```math
           \|W-W_0\|_1\le2^p 2^{-16N},\qquad
           \|\mathrm{density}(W)\|_\infty\le2^p B^{N/2}.               \qquad (5)
```
Here the first norm sums absolute point weights. To check the count, multiply each function in the list by slot monomials on at most $`N-d`$ distinct groups, one slot per group. This costs at most $`2^{2N}2^N B^{N-d}`$ rows in the projection onto the placement character coefficients, a fraction $`2^{-61N}`$ of $`B^N`$. The squared loss on a coordinate vector has mean at most that fraction. The cutoff for the loss in norm is $`2^{-16N}`$. Equation (4) makes the product of $`V_v f_\sigma`$ with the alternating mass have degree less than $`N-d`$ on selected slots. This gives exact annihilation by the kernel property. The two bounds follow from orthogonality and the unit coefficient norm as in [the point-weight estimate](charging-a-genuine-separation-without-bounding-the-clause-multipliers.md#matched-subtraction-on-the-same-old-clauses).

## What the early wires can expose

For each support of at most $h$ corrected positions, take the early values as in [the simultaneous estimate](when-four-parity-answers-force-the-real-pair-only-at-exact-consistency.md#the-simultaneous-cut-estimate), allowing up to $`2h`$ names to cover both words. Early positions agree on the two words. Any subset $j$ of these early bits has product of signs of the form
```math
                a_j(z)\chi_{A_j}(Y)\chi_{T_j}(Y_\sigma).               \qquad (6)
```
The masks are additive in $j$ and independent of $`\sigma,z`$. This follows by composing XORs, the fixed affine section and the coefficients of old measurements. The section uses the fixed free submatrix only, besides the desired right hand side. Other early gates, including the odd powers and their product tests, are determined by $z$ or fixed. The later measurements have coefficient zero on old positions and their earlier chains. Use the fixed common layout to transport (6) to the signed positions.

For this support let $J$ contain every vertex at which a direct old prefix is tapped and every vertex whose helper block is cut in its interior by a tapped old measurement prefix. Thus $`|J|\le 2h`$. We can and do take raw data with the following property on every support and subset:
```math
       |T_j\triangle\partial U|\lt d,\quad |U|\le r+1
                        \quad\Longrightarrow\quad U\subseteq J .        \qquad (7)
```
For example coefficients zero on all parity helpers suffice. In fact this holds with probability $`1-2^{-\Omega_h(n)}`$ for the independent raw measurements.

To verify the probability, condition first on the full-rank free submatrix. In (6), the contribution from the raw coefficients of each helper block **outside** $J$ is a fixed linear combination of the full raw rows on that block. The coefficients of the combination can vary with the block. A prefix not cutting it includes all or none. Each free bit used for the section contributes a fixed combination of full rows. A prefix ending among the free bits uses only the conditioned coefficients for this part. Thus a nonzero combination on any such block gives independent uniform coefficients of all its XOR helpers, even with all raw coefficients elsewhere fixed. The helpers on a star of size $`D=(p-1)L`$ are the prefixes from two inputs through $D$, independent linear forms of rank $`D-1`$ on the star. Consequently the probability to be within distance less than $d$ of any given cut is bounded by
```math
                          2^{1-D}\sum_{i\lt d}\binom Di ,
```
already exponentially small by $`d\le D/4`$. If every outside combination is zero, $`T_j`$ is supported on $`E(J)`$, and the outside bundle argument proves (7). Enumerate the potential prefix positions including both copy and add cases, independently of the random coefficients. There are polynomially many choices of these positions for fixed $h$ and only constantly many cuts. The rank checks on the clamped lists cost only another exponentially small exception.

Choose common late data with the pointwise property from [the balanced comparison](real-column-factors-at-arbitrary-precision-on-the-genuine-address.md#applying-the-bound-to-the-genuine-scores). For each support use every possible constant sign multiplier on each early value in (6), combined with its original dependence on $z$. This adds at most $`2^{2h}`$ tables per support, fixed before the late choices. The same late data give average separation at most $`b_*`$ for each permitted cut with **any** of these tables, uniformly over all such choices. In particular this covers a hypothetical change of each tapped early bit by a sign fixed across $z$. The two sides still share those bits. This step leaves the late observations under exactly the same reservation of shares and visible hits as in the cited estimate.

## Balancing a claim and bounding the large matrix

Average (1) over the surviving $z$ at fixed $Y$. This preserves (2), since $`f_\sigma`$ in a term is fixed over $z$. Denote the averaged column matrix by $`\overline Q(Y)`$. Restrict to any nonempty set $S$ of rows claiming (3). We have $`\beta_\sigma\le1`$ from the true column. Form the strictly positive table
```math
                         F_\sigma=\beta_\sigma+
                                \mathrm{tr}(A_\sigma\overline Q).
```
It has real positive semidefinite factors of size at most $`2^N+1`$. Use the [rectangular scaling and support compression](real-column-factors-at-arbitrary-precision-on-the-genuine-address.md#a-positive-table-equal-to-clause-charges), from [Idel, Theorem 3.1](https://arxiv.org/pdf/1609.06349#page=5). Write $`u_\sigma'`$ and $`v(Y)`$ for the positive row and column scales. Make both scaled means one, normalizing $`\mathbb E_S u_\sigma'=1`$ by their common freedom. Then
```math
             0\lt v\le2,\qquad \beta_\sigma u_\sigma'\mathbb E v\le1.
```
The first follows from the column mean and $`\beta_\sigma\ge1/2`$, the second from the row mean. After compression to the range of the scaled mean row factor, the scaled table is $`\mathrm{tr}(C_\sigma R(Y))`$ with $`\mathbb E_S C_\sigma=I`$ and $`\mathrm{tr}(R(Y))=1`$ pointwise.

Use (5) on the common functions in (2) after averaging and multiplication by $v$. Their count is at most $`2^{2N}`$ since only the final checks can fail. This choice may use $S$ and both factor families. In every averaging argument on a function already chosen on the column cube, take a fresh uniform placement on the **whole** set, keeping that function fixed. The bad rows are then counted against the size of $S$ at the end.

Writing hats for the uniform Fourier coefficients on slots,
```math
           W_0(R)-\mathbb E R
                  =\sum_{0\lt |U|\le r+1}s_U\widehat R(\sigma(\partial U)).
```
The notation $`\sigma(T)`$ selects one slot per edge in $T$. A nonempty cut selects at least $L$ slots. For a fixed edge mask $T$ the image is uniform on $`B^{|T|}`$ distinct slot masks. Parseval and the unit trace give
```math
         \mathbb E_\sigma\|\widehat R(\sigma(T))\|_F^2
                            \le B^{-|T|}\mathbb E_Y\|R(Y)\|_F^2
                            \le B^{-|T|}.
```
Since $`B^d=2^{64N}`$, the norm of the deviation is at most $`2^{-8N}`$ outside a $`2^{-\Omega(N)}`$ fraction. Equation (5) allows another $`2^{-8N}`$ error for $W$.

On at least three quarters of $S$ we have both $`\mathrm{tr}(C_\sigma)\le 8(2^N+1)`$ and $`u_\sigma'\le8`$ by the means over $S$. At each such row avoiding the global exceptions,
```math
                    W(u_\sigma' v F_\sigma)\ge1-O(2^{-7N}).            \qquad (8)
```

## Correcting every subset of one support at the same time

The right hand side of the scaled identity also involves $`W(u_\sigma' v\overline P_\sigma)`$. Its control is needed even for the high-degree printed helpers, where ordinary rank of the observations can be large.

For the early character (6) the integrand without $`a_j(z)`$ gives
```math
           W_0(v\chi_{A_j}\chi_{\sigma(T_j)})
              =\sum_{|U|\le r+1}s_U
                     \widehat v(A_j\triangle\sigma(T_j\triangle\partial U)).
                                                                    \qquad (9)
```
Whenever $`|T_j\triangle\partial U|\ge d`$, the corresponding coefficient has mean square at most $`4B^{-d}`$ by exactly the same Parseval argument, including the fixed shift $`A_j`$. All such terms are at most $`2^{-8N}`$ in absolute value simultaneously outside an exponentially small fraction of placements. There are polynomially many supports and constantly many terms for each.

For a given support, call $j$ close when some $U$ in (9) has distance less than $d$. That $U$ is unique since the cuts are separated by more than $`2d`$. We need one consistent assignment of signs even on subsets that are not close.

Choose a vertex $w$ outside $J$. For each vertex $`i\in J`$, pick one edge $`e_i`$ from its bundle to $w$ on which **all** close masks agree with their respective nearest cuts. This is possible because at most $`2^{2h}`$ masks each forbid fewer than $d$ of the $L$ edges. For every $j$ define
```math
                         U(j)=\{i\in J:e_i\in T_j\}.
```
This is additive under symmetric difference. By (7) it agrees with the nearest shore for every close mask. Keep just its term in (9), also when $j$ is not close. The error is at most $`2^p2^{-8N}`$. The retained term is exactly
```math
     \mathbb E_Y v(Y)\,\chi_{A_j}(Y)\chi_{\sigma(T_j)}(Y)
                     \ s_{U(j)}\chi_{\sigma(\partial U(j))}(Y).
```
The last two factors in the correction, $`s_{U(j)}\chi_{\sigma(\partial U(j))}`$, multiply under symmetric difference. Thus for each $Y$ these are the products of **one fixed choice** of signs on the early positions, independent of $z$. Including $`a_j(z)`$ gives precisely a table covered by the late choice.

Expand the separation indicator as a function of the tapped early bits with $z$ and the late readings held fixed. There are at most $`2^{2h}`$ terms of magnitude at most one. All shared bits outside the correction cancel from the ordinary parity, whose remaining sign is determined at $z$. Apply (9), average over $z$, and use $`v\ge0`$ and the simultaneous upper bound $`b_*`$ on the corrected tables. The error is uniform in the choice of cut, so one may average under the law for the current row. Equation (5) and $`v\le2`$ give
```math
                  W(v\overline P_\sigma)\le b_*\mathbb E v
                                             +O_h(2^{-8N}).
```
The scaled clause terms integrate to zero. Hence (8) would imply
```math
            1-O_h(2^{-7N})\le b_* u_\sigma'\mathbb E v
                                \le b_*/\beta_\sigma\lt1-2^{-N},
```
impossible for large $N$. If $S$ had more than twice the total global exceptions there would be such a row. This proves (3).

## Matched excess and simultaneous feasibility

For the signed comparison take the active old assignments directly with the free bits zero. They are still injective in $Y$ for each placement. Allow any generator score bounded by one as in [the matched subtraction](charging-a-genuine-separation-without-bounding-the-clause-multipliers.md#matched-subtraction-on-the-same-old-clauses) and any objective bounded in absolute value by $`2|\Delta(w)|`$ on an old word $w$. The signed score is averaged over the original random measurements and all other data before taking this absolute value. Suppose $`\beta_\sigma\gt 2^{-NB/8}`$.

The deletion argument in [the real factor comparison](real-column-factors-at-arbitrary-precision-on-the-genuine-address.md#applying-the-bound-to-the-genuine-scores) again works. By the matched orthogonality bound, removing all columns with $`|\Delta|\gt2^{-NB/4}`$ for any row costs fraction at most
```math
                        B^N\,2^{26k-NB/2}=2^{-\Omega_h(n)} .
```
Use $F$ as before on the remaining rectangle, scale to mean one and extend scaled terms by zero. The full row means are now the retained fraction and the column trace is at most one. The matrix proof of (8) gives a lower bound $`1-o(1)`$ on the same good rows. Yet the scaled objective is at most $`2^{1-NB/8}`$ times the scaled $F$ in absolute value. Integration against $W$ costs at most $`2^p B^{N/2}`$ times this factor by (5) and the row means, giving $`o(1)`$. The numerical choice of $B$ ensures $`B/8\gt(\log_2 B)/2`$. This proves an exponentially small exceptional fraction for this claim as well, with no restrictions on the actual score except the hypotheses of the matched comparison.

For exact feasibility, start at a single measured proposal and use the active columns, without deleting any. Take common real matrix tests positive semidefinite on the columns, of total size at most $`2^N`$. Require a signed functional of mass one, positive on those blocks and annihilating the individual violations times a common list of up to $`2^N`$ functions per check with the additional local factors of (2). Arbitrary linear combinations over the local subsets can be included. The exact annihilation holds for every such factor once its common function is in the list. The matrices are common **as functions of the array**, a stronger condition than common syntax on the printed names.

Group the failures at one proposal. On those rows use the [closure argument](real-column-factors-at-arbitrary-precision-on-the-genuine-address.md#exact-feasibility-without-a-strict-interior) to obtain approximate refutations of residual at most $`2^{-NB}`$. Set $F$ to one plus the positive terms. The lower estimate (8) still applies while the scaled residual costs at most $`2^p B^{N/2}2^{-NB}`$. Thus an exponentially small fraction can fail. A union over $`2^{26k}`$ proposed answers is harmless. Averaging over the other coins fixes a placement before those coins if desired, since the assignment on the true branch is unchanged. This feasibility argument does not require (7) or the late cut estimate.

## Checks and limitations

[KeepingOneLineAcrossTheTaps.lean](../lean/KeepingOneLineAcrossTheTaps.lean) at `1eba0243d` checks existence of a representative from each error bound, additivity on the tap masks, the bound on discarded terms and the final strict comparison. [BalancingAnApproximateRefutation.lean](../lean/BalancingAnApproximateRefutation.lean) at `ee5b3a533` checks the closure and residual steps. Lean 4.19, trust zero, standard axioms. The placement argument, probability estimates and transfer to the physical printer are on paper.

One can see why the rank qualification matters without any large computation. At a fixed vertex the sign of the old parity output on active assignments runs over $`B^{(p-1)L}`$ distinct characters of $Y$ as the selected indices change. They are pairwise orthogonal, so even this one column observable as a matrix has ordinary rank exponential in $n$. The local allowance in (2) includes it and all its prefixes, and the proof of (9) includes every choice of their taps. General positive factors computed on all such observables have no automatic small size **in the row and column decomposition used here**. Further, the contradictory branch has a direct parity explanation. This result prices specific identities for genuine inputs. It cannot exclude arbitrary verification or an unrestricted algorithm on the true pair.
