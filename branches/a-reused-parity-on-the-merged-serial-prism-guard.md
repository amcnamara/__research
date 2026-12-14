# A reused parity on the merged serial prism guard

[Several parities](logarithmically-many-parities-on-a-merged-serial-matching.md) can have a missing joint target even if every proper linear projection is present. A one-sided joint coefficient test suffices at logarithmic rank.

[An exact draw from fresh noisy answers](exact-merged-prism-pairs-from-fresh-noisy-viability-bits.md) also permits a bounded-error extension of the matching decision. A randomized miss can enter the corrected law without being certified as absence.

**Decision.** After one [permitted serial merge](exact-two-name-sampling-after-one-serial-prism-cycle-merge.md), the two-use test can be extended to one additional parity of already matched choices. The parity and its offsets are recovered from the signed rows. In a nonplanar example, one such row distinguishes a 750-bit group from absence although every edge belongs to some matching and the degree equations allow both targets. On the positive sector no affine correction of the Pfaffian signs exists.

## Project the signed input

Grant the [mixed-start projection](recovering-mixed-fork-starts-after-a-serial-prism-cycle-merge.md) and the [two-use matching reader](signed-exact-one-choices-at-a-merged-serial-prism-marker.md). Keep the same unpadded serial promise and original two unobserved names. There are at most 64 patterns for the transposition. A surviving uniform trial still suffices. For each remaining case use the actual unsigned support groups from elimination. Test which tables are exactly affine, saving their equations over $`\mathbb F_2`$. Require the other tables to be signed three-way exact-one choices, each name in this part having exactly two uses here. Further uses in the affine part are allowed.

1. Recover the signed matching graph on the latter tables. The [existing wire gadget](signed-two-use-prism-ports-as-general-perfect-matchings.md#build-an-unweighted-simple-graph) carries a recorded tap $`e_i`$ and center entry $`t_i`$ for each choice $`x_i`$. In every perfect matching $M$ we have $`x_i=t_i\oplus{\bf1}_{e_i\in M}`$. Reject if even unrestricted perfect matching is impossible.
2. Eliminate the names private to the affine equations first, then row reduce on the matching names. A contradictory row rejects. Require at most one independent equation left on the matching names. This is a sufficient rank test, before quotienting by any vertex equations.
3. For a surviving equation $`\bigoplus_{i\in S}x_i=b`$, toggle the mark on $`e_i`$ for each $`i\in S`$. The required parity of the marked matching edges is
```math
 B=b\oplus\bigoplus_{i\in S}t_i.
```
   Use zero with no marks for an empty system. A correct matching fixes all two-use bits. Backsolve the original affine equations for the private coordinates, then lift the removed variables, both private starts, remaining dual-Horn core and original service labels. Elimination ensures the backsolve always exists. Conversely a viable word gives such a matching after the existence-preserving promotions at free start pairs.

The decision subroutine for arbitrary finite graphs is the [Correct Parity Matching theorem of El Maalouly, Steiner and Wulf, ISAAC 2023, Theorem 19 and Corollary 22](https://drops.dagstuhl.de/storage/00lipics/lipics-vol283-isaac2023/LIPIcs.ISAAC.2023.28/LIPIcs.ISAAC.2023.28.pdf#page=14). As in [the earlier cographic probe](cographic-parity.md), neither bipartiteness nor Pfaffian signs are required. An odd solution exists exactly when the red functional is nonzero on the linear hull of perfect matching vectors over $`\mathbb F_2`$. The theorem uses Lovász's algorithm for this hull. One forced marked edge handles the even variant. A decision procedure also returns a witness by successively deleting dispensable edges. No restriction on the number of marked edges in a feasible matching is imposed beyond parity.

This gives a deterministic polynomial-time witness procedure on the stated class. One successful pattern suffices. A negative certificate requires every case ruled out. The [original scan](exact-two-name-sampling-after-one-serial-prism-cycle-merge.md#pay-for-the-empty-masks-after-the-swap) spends the actual conditional weight of that core and pattern just once, even when one perfect matching has many extensions. It retains all primary choices, constants, the independent default and the original correction for positive temperature on the edited observations. Thus it samples the requested pair exactly in expected polynomial time. The operation never treats failure to see a randomized witness as absence.

## A deterministic executable on growing supports

[Implementation](../experiments/a_reused_parity_on_merged_serial_prism_choices.py). The general theorem above enters through a deterministic matching callback. Here is the separate implementation used for every control, without that callback.

Find small sides $U$ of two-edge cuts of a component, requiring $`|U|\le\max(10,\lfloor\log_2 n\rfloor+1)`$ on an $n$-vertex graph. It suffices to consider pairs with identical nonzero columns in a cycle basis. Indeed their joint indicator is then orthogonal to every cycle, hence a cut, and neither edge is a bridge. Conversely each such two-edge cut of non-bridges has this column equality. Delete each candidate pair temporarily and examine the resulting sides.

Try all four subsets of the two boundary edges. Reject a double use of any one interior endpoint. Delete the interior endpoints used by the subset and compute the possible parities from marked **internal** edges by matching the first remaining vertex in all ways, memoizing by remaining subset. This costs $`2^{|U|}\mathop{\mathrm{poly}}\nolimits(n)`$. Exterior infeasibility is harmless since the test only needs an upper set of attainable parities. If the union is a singleton, remove all its internal marks and add its bit to the target. There is no contraction and each update preserves every global matching's parity test.

With at most $`\max(8,\lfloor\log_2 n\rfloor+1)`$ marks left, enumerate the subset of marks used, rejecting repeated endpoints or incorrect parity. On each remainder forbid all unused marked edges and run ordinary maximum matching. Above this support cap the implementation declines when no general callback is supplied. The rank-one theorem and the implemented recognition domain are distinct.

## A noncut bit invisible to the degree equations

Remove the spoke at zero of a Petersen graph. Use the usual two cycles with steps one and two on five positions. Mark the five outer edges. At each of the four remaining spokes exactly one of two things happens. The spoke is used and neither cycle covers that index, or both cycles cover it. Thus the sets of indices covered on their cycles agree off zero. Since both sets have even size, they agree also at zero. They cannot have size two, as that would require an edge of step one and step two on the same index pair. The rim contributes zero or two edges, and the two exposed ports agree in every completion. [OpenedPetersenParity.invariant](../lean/OpenedPetersenParity.lean) verifies both statements with no assumption on the exterior.

Join the exposed vertices to the two subdivision sites obtained by subdividing one edge of $`K_{3,3}`$ twice. This gives a simple cubic graph on 18 vertices with 27 edges. When the two connectors are absent there are four matchings from the Petersen side and six from the subdivision. When present there are two on the first side and four on the second. There are 32 matchings in total, four with no rim edge and 28 with two. Exhaustive checking finds every edge used. Toggling the five rim edges of any perfect matching preserves the odd-degree equations and changes the marked parity. Thus even after deleting unused edges, the degree equations admit both targets. The matching constraint admits only zero.

The [planar reader](planar-matchings-with-parities-on-reused-prism-ports.md) fails the graph test. The [sector sign reader](learning-matching-signs-only-in-the-measured-prism-sector.md) asks whether crossing parity is affine in the matching entries on the requested sector. Fix a single connector-free Petersen choice. The six lifts of the $`K_{3,3}`$ matchings lie in the zero sector. Every edge is used an even number of times across them. In particular the two outside edges of the subdivided path are each used twice, the middle edge four times. The sum of any affine bit over the six is zero. Yet the six crossing parities sum to one.

For the last assertion order the three left and then the three right vertices. On $`K_{3,3}`$, crossing parity is permutation parity plus a fixed bit, with three odd permutations. For an edge $uv$ replaced by $u,a,b,v$, insert $a,b$ consecutively just after $u$ in this order, with $u$ before $v$. When the original edge is unused, the adjacent pair $ab$ contributes no crossing. When used, $ua$ contributes none and $bv$ has the old crossings. Put the fixed choice separately. Finally an adjacent vertex-order swap toggles crossing parity unless those vertices are partners, an affine change. The obstruction therefore holds in the actual recovered order. Direct linear fitting and the earlier randomized learner both refused the positive case. On the empty sector the sign condition is vacuous.

## Where the extra row comes from

Encode each vertex by the five clauses excluding non-one-hot words of the three signed incidence literals. Complement the bit for one rim edge at **both** ends and use its complemented literal in the parity. Encode the running binary sum of the five marked literals by successive ternary XORs, with a new name for each partial sum. The last update also adds a target $B$, giving an output $z$. Each check is printed by four clauses excluding the wrong three-bit patterns. Use the serial six-use compiler directly.

Before editing, either target permits every matching by choosing $z$ accordingly. Transpose the marker image with the slot testing the negative private start of $z$, using the complementary rail on an inverted tap. The default agrees. On the activated branch the start must be high, so the positive arm is disabled. Every surviving nonconstant therefore represents $z=0$. Conversely every assignment with $z=0$ has its ordinary serial encoding with precisely those starts.

On projection, the positive occurrences of $z$ disappear and its negative occurrences may all be high. The last check becomes binary. The other parity groups retain four forbidden corners each. Every earlier partial sum has at least two uses of each polarity, and the vertex tables retain all five exclusions. The [mixed and two-use solvers](signed-exact-one-choices-at-a-merged-serial-prism-marker.md) miss these cases. In particular the new affine checks reuse matching bits, so a cut on the matching names cannot separate independent instances. The projection reads an XOR with right side $1-B$ on raw choices. Accounting for the one complemented tap restores $B$. The checker also uses the longer switched construction with an upstream parity of three ternary checks, and a control adding one more spoke to the marked set on which both requested values lift.

## Linearly many reused choices

Start with vertices $(i,j,b)$ modulo $`s\ge3`$, with $b$ a bit. Join $(i,j,0)$ to $(i,j,1),(i+1,j,1),(i,j+1,1)$. Replace each first-type edge by the opened Petersen graph with its exposed ports attached to the old endpoints. At the origin instead insert the twice-subdivided $`K_{3,3}`$ with ports at its subdivision sites. Mark every Petersen rim. There are $12s^2-2$ vertices and $5(s^2-1)$ marked edges. The same signed accumulator and single transposition apply.

A matching of either shifted type avoids every connector. Fix these edges and a matching on every Petersen piece, leaving the same six conflicting sign witnesses. The first matching type uses both connectors of every replacement. Together with the other shifted type and the internal completions, these realize every edge. The square torus is a minor. Even after any combination of vertex parity equations, each of the disjoint odd marked rims has odd intersection with the remaining marks. Thus at least $s^2-1$ marks remain under such changes.

For every Petersen piece the two connectors are a two-edge cut of non-bridges. No two-edge cut splits its internal vertices. Indeed there is a path through the exterior between the two open ends. Adding that path to the piece gives a subdivision of the three-edge-connected Petersen graph. A cut separating original vertices there needs at least three edges. Consequently any earlier support elimination that meets such a rim removes the whole rim. Otherwise the ten-vertex side test removes its marks at zero by the proved invariant. The implemented solver resolves every size. This is a decision computation on the recovered graph. It does not price Petersen completions as equiprobable primary words.

## Tests and limits

[Checker](../experiments/check_a_reused_parity_after_projecting_the_serial_prism.py) at 555d92b1.

| Input stage | Controls | Recovered result |
|---|---|---|
| Short signed primary guard | 6,693 names, start 3,208, both targets | 750-bit conditional group or no nonconstant |
| Switched signed primary guard | 17,321 names, start 8,142, both targets | 1,979-bit conditional group or no nonconstant |
| Additional spoke in the projected test | Both targets | Both give valid signed words |
| Growing grouped clauses | 106, 298 and 766 matching vertices | 40, 120 and 315 marks, removed in 8, 24 and 63 ten-vertex sides, respectively |

The two primary checks recover the same five edges in received order, namely $01,02,14,26,46$, and the two requested parities. The growing execution starts from signed projected groups. The earlier existence and compilation arguments supply the transfer to larger original inputs.

The short guard was also replayed at [the canonical numbered bundle frame](../experiments/numbered_comparison_runs_at_the_coupled_coloring_guard.py). The 2,228,769 service blocks give 2,407,070,594 measured comparisons. The exact runs of thirty lanes are shuffled and endpoint orders vary. The only other comparison inputs are the fourteen local checks. Pins use the fixed layout. The repeated native clauses remain implicit.

| Target and tap polarity | Changed primary slot | Output addresses | Returned representative |
|---|---:|---|---|
| Zero, ordinary | 1,956,439 | 1,965,778,045 and 1,965,778,046 | Nonconstant, $(0,1)$ |
| One, inverted | 1,956,438 | 1,965,776,035 and 1,965,776,036 | Constant, $(0,1)$ |

Each replay restores a marked service word and checks every comparison. The XOR readings above are representatives. The activated all-one primary is legal in both cases, as is the independent inactive default. The negative floor has probability $1/2$ of XOR one. The positive floor has probability at least $(1+M)/(2+M)$ for the 750-bit group $M$. The exact-law result uses the [registered correction](exact-two-name-sampling-after-one-serial-prism-cycle-merge.md#restore-positive-temperature-on-the-edited-measurements), including the actual edited comparisons. General SAT and exact joint sampling beyond recognized cases remain open.

For reproduction use Python with NetworkX and NumPy. The Lean theorem at ec93c41d uses only the standard library and reports no axioms. It checks the open local parity, conditional on the two cycle matchings and four retained incidence equalities.

```sh
export PYTHONPATH=experiments
python3 experiments/check_a_reused_parity_after_projecting_the_serial_prism.py
python3 experiments/check_a_reused_parity_after_projecting_the_serial_prism.py --printed 1 0
python3 experiments/check_a_reused_parity_after_projecting_the_serial_prism.py --printed 0 1
lean +leanprover/lean4:v4.19.0 --trust=0 lean/OpenedPetersenParity.lean
```
