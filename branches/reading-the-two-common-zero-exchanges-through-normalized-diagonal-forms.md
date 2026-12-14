# Which hidden exchange changes the marker?

**Counting distinct pairs of observed affine forms distinguishes both reference exchanges.** This gives the extendible marker values on the two public families without either projected field space. One more swap preserves even the separate signed occurrence counts at every site while changing that answer.

## The observation

Take the [numbered common-zero printer](recovering-the-relative-site-indexing-of-two-numbered-common-zero-kernels.md) on the true normalized layout. Keep only the unpinned diagonal forms with their multiplicities, and the marker in the orientation being reported. They can be shuffled and the common affine parameters can change basis. Conflicts have already constrained this space. The test receives no tensor entries outside the diagonal, producer controls, packets, prime labels, common groups or field eliminations.

Write $U$ for the **set** of nonconstant forms whose translates by one are absent. The [mixed-degree reader](../experiments/counting_mixed_charge_degrees_on_affine_diagonals.py) chooses the sites by the known 61 copies on each side. For either event $t$ of a site, or either side of the marker, let $`d_q`$ count variable comparisons controlled by that underlying bit on $q$ colors, including all repetitions in both polarities. Then

```math
 D(t)=\tfrac12\#\{R\in U:R+t\in U\}
     =3d_3+5d_5=D(1+t). \qquad (1)
```

This statement is independent of the check matrices. A single lookup per member of $U$ suffices per requested event. Grouping by common high bits is a speedup when the chosen events occupy fewer bits. The general scan is polynomial in the displayed diagonal.

### Why this counts every comparison exactly

Use the [comparison record identities and conditional color laws](testing-what-normalized-diagonals-preserve-with-all-conflict-edges-erased.md#distinguishing-the-two-sides-of-a-varying-shift). On either setting of the control, one of the two comparisons at a shifted tag $Y$ is active. Write $`M_{tY}`$ for its binary pair marginal with event $t$. The active miss displays $`t+M_{tY}`$ and the other comparison displays $`M_{tY}`$ as an inactive hit on that very half. Both are unmated. Each tag therefore gives a pair in (1). The large event, of conditional probability $`(q-1)/q`$ on its active half, determines its missing tag there. Different tags and distinct edges give different events by uniformity and conditional independence. The other half is empty. This works even when a repeated control governs several edges on one torus.

Conversely suppose two unmated forms sum to $t$. Token remainders are impossible. Their nonzero leaf signatures, modulo the constant token rows, distinguish all their emitted expressions. A non-token event has no such signature after averaging at fixed controls. For the other forms hold all free controls except this one fixed, permitting the two settings by leaving the site unused. The conditional laws are available even when the total charge is wrong. Each probability stays fixed or is zero on one side. On $t=0$ the two probabilities agree. On $t=1$ they sum to one. No conditional probability is one or one half. Thus the common inactive probability is zero, as also checked by `activeHalf` in [UnmatedShiftEvents](../lean/UnmatedShiftEvents.lean). Both events have positive probability on the other side and hence are comparisons on this control.

The possible numerators on 225 equiprobable units are zero, 9, 27, 117, 25, 75, 45, 135, 150 and 180. The only complementary positive pairs are $`(75,150)`$ and $`(45,180)`$ up to order. Each larger one is exactly a missing tag in an active comparison. It has just one affine mate under translation by $t$, and the two records above already exhibit that pair. In particular any discrepancy between the two tag readings in a cubic pseudo-solution causes no overcount. Counting *occurrences* of the smaller form can fail.

## Separating the primes and orienting a sum

The [refined reader](../experiments/two_prime_loads_and_the_signed_five_port.py) matches a member of each pair in (1) with a member of a pair on the complementary half. Require their sum to have multiplicities five and one, in that order, for a ternary singleton, or nine and one or twelve and four for a quinary singleton. Each pair admits such a match because the two shifted pieces of $Y$ sum to $Y$. On the first half the sum must have conditional probability $`1/q`$. Only the smaller piece of a pair at that same prime can have this probability. Count pairs by their possible prime, regardless of how many matches they have, then divide by three or five respectively.

More information is available at five. Count **unordered pairs of distinct last indicators** passing the [zero-side test](testing-what-normalized-diagonals-preserve-with-all-conflict-edges-erased.md#distinguishing-the-two-sides-of-a-varying-shift) at $t$. Each such pair is the two ends of a variable comparison on which $t$ selects equality. The original test still works with shared controls. In its final XOR check, portions on different edges activated on the same half give probability $`8/25`$ by conditional independence. Portions on different halves would give $`1/5`$ on both, neither possible. The genuine terminal pair exists at each matching occurrence. The ends use fresh color tags on every edge. Count a terminal pair once even if several internal witnesses pass.

For a chosen representative $`x_j`$ at each site and for the marker, let $`v_j,w_j`$ be these numbers at $`x_j,1+x_j`$ respectively. The former counts complemented control occurrences and the latter ordinary ones. Let $F$ be half the number of forms with multiplicities 24 and six, in that order. These occur twice per fixed shift of value one. A consequence on the actual representatives is

```math
                 F+\sum_j \bigl(v_j+(w_j-v_j)x_j\bigr)=0
                    \pmod 5 .                              \qquad (2)
```

This sums all printed quinary checks. Each internal link contributes both signs, with five links per join. Their contribution vanishes. In particular (2) keeps the offset even when every reference is reversed. It may be much weaker than the entire projected row space.

## Marker decision and the first failure of the statistic

Use the [two published exchanges](a-common-zero-after-reindexing-the-two-demand-systems.md#the-two-exchanges-on-the-original-names) of quinary generator positions, with the systematic checks of `Dense`, before the masks and order of sites are chosen. Each entry below represents a whole list of 133 sites. The other 105 lists have load eight. There are 464 ternary and 630 quinary occurrences per marker, so its load is 4542.

| Exchanged positions | Remaining five loads in sorted order | Uncovered pairs | Legal marker bits |
|---|---|---:|---|
| Zero and one | 218, 853, 859, 874, 898 | 0 | Fixed sign only |
| Zero and two | 218, 853, 853, 874, 904 | 1 | Both |

For these two cases the maximum alone identifies the exchange. The centered quinary coefficients have positive mass 364 and negative mass 266, with repetitions. A fixed zero shift gives two forms with multiplicities thirteen and ten, and a fixed one shift gives none. Thus counts 728 and 532 distinguish the two fixed signs in the canonical marker orientation. This is the orientation of `decide`. If the marker is supplied with a possible reversal, compare half that count with its two terminal-pair counts instead. The side with the matching number selects the honest bit. The other side is also legal precisely in the second row. This last assertion grants the published common-zero calculation, including its actual lift.

The promise matters. After the first exchange also interchange quinary positions five and six. In each prime these two positions each have one positive systematic occurrence. Their partner positions in the equations have changed. The signed incidence of every site, including separate prime loads and both marker sides, remains unchanged, yet the number of uncovered pairs goes from zero to one. The new opposite placement therefore extends. This collision is for the occurrence statistic. The complete affine lists may still reveal which terminals belonged to the same packet.

## Evidence

The [mixed comparison check](../experiments/check_mixed_loads_at_the_two_numbered_kernel_exchanges.py) eliminates each isolated normalized comparison, with a free control and both fixed controls. Both sides give three and five distinct pairs respectively at the variable gates. Counting record copies gives three and five there but twelve and fifteen in the corresponding true-event restriction. A combined anonymous control with twelve gates yields loads 15, 13, 11 and 9. The [signed row check](../experiments/check_markers_in_both_orientations_of_a_comparison_bundle.py) shares six control forms across 51 local images. It verifies both orientations at each and all 640 affine values over two fixed controls, five choices of references and 64 assignments.

Five larger controls construct the signed packets, retain site multiplicities, variable comparison records on an affine restriction and the local fixed-shift blocks. Every variable comparison uses random masses on its colors summing to the active half, with its actual matched and mismatched records. The receiver sees the merged counter and the marker. These are compressed controls of 12,527,526 entries each. They leave out the vertex records and most of the token printer. The full-list statement follows from the conditional argument above. The independent verifier examines all 18,876 projective pairs. All four legal profiles match, and the additional exchange matches the first profile while changing its verified answer. Among the 24 orders of the first four positions, twelve have maximum 898 and none of those have an uncovered pair. Of the twelve with maximum 904, six have an uncovered pair and six do not.

Run both checks with `PYTHONPATH=experiments` at the repository root. No full regularized matrix or new interior extension is claimed. The affine count reduces the information required on the stipulated alternatives. Arbitrary reindexing and arbitrary check systems still require a way to see shared incidence within each equation.
