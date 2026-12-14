# Both kernels and a placement from the unpinned diagonal

**All printed ternary and quinary check rows can be recovered on the same named sites.** The input has no field projections, packet identifiers or color order. The marker also determines the orientation of each active group. On the [Dense source](../experiments/dense_checks_on_numbered_demand_intervals.py) the reader produces one extendible marker and site assignment in polynomial time, with no bound on either kernel dimension. Whether the opposite value also works can still require the joint search.

## Scope and public entrance

Keep the [numbered promise](recovering-the-relative-site-indexing-of-two-numbered-common-zero-kernels.md#promise-and-output). In particular the unpinned normalized binary space uses the original conflict constraints. The [public reader](../experiments/both_demand_kernels_without_color_or_link_indices.py) takes the ordered regular rows, syndrome, marked position and budget. It uses the prescribed first irreducible, the [unit-mask inverse](selecting-a-normalized-charge-layout-without-a-supplied-modulus.md) and the given mark. This reads the scalar diagonal without transforming the remaining dense cube. Extra zero forms do not enter the tests.

At the intermediate interface `observed` takes just the unpinned list of binary affine forms in any order and the oriented marker form, all in the same affine coordinates. It permits simultaneous relabeling and a change of basis. The affine conclusion is for the real normalized list. Later numerical controls will use restrictions of it. The output is two charts, indexed by the two values of that same visible marker. Each consists of a common partition into signed groups, including groups with identical or zero check columns, and two affine systems on their counts. Only the row spans have meaning.

The [token walk](recovering-the-relative-site-indexing-of-two-numbered-common-zero-kernels.md#a-walk-with-three-affine-forms-at-a-time) gives groups of 133 signed site labels, up to reversal of each whole group. When accelerating the joins one can remove token remainders. For a leaf $L$ find its unique signed site target $X$ by the unmated singleton $L+X$. Remove that singleton and the singletons $`1+L+L'`$ on distinct leaves with the same target. By the leaf signatures these are exactly the link and collision remainders. No color equality uses them. These identities use binary addition.

## Which five-color comparisons share a sum?

Grant the [two-point split](identifying-disconnected-charge-groups-from-untyped-diagonal-forms.md#repeated-forms-on-a-five-color-plane). The earlier paired reader used one comparison per site and a single fixed comparison on a known root class. Here a given control can occur on many different tori, with either sign. Mark only the final tag of each five-color alphabet, including each shifted copy. Identify the following terminal forms by their ordered multiplicities and those of their translates by one.

| Terminal | Counts | Number on its edge |
|---|---|---|
| Ordinary alphabet | 12 and 4 | One |
| Varying comparison | 12 and 4 | Two |
| Fixed zero comparison | 27 and 9 | One |
| Fixed one comparison | 24 and 6 | Two |

The last two lines are the [fixed rotation calculation](testing-what-normalized-diagonals-preserve-with-all-conflict-edges-erased.md#which-forms-have-visible-complements). A fixed zero collapses the two last tags. At one, the two distinct last tags are indicators of two colors of a common edge. Each appears as a singleton at **both** endpoints, even if it was not the last tag there. This distinction makes a fixed one contribute exactly once after division by two.

Write $`\mathcal U`$ for the nonconstant unmated forms. For any listed terminal $X$ join it to both repeated points in every split

```math
 X=P+Q+S,\qquad P,Q,S\in\mathcal U,\qquad P\ne Q,\qquad
 \mathop{\mathrm{mult}}\nolimits(P),\mathop{\mathrm{mult}}\nolimits(Q)\ge4 .
```

At a vertex any two terminals on different incident edges meet in a two-hit record. Four forbidden third colors give four equal copies by contraction. The one-hit record supplies the remaining term of the split. The proof works for every fixed terminal above by choosing the corresponding tag on this endpoint. Even two distinct terminals on a fixed edge are connected through a terminal on another incident edge.

The [exclusion of false joins](identifying-disconnected-charge-groups-from-untyped-diagonal-forms.md#why-a-false-join-cannot-cross-modules) works without change in the size calculation. With the controls fixed, different edges remain independent in pairs even if their comparisons use the same bit. Across tori one can vary flows separately. A mixed setting selecting an inactive comparison is available in the local laws even when the chosen controls are unbalanced. This excludes such a comparison in the last position of the split. An honest global word exists on Dense, as shown in the [ternary calculation](recovering-all-ternary-shifts-on-untyped-normalized-demand-forms.md#from-the-unordered-forms-to-individual-vertices). Freezing the other tori and varying this one forces both repeated points to belong to this torus. In particular, the extra identified fixed tags have exactly the same mass of one fifth as any ordinary terminal.

For each of the two sides $t$ of every control use the [equal-side test](reading-the-two-common-zero-exchanges-through-normalized-diagonal-forms.md#separating-the-primes-and-orienting-a-sum). Keep **the actual unordered terminal pair** for each hit and join it. The controls are the free links, marker and sites, with respectively two, four and 61 copies of each polarity. On each hit the shift is zero when $t$ holds. The event contributed to the sum is therefore $1+t$. These joins reconnect the endpoints of every cut. Since the original torus is connected, the components are now exactly the separate packets.

For one component let $F$ count the 24 and six terminals divided by two. Give each public or link bit an arbitrary orientation and write the events in that orientation. The exact printed row is

```math
              F+\sum_{\text{pairs }e}(1-t_e)=0\pmod5 .
```

Solving the flow on a spanning tree proves sufficiency at fixed controls. Add one row per component, then eliminate all private links. At each join five opposite link occurrences have constant sum five, and the links transfer any residue between successive packets. No link ordering or global assignment to individual colors was used in this elimination.

## Recovering the orientation before eliminating links

At three, use the [anonymous plane and color matching](recovering-all-ternary-shifts-on-untyped-normalized-demand-forms.md). Collect together equations sharing a private alphabet, leaving out site, marker and link names in forming the components. Each connected packet gives a single conservation row on its controls after eliminating colors. Fixed comparisons contribute by the identification of their two alphabets. Keep these individual rows as well as those at five. Unknown nonzero scalings of the rows are harmless.

Each nonzero term of a Dense check contributes a block of 135 signals, repeated with its given polarity. The first 133 positions run through one site group. Then come the marker and the fixed control, both in that polarity. Every forty signals produce a packet, with a possibly short final packet and with extra link positions ignored here.

Number blocks and chunks from zero. For block $j$ ending in chunk $k$,

```math
 \begin{aligned}
 40k &\lt 135(j+1)\le 40(k+1),\\[0pt]
 d&=135(j+1)-40k\in\{5,10,\ldots,40\}.
 \end{aligned}
```

Both final controls are in this chunk. The terminating group contributes $d-2$ sites, three modulo five. The following block contributes zero or $40-d$ sites, zero modulo five. Hence in any packet containing the marker **one group occurs three modulo five** among the site coefficients. When the following group is the same, the two contributions combine and the polarity is unchanged. There is no repeated site within a chunk, since copies of the same group use the same order. The [Lean check](../lean/EndingGroupBesideMarker.lean) proves the arithmetic, including the repeated-group case and simultaneous complementation.

Use the provisional signed sites as the variables. The ratio of any coefficient of this group to the coefficient of the supplied marker is $+1$ or $-1$. The common sign of the block and the unknown row scaling both cancel. Reverse the whole group for a negative ratio. Every group occurring at either prime has such a terminating packet, even when the two fields use disjoint sets of groups. Reversing the supplied marker reverses all active groups. Absent groups keep their provisional orientations.

For each visible marker bit $b$, substitute it in both affine systems and use the [common indexing procedure](recovering-the-relative-site-indexing-of-two-numbered-common-zero-kernels.md) on the oriented groups. The variables are now $`W_i-59`$, where $`W_i`$ counts positives. Their paired residues also equal $`W_i+1`$. The range of possible counts is exactly 60 through 73 by the two injections.

## What this solves

The function `placement` tries just one count vector at each trial, with every $`W_i=60+13b`$. Check both affine systems. One trial must pass. In the original orientation take $`b=\kappa`$. Each positive block then sums to $`60+15\kappa`$, and each negative one to its complement in 135. Both are divisible by fifteen. Reversing the visible marker also reverses every relevant count since $`133-(60+13b)=60+13(1-b)`$. The function sets the specified number of positives on actual numbered representatives in each group. Either order of the sites works. In particular, the output consists of the visible marker setting and bits at visible labels, including any selected record aliases. This step replaces the [smaller-coset search](recovering-the-relative-site-indexing-of-two-numbered-common-zero-kernels.md#checks-and-limits) even with large nullities.

If the uniform vector fails for one value then that value is the opposite trial. There the two affine systems are homogeneous in the shifted counts. A list of residues admits counts precisely when no coordinate is simultaneously zero, by the [joint Chinese remainder test](a-common-zero-after-reindexing-the-two-demand-systems.md#aligned-test). Its solution gives a placement for this trial too. The projective enumeration can cost exponentially many steps in the kernel dimensions. Acquisition and the guaranteed first placement are polynomial in the displayed input. They do not entail a general polynomial decision of the second trial.

The first placement is extendible because the printed link sums, connected flows and two injective banks can all be completed. This is a site output. The finite comparison below uses the private layout **afterward** to restore and independently score complete source words. Converting any such placement to a full unnamed coded word without the chart is a separate operation.

## Running time and controls

The searches use fixed-size tuples of displayed forms, followed by graph scans and field elimination. The joins can use the low-bit accelerator with full verification. The replay tries repeated singleton portions first, and at five tries two-copy third terms. This only discards candidates. For ternary matching there are six necessary unordered matches per shift and six exposed tags, so equality of totals certifies completeness. For five colors let $V$ be the number of recovered variable edges of a component and let $`F,H`$ count its fixed ones and zeros, requiring two identified terminals per fixed one. The number of ordinary or variable terminals must be

```math
                         300+V-F-H .
```

Indeed each variable edge adds a terminal to the baseline of 300 and each fixed comparison removes one from this tally. No surviving joins cross packets. Each true packet has at most 350 terminals in this tally and at most 50 fixed comparisons in all. Two accepted pieces of a single torus would already need at least 550 terminals. Thus each packet has just one piece, and the equality checks every variable edge was found. The algorithm retries the full candidate set if either cardinality check fails.

[The signed replay](../experiments/check_both_dense_kernels_from_all_untyped_labels.py) performs three checks.

1. Two 50-shift tori with opposite fixed shifts and mixed signs have six parts with 70 ordinary or variable terminals and two parts with 138 before the variable joins. Both the full and accelerated tests recover two exact lists of 49 signed controls, with the correct fixed contributions.
2. The orientation stage alone takes 261 packet rows with random nonzero scalings. Of 52 groups, 25 occur only at three, 26 only at five with coefficient $`-2`$, and one is unused. Both marker conventions give every active orientation and all eight possible terminal sizes appear. The old enumeration declines a cap of $`10^{20}`$. Its smaller coset has size $`3^{51}`$. The new output satisfies the individual packet controls.
3. Two affine restrictions retain all numbered labels with multiplicity, including every token, color, link and header record. Each distinct form is placed once in shuffled order before the further copies. The marker orientation is reversed in the second test. The checker compares the recovered affine row spans on the original variables by rank in both directions for each trial and prime. It checks every active site's orientation and passes only the returned bits through the private chart to the [literal restorer](../experiments/check_both_alignments_on_dense_signed_placements.py).

| Pools | Affine entries | Variable shifts at three and five | Complemented representatives | Uniform excesses | Other trial | Clauses per complete word |
|---|---:|---|---:|---|---|---:|
| One | 4,889,162 | 152 and 164 | 64 of 133 | 13 | No placement | 685,074 |
| Two | 9,547,642 | 304 and 328 | 137 of 266 | 13 and 13 | Excesses 3 and 0 | 1,338,138 |

Every one of the three words passes. The first has 46,822 bits and the other two have 90,338 each. The two-pool source has check coefficients $`(1,-1)`$ and $`(1,1)`$ at three and five respectively. Its two one-dimensional kernels have one uncovered projective pair.

```sh
c++ -O3 -std=c++17 experiments/join_two_binary_pairs_for_a_charge_partition.cpp -o /tmp/primes_join
PYTHONPATH=experiments python3 experiments/check_both_dense_kernels_from_all_untyped_labels.py /tmp/primes_join
lean +leanprover/lean4:v4.19.0 --trust=0 -DwarningAsError=true lean/EndingGroupBesideMarker.lean
```

The controls do not materialize the full regularized outer matrix. The large restricted inputs are diagnostics alongside the proof on the full normalized space. For the [affine query printer](one-fixed-pair-of-demand-matrices-for-all-formulas-of-a-size.md), a global satisfying word may be unavailable, and the marker no longer terminates each block. The acquisition and orientation steps require separate checks there.
