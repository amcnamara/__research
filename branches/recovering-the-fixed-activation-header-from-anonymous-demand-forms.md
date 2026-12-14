# Recovering both active systems when the comparison body is fixed

The [ordered numbered reader](../experiments/reading_fixed_activation_headers_on_numbered_demands.py) recovers the effective affine equations at both marker values on the single-pin and balanced versions of the [fixed-body source](one-fixed-pair-of-demand-matrices-for-all-formulas-of-a-size.md). It uses anonymous **pair** entries of the unpinned tensor. After two rounds of linear restrictions it uses only the diagonal forms, with the marker itself recognizable at an active query. No table of switch or clause names reaches this step.

Use the [direct hypotheses](recovering-anonymous-charge-lines-without-a-global-satisfying-word.md) with the two selector headers in place of direct pin changes. The ordered layout uses the prescribed modulus, consistent repetitions and zero padding. The output gives both fields on the same signed site groups. A group may be reversed, which negates its count coordinate in both fields. Recovering the original order of all input clauses, or deciding the joint affine cover problem in polynomial time, is outside the conclusion.

## Why include pairs?

Write $`d_i=T_{iii}`$ and $`M_{ij}=T_{iij}`$, sharing the same affine parameters and using the [normalized marginal identities](testing-what-normalized-diagonals-preserve-with-all-conflict-edges-erased.md#two-bounds-on-the-affine-space). The diagonal of a forced gate output can be a constant even while its pair rows still vary. The code at `f83e39583` tested lists with fixed selectors evaluated. **The public correction at `aa1c7c299` precedes that test.**

On the current affine space read every constant diagonal. Simultaneously impose

```math
              M_{it}=d_i d_t \quad\text{for every }t
              \quad\text{when }d_i\in\{0,1\}\text{ is constant}.
```

Re-express every diagonal and the visible marker by eliminating the new binary pivots. Repeat once. Neither pass selects a marker bit.

Why does this suffice? First restrict to the small selector header. The seven pad exclusions force the pads false. Each parameter has either one padded pin or four clauses excluding the wrong parity. With the pads false it is fixed. The four clauses for output $z$ select $`z=1-\beta`$ for a live switch and $z=c$ for a switch with fixed value $c$ otherwise. Here these statements hold already for the **diagonals**. The [exact three-block elimination](../experiments/check_the_diagonals_of_an_isolated_selector_gate.py) restricts to the pad, original marker equality, the two parameter pins and a single gate. It tests both encodings, both switch values, and both values of $c$. In each case every output diagonal and every record form agrees with its entire truth table on the two marker values. This finite calculation suffices because each such subtable of the normalized space obeys the same local equations.

Consider any literal inconsistent with a fixed input to an edge comparison. Its diagonal is zero. After the first pass a clause record $R$ giving this literal the wrong value has zero diagonal, since its pair with the literal equals $`d_R`$. After the second pass its entire pair row is zero. The same holds for any label conflicting with the forced value of either pad.

This permits **adjoining the direct pin in the proof**. Add a clause block pinning the comparison input with the two false pads. Give the unique correct record the constant value one, with its slice equal to $M$, and give all other records zero slices. Indeed every old label incompatible with the chosen record has zero pair row. All cubic conflicts involving the chosen record therefore vanish. Contractions with a new block are identities, including repeated indices. With several adjoined blocks use the same construction simultaneously since their correct records agree. Thus the isolated direct-pin calculation really does apply to the restricted space. A live output is still variable. At each such edge use the local pair identities with the actual output label for the split. Only its diagonal is needed to identify the matching control as the negative marker.

Conversely the restrictions keep every witness used in the [one-packet proof](recovering-anonymous-charge-lines-without-a-global-satisfying-word.md#evaluating-a-line). Evaluate all header variables and records literally at the chosen marker. A constant diagonal must agree with its value on every supported reading, by the one-label freezing argument. Therefore every local witness satisfies the first pair restrictions. The same implication holds at the next pass. This protects the line and shift exclusions on either marker trial, including when no joint solution exists.

## Price from the ordered matrix

After binary elimination on the given rows one can project $M$ without expanding the whole coefficient tensor. For binary encoder rows $u,v$,

```math
              T(u,u,v)=\sum_{i,j}u_i v_j M_{ij}.
```

Terms with distinct first two indices cancel by symmetry. Take $L$ independent unit-mask evaluation rows of the scalar encoder, with $L$ the padded coefficient length. They exist by injectivity of polynomial evaluation. The [diagonal address](selecting-a-normalized-charge-layout-without-a-supplied-modulus.md#only-a-single-scalar-code-is-needed) at scalar position $a$ already locates the triple of three equal rows. To replace the last position by $b$ add $`3k(b-a)`$ to the first copy's address, where $k$ is the repetition count. The code checks all $k$ copies. Symmetry of $M$ permits the upper triangle alone.

This reads $`L(L+1)/2`$ groups of repeated entries after the common affine solve. Apply the scalar inverse in each of the two modes, using the same parameters throughout. This price excludes neither the initial scan of the numbered matrix nor elimination on its binary system. Both operations, the two pair passes, and the subsequent incidence tests cost polynomial time in the displayed input. A different order or unknown modulus requires a separate layout guarantee.

## Removing the extra copies and orienting the marker

Let $n$ be the number of selector sites in the input formula. Each of the $n$ switches has two outputs, one per prime. There are four original copies of each marker polarity. When an output is inactive, its first two clauses still read the marker, each adding one copy per side. At an active output all four clauses involve the marker directly or through the output. The output's own variable supplies one more copy. All parameter pins use constant bits. Thus the count on each side is

```math
                4+4n+6a ,
                \qquad a\in\{0,1\}
```

where $a$ indicates a live question. No body record contributes another copy by the direct local laws. The [list of mated forms](testing-what-normalized-diagonals-preserve-with-all-conflict-edges-erased.md#which-forms-have-visible-complements) at sixty tokens per bank contains no other nonconstant pair with equal even counts of at least eight. The residue modulo four distinguishes the two cases and gives $n$. For an intermediate list with the marker name withheld, this identifies the event pair.

Temporarily zero the surplus marker copies, preserving every label position and four copies on each side. This restores the counts in the direct tests. In the active case exactly **one** variable quinary comparison uses this event pair. The [equal-side test](reading-the-two-common-zero-exchanges-through-normalized-diagonal-forms.md#separating-the-primes-and-orienting-a-sum) identifies the actual event that sets the shift to one. It is the negative marker. Take its complement, before any affine equation rescaling, to recover the original positive orientation. If an oriented marker is supplied, output both charts in that requested convention. With no live question neither system uses the marker.

The remaining control occurrences have exactly the fixed values or variable signs used in the [direct argument](recovering-anonymous-charge-lines-without-a-global-satisfying-word.md). The two independent link eliminations return the effective offsets on the same groups. The receiver needs no correspondence of positions between different files. It recovers the effects of earlier answers and clause activations in those equations, without claiming a reconstruction of the named parameters.

## What was checked

**Before conditioning.** [Exact marginal elimination](../experiments/check_inactive_selector_pairs_in_both_numbered_charges.py) retains a shared affine chart for all repeated-index entries. Attach a comparison to one inactive output, keeping the original pins and pads. The output bit is constant in all eight tests. The ternary tags still have multiplicities five and one, or the quinary terminals twelve and four. The original fixed-edge test misses them. This example concerns that rule on a local subsystem. Extra relations on a whole input could determine more.

| Alphabet | Pin | Labels for single and balanced | Distinct raw forms | After one and two passes |
|---|---:|---:|---:|---:|
| Three | Either | 215 and 257 | 40 | 10 and 10 |
| Five | Zero | 543 and 585 | 88 | 26 and 26 |
| Five | One | 543 and 585 | 88 | 28 and 28 |

Both passes give the necessary fixed-terminal signatures on the shuffled coordinates. The [address check](../experiments/check_the_pair_square_on_the_regular_charge_numbering.py) independently inverts the address arithmetic on 6,846 repeated positions in six sizes through field order 4,096. The two smallest use enlarged coefficient lengths as algebra controls. A damaged repetition is detected in each. These tests do not materialize the full outer matrix.

**After conditioning.** The following checks of `observed` and the packet readers use affine restrictions with the selector outputs evaluated as prescribed, as in `f83e39583`. They check the combinatorial and literal steps separately from the pair tests.

* In the [two-pool check](../experiments/check_shuffled_kernels_across_fixed_selector_headers.py) the rows in writer coordinates are $`x=13+\beta`$ and $`5x+y=5-10b`$ modulo fifteen with $b$ a single pin. Changing $b$ forces the opposite marker. The body, pools and bank signs are identical. The single header changes one clause, the balanced one changes four and preserves all signed singleton and pair counts. The restricted lists retain 9,899,250 or 9,899,334 labels. Without the marker name, the reader recovers both orientations of the random mask across the two tests, 2,200 ternary planes and 454 and 327 variable shifts. The verifier compares the two affine spans separately at each prime and marker. The 96,910-bit restorations pass 1,386,490 or 1,386,502 clauses each. This algebra example has no monotonicity requirement on the set of old clauses.
* The [actual three-variable check](../experiments/check_selector_signals_on_both_triple_activation_headers.py) compares masks 254, 253 and 255 after two zero answers in balanced mode, and 191, 127 and 255 after two one answers in single mode. Query the last bit. In each triple the answers are forced zero, forced one, then neither. The anonymous list here includes the header and eight selector-driven packets, with 851,880 or 851,530 entries. The check supplies the other 762 rows and the naming for merging with those rows. All four restored 3,062,660-bit words pass, two at 40,615,806 clauses and two at 40,615,756. The verifier uses the private chart to fill the remaining variables. The joint search still enumerates the two affine spaces.

```sh
c++ -std=c++17 -O3 experiments/join_two_binary_pairs_for_a_charge_partition.cpp -o /tmp/selector_join
export PYTHONPATH=experiments
python3 experiments/check_the_diagonals_of_an_isolated_selector_gate.py
python3 experiments/check_inactive_selector_pairs_in_both_numbered_charges.py
python3 experiments/check_the_pair_square_on_the_regular_charge_numbering.py
python3 experiments/check_shuffled_kernels_across_fixed_selector_headers.py /tmp/selector_join
python3 experiments/check_selector_signals_on_both_triple_activation_headers.py /tmp/selector_join
```
