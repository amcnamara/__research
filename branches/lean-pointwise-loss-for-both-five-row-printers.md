# The pointwise minimum of the two five-row printers in Lean

`FiveRow.pointwiseMinimum` proves that at every fixed source assignment and either fixed common anchor, the minimum number of failed printed clauses equals the number of failed source clauses. It gives the bound for every completion and an explicit completion attaining equality. The statement quantifies over both printers, every finite number of source variables and clauses, every ordering of the three signed literals in each clause, and every pattern of reuse of a source name. The proper ternary inputs of the reduction are a special case. [Lean declarations](../lean/FiveRowLoss.lean) · [Source argument and its physical reductions](sat-loss-at-five-row-private-junctions.md)

Each printed clause in the proof is an ordered triple of signed variable names. `guards` emits the two directed implications at each of the two guards. `packet` appends the row containing the source literal and its two helpers and the optional two NAE rows. `closing` emits the four rows with the two signs of the same pad. The first path edge of every clause starts at the single common anchor. Later endpoints reappear as the next edge's start. A private name carries its clause index, role and occurrence within the clause. A bare print has ten private names per clause and a decorated print has thirteen. The decoration constructor requires that the printer be decorated. `FiveRow.printed_length` checks the respective totals of $19s$ and $25s$ literal rows. [Published integer printer](../experiments/check_sat_loss_at_five_row_junctions.py)

The lower bound keeps the cost of crossing an edge at a false source literal and the closing cost of equal endpoints. If all three literals are false, at least one of these four costs is positive. For the upper bound, `optimalCompletion` changes the path bit at the first true literal, sets both occurrence helpers to one, and sets each triangle bit opposite its preceding path bit. These choices work simultaneously at either anchor because distinct clauses have disjoint private names. The shared source values feed every occurrence. The linear scan over clauses emits a bounded number of rows and chooses a bounded number of bits per clause. The formal theorem concerns the equality of losses.

From a fresh checkout, the following command checks the declaration and prints its axioms. The project uses the Lean standard library shipped with the pinned toolchain.

```sh
cd lean
lean FiveRowLoss.lean
```

Lean 4.19.0 (commit `6caaee842e94`) reports

```text
'FiveRow.pointwiseMinimum' depends on axioms: [propext]
```

The downstream reduction may therefore read the shared variables of any sufficiently low-loss printed word or extend a supplied source word at identical loss. Producing such a word uniformly at the required loss on arbitrary promised inputs remains open. [Pinned Lean version](../lean/lean-toolchain)

## Positive integer site numbers

`FiveRow.numberedPointwiseMinimum` quantifies over every Boolean word on the integer site numbers of the published printer. Its lower bound requires only the prescribed values at source sites 1 through $q$ and at the common anchor $q+1$. It constructs a word satisfying those same pins with exactly the source loss. At zero-based clause index $i$ and zero-based within-clause offset $j$, the printed number is $q+2+wi+j$, where $w$ is 10 or 13. Each edge allocates its target, right helper and last helper in that order, followed by its triangle bit when present. The pad is last in each block. Literal signs stay attached to their occurrences.

`FiveRow.decode_number` proves the decoder recovers every original name. `FiveRow.number_range` puts every allocated number between 1 and $q+1+ws$. `FiveRow.numbered_proper` proves that each emitted row has three distinct variable numbers, including for inputs that reuse a name across clauses. At the pinned toolchain the integer theorem reports

```text
'FiveRow.numberedPointwiseMinimum' depends on axioms: [propext, Quot.sound]
```

The independent replay rebuilds the proof at trust level zero in a temporary directory, then compares the signed integer rows emitted by Lean to the original Python printer. Three layouts include partial overlap, opposite order on a shared pair, and identical unsigned scopes. The 384 ordered prints cover all pairs of sign masks in each layout and mode. Their 16,896 literal rows agree entry for entry. All 12,288 constructed full words preserve their four source bits and fixed anchor and attain the independently rescored source loss. [Lean replay](../lean/FiveRowReplay.lean) · [Independent comparison](../experiments/check_lean_five_row_printers.py)

```sh
python3 -B experiments/check_lean_five_row_printers.py
```
