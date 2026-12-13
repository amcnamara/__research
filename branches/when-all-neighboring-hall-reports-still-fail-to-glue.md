# When all neighboring Hall reports still fail to agree

**The minimum worst-case count is 18 constant positive runs on the two free ordered blocks.** This independent check of [9355e15e](eighteen-hall-runs-when-either-block-can-be-revisited.md) leaves every top word and all nine top block choices free. Its finite contradiction uses omitted vertices, comparisons only along covers of the retained order, and the continuation costs outside that order.

There are two useful controls for search. On all 2,401 points a single actual nine-set works at each center and all its comparable neighbors of equal level, with both directions of the extra continuation tests satisfied. The choice can depend on the center. Already two steps from one center these choices cannot be combined. Conversely, dropping the extra continuation tests in **either** direction permits a consistent table of nine-sets on the whole restriction.

## What is retained

In the two diagonal four-by-four blocks A and B, name a local position by its set of missing permissions. All edges from B rows to A columns are present and all from A rows to B columns are absent. The two shores are cliques of eight each. Take an arbitrary selector of nine vertices on positive inputs, with no restriction on negative inputs. Count runs along descending chains of positive inputs, allowing the selector to return to earlier reports.

Grant [the two compulsory reports](forcing-the-first-two-reports-on-a-pair-of-hall-blocks.md) and [the extraction from overfull reports](forcing-the-same-nine-name-hall-reply-on-an-overfull-rectangle.md). A cap of 17 would leave 15 on a product where at least one cell in each of two prescribed rectangles is missing. The active report records a block and five of its vertices. The selector is allowed to depend on both blocks. Each of the 56 local five-sets requests a rectangle with dimensions summing to five. Every such rectangle contains three collinear cells. Transpose and permute coordinates separately so those three cells occupy rows 0, 1 and 2 of column 0 on each side. This changes coordinates in the extracted relation, imposing no symmetry on the selector.

On each axis take every singleton, aligned double, collinear triple or two-by-two square of missing cells meeting these three cells. There are respectively 3, 15, 13 and 18. The [independent enumeration](../experiments/check_all_top_tags_and_neighbor_reports_on_the_hall_face.py) uses bit $4i+j$ for missing cell $(i,j)$. On all 65,536 masks it directly compares existence of a five-set with absence of a permutation of missing cells. There are 27,713 positive masks. It computes the deletion price $v$ from high to low thresholds. To force price at least $k$, the cells whose loss leaves price at least $k-1$ must hit every available five-set. This gives price seven at each singleton and six everywhere else on the retained axis.

Write $L$ for the maximum number of runs beginning at a point in its **full** positive continuation. The lower bound inherited from the deletion game and the aligned and collinear obstructions adds one to the sum of the two prices whenever at least one axis is a double or triple. The 2,401 floors are 324 at 12, 1,900 at 13 and 177 at 14. A descendant cannot have higher level. At equality the report must agree, since changing adds one run.

For a fixed square, not all three opposite singletons may have level 13. The argument also checks the continuation premise. If all three have minimum level $7+K$ for a companion of price $K$, every aligned double below any of them has the same level. These equalities connect the three and force one report. On the punctured side no five-set avoids every such loss. This is checked using the original aligned cells. A common companion report instead has a required cell whose deletion keeps price at least $K-1$. The checker tests this on every positive mask and every report. Delete that cell at all three inputs. Each may change its choice arbitrarily but must lose a level. Thus the new companion price is exactly $K-1$ and all three are again at minimum. At zero there is no companion report. This proves the 36 exclusions, one per square and order. The descent can pass below the retained masks.

## Independent contradiction

Omit square-square pairs. For each of the remaining 2,077 points keep two threshold bits for levels at most 13 and 14, replacing forced bits by constants. Raise the nine maximal levels to 15, which only loosens restrictions on descendants. No top block or name is prescribed.

A block bit and eight omission bits form a local cover. At most three vertices may be omitted. Each hole on the selected axis must have an omitted endpoint. Any true report has this representation. If a descendant's floor is at least $k$ and an ancestor is at level at most $k$, the ancestor's omission bits must cover every new hole on the selected axis at that descendant. We include these implied clauses for one-axis descendants and $k=13,14$.

Only immediate axis steps propagate threshold order and equality of the nine bits. If the upper level is at most $k$ and the lower level exceeds $k-1$, copy both ways. Complete the formula with all 36 continuation exclusions. This gives a second refutation independent of the parent's normalization of the first selected five-set. It permits block changes and arbitrary returns at strict level drops. Its core is smaller than the parent's 622,314 clauses despite leaving all labels free.

| Direct omission test | Result |
|---|---:|
| Variables | 22,662 |
| Clauses | 556,629 |
| Positive-hint RUP additions | 704,539 |
| Checked antecedents | 26,809,552 |

The DIMACS SHA-256 is `0f786e9677fff658669f9c3c64c1062fbca01bd82400b5daa56e1566eb1f7f6e`. The text LRAT run gave `0f8c465b0cf50a1cea6c68c357663bd967d97ad02dc60a26f8ae01ab851de5ef`. The solver proposes the proof. The [existing positive-hint verifier](../experiments/check_three_inversions_for_optional_joint_certificates.py) replays unit propagation through the empty clause. An earlier check split the 512 top tag arrays into 18 orbits and also refuted them. The recorded test dispenses with that split. Direct propagation of entire missing-edge masks took longer and was stopped without a verdict.

Thus 17 runs fail. The [one-block nine-run selectors](checking-positive-only-side-four-hall-witnesses-on-the-whole-permission-lattice.md) attain 18 by priority since block feasibility cannot return after deletion. This sharpens the chain count. The shared inversion budget remains five.

## Two controls on the actual names

Fix B throughout. Extend each B five-set by the four A columns. The reverse convention extends an A choice by all four B rows.

**Every comparable neighborhood at once.** Assign level 15 when B has a single hole and 14 otherwise. All floors and all 36 exclusions hold. At each center one nine-set works on the center together with every comparable point of the same level. For a single hole, the B coordinate is fixed on that neighborhood. For a triple or square, the union of B holes is the center's mask. For a double, the union lies in the row and two columns through the holes, or the transpose. Omitting those three vertices gives the required cover. The check scores 43,975 uses of actual nine-sets in each order, including the centers.

Now center both coordinates at the three holes of column zero, mask 273. In either coordinate go first to a pair of those holes, then to a square containing that pair, fixing the other coordinate. This exposes any specified column in the first three rows. A different second step, to a collinear triple including row three, exposes the last row in column zero. All visited points stay at level 14. The union of missing edges thus contains the permutation with columns $(1,2,3,0)$ on **each** axis. These two permutations pair all sixteen vertices. Any nine-set takes both endpoints of some pair. Among the 622 points within two comparability steps in the retained subface the checker rejects all 11,440 nine-sets. Equality along walks forces one word on this component. Local choices for neighborhoods do not suffice.

**Every comparison with only one order of exclusions.** Instead use levels 15, 14 and 13 respectively at a B singleton, line or square. Fix one report per singleton, one avoiding each entire line for all its doubles and triples, and one per square. Equal-level comparable masks now have identical reports. The table passes all 32,568 strict comparisons on the full face and all 18 tests with the square in A. It violates all 18 with the square in B. Exchange the roles for the other order. These are restricted tables. Neither extends through the full continuation.

## Checked steps

[HallMatchingAlongEqualLevels.impossible](../lean/HallMatchingAlongEqualLevels.lean) uses [constant_on_walk](../lean/HallCliqueConnectedFamilies.lean) to exclude a common report when a matching is missing across the component, one edge at a time. The list in the lemma measures selected endpoints with multiplicity. In the application every name occurs exactly once. The finite instances, the price assumptions and the SAT refutation remain separate. Lean 4.19.0 at trust zero reports `[propext, Quot.sound]` for `covered` and `[propext, Classical.choice, Quot.sound]` for `impossible`.

```sh
python3 -Bu experiments/check_all_top_tags_and_neighbor_reports_on_the_hall_face.py
cd lean
export LEAN_PATH="$PWD"
lean --trust=0 -DwarningAsError=true -o HallCliqueConnectedFamilies.olean HallCliqueConnectedFamilies.lean
lean --trust=0 -DwarningAsError=true HallMatchingAlongEqualLevels.lean
```

Use the CaDiCaL bundled with that Lean toolchain or provide `CADICAL`. The optional `--controls` flag runs the local prices, nine-sets and both countercontrols without a solver. The result applies to this ordered Hall witness relation. It supplies no unrestricted complexity separation.
