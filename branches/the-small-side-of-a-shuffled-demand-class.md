# The small side of a shuffled demand class

On the [growing shared-demand family](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md) at `bfe519d5`, the cutoff **sixteen copies on both sides** is valid. The smallest cutoff that by itself excludes all nuisance classes on these full pair tables is **eleven**. The fixed zero-shift alphabet supplies a nuisance with thirteen equal positive labels and ten opposite ones. This concerns the proposal step, before any field or real verification. A spurious proposal need not spoil a verified decision.

Use the same common relabeling of diagonal coordinates in all tensor axes. Grant the [local laws after moving the defect](thirteen-shared-demands-survive-every-single-record.md#a-common-local-law-after-conditioning) and the [trial and permanent fixing rule](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md#deriving-the-local-tables) for the true numbered layout. The independence needed below is the ability to realize specified local observations, even on the wrong marker. Global solutions need not exist on that trial. We do not assume a simultaneous distribution giving a global solution.

## Counting equal events directly

For each clause, sort its three variable IDs, enumerate all eight assignments in lexicographic order and remove exactly the falsifying corner. In the [independent check](../experiments/check_both_sizes_of_a_numbered_demand_class.py) at `e6236c94`, a positive literal or clause record is represented by a bit mask on local readings. Each reading sets the two literal choices and the seven record choices directly. Equalities and oppositions surviving the full trial rule must respect those readings. Even paths through other owners preserve the relation, by consistency of the three-observation laws. Grouping by exact mask and pairing masks with their complements therefore gives upper bounds.

The first numerical column below maximizes the number of copies of an event of probability at least one half. The last column maximizes the smaller of the two complementary sizes, possibly for a different event.

| Alphabet size | Shift | Signed clauses | Maximum high count | Maximum smaller side |
|---:|---|---:|---:|---:|
| 3 | zero | 14 | 3 | 3 |
| 3 | one | 14 | 3 | 3 |
| 3 | fair | 14 | 1 | 1 |
| 5 | zero | 58 | 13 | 10 |
| 5 | one | 58 | 8 | 6 |
| 5 | fair | 58 | 6 | 5 |

These include two alphabets, all prefixes and the shift comparisons. The controlling bit belongs to its own class. For a free shift no record involving both the control and a color can have probability one half. An unshifted single alphabet is contained in the corresponding fixed-zero case. For fixed zero and five colors the two high masks 7 and 28 have thirteen positive readings each. Their complements 24 and 3 have ten each. Here bit $i$ refers to real color $i$.

No vertex clause can add even a **low** copy to one of those complements. A record of a forbidden triple with one or more hits has probability at most $1/5$, whereas those complements have probability $2/5$. All misses have probability $13/25$. More generally the two complete vertex enumerations give 27 and 275 distinct positive event masks, respectively. None equals a nonconstant subset of any one of the three incident colors. Both shift signs were tested. The parent two-owner extension separates different edges and different vertex tests. In particular a high all-miss event at five colors determines its triple. A free choice in either of the other two colors can change it with the joining edge held fixed at a nonexcluded value. This precludes a second high copy across a join.

For token events, the signed OR clauses along one ordered list distinguish earlier destinations, the newly added one and later destinations. A high nonsingleton prefix or suffix can occur in the four clauses of only one step, plus a literal. At the final comparison the final prefix and opposite last leaf, including their two padded comparisons, still have at most five copies. A collision avoiding one site on both tokens determines the token pair and site. The support of two named destinations is the off-diagonal even when all sites are occupied. No proper event of one token agrees with one of another since the off-diagonal bipartite graph is connected. One can put two specified tokens away from a site and vary the sign there by exchanging two remaining opposite tokens, also when full. Thus no one- or two-token event supplies the sign of that site. Free segment bits have just the literal and the private record on each side.

The replay prices two genuine 43-leaf chains and a fully occupied 30-site control made by closing the same two initial segments at their new last leaf. It compares 1,806 and 870 ordered pairs of distinct destinations. Both give maximum high and smaller counts of five. At one site, project the thirty token destinations and all link and collision records. For each token landing there use its forced sign, and for the unoccupied possibility use both free signs with their correct multiplicities. The 86 and 60 equiprobable readings give sixteen copies on either side, one literal and fifteen links. The 30-site check is a local pool control. It does not change the public 43-site printer.

## Why the ten smaller copies really coincide

Equality under a convenient distribution alone would be insufficient for a lower bound. Here is a second calculation on the actual clauses, using necessary equations of the binary trial reader.

Write $`d_x=T_{xxx}`$ and $`M_{xy}=T_{xxy}=T_{xyy}`$. The last identity follows by summing one slot over the block of each label, using within-block conflicts. For literal $x$ in a clause and any label $t$,

```math
           M_{xt}=\sum_{R\ {\rm assigning}\ x} M_{Rt},
           \qquad d_x=\sum_{R\ {\rm assigning}\ x}d_R .
```

For the first, sum $`T_{Rxt}`$ over the clause block. Incompatible entries vanish. A compatible record $R$ forces $x$ so $`T_{Rxt}=M_{Rt}`$ by summing over the two literal choices. Take $t=x$ and use $`M_{Rx}=d_R`$ in the compatible case to obtain the second.

Use the fixed zero shift of the edge controlled by variable 1 at marker zero. The pad is fixed false. Keep only its 58 signed clauses and their literal blocks.

1. A trial fixing one Boolean variable pins the chosen literal to one in the trial equations, even when expressed by pinning the opposite to zero. Every inconsistent record $R$ then has $`M_{Rt}=0`$ for every $t$ by conflict with the pinned literal. A permanently zero record has this property as well.
2. Project once by the first identity. A literal with no supporting records in one incident clause has all its second moments zero. Every other record assigning that literal now has zero **diagonal**. This last step alone is insufficient to discard the record at second order.
3. Eliminate the diagonal variables over the binary field using those zeros, the block totals one and the second identity. Any record that vanishes for both pin values is permanently zero. Indeed its pair with the tested literal cannot admit the record value one. Only then use this zero at second order in further tests.

The procedure `force` runs these eliminations through stability, then reduces the remaining affine forms. Within each of masks 7, 24, 28 and 3 the reduced forms are identical, with respective multiplicities 13, 10, 13 and 10. Opposite forms differ by one. Both values occur by the local law. Hence the full pair masks are equality or opposition as claimed. This is a sufficient subset of the full trial equations. It proves sharpness for rejecting nuisance components by the two sizes alone. It does not assert that the much weaker stream used in the next test already forces these color classes.

## Choosing only records

Take each original `Injections` input at $k=15$, with 886,405 diagonal labels. Give the first 43 numbers to the records of opposite-token links in the order

```math
      \text{site}=6+((11i+12)\bmod 43),\quad
      \text{bit}=i\bmod2,\quad
      \text{token index}=(7i+3)\bmod15,\quad 0\le i<43 .
```

Each link is read at false pad and the indicated demand bit, forcing the leaf absent. All other labels receive a common shuffled order. Only the 1,980,324 sparse binary masks reach [the support finder](../experiments/shuffled_diagonal_supports_of_shared_demands.py). The [fast joined comparison](../experiments/check_shared_demand_supports_without_a_literal_chart.py) also uses 120,244 literal-exclusion and pin tables for its separate field and interval stages. This grants the same additional information as the parent comparison. It does not implement the astronomical numbered matrix in memory.

The recovered IDs are exactly 0 through 42. The first event is variable 18 at zero. Both field eliminations give signs $`+1,-1,+1,\ldots`$ on the representatives. Complementing the negative terms yields the **same** integer $V=43-W$ at both primes, where $W$ counts original ones. The residues are $`43+\kappa+\beta`$ modulo 3 and 5. The independent token test gives interval $`[15,28]`$ with 1,290 incident labels and 27,090 conflicts.

| Fixed sign | Marker | Both residues | After capacity |
|---:|---:|---|---|
| 0 | 0 | 13, 28, 43 | 28 |
| 0 | 1 | 14, 29 | empty |
| 1 | 0 | 14, 29 | empty |
| 1 | 1 | 0, 15, 30 | 15 |

As a sensitivity check, relax only the first record-to-literal equality in the sparse comparison from mask 9 to implication 11. The sixteen-copy rule then supplies just 42 names, omitting site 18. This is a weakened stream. That relaxation cannot be the actual fixed-pad link table. Absence from a proposal does not rule out a solution.

Run `python3 -B experiments/check_both_sizes_of_a_numbered_demand_class.py --joined`. Without `--joined` the program performs only the local checks. The public address-pair construction and recovery under arbitrary physical-column shuffles remain separate questions.
