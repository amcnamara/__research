# What can one bit carry through crossed wiring?

A twelve-station section can route its twelve copy wires by any permutation. Adjacent sections share a successor edge, including the last edge back to the first section. At each station an exactly-one rule constrains the station bit, the next bit and a copy bit. Two further junctions enforce the copy relation. The public file encodes these junctions as CNF. The family has one three-use site per station, is connected and has proper junctions. For the standard numbering, the number of three-use sites eventually exceeds any fixed multiple of the logarithm of the file length. [Wiring](../PhysicalPnp/WiringCrossed.lean) · [Geometry and scaling](../PhysicalPnp/WiringCrossedSize.lean)

## Why two local counts suffice

Sum the twelve exactly-one equations in one section. If its first bit is $a$ and the bit it passes to the next section is $b$, the result is $3\sum_i x_i+b-a=12$. The difference of two bits can be divisible by three only when the bits agree. All sections therefore carry the same boundary bit. Let $m_{j,b}$ count the local assignments in section $j$ for that bit. For $k>0$ sections the exact number of satisfying assignments of the original wiring is

$$
2^{8k}\left(\prod_j m_{j,0}+\prod_j m_{j,1}\right).
$$

The power of two counts the independent auxiliary choices in the original junctions. In particular, individually feasible sections can make an impossible ring. One section can require a zero at the boundary and another can require a one. [Conservation](../PhysicalPnp/WiringCrossed.lean) · [Exact count](../PhysicalPnp/WiringCrossedCount.lean) · [Opposite boundary requirements](../PhysicalPnp/WiringCrossedControls.lean)

## A curve that survives vanishing counts

The first 4,291-bit file has 1,280 models. Its equal-length partner has none. Both counts are zero modulo five. Preserve the two boundary channels separately. Replace each positive local count by its residue modulo five after removing all factors of five, and give zero the residue zero. Let $u$ and $v$ be the products of these residues in the two channels. In the five-element field, $c=u^2-2v^2$ is zero precisely when both channels have died, since two is a nonsquare. The curve $y^2=x^3+c^2x+1$ is nonsingular at every possible $c$. Its projective point count gives the trace $6-\#E(\mathbb F_5)$. The traces for the original pair are $-3$ and $0$. With either of two positive sections chosen independently at each position, the full count is $(4^k+1)2^{8k}$. It vanishes modulo five for every odd $k$, while the constructed curve still detects a solution. [Curve equivalence](../PhysicalPnp/WiringCrossedReadout.lean) · [Point counts](../PhysicalPnp/WiringCurveFive.lean) · [Calibration](../PhysicalPnp/WiringCrossedCalibration.lean)

The constructor tests the twelve rows on each of 4,096 possible local assignments and splits the survivors according to their first bit. The shared table costs 49,152 indexed row tests per section. Five divisions by five suffice for each local count, two field products run around the circle, and 25 affine candidate pairs plus the point at infinity give the final point count. These charges describe the specified table algorithm. The direct Boolean reader can keep one feasibility bit per channel and decide the same family. [Executable constructor and schedule](../PhysicalPnp/WiringCrossedWork.lean) · [Direct Boolean criterion](../PhysicalPnp/WiringCrossedReadout.lean)

The reader recovers the sections using the public order of the junction records. It accepts arbitrary injective numerical names and numerals with redundant high zeros. On a raw file of $L$ bits, the proved registration bound is $18(L+1)^3+(48L+1)^2+3000(L+1)$ indexed operations. The name-distinctness check also has a separate single-head tape implementation costing $16(L+2)^4$ transitions. The end-to-end native clock for the renamed twelve-station reader remains open. The earlier three-station family has a two-sided classifier on every raw input with a native bound of $12(L+2)^2$. [Renamed readout](../PhysicalPnp/WiringCrossedNamesRead.lean) · [Registration costs](../PhysicalPnp/WiringCrossedNamesWork.lean) · [Alias check](../PhysicalPnp/WiringCurveNativeRoles.lean) · [Three-station classifier](../PhysicalPnp/WiringCurveNativeVerdict.lean)

## What the ordinary solvers see

The reproduced comparison uses 28 files, 112 branching runs and 28 orders computed from the original incidence graph. The field searches solve the reduced data equations and enumerate Boolean settings of their free coordinates. Branching, residual matching and incidence elimination see the full original junctions. The last two columns count actual loops in the minimum-degree implementation.

| Five sections, renamed, 36,529 bits | Exact models | Branch points across four orders | Boolean trials over $\mathbb F_3$ / $\mathbb F_5$ | Largest encountered width | Candidate vertices scored / tuples tested |
| --- | ---: | ---: | ---: | ---: | ---: |
| Mixed positive | 1,126,999,418,470,400 | 37–704 | 1 / 1 | 4 | 88,410 / 14,736 |
| Matching end conditions | 70,368,744,177,664 | 91–4,996 | 8,197 / 5 | 4 | 88,410 / 14,415 |
| Incompatible end conditions | 0 | 3,337–5,043 | 16,384 / 8,192 | 5 | 88,400 / 16,241 |

The largest width encountered anywhere in the comparison was five. A separate proof applies to every arrangement in this family. A path of bags can hold one whole section, the next entry bit, and the bit where the ring closes. Each bag contains at most 86 site and junction vertices, giving width at most 85 independently of the section count. Local elimination on these bags already has polynomial work on the family. Bounded-incidence-width counting has a substantial prior literature. The finite-field readout gives an exact geometric translation and the ordinary decomposition explains the scaling. [Path decomposition](../PhysicalPnp/WiringCrossedBags.lean) · [Slivovsky and Szeider on CNF incidence width](https://ac.tuwien.ac.at/files/tr/ac-tr-20-006.pdf)

Run `python3 scripts/crossed_wiring_baseline.py` from the repository root for all rows. The separate Lean parsing regression also exercises padded 12,277-bit and 51,697-bit pairs, rejected aliasing, and malformed input. [Independent comparison](../scripts/crossed_wiring_baseline.py) · [Lean compiler fixtures](../scripts/CrossedWiringWords.lean) · [Renamed-file regression](../scripts/CheckWiringCrossedNames.lean)
