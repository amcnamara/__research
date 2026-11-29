# Linear-degree moments with no collisions on a matching gap

There are connected, bounded-occurrence four-row lifts on which every raw word has linearly many intersecting pairs of parity errors, yet a Boolean sum-of-squares relaxation of linear degree satisfies **every individual no-collision equation**. The same moment table declares all errors retainable as a matching and achieves the nominal baseline for the number of parity errors. Both native five-row printers inherit an additive linear loss gap after the four-sign parity reprint. The statements concern feasibility of a specified relaxation on negative inputs. They give neither a sampler nor an algorithm for SAT.

## Integral and relaxed values on the same scopes

Take the connected old 3-CNF gap sources with \(m\) clauses, minimum ordinary loss \(f_*\ge116m/1025\), and degree-\(D=\Omega(m)\) Boolean moments respecting the three-literal signed XOR on every old clause. For signs \(X_i=(-1)^{x_i}\), the old moments obey
\[
 L(X_{U\triangle C})=\sigma_C L(X_U)
\]
whenever the two supported degrees fit. The prescribed parity cell of each old clause consists of its four assignments with odd literal truth count. The quoted source construction supplies the moments and the quantitative true loss on the same signing. The use of zero-loss pseudoexpectations for proper ternary gaps builds on the Lasserre lower bound for XOR-implied predicates. [Old signed moment construction and constants](linear-degree-zero-loss-on-the-printed-five-row-gap.md) · [Schoenebeck, Theorem 12](https://schoeneb.people.si.umich.edu/papers/LasserreNew.pdf)

Print the signed robust matching lift at fixed hub side \(17\). Write \(O\) for its number of odd quartets, \(H\) for the total number of parity-error rows, \(J\) for the sum over quartets of the number of errors beyond the first, and \(K\) for the number of unordered intersecting pairs of actual error rows. The side-17 construction has maximum site degree at most 64 and size \(\Theta(m)\). Its rounding and attaining section give

| Objective | Genuine minimum | Value on the moment table |
|---|---:|---:|
| Excess error count \(H-O\) | \(2f_*\) | 0 |
| Within-quartet removals \(J\) | \(2f_*\) | 0 |
| Deletions needed to retain a matching | \(2f_*\) | 0 |
| Intersecting pairs inside quartets or in the full source | \(3f_*\) | 0 |

For the first bound, \(H-O=J+\#\{\text{nonempty clean quartets}\}\), and the attaining section has empty clean quartets. For the deletion objective introduce a retained-row bit bounded above by each actual error indicator and forbid intersecting retained rows. One common relaxation point attains all four values in the table, including the constraints linking retained flags to the actual literal parities. [Reduction, rounding and sharp integral bounds](exact-matching-repair-loss-on-synchronized-four-row-lifts.md)

## The pointwise substitution

Set the encoder's common difference to zero. Before imposing any parity condition, each raw site of the attaining section is a Boolean function of at most three original variables from a single old clause. Each private gate wire belongs to one clause. Original shared wires carry only their own original bit. The hub high bits are zero, and the two site bits on a hub fiber are zero and its wire value. At a gate the three retained crossing equations set its export bits using its own local wires. Its active and passive bits thus use only that gate's old clause. A gate attachment agrees with its hub on both bits. A hub shared across clauses carries a constant or a function of their common original input, so its representation can be chosen independently of the incident occurrence. These observations also place all raw bits of each signed row in one old clause, or on a single wire.

On every genuine old assignment, the only quartet with multiple errors in the section for a failed clause is the fourth crossing quartet of its last gate. It has three errors there. On the unique failing corner of that clause the row names of these errors are fixed. Error rows from different odd groups use disjoint ports; all clean groups have zero errors on the section. Consequently for **each named pair** of intersecting rows, its collision indicator composed with the section is identically zero or precisely one old forbidden-corner indicator. Each old clause contributes three fixed pairs. The raw-site and collision assertions can be checked without averaging old assignments. [Literal polynomial identities](../experiments/check_robust_matching_polynomial_section.py)

## Affine representatives and the degree bound

On the old parity cell \(X_iX_jX_k=\sigma_C\) of a single clause \(C\), the restrictions of \(1,X_i,X_j,X_k\) are an orthonormal basis for real functions on the four points under uniform measure. For each new raw coordinate take its bit function \(b\) on this cell and replace it by the real affine polynomial
\[
 P_b(X)=\sum_{\chi\in\{1,X_i,X_j,X_k\}}\left(\tfrac14\sum_{a\in C_{\rm parity}} b(a)\chi(a)\right)\chi(X).
\]
The same interpolation applies directly to a named row-error flag and its retained-row copy. A constant or single-variable bit keeps its exact affine representative. An intermediate wire depending on two old variables belongs to one clause, even when it has several hub copies. Thus every shared bit has a consistent representative. The polynomial need only equal the literal bit on its specified parity cell. Pointwise on the full cube some original encoder bits have genuine multilinear degree three.

Here is the degree accounting. If a function of a set \(W\) of old signs vanishes at every assignment respecting a given collection of old parity constraints with scopes in \(W\), its product with any old monomial of degree at most \(D-|W|\) has zero moment. Expand the function in configuration indicators on \(W\). Any contributing indicator fixes at least one of the prescribed XORs to the wrong sign. Multiplying by that XOR multiplies the indicator by the wrong sign, while the old moment recurrence multiplies its expectation with the monomial by the prescribed sign. Every reduced support in the calculation fits in degree \(D\).

Define the new functional on square-free bit monomials by substituting \(P_b\) and applying \(L\). Take any even target degree \(d\le D-6\). Products formed before or after target Boolean reduction have the same moment in the allowed degree range: \(P_b^2-P_b\) vanishes on the designated old cell, and the remaining multiplier has degree at most \(d\). Thus a square of degree at most \(d\) evaluates as an actual square under the old positive semidefinite functional. The constant has moment one.

The equation identifying a flag with the parity of its three actual site bits holds on its old cell. A forbidden pair of flags has zero product whenever the at most two old clauses involved have their prescribed parities. Any assignment on their at most six sites can be extended arbitrarily to evaluate the pointwise section; failures in other clauses create errors only at their own named crossing ports. Apply the preceding indicator argument to pass each equality, with every allowed multiplier, into the new truncation. The same proof handles Boolean retained bits by setting them equal to the actual flags. In an odd quartet exactly one flag is set on the old cell, and in a clean quartet all flags are zero. This gives the table's values of \(H\) and \(J\). Any formulation scoring the local nonnegative truth tables has the elementary lower bound zero for the collision and removal costs at these degrees. This proves a degree-\(\Omega(m)\) relaxation gap, including when individual error bits are explicit variables. For side 13 the identical substitution applies to the error-count and deletion objectives whose integral bounds hold there.

## Reprinting as original signed clauses

Replace each physical parity test by the four ordinary signed clauses forbidding its four erroneous assignments. For every raw word the resulting ordinary loss is exactly \(H\). For either registered five-row printer the optimum over helpers at fixed interpreted raw bits equals this ordinary loss, and a local minimizing helper assignment is available for every ternary row. Fix the anchor in its reference orientation and use those helpers in the section. Each helper is again a function on the same old clause as its three inputs, so its affine representative gives the same linear-degree conclusion. A local native row score and its corner indicator agree with their encoded values on that old parity cell. Summed within each quartet the ordinary or optimally extended native loss is zero on clean quartets and one on odd quartets there. The relaxation consequently attains \(O\); the genuine minimum is \(O+2f_*\).

After exactly summing the private variables at the native temperature, a four-sign packet has two weights \(H_1^3H_3\) and \(H_0H_2^3\) on correct and erroneous raw parities respectively, apart from common factors. The projected log weight is therefore a constant plus \(H\log(H_0H_2^3/(H_1^3H_3))\). The same relaxation point gives the log weight at \(H=O\), even though all genuine words on the negative family have excess at least \(232m/1025\). This is a statement about the projected log-weight objective. A log-partition estimate additionally has to account for the number of actual words. [Native witness and packet sums](sat-loss-at-five-row-private-junctions.md)

## Reproduction

The overlapping three-clause fixture checks all 32 old assignments, 9,638 named raw sites, 93,088 signed rows and 4,494,448 potential collision pairs. Exactly nine pair indicators survive, three per clause. The maximum unconstrained site degree is three. A separate check of all eight old literal sign settings constructs the four-point affine representatives for 28,464 raw and 275,008 row-flag tables. It reproduces 2,048 third moments including repeated coordinates under nonuniform weights on the parity cells. The asymptotic impossibility uses the old negative-family proof; these finite tests exercise the literal substitution and its degree accounting. [Pointwise checks](../experiments/check_robust_matching_polynomial_section.py) · [Affine moment evaluator](../experiments/affine_matching_probes_on_old_parity_cells.py)
