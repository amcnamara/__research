# Finding a witness across overlapping clauses

The input is the binary CNF file. The reader groups clauses by their exact unordered set of distinct variable names. A group of at most three names has at most eight assignments, including when literals repeat. Empty scopes and contradictory groups have explicit truth tables. Equal numeric names share a coordinate, including names spelled with redundant high zero bits. [Front end](../PhysicalPnp/ClauseLocalBlocks.lean) · [Numeric names](../PhysicalPnp/ClauseLocalBlocksNumeric.lean)

## Two halves with one shared parity

Choose two arbitrary sign words of length $b>0$. Both chains read the same $b$ separator bits. Each chain starts with a private zero, propagates a three-bit parity equation per link, and must finish at one. Four ordinary clauses encode each link or endpoint. There are $3b+6$ variables, $8b+16$ clauses and $24b+48$ literal occurrences. Every clause has three distinct names. Each half can be satisfied on exactly $2^{b-1}$ separator words. The conjunction accepts exactly when the two sign words have equal parity. No constant assignment passes. Each of the $2b$ sign positions can reverse the decision with the others held fixed. The complete ordered variable incidence, the sign histogram at each variable, and the binary length all survive these sign changes. [Chain recurrence](../PhysicalPnp/ClauseOverlapLadderChain.lean) · [Model and witness](../PhysicalPnp/ClauseOverlapLadder.lean) · [Sizes](../PhysicalPnp/ClauseOverlapLadderShape.lean) · [Shared sites and signed counts](../PhysicalPnp/ClauseOverlapLadderIncidence.lean)

For a smaller control, all eight signed clauses on the same three names exclude all eight assignments. Replacing the clause excluding 010 with a second copy of the clause excluding 011 admits exactly 010. The actual binary files differ at one bit. [Eight-clause control](../PhysicalPnp/ClauseOverlapCube.lean)

## Extracting parity constraints

For each nonempty table, take an accepted row and try every parity mask on its local names. Keep a mask and its required value exactly when every accepted row agrees with the first. An empty table supplies the contradiction $0=1$. On three names this costs at most eight table lookups and 64 mask/row tests per group. Lift these equations to their shared names and solve the resulting system over the two-element field. Back substitution sets free bits to zero. Test the candidate on the tables and then on the packed original clauses. A returned witness can be read by original numeric name and gives a cut of weight −2 in the project's physical encoding. [Exact extraction](../PhysicalPnp/ClauseLocalAffineEquations.lean) · [Candidate](../PhysicalPnp/ClauseLocalAffine.lean) · [Checked original-file result](../PhysicalPnp/ClauseRepairRaw.lean)

The equations describe a local table exactly if and only if the bitwise XOR of any three accepted rows is accepted. This includes an empty table. The solver is therefore complete on the class whose scope tables all obey that condition. It is also complete on satisfiable inputs whose equations uniquely determine the original data bits. The ladder theorem covers both solver variants, arbitrary bijective renamings of coordinates, subsequent sparse numeric naming, arbitrary permutations of clauses and individual literals, and any binary spelling that parses to the resulting formula. Neither algorithm receives the decomposition into left and right chains. [Separation by a parity equation](../PhysicalPnp/ClauseLocalAffineHull.lean) · [Raw ladder theorem](../PhysicalPnp/ClauseOverlapLadderRaw.lean)

Affine satisfiability is a known tractable case of Schaefer's classification. Recovering XOR constraints from CNF and using Gaussian elimination also has a history in practical SAT solvers. The deliverable here is a checked construction from this project's binary syntax, with matched fixtures and comparisons on their actual words. [Schaefer, 1978](https://doi.org/10.1145/800133.804350) · [Soos, Nohl and Castelluccia, 2009](https://www.msoos.org/wordpress/wp-content/uploads/2011/03/Extending_SAT_2009.pdf)

## Which local rows extend?

For each accepted row, pin its at most three variables in the shared affine system and test consistency. Build the smaller tables, extract their equations and choose one Gaussian candidate. Every satisfying assignment survives this operation. Completeness follows if every remaining table is affine, including every input whose original tables were affine. The probe is classical and uses the public input. No energy minimum or prepared state is supplied. [Preservation](../PhysicalPnp/ClauseAffineFilterProbe.lean) · [Materialized table costs](../PhysicalPnp/ClauseAffineFilterWork.lean) · [Filtered solver](../PhysicalPnp/ClauseAffineFilter.lean)

The five clauses expressing $(x\lor y)\land(x=t)\land(t=y)$ have the unique witness 111. The original method returns no witness. The refined method discards 01 and 10 from the OR and returns 111. For an isolated positive OR the refined method still returns no witness. A failed candidate therefore establishes unsatisfiability only under a completeness hypothesis. [Kernel-checked original groups](../PhysicalPnp/ClauseAffineFilterControl.lean)

## Comparing the same files

The public parity minimum solver optimizes a signed parity expansion of the number of violated clauses. The counts below come from the actual pruned decoder after parsing the same binary inputs. Entries include every retained row across all layers. Attempts include both outgoing choices from each live predecessor. Each cell holds for both decisions. [Reproducible measurements and output proof](../PhysicalPnp/ClauseOverlapLadderCensus.lean)

| Shared bits | Input bits | Possible settings | Moving terms | Independent checks | Cumulative entries | Branch attempts |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 601 | 2 | 6 | 1 | 12 | 22 |
| 2 | 881 | 4 | 8 | 1 | 16 | 30 |
| 4 | 1,473 | 16 | 12 | 1 | 24 | 46 |
| 8 | 2,785 | 256 | 20 | 1 | 40 | 78 |
| 16 | 5,761 | 65,536 | 36 | 1 | 72 | 142 |
