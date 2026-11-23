# Folding a list of parity queries into one CNF

Suppose each component CNF has $M_i$ models on its declared variables. One further CNF can return the OR of their model-count parities as its own lowest bit. The constructor preserves a stronger integer identity. Its exact model count is

$$
1+\prod_i(1+M_i).
$$

The product is even precisely when one factor is even, which happens precisely when one component has an odd model count. The outer one turns that event into an odd answer. Two one-model components, for example, produce a five-model formula. An empty list gives count two and bit zero. In Lean, `composed_count` proves the integer identity and `composed_bit` identifies the first bit with the repository’s ordinary compiled phase-residue query. Arithmetic closure of counting functions and modular counting classes is established work. [Constructor and proofs](../PhysicalPnp/ParityComposition.lean) · [Beigel and Gill on modular counting classes](https://www.cis.temple.edu/~beigel/papers/bg-mods-tcs.html)

## Where the extra model comes from

Give a source formula a new selector bit. When the selector is one, require all the original clauses. When it is zero, force every declared variable to zero. A negative selector literal on each original clause implements the first condition. One binary clause per declared variable implements the second. This gives exactly one inactive assignment and exactly one active assignment for every original model. For an empty formula on $v$ declared variables, the tagged formula has $1+2^v$ models. Variables the source never reads must still be fixed in the inactive assignment. [Optional-model bijection](../PhysicalPnp/ParityComposition.lean)

Give the tagged components disjoint, contiguous blocks of numbered variables and conjoin them. The restrictions of a combined model to the individual blocks can be chosen independently, so their counts multiply. One final selector around that product adds the outer one. Each component receives its own guard once, then the entire conjunction receives one outer guard. [Disjoint block numbering and count proof](../PhysicalPnp/ParityComposition.lean)

## Size and access assumptions

Write $v_i$ for declared variables, $c_i$ for clauses, and $R_i$ for the total number of clause headers and literal occurrences. The result has exactly $1+\sum_i(v_i+1)$ variables and exactly $\sum_i(R_i+2c_i+7v_i+3)$ records. These are linear bounds in the total declared widths and records, also when the list grows polynomially with the original verifier input. A binary width header alone can describe many unused variables. On one entirely empty source of declared width $v$, this particular construction emits $7v+3$ records. [Exact size and unused-variable theorems](../PhysicalPnp/ParityComposition.lean)

The executable `pack` writes the arity in a self-delimiting binary header, followed by the serialized numbered clauses. The theorem `unpack_pack` verifies that decoding recovers the arity and every literal index. This matters even for the empty family, whose result has one declared bit and no clauses. [Packing and decoding proof](../PhysicalPnp/ParityComposition.lean)

A supplied list of filters can now be evaluated through one exact parity query on the composed formula. The count identity allows a polynomial list to be combined without computing any of its individual model counts during construction. Generating a list that catches every relevant yes input, and computing the exact parity of the composed CNF, each require their own algorithm or assumption. [Witness filters](../PhysicalPnp/WitnessIsolation.lean) · [Parity-residue evaluator](../PhysicalPnp/PhaseResidue.lean)
