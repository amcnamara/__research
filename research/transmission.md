# How much must a SAT device send across a cut?

Suppose Alice holds a formula in conjunctive normal form (CNF) on $n$ Boolean variables. Every clause must pass, and a clause passes when at least one of its literals is true. Bob adds one unit clause per variable, fixing all their values to an assignment $q$. He wants to know whether the combined formula is satisfiable. For example, if he fixes $x$ to false and $y$ to true, Alice's clause $x \lor y$ passes. Her clause $x \lor \neg y$ fails. Bob's choice turns satisfiability into a query about one particular row of Alice's truth table. The model and proofs are in [Transmission.lean](../PhysicalPnp/Transmission.lean).

## An exact storage and transmission tradeoff

Give Bob $h$ bits of information about the actual formula in advance, before he learns his assignment. Then Bob sends $b$ bits to Alice, Alice sends $f$ bits to Bob, and Bob decides. Both messages have fixed length. Computation within each side is free and the answer must be correct on every input. An exact protocol exists **if and only if**

$$
h + 2^b f \;\ge\; 2^n.
$$

`protocol_exists_iff` proves both directions.

1. Each truth table has a CNF. For each rejected assignment, write a clause that fails exactly there. Pinning a query assignment then recovers its truth-table bit. See `holds_block_iff`, `models_table_iff`, and `pinned_sat_iff`.
2. For a given formula, save Bob's cache and the reply Alice would send to each of the $2^b$ possible questions. These $h+2^b f$ bits suffice to reproduce Bob's answer to every assignment. Distinct truth tables must therefore give distinct saved records. There are $2^{2^n}$ tables. Counting records gives the bound in `preload_feedback_bound`.
3. When the bound holds, assign each of the $2^n$ truth-table bits a public position, either in Bob's cache or in a particular reply. Bob can read a cached bit directly. For an uncached bit, he identifies its reply using $b$ bits and reads the appropriate position in Alice's response. The proof constructs a position for every assignment, including when one of the budgets is zero.

With three variables and an empty cache, a forward-only device needs eight bits. One bit of feedback reduces the reply to four bits. Three bits of feedback reduce it to one. Alice can implement this by answering for every suffix of the prefix Bob sends. `prefix_protocol_correct` checks that implementation and `prefix_matches_bound` verifies its cost.

## What the bound measures

A boundary that carries $w$ forward bits per tick for $T$ ticks has a fixed transcript of $wT$ bits in this model. With empty initial cache and no feedback, `one_way_cut_bound` gives $wT \ge 2^n$. Applying it to hardware requires that the transcript account for all observable information, including any timing choices. A proposed area or energy law would have to justify a bound on the operational budgets $h$, $b$ and $f$. Thompson used related bisection arguments to obtain area–time bounds for sorting and Fourier transforms in a specified VLSI model. [Thompson, *A Complexity Theory for VLSI*](https://www.cs.auckland.ac.nz/~cthombor/Pubs/cmu-cs-80-140/)

The exponent counts variables. In any fixed-length encoding capable of describing all these CNF truth tables, at least $2^n$ description bits are already needed (`description_bound`). For a left input of $m$ bits, *any* split decision problem admits the protocol that sends all $m$ bits and finishes locally (`send_input`). Once both sides' data are together, `inspect_pinned` decides the restricted SAT instance with exactly one clause-header visit per clause and one indexed lookup per literal. This is a count of record visits with direct access to $q$. A single cut with free local computation thus gives at most a linear lower bound in the explicitly transmitted input length, even for unrestricted SAT.

## Research context and a next test

The underlying table lookup is the INDEX communication problem. Direction-sensitive bounds and data-structure interpretations have an established literature. Recent work also uses communication complexity for CNF *search*, asking parties with a split assignment to find a falsified clause of a known unsatisfiable formula. The result here supplies a checked calibration for the resource accounting. [Miltersen et al., *On Data Structures and Asymmetric Communication Complexity*](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/MILTERSEN/JOURNAL/final.pdf) · [Chakrabarti and Kondapally, *Everywhere-Tight Information Cost Tradeoffs for Augmented Index*](https://www.cs.dartmouth.edu/~ac/Pubs/random11augidx.pdf) · [Riazanov et al., APPROX/RANDOM 2025](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.64)

A further test would impose successive deadlines on a *single succinct input*, allow redistribution and feedback, and charge for preprocessing. A counterexample to simply adding cut costs already follows from the theorem. With $h=2^n$ and $b=f=0$, Bob's initial cache answers every later query about the same formula. A superpolynomial time bound would require a family on which every uniform algorithm incurs many distinct, sequential transfers, even after choosing its own input placement. Proving that requirement remains open here.
