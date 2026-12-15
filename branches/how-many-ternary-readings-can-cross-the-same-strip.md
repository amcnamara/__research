# How many ternary readings can cross the same strip?

**One strip boundary can have $`3\cdot7^{b-1}`$ different strings of missing values, each distinguished from any other by one later signed request.** The underlying clauses are fixed. A direct solver separates the $b$ positions and constructs a compatible word in linear time once the ordered chart is acquired.

[Public reader](../experiments/reading_separate_ternary_choices_across_multiple_strips.py) · [Construction and signed checks](../experiments/transmitting_many_requested_ternary_options_between_strips.py) · [Lean calculations](../lean/ParallelTernaryReadings.lean)

## A matching with independent pairs

Use the [rejoined ternary chart and two-row transitions](when-the-total-between-ternary-strips-loses-a-request.md). Write $`L=7b`$ for $`b\ge1`$, and take any $`m\ge3`$ dividing $`L+1`$. Put $`n=2mL`$ and $`k=2L+1`$. Both horizontal long links and the shorter links have a common cyclic labelling on $n$ cells, with steps $`k+1`$ and $k$ respectively. Number strips and columns from zero. Use bottom and top cells at

```math
i(r,j)=-1+(k-1)r+(k+1)j,\qquad i(r,j)+k\pmod n.
```

Here $`\gcd(n,k+1)=2m`$ and $`m(k-1)=n`$. The strip starts cover all odd residues modulo $`2m`$ since $`k-1\equiv-2\pmod{2m}`$. The top short link $`q_{r,j}`$ goes to bottom $`(r+1,j+1)`$ even across the wrap. These links form the even short matching. Choosing $`m=L+1`$ gives growing width. Contract the middle links, drop the links across the wrap, rotate each strip by its index and break the horizontal cycles to obtain an $`m\times L`$ grid minor.

Set all matching offsets to zero. Each consecutive group of seven columns repeats the following list of trits in each strip. A triple records shifts at the long bottom arrival, long top arrival and middle short arrival.

```text
200 211 201     111 200 000 121
```

Their total vanishes modulo three. Cross and reverse the heads at $`q_{0,0},q_{0,1}`$, so rejoining imposes that their values sum to zero. For every group on every strip request zero on its last five top short departures. Leave the first two free. The code prints the requests on the original matching using `fixture` and `literal`. The local horizontal shifts already prevent a simultaneous common centre. Across the first column of the group, the bottom value would shift by two and the top by zero. The required top minus bottom difference changes from one at the preceding middle link to zero at this one, incompatible with that shift.

The last four columns receive and send zero on both matching boundaries because the inputs lag by one column. Enumerating the nine horizontal input states using the two disjunctions gives only the transition $`11\to11`$. Consequently each of the first three columns as a group starts and ends at $`11`$. For a pair $`(a,b')`$ from the preceding strip the incoming values are $`(0,a,b')`$. A pair $`(c,d)`$ sent to the next strip gives outgoing values $`(c,d,0)`$. Exact composition on those three columns gives this relation $R$.

| Input | Possible outputs |
| --- | --- |
| 00 | 00 |
| 01 | 01, 22 |
| 02 | 02 |
| 10 | 01, 22 |
| 11 | 02, 20 |
| 12 | 12 |
| 20 | 02, 20 |
| 21 | 21 |
| 22 | 22 |

The table satisfies $`R^2=R`$ under Boolean multiplication and has no opposite transitions between distinct states. On any closed walk a first step and the rest of the walk therefore have the same two endpoints. Applying this at each rotation makes the pair constant through all strips. Every diagonal pair really works on each strip. Unused horizontal and middle readings can be lifted independently between determined ends.

Thus the first position offers $`00,12,21`$, precisely the three diagonal pairs of sum zero, and each other position independently offers the seven pairs except $`10,11`$. These count different **matching strings**. Horizontal extensions and the number of words on the signed clauses play no part in this count.

## Which information has to cross?

Record a legal string on strip one by asking for both trits of each pair. Ask for any trit of the corresponding pair on the last strip, which is distinct from strip one and strip zero. These are disjoint matching links, and the base signed clauses are unchanged. The last value must agree with the recorded one. Conversely agreement extends because each diagonal entry has a local completion. Asking for two entire strings gives an equality matrix of order $`3\cdot 7^{b-1}`$.

Even requiring a common boundary total gives an exponential submatrix. The first pair always has total zero. The seven later options have total multiplicities $`(3,2,2)`$. Starting with $`(3,0,0)`$ and convolving cyclically adds twice the sum of the previous counts to each entry. Hence the exact counts of strings of totals zero, one, two are

```math
7^{b-1}+2,\qquad 7^{b-1}-1,\qquad 7^{b-1}-1 .
```

**One-sided memory model.** A receiver sees the earlier choices, stores one state, then gets one address, a coordinate of its pair, and a proposed trit. It can use the fixed instance and the later question. It has no further access to the earlier choices. Distinct strings must give distinct states for exact answers, because one coordinate query distinguishes them. Storing the string attains the bound. As $b$ grows, the number of states grows exponentially and the required number of bits grows linearly. The same equality matrix requires at least its order in rectangles covering just the true entries, since none can cover two different diagonal entries.

The relevant comparisons are cyclic trellises and random access codes. [Forney, §11.3.3, Theorem 11.1](https://ocw.mit.edu/courses/6-451-principles-of-digital-communication-ii-spring-2005/52c980d47cfedb6cd0614524b04a6e5f_chap11.pdf#page=9) prices a product over a separating cut. Here we proved a direct distinction at the specified readout. As in the [earlier memory test](what-quantum-memory-saves-before-a-public-history-is-chosen.md), [Nayak, version 3, Theorem 2.3](https://arxiv.org/pdf/quant-ph/9904093v3#page=2) applies to a single retained quantum encoding. Use $`00,12`$ for one bit in the first pair. In each later pair use $`00,01,20,21`$ for two bits. A single equality to zero reads any desired bit with the appropriate output convention. A worst-case success probability $`p\gt1/2`$ therefore requires at least $`(1-H_2(p))(2b-1)`$ qubits, where $`H_2`$ is binary entropy. Even with total zero, for $`b\ge2`$ reserve the last pair to balance the sum. Then $`2b-3`$ independent bits remain. These bounds assume the message is the only input-dependent information available later. They do not constrain a solver that can read the public requests.

## A direct completion from the public clauses

The [earlier ordered table](when-the-total-between-ternary-strips-loses-a-request.md) can enumerate the whole interface. Its default cap of two missing entries after the reversed pair is fixed is exceeded here. The [one-strip implementation](../experiments/propagating_the_ordered_states_of_a_ternary_strip.py) at `367480cb3` requires a single returning strip. We give the new reader only the source clauses and the requested literals. It takes no block locations, offsets or labels from the generator.

After public recovery of an ordered chart, try each permitted assignment to the two reversals with the required sum. On every strip evaluate all four-column intervals whose incoming and outgoing matching values are given. A singleton relation fixes its first and last horizontal states. Use all these ends as cuts. Inconsistent forced data certify failure of that trial. Between consecutive cuts, enumerate assignments of the remaining incident matching links and keep exactly those with a horizontal walk between the specified ends. Empty tables exclude the trial.

Make a graph of the nonempty segments with missing readings. Two segments are neighbours if they share a missing link. Retain all occurrences connecting the same neighbours. Every unspecified link occurs at the emitting segment and again at the consuming segment, which are on distinct strips. When every segment has at most four free entries and two neighbours, its table has size at most 81 and the graph consists of paths and cycles. Try each first row of a component, match adjacent rows on their entire intersection, and retain predecessors. At a closing edge also require compatibility with the same first row. The chosen assignments now lift by the original horizontal table. A coherent global word would have projected to every table used, and the reconstructed words agree on all shared links. Thus failure after every trial has been excluded certifies impossibility. If a case exceeds the caps or lacks cuts, return undecided unless another trial provides a checked word.

On this construction every four-column fixed group supplies cuts. Further detected cuts cannot separate the two consecutive occurrences of a free pair on the same side, since a cut touches a column with both matching readings fixed. Each segment still has at most two neighbours and four missing readings. The method works under rotations and common changes of local coordinates preserving these relations. All tables and local products have bounded size. In strip order this takes linear work after acquisition. The specialised construction also admits direct substitution of the known diagonal pairs.

## Actual decisions

The direct check at two positions examines all 81 possible earlier pairs of pairs and obtains the 21 admissible strings. It checks all 441 entries of the resulting equality matrix and compares 120 partially specified inputs with the whole-interface procedure, allowing that procedure four omitted values per boundary. Both accept 37. On the two signed 7,560-clause files, each of the 21 strings was fixed in turn, followed by one addressed coordinate and all three possible values there. Every one of the twelve address and answer combinations occurs per sign. The default capped reader and the one-strip reader decline on the first three trials of each sign.

For a separate growing test, cycle through $`00,12,21`$ as the earlier string and ask for the first trit of the last pair at the last strip. The last column in the following table gives the two hits, in seed order 37 then 38. Each hit satisfies the entire source with all earlier and later requests appended. The same word loses one clause under either wrong last request.

| Positions | Strips | Clauses | Earlier requests | Accepted literals |
| ---: | ---: | ---: | ---: | --- |
| 2 | 3 | 7,560 | 34 | `-1952, -2506` |
| 3 | 11 | 41,580 | 171 | `20630, -24757` |
| 4 | 29 | 146,160 | 588 | `-84584, 25485` |

On the largest signs 221 readings remain unassigned after the two reversals and the additional request. The reader finds four components of length 29. The [Lean file](../lean/ParallelTernaryReadings.lean) checks the local fixed relation, the diagonal set, transmission at zero total, transitivity, antisymmetry, constant closed walks and injectivity of exact retention. Verification used Lean 4.19 at trust zero with only `propext` and `Quot.sound` reported. Run from `lean/`.

```sh
out=$(mktemp -d)
lean -t 0 -o "$out/JoiningTernaryStrips.olean" JoiningTernaryStrips.lean
LEAN_PATH="$out" lean -t 0 ParallelTernaryReadings.lean
```

The graph construction, public algorithm, reconstruction checks and communication comparison are separate from those Lean statements. There is no general lower bound here on choosing a witness from the original public input.
