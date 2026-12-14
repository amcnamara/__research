# Moving between witnesses at a violated junction on the physical clock

A reversible four-state move at one actual junction increases terminal success by a factor of **four** on the uniform station state. Dephasing before the move removes the gain. Classical correction of the same junction attains the entire gain. On the public lift of the original candidate register the same coherent move instead loses a factor of four.

There is a stronger obstruction. In the archived compiler **126 changed station bits** are necessary even to connect two different valid source assignments. To reach validity from the ordinary prefix lift of a false assignment takes at least **189**. Both numbers are attained on the original byte representation. The general bound below applies to an arbitrary sequence of moves through work states, provided its *net accepting transitions* have the stated support.

This tests the [physical alternative](quantum-research-from-physical-machines-to-public-witnesses.md#2-follow-the-machine-to-a-concrete-hamiltonian) at `68abdc05`. It concerns preparation on the actual ring. The observable under study here is acceptance of a complete witness.

## The public input and three different registers

Use [the archived writer](https://github.com/amcnamara/__research/blob/6c3ed0f04041872febae2b20dc2c00b5c89150d9/research/single-rail-tape-clock.md) at `6c3ed0f0`. Its [mounted theorem](https://github.com/amcnamara/__research/blob/6c3ed0f04041872febae2b20dc2c00b5c89150d9/PhysicalPnp/SingleRailTapeWriter.lean) supplies polynomial time on every input for producing `SingleRailSAT.file` and returning the head. Numerical names are normalized, malformed input or an empty clause gets a contradiction, and the empty formula is satisfiable. The examples below are valid nonempty formulas. Give the algorithm the public source word or, where indicated, the mounted file alone.

1. Let $n$ be the number of occurring source variables in the normalized formula and $A$ its number of satisfying assignments. The [board compiler](https://github.com/amcnamara/__research/blob/6c3ed0f04041872febae2b20dc2c00b5c89150d9/PhysicalPnp/WiringSATTriples.lean) uses complementary literals, prefix OR values and three auxiliary bits per gate. Its extension is deterministic on any input assignment. With $m$ clauses and $l$ literal occurrences, there are $`M=3+n+3m+4l`$ positive exact-one triples. Every satisfying assignment gives exactly one legal board assignment, on the used names. This is `modelEquiv` and the dense relabelling. A false assignment has the same canonical extension, failing a terminal pin in each violated clause.
2. The station register has $`N=210M`$ bits. The writer supplies the permutation $p$ and the mounted equations on data $x$ read

```math
         x_i+x_{i+1}+x_{p(i)}=1 .
```

Indices wrap around. In [the routing columns](https://github.com/amcnamara/__research/blob/6c3ed0f04041872febae2b20dc2c00b5c89150d9/PhysicalPnp/WiringTripleRoutingColumns.lean) each board-name occurrence has one anchor and three strands. For each strand a single auxiliary pair completes three exact-one equations, with first bits equal to the anchor, this strand and the next occurrence's strand. Thus all these first bits agree. Cycling over equal names identifies the board value. The remaining rows are rotations of the board triples. These are [the projection and link tests](https://github.com/amcnamara/__research/blob/6c3ed0f04041872febae2b20dc2c00b5c89150d9/PhysicalPnp/WiringTripleRouting.lean).

When the common bit is zero, each of its three independent pairs has two choices. When it is one, only the zero pair works. A legal board has exactly $2M$ zero occurrences. The subsequent [seven-station expansion](https://github.com/amcnamara/__research/blob/6c3ed0f04041872febae2b20dc2c00b5c89150d9/PhysicalPnp/WiringSingleRailStates.lean) has unique extension. Hence exactly $`A2^{6M}`$ station words are accepted. In particular a unique source word is highly degenerate on stations.

3. The [full file](https://github.com/amcnamara/__research/blob/6c3ed0f04041872febae2b20dc2c00b5c89150d9/PhysicalPnp/SharingCircle.lean) uses $4N$ names. Each station has one data bit, a copy and two auxiliaries. Their values can be filled as $`(x_i,x_i,1-x_i,0)`$. The two auxiliary equations force the copy to equal the data. The third equation is the station test with the corresponding copy. The file encodes each equation by four clauses. This gives an actual full check at cost $`12N`$ clauses. Summing all station equations gives $`3\sum_i x_i=N`$, so the number of *all* valid full words per valid station word is $`2^{2N/3}`$. We fill a single canonical one after the move. We do not put uniform weight on independent guesses of these extra names.

A reader given only the mounted file can check all its blocks and extract $p$ from the first triple of each. The source-labelled extension below assumes public source access. The junction operation itself receives only the parsed permutation and the station register.

## How far the mounted candidates actually are

For each source candidate $w$ use the public canonical extension $`E(w)`$ on stations, including when it fails. In the three link pairs choose the complement of the primary bit followed by zero. Let $z$ be a satisfying source word. Let $D$ count board **occurrences**, including repeats, whose values change between the two canonical board assignments. Let $r$ count source bits changed, $c$ the number of occurrences of those bits among the original literals, and $u$ the number of clauses violated by $w$.

The minimum Hamming distance to a station solution projecting to $z$ is

```math
 \min_{y\ \mathrm{over}\ z} d(E(w),y)
 = d(E(w),E(z))
 =21D
 \ \ge\ 21(2r+4c+3u)
 \ \ge\ 126r+63u .
```

First, every changed board occurrence flips the anchor and all three strands. In each of the three auxiliary pairs the required sum changes between zero and one, costing at least one more changed bit. The canonical extension attains all seven changes and pays nothing on unchanged occurrences. Next, for the rail permutation $e$ the [seven coordinates](https://github.com/amcnamara/__research/blob/6c3ed0f04041872febae2b20dc2c00b5c89150d9/PhysicalPnp/WiringSingleRail.lean) at an old site are

```math
               (0,1,0,0,1-x_i,x_i,x_{e(i)}) .
```

Every changed old bit therefore costs exactly three station changes.

For the inequality count the two complementary data occurrences per changed variable. At a gate let $a$ be the previous prefix and $b$ the literal truth. There is one occurrence of the complemented literal. The private bits and the new prefix are

```math
 U=(1-a)b,\qquad V=ab,\qquad S=a(1-b),\qquad h=a\lor b.
```

Write $`\delta`$ for a change indicator. On all sixteen pairs of gate settings,

```math
  3\delta b \le 2\delta U + 2\delta V + \delta S +\delta a +\delta h .
```

The coefficients of the private bits are their multiplicities. Charge one of the two sites in each changed prefix pair to the gate before that prefix and the other to the gate after it, when present. Thus each changed literal costs four occurrences including the complemented literal. At the end of a violated clause the final prefix also changes. There is one unused site of its prefix pair, the final pin, and the occurrence of the complemented final prefix within the last gate's own equation. None has been charged above. This proves the bound since every normalized name occurs.

The smallest change between lifts of different valid source assignments costs **126**. In $`x\lor y`$ keep $x$ true and toggle $y$. Exactly six board occurrences change. The first possible repair of a false source candidate costs **189**. The false and true settings of the single positive unit differ in nine board occurrences. These are minima over the union of mounted inputs. Individual formulas can have larger distances. The unit example also explains why considering only changes between two valid lifts would miss the cost of entering the solution set.

## One move at a failed junction

Use zero-based numbering. For an old site $i$ take the row $`s=7i+5`$, whose three data sites are $`s,s+1,p(s)`$. The three other rows

```math
                    s-1,\quad s+1,\quad p(s)-1
```

each meet the triple just at their respective site. Indeed lanes four and six have no other input of lane five or six in these checks, and the old copy destination of $i$ differs from $i$. More explicitly, row $`s-1`$ reads lanes four, five and two of the same old site. Row $`s+1`$ reads its lane six, the next lane zero and a lane four. The last row has the same form as the first at the old copy destination. These statements use the actual copy map, including the wrap.

Fix all outside bits. Subtract the other two entries of each of these checks from one to get the required local triple $b$. If it is nonbinary or does not sum to one, do nothing. Otherwise use the four-state block

```math
                  b,\quad b\oplus e_1,\quad b\oplus e_2,\quad b\oplus e_3 .
```

The other four states are fixed. Only the center could satisfy all checks. Every noncentral member violates the watched row. Every station solution is the center of one such block, and no two solutions share a block.

**Clean circuit.** Compute the outside controls reversibly. Permute the eight local strings so the block is labelled zero through three in the stated order. Conditioned on the first label bit being zero, perform two Hadamards on the remaining label bits. Undo the permutation and erase the controls using the unchanged outside sites. This is a constant-size logical circuit over reversible Boolean gates and controlled Hadamards, independent of the unknown assignment. It changes a witness during the computation. In particular the observation of the failed row is a coherent conditional operation, with no recorded measurement. The accepting row of this matrix is $`(1,1,1,1)/2`$. Keeping a distinguishable input label or dephasing the incoming register removes its interference. Dephasing after recombination preserves the measured probabilities.

**Classical control.** The same three outside equations tells a classical algorithm exactly when to change a faulty input to the center. It leaves the center alone. A reversible version writes the old index into two initially zero work bits, controlled on block membership, and resets the index. Those bits must be retained for this many-to-one correction. This gives a checked fourfold gain even from the dephased input. It uses no decision oracle.

For the station-uniform state put $`p_0=A2^{6M-N}`$. Equal incoming amplitudes become twice the former amplitude at each accepting center. For the source-uniform state put $`q_0=A/2^n`$. It can be made clean by computing $E$ and XOR-erasing the original variables using their data anchors. This reads back every variable even on false inputs. No second canonical candidate lies in any one accepting block. A single incoming center loses three quarters of its probability in the clean move. The direct calculation gives the following probabilities **before** multiplying by the terminal clock weight.

| Initial state | Time change alone | Clean move | Dephase before clean move | Classical correction |
| --- | ---: | ---: | ---: | ---: |
| Uniform stations | $`p_0`$ | $`4p_0`$ | $`p_0`$ | $`4p_0`$ |
| Uniform source and canonical lift | $`q_0`$ | $`q_0/4`$ | $`q_0/4`$ | $`q_0`$ |

The classical correction on these normalized inputs may change an invalid local pattern. It cannot turn an incorrect source into a correct one.

## A classical comparison for a whole sequence of supported moves

Take a clean preparation $`\sum_i a_i\lvert i\rangle`$ on an orthonormal basis indexed by public candidates. Let $R$ denote the **accepting part** of the rest of the evolution, retaining an orthogonal environment for measurements, discarded workspace and all unobserved randomness. It is a contraction. Suppose the accepting columns vanish off $S$. Then

```math
                   \lVert Ra\rVert^2
                   =\lVert R P_S a\rVert^2
                   \le \sum_{i\in S} \lvert a_i\rvert^2 .
```

Here $`P_S`$ is the coordinate projection. The same statement holds for a mixed state by summing over a purification. With a common terminal weight one may strip off that weight first as in the table. For a general readout the bound already includes the probability of reaching the readout. A quantitative relaxation with $`\lVert R(I-P_S)\rVert\le\epsilon`$ replaces the right side by $`(\lVert P_S a\rVert+\epsilon)^2`$. A small norm for each separate column does not by itself give this operator-norm premise.

For the useful specialization, suppose every accepting transition from $i$ must end at a word in a publicly enumerable list $`L_i`$. Let $S$ contain exactly the candidates whose list passes at least once. Classical sampling of the initial diagonal followed by checking the whole list attains the upper bound, if finding such a word is the goal. The statement requires efficient diagonal sampling and list generation. It need not reproduce the quantum output distribution. Intermediate superpositions may be unrestricted. Confinement of just one intermediate gate would not justify the premise on the accepting transition.

* On uniform stations, alteration of at most $d$ net bits on accepting transitions allows a list of $`\sum_{j=0}^{\min(d,N)}\binom Nj`$ tests, each a linear scan of the mounted clauses in the indexed model after parsing. On a single tape replace each indexed lookup by a polynomial sweep.
* On the uniform canonical lift, list source assignments differing at at most $`\lfloor d/126\rfloor`$ positions. Test each against the source and compute the exact weighted distance $`21D`$ for successful candidates. This decides existence of **any** legal lift in the radius, including noncanonical choices. On a false starting word the sharper numerator is $`d-63u`$. Reject a negative radius directly. Per attempted source word the occurrence calculation costs linear indexed work after normalization. In particular every fixed radius gives a polynomial clock on both answers. Even for growing radii on unique-source formulas, if $`d/126\le (1/2-\eta)n`$ for fixed $`\eta\gt0`$, the binomial lower tail is exponentially small. This last bound prices probability without asserting an efficient search of that whole list.

**An adaptive single error.** A classical repair can also inspect the violated rows to choose the location. At a solution, flipping station $j$ violates exactly the three rows $`j,j-1,p^{-1}(j)`$. No two stations give the same set. For two cyclic adjacent pairs to fit in three positions they would have to be consecutive. Equality for stations $j$ and $`j+1`$ would require $`p^{-1}(j)=j+1`$ and $`p^{-1}(j+1)=j-1`$. The inverse destination lanes are $`(1,2,4,0,6,5,3)`$. Only lanes zero and one can satisfy the first condition, and each fails the next. This proves disjointness of radius-one balls. The violation set identifies the proposed error by table lookup. Flip it and check the full file. The best possible acceptance under the radius-one condition is exactly $`(N+1)p_0`$. A reversible repair can keep the error label, including a distinguished no-change label.

For a clean variant coherently relabel each such ball as its center and its index, with a separate flag for the complement. This partial bijection and its inverse are efficient by the same syndrome test. On each ball, the inverse unitary that prepares a uniform index sends the uniform vector to index zero. Decode the result and erase scratch by the inverse bijection. Uniform preparation uses a binary partition, with a rotation at each split given by the two child sizes. Polynomial accuracy follows by a polynomial number of rotations each to the requested accuracy divided by the gate count. The exact bound for classical repair and the four-state clean gate use no growing family of rotations. Rejected-to-rejected matrix entries of a ball transform may connect words two apart. Only the **accepting** rows obey the claimed radius one.

## Preparation, clock and costs

Pad the reversible computation to $`T=2^h`$ snapshots with $`h\ge2`$. Choose the same polynomial bound on the writer, routing and verification for inputs of equal length and pad the shorter circuits. In particular use one common clock on the three main inputs. Prepare a time register explicitly. A uniform time gives terminal weight $`1/T`$. For a second time law use a fair initial choice. On one arm use only the terminal time. On the other arm use the first $`T-1`$ times by taking $`h-1`$ fair bits and one more fair bit unless the prefix is all ones. In that last case append zero. This gives terminal weight $`1/2`$, penultimate weight $`1/T`$, and all other times weight $`1/(2T)`$. The first choice is recoverable from whether the time is terminal. It can be erased. These laws change the distribution of readout times alone.

Prepare the corresponding history by controlling every step on the time being sufficiently late. The controls and inverse are uniform polynomial circuits. At the endpoint, read the data, restore the four names per station and verify the complete mounted file. On YES the source value is also readable on the data anchors. NO accepts with probability zero. The log-size clock controls and their reversals cost polynomial work even by serial comparison. The number of stations is at most $`210(18+2\lvert W\rvert)`$ for raw input word $W$. The mounted writer and the parser have polynomial clocks on malformed inputs too. Copy ports need not be geometrically adjacent. An indexed elementary operation can be routed by swapping the corresponding wires down the tape and back in linear overhead in the used space. Ordinary reversible computation of the controls can store a polynomial transition record and reverse it after copying its output. The local block itself has a fixed-size permutation and controlled-Hadamard implementation. The extra work bits for its coherent version are clean before checking the corrected register. Cost comparisons include the same scan for the classical repair. The clock test in the experiment enumerates small dyadic registers, without claiming to have executed every history slice of the tape machine.

This construction uses a circuit, with exact Boolean controls, Hadamards and controlled Hadamards. It requires neither a ground-state oracle nor a lower bound on a spectral gap. [Bausch and Crosson, Theorem 8](https://arxiv.org/pdf/1609.08571v3#page=7), published in Quantum, gives an upper bound of order $`T^{-2}`$ on the product of gap and smaller endpoint weight for their bounded tridiagonal Hamiltonian. It does not provide a witness overlap for this input. For a finite approximate compilation, a sum of gate errors at most $`\epsilon`$ in operator norm changes an event probability by at most $`2\epsilon`$ by telescoping and projection. Resolving an exponentially small mass relatively may require exponentially small additive error, hence linearly many precision bits in its exponent. The analysis uses the exact clean gate.

All entries of the table must be multiplied by the terminal probability. Reaching constant probability by independent restarts of a small success probability $p$ takes $`\Theta(1/p)`$ runs. A polynomial cap on runs keeps the clock polynomial on NO and cannot overcome exponentially small $p$ on YES. Repeating the one-variable controls with fresh names yields $`M=3+23n`$ for $n$ copies, with $`A=1,2^n,0`$ respectively. The selected gate on the first data name has the same private tests for every size. Both constant-factor gains on the uniform station state remain exponentially small in the input's number of names. The uniform-source control on the tautologies already succeeds. No conclusion about a general SAT decision follows.

## Reproducing the comparison

The [experiment](../experiments/moving_a_witness_at_one_mounted_junction.py) at `4e2823a8` regenerates the files and verifies the five recorded SHA-256 digests. Run `python3 -B experiments/moving_a_witness_at_one_mounted_junction.py`. To compare with the actual writer, unpack the old commit and use the [exporter](../experiments/EmitMountedRingWitnesses.lean) from the current checkout.

```sh
root=$(pwd)
old=$(mktemp -d)
git archive 6c3ed0f04041872febae2b20dc2c00b5c89150d9 | tar -x -C "$old"
(
  cd "$old"
  lake build PhysicalPnp.SingleRailSAT PhysicalPnp.BinarySATRaw
  lake env lean --run "$root/experiments/EmitMountedRingWitnesses.lean"
)
python3 -B experiments/moving_a_witness_at_one_mounted_junction.py "$old"
```

The exporter uses one byte per tape bit. All three main inputs have one name, two clauses of two literals each, 25 source bits, 26 board triples, 5460 stations, 4553539 tape bits and 65520 printed clauses. The Python compiler and `SingleRailSAT.file` agree byte for byte. We read back the permutation from this file, check all other rows against its implied syntax and use row 572 with sites 572, 573 and 740.

| Signs of the two clauses in order | Source count | Valid local patterns on canonical lifts | Distance to a different valid input |
| --- | ---: | --- | ---: |
| Both positive twice | 1 | 100 | 672 |
| Negative then positive, positive then negative | 2 | 010 and 100 | 546 |
| Both negative, both positive | 0 | none | no valid target |

For each of the three files the control checks all 512 settings on the nine sites in the local computation. The classical correction changes 36. For each displayed canonical solution it checks all four columns and their inner products, the actual clauses on all four words, the distinct single-error syndromes, and additional solutions from reversing free auxiliary pairs. It checks each normalized candidate after the local move on both the positive and negative files. There are $`2^{156}`$ station extensions per valid source assignment. With the tilted clock and uniform station inputs the unconditional success is $`A2^{-5305}`$ before the move and $`A2^{-5303}`$ after it. With normalized inputs the respective probabilities are $`A/4`$ and $`A/16`$. These full probabilities follow from counting and the block rule. We do not enumerate the full Hilbert space.

The positive unit uses 2310 stations and 27720 clauses, with distance 189. The two-name disjunction uses 3360 stations and 40320 clauses, with distance 126. Both additional files agree on every bit. In the first case one of the two source inputs is false. In the second both tested source inputs are valid.

[InteriorClockAcceptance](../lean/InteriorClockAcceptance.lean) verifies the contraction under its explicit norm and zero-column assumptions, the link choices and lower cost, the local Walsh sums and the prefix gate inequality. Run `lake env lean --trust=0 -DwarningAsError=true /path/to/lean/InteriorClockAcceptance.lean` under Lean 4.19.0 with Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The first two declarations use `propext`, `Classical.choice` and `Quot.sound`. The remaining three are axiom-free. The global support mapping, occurrence count and clock application are proved above. The exporter uses the archived project separately.

The first calculation took about 137 seconds. The prior search granted the mounted writer, the uniform history identity and the bounded-clock comparison. The experiment closes this single local correction as a source of advantage over matched classical repair. A new proposal must pay for motion into columns whose accepting neighborhood cannot already be searched cheaply, or for a different initial preparation.
