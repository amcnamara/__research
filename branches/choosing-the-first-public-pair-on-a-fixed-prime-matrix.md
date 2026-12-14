# Choosing the first public pair on a fixed prime matrix

**Moving selected centers by one suffices to encode arbitrary proper 3-SAT.** At prime thirteen the number of source variables fixes the matrix. Every row uses three different groups. Every unordered pair of groups occurs at most once. The matrix has full column rank and group degrees lie in $`\{5,13,14\}`$. Each table allows five consecutive planes. All formulas of the same size parameter have identical counts of every signed literal and every unordered signed literal pair under a common naming.

The [compiler and reader](../experiments/fixed_prime_rows_for_an_arbitrary_public_sat_input.py) work in opposite directions. Writing the instance needs no witness. Reading from the numbered signed clauses recovers the original Boolean problem up to variable names, independent complements and removal of duplicates. When triples with seven forbidden corners cover the variables, the reader produces the first pair in polynomial time on YES, including cases declined by the [flow and cycle test](choosing-many-integer-lifts-before-the-first-public-pair.md). On the entire family a uniform first-pair procedure is equivalent to one for arbitrary SAT, with the same computational model and a polynomial change in clock and success bound.

## What is fixed

Grant the standard universal factor graph idea in [Feige and Jozeph, Theorem 1 and Appendix A](https://arxiv.org/pdf/1204.6484), [Tovey's cyclic implications, proof of Theorem 2.1](https://cedric.cnam.fr/~bentzc/INITREC/Files/CB11.pdf#page=2), ordinary implication components, [recovery of hidden digits](additive-labels-from-three-partial-shifts-on-public-clauses.md) and [recovery of central equations](pinning-linear-sized-records-before-the-first-public-pair.md#central-equations-on-unlabelled-letters). These give the starting methods. The question is whether one can retain a **single weighted linear system**, sparsity, all the five-plane projections and exact witness recovery at the original public verifier.

Write $`b=\binom n3`$, where $`n\ge3`$ counts the named source variables, including unused ones. The input can use any subset of the eight polarities on each triple. The fixed matrix $`M_n`$ over $`\mathbb F_{13}`$ has $47b$ columns and $143b$ rows. Row $r$ permits
```math
                    (M_n x)_r-h_r \in \{-2,-1,0,1,2\}.
```
The source controls only $8b$ binary choices of center. We fix the grouped scopes, coefficients and base centers. Changing one center exchanges two sets of 169 forbidden signed clauses in the Boolean representation, so the underlying **Boolean** scopes can change. A permutation, literal gauges and the choice of origin in each alphabet may be fixed in advance independently of the source.

## A rigid reference with unused pairs

Use indices $`1,\ldots,23`$. List triples $`i\lt j\lt k`$ with binary XOR $`i\oplus j=k`$. All centers are zero. Compute the three coefficients separately on each triple.
```math
\begin{aligned}
s&=(1664525(i+32(j+32k))+1013904223)\bmod 2^{32},\\[0pt]
a_u&=1+\big(\lfloor s/12^r\rfloor\bmod12\big),\qquad
(u,r)=(i,0),(j,1),(k,2).
\end{aligned}
```
There are 63 triples. They force all 23 letters to zero.

Here is the finite proof, with [executable census](../experiments/check_a_fixed_prime_host_on_both_public_signs.py). Start with the empty prefix. For every surviving prefix of length $k-1$ intersect the following sets over just the triples ending at $k$, starting with the entire field.
```math
       \{z\in\{0,\ldots,12\}:(a_ix_i+a_jx_j+a_kz+2)\bmod13<5\}.
```
Recurse once per remaining letter. By induction these are exactly the assignments satisfying all rows supported on the current prefix. The checker stores each set as a thirteen-bit integer. The consecutive counts from zero through 23 are

```text
1 13 169 845 10985 54925 105625 78125
1015625 5078125 9765625 7223065 2054197 224471 9375 111
1443 7215 13875 10221 2905 327 27 1
```

The zero word survives. This also proves full column rank, since the entire linear kernel would survive. This part uses exhaustive finite computation. The modular copy lemmas below have a separate Lean check.

Call the lower seven sites $`A_0,\ldots,A_6`$, the next eight $`B_0,\ldots,B_7`$ and the last eight $`C_0,\ldots,C_7`$, each in increasing order. Within $A$ there are seven triples. Each pair within $B$ or within $C$ has its third point in $A$. Every pair between $B$ and $C$ is unused, because its XOR is at least 24. The degrees so far are eleven on $A$ and seven elsewhere.

## Boolean restrictions and activation

For each source triple in lexicographic order use a separate reference and 24 further sites $`x_0,\ldots,x_{23}`$. Side $u=0,1,2$ of the triple uses sites $8u+j$, one per sign pattern $j$ in lexicographic order, negative first. Each copy represents the original bit, before polarity.

**Restrict the alphabet.** For $`x_i`$ use the two forms
```math
       x_i+B_{t\bmod8}+C_{(t+\lfloor t/8\rfloor)\bmod8},
       \qquad t=2i,2i+1 ,
```
with respective centers $2,-1$. The windows $`[0,4]`$ and $`[-3,1]`$ cut out precisely zero and one. In either case the two absolute errors are one and two in some order. Hence at least $24b$ rows depart from any single common absolute error. Even the two restrictions on one site cannot both be central.

**Identify the copies.** In block and site order run a cycle through **all** the copies of each original variable. From $`x_i`$ to the next copy $y$ impose $`x_i-y+T_i`$ at center two. For $`i<8`$ use $`T_i=B_{(2i+4+\lfloor i/4\rfloor)\bmod8}`$. For $`i=8,\ldots,23`$ use the $A$ indices
```math
                 0,1,2,3,4,5,6,1,\quad 2,3,4,5,6,0,1,0 .
```
The reference belongs to the block containing the tail. The window says $`y\le x_i`$, hence all bits on each cycle agree. Both constant cycles work.

**Activate clauses.** For polarity vector $`\sigma\in\{-1,1\}^3`$ with index $j$, put $d$ equal to the number of negative entries and $e=1$ if this signed clause occurs in the source, zero otherwise. Use
```math
                 \sum_{u=0}^2 \sigma_u x_{8u+j},
                 \qquad h=2+e-d .
```
Adding $d$ to the form gives the number of true literals. Window $`[0,4]`$ always accepts and $`[1,5]`$ accepts precisely a satisfied OR. The [Lean file](../lean/PrimeWindowCopy.lean) proves the two restrictions with their offsets, the order relation, the constant cycle of arbitrary length and activation on three Boolean literal values.

It follows that projection to source bits and constant extension on their cycles are inverse bijections. In particular inactive slots cannot supply extra choices. The matrix also has full column rank. First the reference rows determine their own coordinates in the kernel. Then one restriction per copy determines the remaining coordinates.

**Incidence check.** For each of the 48 reference pairs, subtract its $B$ index from its $C$ index modulo eight. This difference together with the $B$ index recovers $`(\lfloor t/8\rfloor,t\bmod8)`$. Neither reference label repeats at a single site. The first eight link tags are a permutation of the $B$ sites. A tag index differs from the two indices $2i,2i+1$ of the current copy and $2i+2,2i+3$ of its successor, modulo eight when the cycle stays in this octet. At an exit the successor either wraps to the first site or uses a different reference block. In each of the last two octets adjacent tags differ, including the wrap. Thus no reference-copy pair is reused. Cycles have length at least eight and link copies of the same variable. Clause rows use three different variables and disjoint copies. All group pairs are therefore unique across rows.

Each $B$ and $C$ gets six restriction uses. The tags add one to each $B$, three to each of two $A$ sites and two to every other $A$ site. Per block there are 24 groups of degree five, 13 of degree thirteen and ten of degree fourteen. Each copy meets two restrictions, two links and one sign row. The row count is $63+48+24+8=143$. The grouped incidence is connected since it links all source triples along their shared variables.

## Returning to numbered clauses

Use [the same signed printer](../experiments/check_signed_joint_pins_on_five_parallel_planes.py), function `formula_with_offsets`. An independent origin $`w_i`$ changes the target vector to $`h+M_nw`$. Choose one literal from each group of thirteen. Each wrong tuple is forbidden by a negative triple in these literals. Pair exclusions have a shared false pad and seven clauses fix the three pad values. A split disjunction uses ten private variables per group. Given one true position the earlier prefix wires are forced forward and the later wires are forced backward. Thus every word of the group problem gives **one** printed word, and reading the chosen positions and subtracting the publicly generated origins reverses the lift.

There are $1081b+3$ Boolean variables and
```math
      (47\cdot89+143\cdot1352)b+7=197519b+7
```
proper clauses. Each table excludes exactly eight letters at the third position of every pair in the other two groups. This proves equality of all signed pair counts because the padding and private rows are fixed across activations. Literal counts follow by summing over the two other sites of each clause. For any Boolean source assignment, at most one polarity on each triple is false. Constant extension and private completion then violate at most $b$ printed clauses. Even on NO the raw fraction can always be kept below $1/197519$. The transfer here requires **exact** satisfaction before the public encoding.

### Recovering the source without the naming tape

The [reader](../experiments/fixed_prime_rows_for_an_arbitrary_public_sat_input.py) receives only the scrambled signed triples. Apply [the digit recovery](pinning-linear-sized-records-before-the-first-public-pair.md#central-equations-on-unlabelled-letters), then [normalize each row](a-first-public-pair-after-many-forced-changes-to-the-middle-planes.md#from-signed-triples-to-unscaled-errors) to errors in $`[ -2,2 ]`$ up to sign. The scale test still works at thirteen since $4$ is outside that window. We have a different affine coordinate on each group, common to all of its occurrences.

* Identify the reference groups by degree greater than five in the grouped incidence. Solve just the center equations supported entirely there. Their unique solution gives their correct letters. Completeness at this step follows from the anchor census. Other families may have noncentral reference solutions.
* Intersect the constraints on each remaining group having two reference neighbors. Sort the two surviving letters in the recovered coordinates. This may reverse the meaning of the local Boolean bit.
* On each row with two copies, list the one excluded pair. Insert both ordinary implications. On a row with three copies either all eight patterns survive or exactly one is forbidden. Retain the latter exclusions separately.
* Take strongly connected components on the states of the copies. On each original variable these are the two constant states propagated around the directed cycle, with the opposite state propagated in reverse. No binary link touches another original variable. Give each complementary pair of components one Boolean variable in arbitrary polarity. The ternary exclusions are exactly the source formula in this basis.

This works even for an unused variable, which has a cycle and no active ternary test. A word on the recovered formula lifts by the component map, the two-letter choices, the recovered reference point and the private completions. Check it on every received clause. Separately, when *reducing* a source with given names to this family, the writer has its own public numbering. It can read **any** returned word back to the original variable names by replaying the numbering, without needing to match an automorphism of the two presentations.

The concrete solver tries the seven-corner rule on the recovered clauses. When such scopes cover every variable, a satisfiable input determines each bit, even if only a few of the source triples are so constrained. For example one may prescribe one consistent corner at every triple and forbid exactly the other seven. Adding its eighth clause at a single triple gives an unsatisfiable companion. The simple rule is polynomial on both outcomes. If its pins fail to cover, it can decline even when solutions exist.

The central reader always declines these images. The [graphic reader](a-first-public-pair-after-many-forced-changes-to-the-middle-planes.md#recovering-the-divergence-equations) needs a connected graph with $m/2$ vertices on $m$ rows, hence $g=m/2+1$ groups. Here $g=47b$ and $m=143b$. This excludes that specific test independently of enumeration of four-row dependencies.

## The original two calls

Given the public mark and a verified word, use [the half-chain construction](pinning-linear-sized-records-before-the-first-public-pair.md#producing-both-addresses) with the all-zero mode of the 820-color comparison. The emitted address $s$ and $`s+\sigma`$ use the same public print. The active fraction is at most $`649/2^{20}`$ with zero support error. [The proved tolerance](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) gives acceptance of both addresses, deterministically. Include the forced input, matrix and shift, all table reads, the one candidate word, address expansion and both verifier runs. All take polynomial time at the registered fixed order on YES and NO. On the seven-corner class this gives success one on every YES without an external witness. There is no accepted pair on NO.

For **all** center choices in this construction, suppose instead that a polynomial-clock algorithm supplies any passing pair with inverse-polynomial probability on every YES. Run it on the public print built from an arbitrary proper source. The size increase is polynomial. [Recover a satisfying assignment from the actual two checked words](from-a-first-verified-public-syndrome-pair-to-an-ordinary-sat-witness.md#recovering-the-difference), then project back through the naming tape. Thus the procedure also produces the original SAT witness, with no additional success loss. Conversely a SAT witness routine directly supplies the printed word and both addresses. Parsimony applies to satisfying words up to the printed formula. No counting correspondence for accepted addresses is asserted.

Proper ternary SAT suffices for ordinary SAT search by the usual gate conversion and padding of short clauses with all signs on fresh sites. Use independent trials and the [decision and witness transfer](verifying-a-public-pair-without-a-supplied-lift.md). A deterministic always-successful procedure here would give $P=NP$. In the randomized case the appropriate decision condition is $`\mathrm{SAT}\in\mathrm{RP}`$. In the quantum case it is $`\mathrm{SAT}\in\mathrm{BQP}`$, which would imply $P=NP$ under the external premise $`P=\mathrm{BQP}`$. Those conditions remain open. The comparison concerns uniform work, including any processing of the common matrix.

## Reproduction and limits

[Run the checker](../experiments/check_a_fixed_prime_host_on_both_public_signs.py) with `--larger --shorter`.

* All 256 activation patterns on a single source triple gave the correct truth value on all 2,048 pattern-assignment pairs. Structural checks including field rank and distinct unordered pairs reached nine source variables, 3,948 groups and 12,012 rows.
* On 197,526 received clauses and 1,084 names per sign of the SAT promise the two cases agree on 72,501 signed cross-group literal pairs, eight occurrences each. The full signed pair histograms also agree. Both earlier procedures decline both inputs. The new quotient has three variables and seven or eight exclusions. On the positive input the returned assignment differs in 61 bits from the private completion of the arbitrary origin, which fails. A separate three-clause source gives five distinct returned source assignments when all eight quotient words are tried. The seven-corner rule alone declines that control.
* On 790,083 clauses and 4,327 names the quotient has four variables and 28 or 29 exclusions. The returned YES word differs in 290 bits from the origin completion. On both sizes the returned positive word violates exactly one clause of the corresponding NO, attaining the optimum there.
* For the smaller unique positive example the two public marks each give 1,956,834,015 labels, field size $`2^{38}`$. With nineteen point-form pairs $(0,1)$, final point two, direction one in the first form only and hash seven, the dense symbols are 90809629143 and 2723257568. For mark zero both ties and stitches are $(1,1)$. For mark one both are $(0,1)$. These are actual compressed row calculations. Full-length acceptance uses the proved bound. On the independent shortened input the four explicit calls accept with 1,408 ones in 3,144,952 address bits, costs 270,336 and 306,240 or 306,242 below 393,119.

Lean 4.19 with `--trust=0` checks `PrimeWindowCopy.pins`, `link`, `ring` and `activate` using only `propext`, `Classical.choice` and `Quot.sound`. The exhaustive anchor calculation, incidence argument, compiler, signed inverse and address transfer are separate.
