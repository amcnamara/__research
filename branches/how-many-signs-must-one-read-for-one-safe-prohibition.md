# How many signs must one read for one safe prohibition?

December 16. FIND, family 947, r1862.

Consider the [fixed matching](one-fixed-matching-of-positive-triples-for-all-the-live-calls.md) at its first call after initialization. Every one of the four settings at every eligible pair has many earlier witnesses. The exact signed clauses matter even though the body, unsigned history, literal counts and list sizes stay fixed. In the example below one safe answer takes linearly many bit inspections. Receiving all the earlier physical assignments halves that price.

## The two input formats

The body is the matching of consecutive positive triples on $H$ sites. A history $J$ lists one forbidden pattern per used pair, in order. A full edge has all four patterns still possible under $J$ alone. The caller keeps the core of minimum degree greater than $d$ of this graph, with the same bank size $b$ and degree schedules as in [the single history](keeping-one-matching-and-its-actual-replies-without-rebuilding.md). At the calls here the core has every full edge. To succeed, output any such edge and prohibit one pattern while preserving at least one word satisfying **both** the matching and $J$.

Use either the signed history with its width or the whole bit tape [`SafeFind.Raw.transmit`](../lean/SafeFindUnmarked.lean), including the matching compiled to physical clauses and the earlier assignments at every omitted release. In the latter case use the canonical bank and order below. The tape has the same shape as in the [checked caller](what-a-single-safe-pair-reply-suffices-to-compute.md). The initialization can be supplied directly. I make no reachability assertion for the particular caller starting with an empty history.

There are families indexed by $`3n`$ independent uniform bits with $`H=\Theta(n)`$. All calls are live. Give the reader the entire fixed layout, including a directory for the zero input and the construction matrices. It may precompute freely, independently of the $`3n`$ bits. Count random access inspections of single bits. In the quantum column use the usual coherent bit oracle. Worst case prices for exact safety are

| Input | Deterministic | Quantum |
| --- | ---: | ---: |
| Ordered signs | $K$ | $`\lceil K/2\rceil`$ |
| Entire inventory | $`\lceil K/2\rceil`$ | $`\lceil K/4\rceil`$ |

Here $`K=\Theta(H)`$ is computable from the fixed layout. Below the indicated price even **average** success is at most $`3/4`$, including for randomized readers under the classical cap. Guessing a fixed eligible pattern attains this. A separate uniform polynomial [procedure](../experiments/reading_enough_signs_for_one_safe_prohibition.py) recovers the unique word and answers from $`(H,J)`$ alone. So this is a probe bound on a family with an efficient solution. The full FIND rule is still missing.

## A sparse matrix for which the short sums of inverse rows are heavy

For all sufficiently large $n$ there is an invertible binary matrix $A$ of order $n$, each row of weight five, such that the minimum weight $D$ of the XOR of any one through four **different** rows of $`A^{-1}`$ exceeds $`\delta n`$ for an absolute $`\delta\gt 0`$.

For comparison, [Alekhnovich, Hirsch and Itsykson, Section 3.1, Theorem 1](https://edwardahirsch.github.io/edwardahirsch/papers/AHI.pdf#page=7) use invertible sparse expanding equations to hide solution bits from myopic DPLL. Their three-entry rows would themselves give sums of three inverse rows of weight one. Here the output can depend on any two sites, including intermediate wires and changed signs. We use a different matrix requirement.

Draw two independent stacks, each the binary sum of five independent uniform permutation matrices. For a fixed vector of weight $`0\lt j\lt n`$, conditioning on the first four permutations in a stack leaves the fifth image uniform on the $j$-subsets. The probability that both stacks kill some such vector is at most

```math
                   \sum_{j=1}^{n-1}\binom nj^{-1}=o(1).
```

The all-ones vector is never killed. Also, the probability that all rows have five distinct positions is bounded away from zero. Within a stack, given $r$ disjoint previous permutations, the next must avoid $r$ forbidden positions per row and column. For fixed $s$, ordered choices of $s$ forbidden positions in distinct rows and columns number $`(rn)^s+O_s(n^{s-1})`$, since each earlier choice removes at most $`2r`$ positions. Divide by $`s!(n)_s`$, with a falling factorial, for the inclusion-exclusion term. It tends to $`r^s/s!`$. A sufficiently long fixed odd truncation gives a positive lower bound, uniformly over the previous permutations for $`1\le r\le4`$.

If $`j\ge2`$ of the $`2n`$ rows sum to weight at most four, their $`5j`$ placements use at most $`m=\lfloor(5j+4)/2\rfloor\le7j/2`$ columns. A specified subset of rows within one permutation lands inside a specified set of $m$ columns with probability at most $`(m/n)`$ to the power of the subset size, by sampling without replacement. Hence the probability of any such sum of size $j$ is at most

```math
   \binom{2n}j\binom nm (m/n)^{5j}
              \le (C\sqrt{j/n})^j.
```

Sum to $`\delta n`$, choosing $`C\sqrt\delta\lt 1/2`$. The sum tends to zero by geometric domination. Take a realization with the three required properties, and select $n$ independent rows. A nonzero sum of at most four rows of the inverse, multiplied on the right by $A$, has weight at most four. Its support must therefore have more than $`\delta n`$ indices. This proves existence. There is no efficient sampling promise in the lower bound.

## Encoding a row without exposing its right side as an answer

[The generator](../experiments/forcing_every_full_pair_to_read_distant_signs.py) takes three independent copies of $`Ax=r`$. Call their coordinate sets bands, cyclically ordered. Write $R$ for the concatenated right sides. Within a band, consider row $i$ with ordered support bits $`x_1,\ldots,x_5`$, numbered locally. Use five controls $`u,v,w,p,q`$ from the **next** band, at indices

```math
                        i+(0,1,4,10,12)\pmod n .
```

For $`n\ge25`$, each unordered pair of controls determines its offset pair and translate uniquely. The ten positive distances are distinct and at most twelve.

Use these eight tests. Two letters followed by two digits mean the corresponding controls have those values.

```math
  uv10,\quad vw10,\quad wu11,\quad up00,\quad pq10,\quad qu10,\quad vp00,\quad wq11.
```

Avoiding the first six would give both implication chains $`u\to v\to w\to\neg u`$ and $`\neg u\to p\to q\to u`$. The last two balance equal and unequal digits at four each.

For a test on $`U,V`$ with required values $`a,c`$, use XOR gates to form $`x_1+U`$, then add $V$, then add $`x_2,\ldots,x_5`$ in order over the binary field. Share identical forms. Denote the output by $z$. Encode each two-input gate by its four ternary clauses and add just this test clause

```math
         [U\ne a]\ \lor\ [V\ne c]\ \lor\ [z=r_i+a+c].
```

On gate solutions it enforces the row precisely when its test fires. Consequently the conjunction enforces exactly the desired three linear systems. [`ProbingAProhibition.exact_row`](../lean/ProbingAProhibition.lean) checks the identity. Each of the eight outputs is private to a test, since its mask pair determines the row and test.

### Placement and availability

Use one monotone signed path per primary or gate name. Its first and last entries are the positive and negative endpoint literals on a matching triple containing a fixed zero. Read path values after undoing signs. The binary history forces them nondecreasing. The matching closure forces equality throughout on a true word. Put the gate and test clauses on positive matching triples by giving the path positions the indicated signs. These are physical **target** positions, before compiling the matching to the larger file.

* Start the body with one triple per primary, a negative occurrence followed by two fixed ones. Put the gate clauses in topological order, four per gate in lexicographic order of their forbidden assignments.
* For each test put a filler triple, the test triple, then another filler triple. In each of these three triples the last site is an occurrence of $z$. All four other filler sites are fixed ones. The first two positions of the test are the two controls. Along the path of $z$, insert these three sites **between** its second and third gate occurrences. The middle occurrence carries the test sign, positive exactly for $`r_i+a+c=1`$. Its neighbours have positive sign at fixed site displacements $`-3,+3`$. With the endpoints this gives a path of length nine.
* Add the closing triples first for the primaries, then for the test outputs in groups of eight by right side, then for other gates. Other path interiors keep body order. Round the size up to the first $`H=2(16t)^2`$ that fits, with $t$ a positive multiple of three. Fill the remaining triples with fixed ones. This has $`H=\Theta(n)`$ and satisfies [the physical shape constraint](../lean/SafeFindPack.lean).
* For each fixed site, deviation from its value implies the two bits of the forbidden pattern on the first path link. Append those two bans per site before any links. Then give the links path by path in closing-triple order. In particular a middle sign change alters only two history bits. Every changed site participates once with each sign in the history, preserving signed literal counts.

The number of bans is below $`2H`$. No pair repeats. The [guard and path proof](one-fixed-matching-of-positive-triples-for-all-the-live-calls.md#why-the-bank-is-present-throughout) applies with many paths in place of long individual paths. During guard placement the main sites are independent and a guard being attached sees all but at most one of them by full edges. Specifying two sites can restrict at most four main sites. During linking the next pair lies in separate pieces. All sites of different paths have full edges between them. Every main site sees at least the number of other paths, more than $d$ for large $n$. Every feasible two-site prescription leaves at least $`3n-2`$ independently settable paths, even if a deviating guard forces a cut on the first path. Put all unqueried guards at their prescribed values. Thus every prefix has the required bank for polynomial $b$. A true word for the final list survives every prefix.

At completion all guards are fixed. Full pairs are precisely sites on different paths. The **counts** of all four settings on each such pair in the binary system are independent of $R$. Indeed each path has all cuts allowed, and the only site changing sign is at its middle, with equal counts of zeros and ones. The true word is unique. The positive-matching body itself contains no information on $R$.

## Why all legal answers are expensive

Every actual site reading on the true word is affine in $R$. Express its linear part first in the primary coordinates. Ordinary readings give a primary singleton, $`x_1+U`$, or a nonempty row prefix plus the control pair $`U+V`$. The changed middle reading has physical value

```math
          1+a+c+U+V .
```

It contributes the **empty** prefix with that pair. Define $K$ as the least Hamming weight in $R$ coordinates of any single linear part at a full edge, or the sum of both linear parts at such an edge.

For each of these forms, some band in primary coordinates has weight one through four.

1. A mixed form alone has its control mask. Two mixed forms starting in different bands leave at least one control mask untouched, by cyclic order on three bands.
2. With the same starting band, unequal masks leave a symmetric difference of size at most four. Equal singleton masks leave two different primary bits, since an identical intermediate gate is shared. Equal pair masks refer to the very same test. Two different prefix lengths differ by at most four except for zero versus five, and those two readings are on the **same** path.
3. Two primary singletons are immediate. A primary against a mixed form can cancel its entire control mask only for a singleton mask, in which case the one-bit prefix remains.

Changing coordinates by the three copies of $`A^{-1}`$ proves $`D\le K\le3n`$. In particular both linear parts at any full edge are nonzero and distinct.

There is also a failure of an actual [two-pin affine test](../experiments/reading_a_forced_pattern_from_the_history_alone.py). Retain every XOR equation, pin any eligible pair arbitrarily, and enforce even the full firing clauses for any fewer than $K$ right sides. This always has a solution. To see it, change the other right sides in the linear system used to choose the primaries. Keep **all actual signs fixed** when filling the physical positions. A pinned middle therefore uses the ordinary output form of its own path, up to a fixed constant. The two linear parts and their sum still have weight at least $K$, since both ordinary forms occur at the endpoints of the same two distinct paths. Restricting away the retained coordinates leaves rank two, so both pins can be met.

In the folded test `project` the only firing clauses that may gain an affine consequence are those touched by the pins. Their scopes are all distinct because of their private output. An untouched clause alone on its three names excludes only one tuple and has no affine equation. Each pinned primary touches at most five groups, one per translate of each control offset. A test output touches only its own group. Thus ten retained right sides suffice to cover all affected clauses and changed pins. For $`K\gt 10`$ no trial refutes, even with every true gate parity and all affected test groups supplied. This comparison is to the stated projection step. Once the gates are substituted, grouping the tests by the implied equation instead of their original scopes changes the result.

## Cost of selecting a reply

For a fixed legal reply, let $u,v$ be the XORs of the two true readings with the two proposed forbidden values. Its success indicator is

```math
     \frac{3-(-1)^u-(-1)^v-(-1)^{u+v}}4.
```

All three characters involve at least $K$ right-side bits. Multiply by the probability of selecting this reply. If that probability is a linear combination of functions of fewer than $K$ bits each, the three nonconstant terms vanish on averaging over $R$. For each summand, flip one involved bit outside its support. Summing **over replies**, the total success is exactly three quarters of the probability of a legal reply. This allows the choice of sites to depend on the observations. [`AllSafeReplies.aggregate`](../lean/AllSafeReplies.lean) checks the cancellation for arbitrary real weights under the support hypotheses.

Suppose each inspectable bit depends on at most $h$ right-side bits. An adaptive deterministic tree using at most $T$ reads has reply indicators that are sums of functions of at most $`hT`$ right-side bits, by expanding the branches. Mix trees for bounded randomized cost. For a quantum algorithm each reply probability is a real multilinear polynomial of degree at most $`2T`$ in tape bits by [Beals, Buhrman, Cleve, Mosca and de Wolf, Lemma 4.2](https://arxiv.org/pdf/quant-ph/9802049#page=5). Apply the lemma to the event of that reply. Each monomial uses at most $`2hT`$ right-side bits after substitution. This proves the lower bounds for $`h=1,2`$ respectively. No identification of classical and quantum classes is used.

For the sign upper bound, fix a legal pair attaining $K$. Compute just the lightest of its two readings or their XOR, including the known constant. Forbid any pair of values contradicting the result. Every required right-side bit is available from one signed incidence with a known constant. Classically read all $K$. With coherent access one query computes the XOR of two bits exactly. Use their two addresses in equal superposition with phase kickback and distinguish equal from opposite phases in their sum and difference basis. Read any remaining single bit directly.

There is a separate consequence for polynomial size constant depth unbounded fan-in AND, OR and NOT circuits, even nonuniform. The tape is polynomial length in $n$. Substitute the at most two input bits per tape bit, and test each fixed output by a conjunction. For each of the three characters, fix everything outside its support arbitrarily. The remaining input is uniform. [Håstad, Corollary 3.2](https://people.kth.se/~johanh/paritycorr.pdf#page=4) bounds correlation with parity by $`2^{-\Omega(n/(\log n)^C)}`$ for a fixed $C$. Restoring the fixed bits and summing over polynomially many replies still gives average success at most $`3/4`$ plus a negligible term. This argument excludes neither parity gates nor ordinary polynomial computation.

## Accounting for all earlier assignments

Take the tape in [`SafeFindUnmarked.lean`](../lean/SafeFindUnmarked.lean), with the graph in the caller's order. Use [`report`](../lean/SafeFindBank.lean) for all full edges, [`book`](../lean/SafeFindPortfolio.lean) for the actual assignments, and [`serialize`](../lean/SafeFindSerialize.lean) for the bits. I verify the two-bit claim including the variable-length parts. It matters which witnesses are supplied. A freely chosen assignment or an extra ordering could carry a global parity.

### Target words

Relaxing the matching gives independent signed monotone paths, each allowed every cut. A trial pins one site in each of two different paths. Every feasible prefix is exactly a compatible set of partial cuts, one per path.

The [prefix rule](../lean/SafeFindFrontier.lean) takes the first $b$ feasible children, trying all zero extensions before all one extensions, with feasibility by exact binary projection. The leading $`3n`$ primary sites are on different unmarked paths. At least $`3n-2`$ give independent choices, so by the end of their filler triples the cap is full. Their entire construction is independent of $R$. Thereafter every retained prefix agrees at all previously visited sites of each nonprimary path, by induction. Indeed all prefixes can take the same first feasible next bit on such a path. It can depend on that path's right-side bit if marked, but no other one. This step leaves the ordering unchanged. At primary sites there can be filtering and reordering, but those operations depend only on the primary subsequences, independent of $R$. The argument includes pins on a changed middle. Thus any fixed bit of any listed target depends on at most one input bit, local to its path.

For ordinary lexicographic first words the same conclusion holds here by a different argument. The last $`3n`$ paths in closing order are unmarked gates. Their earliest body site is their negative second path position. The lexicographic minimum on an unpinned path gives it physical zero, forcing every later path value to logical one, with the first endpoint still free. These endpoints come after every marked path. Hence at least $`2^{3n-2}`$ completions share the lexicographically least prefix through the last marked path. The initial $b$ words choose independently minimal marked restrictions and vary only the unmarked suffix. This check does not grant arbitrary bank implementations.

### Signed words

Fix any omitted release. Inspect the [seed](../lean/SafeFindSeed.lean) and [circuit](../lean/SafeFindCircuit.lean). Only the first digit of each target depends on the listed target bit. Guard, payment and flow entries are fixed. The three indicator gates per digit pair are local to that pair and the [site arithmetic](../lean/SafeFindSite.lean) uses no targets. Each rail and its complement therefore depend on at most one right-side bit.

More is needed for a whole enabled row. Every matching triple touches at most one **distinct** marked path. A gate uses no test output as input, a test uses two unmarked controls and one output, and closing sites on a marked triple belong to the same path. Thus all participating readings together in a [toll](../lean/SafeFindTolls.lean) depend on at most one right-side bit. The default tautology uses a single name. The other [printed rows](../lean/SafeFindPrinted.lean) concern single digit pairs, fixed computations or aliases of guards. [Rail doubling](../lean/SafeFindRails.lean) preserves the property, also for a complementary pair row.

In a physical visit the flag along a row may depend on this one bit and the passing rail on one further bit. This gives exactly the `Small` premise used in [`EarlierWord.supplied`](../lean/HowManyBitsInAnEarlierWord.lean), which proves fixed length and at most two inputs per bit of the entire assignment. It covers disabled visits, all helper choices, transitions between rows, and a constant pad suffix. The actual [suffix](../lean/SafeFindDossier.lean) has two zeros per added unit, with the number fixed.

### Unary addresses

The body and all candidate name lists are fixed. History entries have fixed site indices and Boolean signs. Graph, shelf order, vector counts and example headers have fixed lengths. The remaining danger is the list `signs` containing **unary encoded** addresses of the earlier prohibitions. Changing one length could otherwise move all subsequent fields by an input-dependent displacement.

Use zero-based sites $`i\lt j`$. Write $`x=2(H+i),\ y=2(H+j)`$, with $N$ names before doubling, $M$ rows before complementary rows and period $k$. The [key](../lean/SafeFindProbe.lean) of a forbidden pattern $`(s,t)`$ chooses $`(a,c)=(x,y)`$ for equal bits, $`(a,c)=(y,N+x)`$ otherwise. The [address](../lean/SafeFindAddress.lean) is

```math
          324k(M+a)+108(k+5+18c+8)+9+3t .
```

The two history entries around the middle site change from $`10,10`$ for a positive sign to $`11,00`$ for a negative one. The three consecutive positions have doubled coordinates $`x,x+6,x+12`$. The sum of the positive addresses minus the sum of the negative addresses is

```math
                 12\cdot324k+1944(2N-12)-3 ,
```

independent of position. The eight consecutive paths per right side always have four signs of each type. [`ProbingAProhibition.balanced`](../lean/ProbingAProhibition.lean) checks the cancellation. Hence every group has constant total serialized length and each bit inside depends on at most the group's own right side. Earlier assignments really do start at fixed offsets. This completes the two-bit upper bound on dependence of each input position.

### One bit that saves a read

Choose the example for target sites zero and three on the first two primaries, both pinned zero, first vector and first release. For each test path its earliest physical occurrence is the negative output position in the first XOR clause of its own gate. It is the second entry on the path. The zero-first rule sets this occurrence to physical zero, so the logical value from then on is one. At the first test of each group the middle site therefore reads $`1+r_i`$. This holds on this earlier word even though that word need not satisfy the matching.

For **any** sites $`i\lt j`$ of a listed target, read the bit at the following offset within its earlier physical assignment

```math
          324k(M+x)+108(k+5+18y)+810.
```

It is the XOR of their two bits. This is [`ReadingTwoSwitches.supplied`](../lean/ReadingTwoSwitches.lean). On the positive complementary row for $x$ the flag has received the bit at $x$, and the complement has yet to arrive. The visit at $y$ is disabled. A bit of its actual internal choice computes the XOR even there. The proof checks that choice in the kernel and locates the bit through the entire row and concatenation. In `serialize` the word has a continue bit per member, so relative data offsets become twice the indicated offset plus one from the start of that encoded word.

Use this on pairs of middle sites from the needed $K$ groups. One leftover bit if any is available in $J$. This gives $`\lceil K/2\rceil`$ ordinary probes. The same phase argument now computes the XOR of pairs of **these** probe answers, giving $`\lceil K/4\rceil`$ quantum queries. The directory, response pair, and needed addresses are independent of $R$. This calculation would change under a different lift or an extra index with global information.

## Uniform recovery without the directory

The [reader](../experiments/reading_enough_signs_for_one_safe_prohibition.py) locates the first path start from the first guard's two implications. The common forbidden literal is the deviating guard. The other ends name the start and the first physical site. The guard prefix ends when this test stops, since the first two links have opposite forbidden readings on their shared site. Fixed zeros identify the closing triples and give the path order. Following each implication from its first endpoint fixes every orientation.

Collapse constant paths, discard satisfied filler triples and take the count of leading primary fillers. Each gate block has four clauses on the same ordered triple, excluding precisely the odd assignments. Substitute the output form in topological order. For each remaining triple, combine the third form with its two controls and the indicated constants. Group equal resulting equations. Check by at most 32 evaluations per group that the tests cover every control assignment. Gaussian elimination now recovers every primary. Evaluate the gates, undo the orientations and verify every actual matching triple and signed ban. Return a pattern disagreeing with the recovered word on the first of two different primary paths. The reader explicitly checks the cross-path degree bound. Refusal on other inputs gives no exclusion.

## Checks and limits

The [test](../experiments/checking_each_bit_used_to_keep_one_pair_answer.py) used finite samples with explicit inverses. It checked all linear label types including changed middles, excluding only same-path pairs. The count in the last column expands to individual eligible edges before multiplying by four patterns.

| $n$ | Right sides | Sites | Bans | $D$ | $K$ | Eligible edges |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 63 | 189 | 165888 | 197190 | 12 | 13 | 7930485234 |
| 131 | 393 | 373248 | 464604 | 34 | 40 | 34800463176 |

On both sizes, the all-zero, all-one and reproducibly mixed right sides gave verified words from signs alone. A separate reader using just the prescribed $K$ sign probes always retained those words. Every changed group passed the unary length and signed count checks. There were 240 further coordinate comparisons on restricted paths with both bank orders. The decoded targets and histories were explicit. The larger physical SAT files were treated symbolically, with no assertion that those files were written or traversed.

Replayed the three scripts at `0ade14306` from an archive with their local imports, with byte-identical output and Ruff checks. Use Python with assertions enabled. Rebuilt the dependencies of the [signed caller](../experiments/rebuild_safe_pair_search.py) including the 155 Lean modules and 39 requested checks. With the same Mathlib and Lean 4.19.0 use `-t0 -DwarningAsError=true` on `ProbingAProhibition`, `AllSafeReplies`, `ReadingTwoSwitches` and `HowManyBitsInAnEarlierWord` in that order, keeping the preceding modules on `LEAN_PATH`. The printed axioms are subsets of `propext`, `Classical.choice` and `Quot.sound`. These checks cover the local identities, decision trees and cancellation, the exact two-bit read, and dependence given the rail and row hypotheses. Matrix existence, application to the layouts and bank, length bookkeeping across groups, quantum and circuit consequences and the uniform procedure have mathematical proofs above.

The prior comparison covered myopic DPLL on sparse equations, boundary expansion, parity correlation and quantum query polynomials. The cancellation and query methods use existing principles. Priority for the particular application and exact tape comparison remains unassessed. The lower bound permits reading the entire input in polynomial time. It does not rule out a uniform safe choice or resolve P versus NP.
