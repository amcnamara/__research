# Successive choices on bits and trits in one signed history

December 15, 2026. Family 947. A single public layout admits a deterministic polynomial reader at **every** width pair on recognized products of binary and ternary affine equations. The history distribution is fixed by the number of Boolean names. No counts, dimensions or witnesses are supplied. On arbitrary satisfiable formulas the same distribution forces the answer with probability between $`1/(96q^2)`$ and $`14/q`$, where $`q=2^{\lceil\log_2(n+2)\rceil}`$ for $n$ original names. Both orders occur.

The loss of a second width has a precise limitation. For a single rectangle chosen without access to the extra source constraints, even an arbitrary distribution on the two sets cannot improve the worst order. A union of $R$ such rectangles gains at most a factor $R$ in that upper bound. The restriction is on how a **filter** is chosen. The reader can inspect all the actual clauses.

Grant [Chakraborty and colleagues, version two, Theorem 1](https://arxiv.org/pdf/1511.07663v2#page=4) on pairwise independence for their word-level hash. Here two distinct whole words can have the **same** projection in one field. Use independence on distinct inputs to each individual field hash, then expose the two tests successively. The [signed trit construction](choosing-a-hash-that-preserves-three-way-affine-choices.md) treats one field. [Eliminating free binary bits](a-free-affine-factor-on-the-binary-public-activation.md) from the older single binary law leaves the original one-hot decoding problem. The changed law below admits both types of free choices simultaneously.

## Public encoding

Start with any proper ternary Boolean formula on $`n\ge3`$ names. Read the forbidden patterns on each support of three sorted names. Scan the supports lexicographically. When a support uses only ungrouped names and its forbidden patterns include a translate of $`\{0,3,5,6,7\}`$, mark that triple with the least such translating mask. The first name has bit weight one. After translation every satisfying word has exactly one true position there. The three possible positions give letters $`0,1,2`$ in that order. Use the other names, in original order, as individual bits. This is an injection on all satisfying words, even if the rest of the clauses impose arbitrary relations.

Pad the bit vector with zeros to length $n$ and the letter vector with zeros to length $`k_0=\lfloor n/3\rfloor`$. In the public prefix place the following fair independent bits.

* Widths $i$ and $j$ uniform on $`\{0,\ldots,q-1\}`$.
* All $`q-1`$ binary rows on $n$ entries with the constant first, and all $`q-1`$ ternary rows on $`k_0`$ entries with the constant first. For the $`c=(q-1)(k_0+1)`$ ternary digits use the least positive even length $w$ with $`2^w\ge4c`$. An all-ones digit, even unused, makes the history dead. Otherwise reduce each digit modulo three.
* The [unchanged binary mask and shift](one-witness-from-the-average-over-forced-histories.md#one-activated-input) $`h,z`$. The next bit $b$ is constrained by $`b=z+h\cdot E(x)`$ on the original $n$-bit word $x$, including all positions of every signed triple.

Require the first $i$ binary and first $j$ ternary affine evaluations to vanish. Conditional on validity all ternary digits are independent uniform because $`3\mid 2^w-1`$. The valid probability is at least $`1-c2^{-w}\ge3/4`$. No draws need to be resampled. The encoder still takes one activation per formula through every history.

Copy the [public gate construction](one-uniform-pair-for-all-clause-activations.md#the-public-positions) with both width comparisons. Each trit uses the indicator pair for letters one and two, taken directly from the signed Boolean positions or fixed false in both positions. The digit circuit, multiplication and addition on this pair are those of the [ternary reader](choosing-a-hash-that-preserves-three-way-affine-choices.md#a-ternary-restriction-with-binary-public-pins). Binary sums use XOR and AND. Compute all rows before gating the final zero tests. These use $`O(qn\log n)`$ names apart from the tag and original positions. Use deterministic truth-table exclusions with the first available spare names for shorter clauses. The mask and both next-bit pins are the ordinary signed ones. All gate locations and the total name count $J$ depend only on $n$. The choice of operands and the source clauses can depend on the formula. Price the full $`8\binom J3`$ slots and the signed-matrix construction polynomially.

## Unequal fibres

Let $S$ be the nonempty set of satisfying pairs of projections. The first hash alone is tested on the set of nonempty binary projections. For any particular binary value that it leaves alone, the second hash is still uniform and tests exactly the corresponding nonempty fibre of trit vectors. Its width has not been conditioned upon.

For a set of $M$ distinct words in one field of order $p$ and width $l$, a pair sees independent affine evaluations. Indeed the leading one followed by either word gives two linearly independent augmented columns. Thus the survivor count $X$ has

```math
 \lambda=M p^{-l},\qquad
 \mathbb E X=\lambda,\qquad
 \mathbb E[X(X-1)]\le\lambda^2,\qquad
 \mathrm{Var}(X)\le\lambda .
```

At $`l=\lceil\log_p M\rceil+1\le q-1`$ the probability of one survivor is at least $`\lambda-\lambda^2`$, hence at least $`3/16`$ in the binary case or $`2/27`$ in the ternary case. These widths are for analysis. They can differ from fibre to fibre. Summing over the disjoint events specifying which binary projection survives alone gives, with $P$ the unconditional force probability,

```math
 P\ge\Pr[\text{one survivor}]\ge
 \frac34\frac{3}{16q}\frac{2}{27q}=\frac{1}{96q^2}.
```

Treating the two hashes as one pairwise independent map would be wrong. For one free bit and one full trit at widths $`(1,1)`$, a pair sharing its bit survives jointly with probability $`1/18`$. A pair differing in both projections survives with probability $`1/36`$.

## Where each order occurs

Write $`g(s)=1/s`$ for positive occupancy $s$ and $`g(0)=0`$. On any bucket of size $s$ the fresh forced probability is at most $`g(s)`$, since the binary affine hull of distinct tags contains at least $s$ points. At a given width in one field the expected $g$ is at most $`\lambda`$ below mean one. At mean at least one use the variance bound to charge $`4/\lambda`$ below half the mean and $`2/\lambda`$ otherwise. Summing over widths gives at most $14$ in the binary case and $11$ in the ternary case, by geometric summation.

Condition first on all ternary data, and project the remaining set onto the distinct binary values. If the binary test retains any projection the whole count is at least the number of retained projections. This proves $`P\le14/q`$. For a full product, conditioning on valid digits, the two counts are independent and multiply. So do the reciprocal charges, including their zero cases. Thus $`P\le154/q^2`$ even on the product of two arbitrary nonempty sets.

For the other extreme let $`n=4k`$, with $k$ unsigned exact-one triples first, followed by $k$ binary names. In each triple forbid the last letter and equate the bit with the occurrence of the middle letter. In Boolean notation on $`(a,b,c)`$ and bit $y$, add $`(a\lor b\lor\neg c)`$ and both binary implications for $`y=b`$, padded on $a$ with both signs. Grouping still takes the designated triples. The $`2^k`$ pairs are distinct in each projection. Thus pairwise independence applies jointly. For every integer $`0\le j\le\lfloor k/\log_2 3\rfloor`$ use

```math
 i=\lceil k-j\log_2 3\rceil+1 .
```

These widths give mean in $`(1/4,1/2]`$ and hence singleton probability at least $`3/16`$ conditional on validity. A linear number of pairs contributes, giving $`P=\Theta(1/q)`$. This coupled source is used for the rate comparison only.

## Arbitrary rectangles selected before the extra constraints

Use $f$ ordinary bits after $k$ unsigned exact-one triples with $`n=f+3k`$, $`k\ge1`$. A filter may know these positions and may use correlated randomness to select **any** union of at most $R$ rectangles of binary and trit values. Its distribution must be the same on the following family. The mask stays fresh and uniform. Additional constraints fix an initial segment of the ordinary bits and independently an initial segment of the trits, to arbitrary values. Binary pins use both signs of each of the first two names as padding. Trit pins forbid the other two letters on that same triple. The first triple is grouped before any such padding support, all original groups keep sign zero, and the reader below accepts the resulting products.

For every such filter some member of the family has

```math
 P\le \frac{6R}{(f+1)(k+1)} .
```

To prove this, fix the random rectangles. On either side consider one arbitrary set of leaves in the full prefix tree and follow a uniform path. At each visited node record $g$ of the number of selected leaves below it. The expected sum including the root and the leaf is at most three on the binary side and two on the ternary side.

Indeed, use potential zero at empty nodes, $`3-1/s`$ at nonempty binary nodes and $`2-1/(2s)`$ at nonempty ternary nodes. For a node of occupancy $`s\gt0`$ put $`t=1/s`$, let $d$ be its number of live children and $u$ the sum of their reciprocal occupancies. Then $`dt\le1`$ and $`u\ge d^2t`$ by Cauchy–Schwarz. Checking the possible positive values of $d$ gives

```math
 \begin{aligned}
 t+(3d-u)/2&\le3-t &&(d\le2),\\[0pt]
 t+(2d-u/2)/3&\le2-t/2 &&(d\le3).
 \end{aligned}
```

So the expected drop pays the charge at every internal node. Terminal potential covers the last charge. Independent translated prefixes let us multiply the two expected sums. At each prefix pair the reciprocal of a nonempty union size is at most the sum of the separate reciprocal charges with the zero convention. Average over the filter, the two uniform paths and uniformly chosen depths. Some fixed pair of translated prefixes satisfies the claim.

In particular when both dimensions are proportional to $n$, a one-rectangle schedule pays the second width even if neither component is affine. To guarantee order $`1/n`$ under this restriction needs at least a linear number of rectangles. This bound does not apply to a filter adapting to the extra clauses or to a mask-dependent retention rule.

## The actual reader and the arbitrary-input consequence

Recover the source clauses from their old-name slots in the signed print. Reconstruct the pair and check both trials including all pins, active clauses and inactive defaults. Refuse malformed pairs. A well-formed invalid digit is a dead history.

Collect clauses by their exact set of underlying binary and ternary coordinates, at most three in total. Intersect the local allowed tables by enumerating the assignments and interpreting the signed triple indicators. If any table is empty there is no word. For each nonempty table require it to equal the product of its two projections. Require each projection to be affine by listing all linear equations true on it and testing equality with their common solution set. This takes bounded work per table after grouping. Decline unsupported relations.

For accepted inputs assemble the two systems, append the respective active hash rows with the fixed zero coordinates removed, and eliminate in each field. Inconsistency on either side certifies emptiness. Otherwise pick one solution on each side, invert the signed group map, verify the word and return its actual masked binary tag with the polarity. This gives a forced answer correctly and a feasible answer in flexible cases. It requires neither a guessed fibre size nor a rank promise on a hash. In particular mixed products with parity equations on the bits and affine planes among the trits stay within this guarantee. A general satisfying relation need not pass the local tests.

On arbitrary inputs, **if** a uniform callable reader supplies inverse-polynomial conditional correlation $`\delta`$ over all forced draws at polynomial forced-mean cost $B$, use [the aggregate extraction argument](one-witness-from-the-average-over-forced-histories.md#recovering-from-aggregate-correlation). Cap measured work at $`\lceil4B/\delta\rceil`$ and return fairly on timeout, including on dead and flexible trials. With $`t=\max(3,\lceil\log_2(n+1)\rceil^2-1)`$, large tag hulls lose at most $`2^{-t}`$ unconditionally. Thus the retained mean of the mask score, zeroed on the excluded seeds, is at least $`P\delta/2`$ for large inputs. For a fixed nonempty seed with affine tag hull $A$ this score is the mean of the corrected Walsh coefficients over $A$. Its square is at most $`|A|^{-1}`$ times the sum of their squares. Averaging and applying Cauchy–Schwarz with $`\mathbb E[|A|^{-1}]=P`$ under the empty convention yields verified coherent recovery at least

```math
 P\delta^2/4\ge\delta^2/(384q^2)
```

per forward and inverse pair using bounded uniform reversible calls. The classical list extraction uses fresh capped calls on changed masks for the same rows. Both price the entire public data and verify outputs. A reader satisfying the assumption on every satisfiable input would give $`\mathrm{NP}=\mathrm{RP}`$ classically or $`\mathrm{NP}\subseteq\mathrm{BQP}`$ coherently. Only the latter together with the external premise $`P=\mathrm{BQP}`$ would give $`P=\mathrm{NP}`$ by the quantum route. The product algorithm alone supplies no such general predictor.

## Replays

```sh
python3 experiments/the_worst_and_best_rates_of_a_rectangular_hash.py
```

The [two-field printer and signed reader](../experiments/one_signed_body_for_two_projection_widths.py) and [control program](../experiments/the_worst_and_best_rates_of_a_rectangular_hash.py) check the following.

* A signed triple with translating mask $5$ and one free bit gives singleton $`1/3`$ and force $`497/1152`$ at widths $`(1,1)`$ conditional on valid digits. Two extra clauses leave trit fibres of sizes one and three. The corresponding rates are $`13/36`$ and $`115/288`$, and the coupled table is declined. All $3822$ row choices over the two inputs and the nine width pairs through width two were counted after suppressing zero coordinates. Here at most six tags occur and they are independent by the power check.
* The four-name signed product gives $1603$ public names, $159$ prefix pins and $5863$ active clauses. One trial pair per width pair and sign gives fourteen live and $114$ dead, including thirteen invalid digit strings. Both answer signs occurred. A separate unused all-ones digit killed every completion at widths $`(0,0)`$. Removing one active offset from one trial was rejected.
* Three signed groups with a trit sum constraint, plus three bits constrained to odd parity, give $26111$ names, $1195$ history pins and $100043$ active clauses. The tested histories on this one activation left $`36,6,1,0`$ words. Verified completions are checked on both marked right sides. The code uses exact sparse defaults, without printing every inactive slot or the full amplified matrices.
* All $600$ translated prefix settings on three bits and three letters preserve the same coordinate grouping. The matched example was checked up to five bits. Over $65536$ arbitrary filters on four bits and $512$ on two trits, the largest separate path sums were $`5/2`$ and $`5/3`$. Their product was $`25/6`$.

[SuccessiveHashFibers](../lean/SuccessiveHashFibers.lean) checks the weighted isolation bound and both potential steps after the Cauchy estimate under Lean 4.19 at trust zero with the standard axioms. Encoding, induction on the two trees and the reader argument are mathematical proofs.
