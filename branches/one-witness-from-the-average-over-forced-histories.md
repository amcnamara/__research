# One witness from the average over forced histories

For each proper ternary SAT input, construct **one activation vector** on the fixed public demand matrices. The public history contains a hash and a mask. A reader only has to beat chance by an inverse polynomial **on average conditioned on the next bit being forced**. The guarantee may be distributed arbitrarily over those histories. It need not hold on any of the isolated buckets. On flexible or dead histories there need be no guarantee, even on how long the reader runs.

A uniform reader meeting this specification for every satisfiable input suffices for polynomial-time randomized witness search on arbitrary SAT, using the reader as a subroutine. A coherent version uses one forward computation and its inverse per extraction attempt. Every printed candidate is verified against the source. We neither sample from the conditional law nor test which histories are forced.

The result changes what one needs to construct. It supplies **no reader** with the assumed bias. A classical randomized reader under the stated clock gives $`\mathrm{NP}=\mathrm{RP}`$. A uniform quantum reader gives $`\mathrm{NP}\subseteq\mathrm{BQP}`$, hence $`P=\mathrm{NP}`$ if one additionally assumes $`P=\mathrm{BQP}`$. Conversely, a decision algorithm for SAT in the respective class can decide one branch on the supplied input and answer the forced question with bounded error. Thus this particular weak aggregate task is already as hard as the corresponding decision goal.

[The supplied-hash inverse](what-one-inverse-at-the-original-forced-hash-recovers.md) also prices verification **at the same rows**. [Preparing the public sign by controlled clause reflections](the-cost-of-using-only-clause-reflections-at-the-supplied-hash.md) matches the cost of a verified ordinary computation up to an explicit factor, using a local inverse square root and coherent erasure. This leaves the initial advantage as the premise.

For bounded occurrence, the [three-site test](recognizing-three-site-switches-by-correcting-a-chain-of-forced-choices.md) finds an orientation given only the promise of a product $F$ of affine blocks of size at most three with no constant coordinates, satisfying fraction at least $`n^{-C}`$, and at most $`n^C|F|`$ total solutions for fixed $C$. At four sites even [one dominant product](when-four-site-switches-carry-the-entire-forced-sign-problem.md) on an always satisfiable formula with two public solutions suffices as the input promise for the full quantum task. The transfer retains the old affine rows and needs a reader and its inverse on the new input. [Fresh probes along a local path](moving-the-public-word-while-checking-one-clause-at-a-time.md) limit verified returns when every report must pass and be retained.

## Why an isolation argument alone misses the test

* Grant [Valiant and Vazirani, Theorems 1.1 and 2.5](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=5) on random linear isolation. The [positive parallel queries](positive-parallel-sat-decisions-for-a-named-witness-with-few-inversions.md) here in the archive include exact tests of bucket occupancy and multiplicity. A guarantee on the aggregate of all forced questions does not promise a useful answer on isolated witnesses.
* Grant [Goldreich and Levin, Theorem 1 and the listing algorithm](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4) and [Adcock and Cleve, version one, Theorem 2](https://arxiv.org/pdf/quant-ph/0108095v1#page=6) for recovering a single word from parity information. Even perfect responses on all the forced masks of one bucket can be the parities of a false word. The [affine hull obstruction](adaptive-mask-identities-and-small-witness-fibers.md#exact-semantic-degree-and-a-small-list-obstruction) explains this ambiguity.
* Grant the [odd power sum decoder](decoding-chart-sketches.md#decoding-up-to-four-distinct-labels) and the [public history positions](one-uniform-pair-for-all-clause-activations.md#the-public-positions). What matters here is that **every** point of a small bucket's coded affine hull decodes to genuine witnesses. The signed sum over that hull survives arbitrary answers on flexible masks. A single average over the history seeds supplies the extraction probability.

The comparisons searched include search to decision from unique instances, average-case parity prediction, list decoding of heavy Walsh coefficients and recovery from odd power sums. Priority for this particular aggregation is open.

## One activated input

Start with $n$ witness bits and proper clauses, $`n\ge3`$. One can first use a polynomial-size circuit verifier for any SAT instance, with ordinary deterministic gate extension to proper clauses and a check of the original witness at the end. Define

```math
q=2^{\lceil\log_2(n+2)\rceil},\qquad
t=\max\left(3,\left\lceil\log_2(n+1)\right\rceil^2-1\right).
```

Use a binary field of degree $d$ equal to the smallest power of two at least $n$, except that $`d=3`$ at $`n=3`$. Zero-pad an $n$-bit word $x$ into that field. Define the binary tag

```math
E(x)=(1,x,x^3,\ldots,x^{2t-1}),\qquad D=1+td .
```

Take a uniform history consisting of these independent strings in order.

1. Two numbers $`u,v`$ in $`\{0,\ldots,q-1\}`$. Put the width $m$ equal to zero if $`v\lt4`$, and to $u$ otherwise.
2. A list of $`q-1`$ independent uniform affine binary rows on $x$, each with $`n+1`$ bits including its constant.
3. A mask $`h\in\mathbb F_2^D`$ and one bit $z$.

The extra chances for width zero allow an explicit test against bad singleton answers below. They preserve the order of the overall forced mass. The bit $z$ balances the two signs.

Immediately after all these names put the queried bit $b$, then the source names and gate variables. The fixed body requires that $x$ satisfy the source, that the first $m$ affine rows evaluate to zero and that

```math
 b=z+h\cdot E(x)\pmod 2.
```

Thus the only change across histories and the two trials is the prefix of public pin positions. Call the set of surviving source words before the answer constraint the bucket. If empty the history is dead. Otherwise the allowed answer bits are precisely those realized on the bucket.

### Construction cost

Use the [ordinary uniform matrix pair](one-uniform-pair-for-all-clause-activations.md), with deterministic support guarantee as there. The number of gate names is polynomial in $n$ and independent of which source clauses are active. Each affine row uses at most $n$ products and $n$ additions of bits plus comparisons of the public indices to gate its test. The tag needs at most $t$ field multiplications, each with $`O(d^3)`$ binary operations using the structure constants, and the mask needs $`O(D)`$ more gates. Require each gate by excluding its wrong local readings. Delete tautologies, remove repeated literals and pad short clauses with all signs on spare distinct names. This last operation introduces no choice of padding values. The source clauses themselves go directly on the source names.

A tower of quadratic extensions by $`X^2+X+c`$ with $c$ of absolute trace one gives uniform structure constants. The top basis bit has trace one by induction, since the relative trace of the new generator is one. At degree three use $`X^3+X+1`$. Each stage of recursive field multiplication uses a bounded number of multiplications at half the degree, giving polynomial time.

For $N$ resulting names, the full public layout has $`8\binom N3`$ clause slots. The order, matrix generation and each preparation of both signed right sides take polynomial time, pricing the entire layout. Extra copies of the same activation input in repeated calls are allowed. No source witness, trusted seed valuation or accepted answer is given to the reader. The uniform fixed-pair proof handles both dead and live restrictions. No assumption about a decoder for the amplified spaces is needed.

## How often the next bit is forced

Fix a seed $`\sigma`$ consisting of the width bits and all affine rows. Let $X$ be the number of words in its bucket. For $`X\gt0`$ write the affine hull of the surviving tags as $`A_\sigma=a_0+V_\sigma`$ and let $`d_\sigma=\dim V_\sigma`$. The forced masks are exactly $`V_\sigma^\perp`$. Their fraction is

```math
p_\sigma=2^{-d_\sigma}=\frac1{|A_\sigma|}\le\frac1X.
```

Use $`p_\sigma=0`$ for an empty bucket. Write $`p=\mathbb E_\sigma p_\sigma`$. On every satisfiable input,

```math
\frac{3}{32q}\le p\le\frac{18}q.
\qquad (1)
```

Indeed if there are $M$ source witnesses, at width $m$ the occupancy has mean $`\lambda=M2^{-m}`$ and variance at most $`\lambda`$ by pairwise independence. At $`m=\lceil\log_2 M\rceil+1\le q-1`$, $`1/4\lt\lambda\le1/2`$. Since the second factorial moment is at most $`\lambda^2`$, the singleton probability is at least $`\lambda-\lambda^2\ge3/16`$. The width occurs with probability at least $`1/(2q)`$. For the upper bound, the widths with $`\lambda\lt1`$ have total conditional forced fractions at most two, using $`\Pr[X\gt0]\le\lambda`$ and summing the geometric series. At the other widths Chebyshev bounds $`\Pr[X\lt\lambda/2]`$ by $`4/\lambda`$. Above that cutoff the fraction is at most $`2/\lambda`$. Their sum over widths is at most twelve. Add at most $`4/q`$ for the extra width-zero choices.

### Every point of a small affine hull

If $`d_\sigma\lt t`$, a basis of $`d_\sigma+1`$ affinely independent tags from the bucket spans the hull. Every point of it is therefore a sum of an odd number of at most $t$ distinct tags from the bucket. This does **not** require counting the bucket or finding the basis in advance.

Here is the decoder for variable $t$. Given a proposed sum, recover the odd power sums $`S_1,S_3,\ldots,S_{2t-1}`$, and the remaining ones through $`S_{2t}`$ by squaring. The number $l$ of distinct nonzero summands is the largest $`1\le j\le t`$ for which

```math
(S_{a+b+1})_{0\le a,b\lt j}
```

is invertible, with zero used if none is. For a true sum the matrix at $l$ factors as a square Vandermonde matrix, the diagonal of the nonzero labels and the transposed Vandermonde matrix. Larger sizes are singular. For positive $l$ solve for the coefficients of the monic degree-$l$ recurrence by

```math
\sum_{b=0}^{l-1}c_b S_{a+b+1}=S_{a+l+1}
\qquad(0\le a\lt l).
```

The same factorization makes $`X^l+\sum_b c_b X^b`$ vanish at the labels. Check that the polynomial divides $`X^{2^d}-X`$ by modular squaring. Split it by the absolute traces of the field basis elements times the indeterminate, taking gcds. The trace pairing separates distinct roots. Include a zero label if needed for odd cardinality. Check the constant tag bit, all padding bits, cardinality, distinctness and the full re-encoding. This takes polynomial time in $`t,d`$, including rejecting bad decodings. Uniqueness follows from the recovery of the roots. Every genuine hull point therefore gives at least one original satisfying word. Always check the extracted word on the original input.

Buckets of dimension at least $t$ contribute at most $`2^{-t}`$ to the **unconditional** probability of a forced history. No decoder for such buckets is required.

## Recovering from aggregate correlation

Assume a positive lower bound $`\delta`$ on mean signed correlation conditioned on a forced history, for each satisfiable source and all sufficiently large $n$. Equivalently the conditional success is at least $`(1+\delta)/2`$. The bound can be any specified inverse polynomial. Suppose also that on this conditional law the expected total running time is at most a known polynomial $B$, including work before the request. For a classical or measured process truncate after $`\lceil4B/\delta\rceil`$ steps and answer fairly on timeout. The conditional score drops by at most $`\delta/4`$. When controlling a coherent circuit directly, require a bounded uniform circuit, or the reversible simulation of this bounded measured process with a full record of measurement outcomes. On dead and flexible histories a specified time bound is unnecessary. Truncation prices every fresh run on these histories as well.

For a fixed seed $`\sigma`$, let $`g_\sigma(h)`$ be the mean sign of the capped answer corrected by $`(-1)^z`$, averaging over $z$ and the reader. Define the real Walsh coefficient

```math
\widehat g_\sigma(a)=\mathbb E_h g_\sigma(h)(-1)^{h\cdot a}.
```

For a nonempty bucket the mean signed score restricted to forced masks, with zero on the other masks, is

```math
a_\sigma=\mathbb E_h 1_{h\in V_\sigma^\perp}(-1)^{h\cdot a_0}g_\sigma(h)
 =\frac1{|A_\sigma|}\sum_{a\in A_\sigma}\widehat g_\sigma(a).
\qquad (2)
```

Indeed the average character of the affine hull vanishes outside its forced subspace and equals the required sign on that subspace. Set $`a_\sigma=0`$ for empty buckets. Set it also to zero in the analysis on buckets of dimension at least $t$. For all sufficiently large $n$ the retained scores satisfy

```math
\mathbb E_\sigma a_\sigma\ge \tfrac34\delta p-2^{-t}
\ge \tfrac12\delta p ,
\qquad (3)
```

by (1) and the superlogarithmic choice of $t$. For smaller sizes a finite exhaustive fallback is sufficient.

### One coherent attempt

Choose $`\sigma`$ uniformly. Use a uniform superposition of masks, an independent uniform polarity bit and clean work. Compute both public trials and the capped response coherently, apply the phase of the corrected answer and uncompute. Include all the circuit's ancillary registers and reverse their preparation, including the polarity. On clean work the mask amplitudes are precisely $`2^{-D/2}g_\sigma(h)`$. The Hadamard transform gives clean amplitude $`\widehat g_\sigma(a)`$ at label $a$. Measure, count dirty work as failure, decode and verify. This charges one forward circuit and its inverse, including computing the public input. A measured one-shot reply or a sample from an unknown response channel alone need not permit this operation.

Let $`b_\sigma`$ be the probability of returning a verified solution. On a retained nonempty bucket,

```math
b_\sigma\ge\sum_{a\in A_\sigma}\widehat g_\sigma(a)^2,\qquad
a_\sigma^2\le p_\sigma b_\sigma
```

by (2) and Cauchy. The latter inequality holds on the discarded seeds too. Taking the expectation of $`2c a_\sigma-c^2 p_\sigma\le b_\sigma`$ with $`c=\delta/2`$ now yields

```math
\Pr[\text{verified solution}]\ \ge\ p\delta^2/4
\ \ge\ 3\delta^2/(128q).
\qquad (4)
```

The factor $p$ occurs once. There is no postselection on a live bucket or on a clean return. Truncation, uniform gate synthesis and repetition have polynomial overhead. If gates are approximated, choose total output variation less than half the lower bound in (4), and still verify the classical word. Independent attempts give bounded error. An unsatisfiable input can never produce a verified solution.

### Fresh measured calls suffice

Set $`\eta=3\delta/(128q)`$. By (3) seeds with $`a_\sigma\ge\eta`$ have probability at least $`\eta`$, since the mean is at least $`2\eta`$ and the score is at most one. For each such seed some coefficient in its hull is at least $`\eta`$. Use the following elementary Goldreich–Levin list step. Choose independent uniform masks forming the columns of a binary linear map $J$ from $`\ell`$ bits to $D$ bits, with

```math
2^\ell-1\ge4(D+1)/\eta^2
```

and the least such $`\ell`$. For the zero vector and each unit vector $e$ in the mask space, ask for a fresh corrected sign at $`Ju+e`$ for each nonzero $`\ell`$-bit word $u$. One may fix the same uniform $z$ for these calls by treating it as part of the seed in (2) and (3). Each call reruns the capped procedure. These are queries chosen by the extractor. Its seed, masks and choices of prefixes are never conditioned on the responses.

Guess all possible $`\ell`$-bit values of $`J^\top a`$. Under the correct guess, multiply each answer by $`(-1)^{u\cdot J^\top a}`$. At fixed $e$, the products have common mean $`(-1)^{e\cdot a}\widehat g_\sigma(a)`$, and are pairwise independent over distinct nonzero $u$ by independence of the corresponding images under $J$ and of the reader's fresh randomness. Chebyshev and a union bound recover all signs together with probability at least $`3/4`$. Compare each sign to the zero shift to recover the label. Decode and check all candidates from the guesses. There are $`(D+1)(2^\ell-1)`$ signed replies and polynomial additional operations. The success probability per attempt is at least $`3\eta/4`$. This argument uses ordinary measured answers, classical or quantum, including on queries where the only guarantee comes from the cap.

## Checks on actual public positions

Take the three-name source with precisely the one-hot solutions, written as integers $`1,2,4`$. It uses five of the eight proper signed clauses. At width zero on the unencoded three-bit masks, the character at $7$ agrees on every forced mask but returns a false assignment. Seven different triples of words give this same sum. With just the tag entries $`(1,x,x^3)`$ over the eight-element field, the three tags are $`19,53,89`$. Their sum $127$ has a unique three-word decomposition. With the full tag including $`x^5`$, the sum is $767$, again identifying exactly the three old words.

In this example $`q=8`$. At any width $m$ the three surviving indicators are independent Bernoulli variables with parameter $`2^{-m}`$, since the three augmented one-hot vectors are linearly independent. Summing the binomial laws over the uniform width bits gives the probabilities of occupancies zero through three in order,

```math
(10235191,2947035,1198245,19173961)/33554432 .
```

Accordingly $`p=33358591/134217728`$. On triples return the character of their sum, corrected for $z$. On pairs return a constant answer independent of $z$. On singletons always return the wrong bit. The aggregate forced correlation remains $`7385821/33358591\gt0`$. Replacing the singleton reply by the constant also gives no singleton signal and raises the aggregate to $`262657/456967`$. This stress test uses the known small solution set inside the synthetic responder only.

The [constructor and decoder](../experiments/one_activation_body_for_all_hashes_and_parity_masks.py) and [independent checks](../experiments/check_search_from_aggregate_forced_bias.py) use $271$ names, $45$ prefix pins, $26243640$ possible proper clause slots and $904$ active slots. Activating the three remaining source clauses produces $907$ active slots and no witnesses. Both have the same public gate positions.

* Take one hash realizing each subset of the three old solutions. For each choice, cover both polarities, all $1024$ mask values, both trial bits and all eight source assignments. The two files together give $524288$ tested candidate words. The satisfiable file had $2048$ dead histories, $4864$ forced on each sign and $4608$ flexible. The negative file had all $16384$ dead. This finite coverage has different seed weights from the exact uniform law above.
* The checks score both signed residues with the public clause positions and the original Boolean and pin conditions. A direct unbatched receiver checks selected complete words. The tests operate on the sparse outer rows. The expansion to the much larger uniform pair is the earlier deterministic theorem.
* All retained hulls passed the Walsh identity, including arbitrary signs away from the forced masks. Eight seeded attempts with the constant singleton response and local detection threshold $0.9$ each used $693$ measured replies. Six returned verified words, two sampled empty buckets. This large numerical threshold tests a known coefficient of magnitude one. It does not substitute for the general inverse-polynomial threshold. Another $68$ parity sums tested up to eleven distinct words on input lengths through $59$ bits, using no field tables.

[Lean 4.19](../lean/AggregateForcedBias.lean) checks the singleton floor, the signed tangent inequality and its finite weighted aggregation at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The circuit construction, spectrum and algorithms remain mathematical and computational arguments. There is no construction here of the assumed predictor and no assertion of priority.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_search_from_aggregate_forced_bias.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/AggregateForcedBias.lean
```
