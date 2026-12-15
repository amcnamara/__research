# What free bits change in the binary activation test

Adjoining any polynomial number of free source bits to the signed exact-one product leaves a weak aggregate reader equivalent to the original critical binary decoding task. Even a rank failure of the free columns can be included exactly in the forward reduction. Gaussian elimination gives useful unconditional readers on small examples. Their two easy ranges carry negligible forced mass once the number of triples grows faster than the logarithm of the full source length.

## Eliminate all free columns

Use $k$ disjoint exact-one triples and $f$ free bits. With $`n=3k+f`$ and $`M=3^k`$, the word space is $`W\times\mathbb F_2^f`$ of size $`M2^f`$. Recover the triples with their signs by reading the five forbidden patterns on each support. The names in no such support are free. For notation permute them to the end, retaining the original order for verification. Every arbitrary bit of the source participates in the binary hash and in the power tag. The [numbered public layout](one-witness-from-the-average-over-forced-histories.md#one-activated-input) uses this full $n$, its original width law, both prime offsets and the actual answer $`z+h\cdot E(x,u)`$ for triple word $x$ and free word $u$. The later gates do not add source names.

At width $m$ the equations are

```math
Ax+Du=b ,
\qquad D\in\mathbb F_2^{m\times f}.
```

Let $`r=\mathrm{rank}(D)`$. Choose the elimination matrix $P$ deterministically from $D$ alone, so that $`PD`$ has $r$ independent rows followed by zeros. Conditional on $D$, $`PA`$ is still independent uniform. On the uniform right-side law so is $`Pb`$. On the planted law condition also on $x$ and take $u$ uniform. The bottom $`m-r`$ transformed equations are exactly the unpadded planted instance at that width. The top right sides are independent uniform given $x$ and $`PA`$, since the top map in $u$ is onto. For every compatible $x$ there are $`2^{f-r}`$ choices of $u$, and solving for one takes ordinary row reduction.

Grant the rectangular rank distribution in [Fulman and Goldstein, equation (1)](https://arxiv.org/pdf/1211.0504v4#page=1). At $`m=H+f`$ put $`j=f-r`$. A direct column exposure also gives

```math
\Pr[j=0]=\prod_{i=0}^{f-1}(1-2^{i-m})\ge 1-2^{-H}.
```

Here $H$ is any nonnegative target, usually $`\lfloor\log_2 M\rfloor`$. A deficient matrix leaves $`H+j`$ equations on the original triples. Erasing those exceptional inputs would permit an unexplained loss in a small success probability. We use them as well.

## Exact transfer at every rank

Given an ordinary unpadded request at width $H$, sample the entire $D$ uniformly. In transformed coordinates put the requested equations first among the bottom rows. Append $j$ fresh independent equations on $x$ there. Independently fill the $r$ top rows on $x$ and their right sides. Undo the elimination. This uses exactly $f$ new rows on $x$ with right sides, regardless of rank.

For each $D$ this is an invertible relabeling of the uniform original and fresh equations onto all padded files with that $D$. Apply a one-output padded decoder, verify, and return the triple part on success. Every returned word satisfies **all the original equations**. The ordinary success is exactly that of the padded decoder under the same rank condition.

The two expected ordinary occupancies coincide,

```math
\lambda=M2^{-H}=(M2^f)2^{-(H+f)} .
```

By [the cell reweighting identity](recovering-in-the-requested-one-hot-bucket.md), the probability of recovering the actual plant also transfers exactly at each rank. In direct terms, when the old request is planted at $x$ the $j$ extra right sides equal the required values at $x$ with probability $`2^{-j}`$. Conditional on this, the padded file has the planted law given $x$ and $D$. Correctly returning $x$ and **its particular planted completion** on that law costs the identical factor $`2^{-j}`$, since the compatible $u$ remain equiprobable. The construction uses no knowledge of $x$. The generated file from a planted input without conditioning on correct guesses need not itself have the planted law.

Conversely take a padded ordinary request, perform the same elimination, and give only the first $H$ bottom rows to an ordinary unpadded decoder. Verify its one output on the remaining $j$ independent rows, then solve for the free coordinates. Conditional on $D$ the cost in success probability is the factor $`2^{-j}`$, hence at most a constant factor overall in the critical band. The same factor applies to hitting the plant by the preceding identity. There is no new decoding assumption about free coordinates. This is a distributional equivalence at the shifted width. It does not condition numerical claims about forced mask counts on a rank being typical.

## Relation to aggregate forced bias and the two clocks

Keep $f$ polynomially bounded in $k$ and the family of lengths uniform. A known inverse-polynomial forced correlation $`\delta`$ on the padded family implies success $`\Omega(\delta^2)`$ on both ordinary and planted **unpadded** requests at $`H=\lfloor\log_2 M\rfloor`$. Here is why [the width argument](recovering-in-the-requested-one-hot-bucket.md#why-shorter-challenges-do-not-cost-a-factor-of-the-number-of-widths) extends.

* Every free bit multiplies the number of ordered zero-sum quadruples by eight. The normalized energy is $`21^k8^f/(3^k2^f)^3=(7/9)^k`$. The pair-sum and odd-subset arguments use the entire padded field word. The width envelope therefore has the same constants, centered at $`H+f`$. Its uniform remainder has total at most $`q2^{-\lfloor k/6\rfloor}=O(1)`$, since $`q=O(k+f)`$. The parent then gives a verified padded survivor, followed by the transfer above.
* A known conditional time bound $T$ permits cap $`\lceil4T/\delta\rceil`$ and an independent fair fallback on timeout. This prices every changed prefix, including dead and flexible histories. Each attempt uses polynomially many fresh measured replies, or one capped coherent simulation and inverse with the parent's decoding and gate costs. The resulting decoder has a polynomial worst-case clock on all files.
* Conversely a bounded unpadded decoder at $H$ with inverse-polynomial success gives the shifted decoder just described. Use the parent's [longer-width verification](recovering-in-the-requested-one-hot-bucket.md#where-all-the-useful-correlation-can-go) on the padded body. At one larger width, solve its prefix, verify the additional equations and answer from the full word. Elsewhere use a fair coin. This gives inverse-polynomial conditional correlation with a polynomial maximum running time, hence polynomial means on both the uniform and forced laws. If starting with only a mean-time bound on ordinary or planted decoder inputs, first cap the decoder at twice that bound divided by its corresponding success guarantee.

Thus the [listing transfer](all-the-survivors-of-one-requested-binary-hash.md) on the original unpadded law still applies. The proof changes the history pins when it uses a public reader. It does not infer the decoder from independently delivered answers. If the padding were superpolynomial, a time bound in the padded size would need a separate interpretation.

## Actual reader from short eliminations

For a nonnegative integer cutoff $s$ use the following data from the numbered arms. No proposed word is supplied.

1. With $`m-r\le s`$, scan the signed triples and keep one partial assignment for each attainable residual syndrome. Updating by the three possible contributions costs polynomial work per entry. There are at most $`2^s`$ entries. Solve for the free coordinates at the end.
2. When $`k\le s`$, enumerate all $`3^k`$ triple assignments and test the residual equations.
3. Otherwise replace each one-hot relation by its affine parity hull and include the original equations. Check inconsistency. If the resulting affine dimension is at most $s$, enumerate that space and verify each candidate. Decline if its dimension is larger.

Return a verified word's bit for the actual mask, including all free coordinates. Answer fairly if no word was returned. These operations cost polynomial time in the full layout at $`s=O(\log n)`$ on both clocks. In particular logarithmically many triples allow perfect forced answers.

For $`k\gt s`$ the conditional correlation from the first and third operations together is bounded by

```math
\frac{160}{3}\left(12\frac{2^s}{3^k}
+2^{s+1}(3/4)^k\right).
```

Indeed at width $m$ the padded mean occupancy is $`a=M2^{f-m}`$. The forced probability is at most $`\min(a,6/a)`$ by pairwise independence and [the original mask estimate](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced). The first route requires $`m\le f+s`$. Summing $`6/a`$ there gives the first term. Before the hash the affine relaxation has dimension $`2k+f`$. The third route can produce a word only at $`m\ge 2k+f-s`$. Sum $a$ there for the second term. The original width probabilities are bounded by $`5/q`$, and the original forced mass is at least $`3/(32q)`$. This also bounds the absolute contribution of arbitrary responses supported on those width ranges. It does not price a more powerful algorithm at intermediate widths. In particular trivial source padding does not turn these short Gaussian searches into an inverse-polynomial reader when $`k/\log n\to\infty`$.

## Exhaustive controls and signed positions

The [eliminator](../experiments/eliminating_free_bits_on_the_binary_activation_source.py) uses the [numbered trial parser](../experiments/one_hot_hashes_at_a_given_right_side.py) with the explicit option to admit free names. Its earlier callers still require the original length convention. The [replay](../experiments/free_bit_padding_on_numbered_hash_requests.py) checks the following.

* For one triple, two free bits and one old equation, all $262144$ padded requests occur exactly once from the embedding. At ranks $0$, $1$ and $2$ the respective live counts are $1352$, $49728$ and $150528$ out of $4096$, $86016$ and $172032$. The exact plant matching counts agree at each live request. For two and three triples with two free bits the rank counts at widths $5$ and $6$ are $`(1,93,930)`$ and $`(1,189,3906)`$. Full-rank elimination reproduces the unpadded widths $3$ and $4$ with ordinary empty probabilities $`10129/32768`$ and $`52087155/268435456`$.
* For each residual width enumerate the distinct affine cuts of the original word set, then update intersections with their exact multiplicities. When free rank is two every surviving tag set has size at most $`2t`$, so the odd-power and constant rows give linear independence. When rank is one the replay checks independence for every single free equation and every affine offset on the original bits. At rank zero it measures the actual tag rank $d$ of each surviving set and charges $`2^{1-d}`$ for a nonempty set. In particular the $108$ tags at three triples and two free bits have rank $100$. Replacing rank by count here would underestimate the forced fraction.
* At cutoff one the low and high readings exhaust exactly the first and third routes. For the latter, conditional on free rank, the affine relaxation on the old bits has $`a=2k`$ dimensions before the $`l=m-r`$ residual rows. A prescribed affine flat of dimension $d$ is the entire solution set with probability

```math
2^{-l(d+1)}\prod_{i=0}^{a-d-1}(1-2^{i-l})
```

when $`l\ge a-d`$, and zero otherwise. To obtain this, force all rows to vanish on the flat and require full rank on its quotient. Only a point or a binary line can leave at most one direction after adding $`f-r`$ free coordinates. Count $M$ singleton flats, $`M(2^a-M)`$ lines with one actual word and $`\binom M2`$ lines with two. Weight the resulting occupancies by their actual forced fractions.

| Triples | Free bits | Forced mass | Conditional score from few rows | Conditional score from few directions |
|---:|---:|---:|---:|---:|
| 2 | 0 | 0.115909 | 0.075893 | 0.651483 |
| 2 | 2 | 0.085272 | 0.041603 | 0.674632 |
| 3 | 0 | 0.088145 | 0.000249 | 0.537938 |
| 3 | 2 | 0.086877 | 0.000166 | 0.538887 |

Both polarities pass on $14$ numbered requests per padded size. The layouts have $4103$ and $17891$ names and $15345$ and $69830$ active signed clauses. A pinned free bit reverses the required answer relative to using only the unpadded word. Another $768$ elimination checks per size compare against direct enumeration. These are the sparse signed rows of the public construction. Full matrix expansion is granted from the parent.

### A supplied request with independent equations

The all-zero equations in the decline check leave many choices. A stronger test uses the [binary NOR construction](choosing-a-hash-that-preserves-three-way-affine-choices.md) on two inputs and one gate whose output must be true. Its six triples give nine path equalities. Embed them as zero-right-side rows and add two independent free pivots, both with zero right side. All $11$ rows at the critical width are independent even modulo the six triple parities. Exhausting $2916$ candidates leaves the single full word $149577$. The cutoff-one reader declines. With cutoff three the remaining affine dimension is three and the reader returns exactly that word. The control verifies both polarities and rejects both opposite trials on $155975$ names, $1431$ history pins and $618157$ active signed rows. This is one deliberately supplied request. It does not estimate the failure rate on randomly sampled hashes.

[Lean 4.19](../lean/PaddedTripleWidth.lean) checks the finite cancellation, transfer at equal mean occupancy and width-score normalization given their scalar hypotheses. Trust zero reports `propext`, `Classical.choice` and `Quot.sound`. The matrix, power-tag and distributional arguments are mathematical. No unrestricted or average-case lower bound on decoding is asserted.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/free_bit_padding_on_numbered_hash_requests.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/PaddedTripleWidth.lean
```
