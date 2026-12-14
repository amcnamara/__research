# What one more incorrect chain costs the public pair

**Correcting a predicted support before splitting it tolerates $0.0003570169 B$ wrong bits** in the [one-percent SAT construction](verifying-a-public-pair-without-a-supplied-lift.md). A direct split has the sufficient bound $0.00009549097 B$ below. Both assume a prediction relative to a genuine selector. The construction of such a prediction on every public YES input remains open.

On a shortened rank-one control with 400 wrong bits, the direct split forces a word of weight at least 408,642 against a limit of 393,119. Correcting first gives two actual verifications, at 270,336 and 306,242. The comparison works for 400 false positives and separately for 400 false negatives. The small control tests the algorithms and the signed thresholds. Its parameters do not instantiate the order-twenty bound.

## The two status checks

Fix the [two-promise compiler](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#deciding-whether-there-is-a-pair), including its forced input. The public data specify the numbered matrix $M$, address shift $`\sigma`$, marker and $t=N/8$. The verifier runs [the original entry](field-anchors-for-the-protected-bit-on-paired-sat-syndromes.md#a-decision-transfer-on-the-same-print) at $s$ and $`s+\sigma`$. A result counts only with status `verified`. In that case the implementation has checked the actual target and weight of the translated word. A declined call can also return the bit zero.

Let $J$ be the set of first addresses passing both calls. If $s$ is in $J$, XOR of the two verified words has syndrome $`\sigma`$ and weight at most $2t$. On NO there is no such word. At a protected forced step the mark of this difference is the required bit. The producer receives no representatives from the verifier, and any hit suffices. All conclusions below concern $J$ directly. High conditional coverage within the set of valid pairs does not bound the probability of producing a first hit.

## Correct the prediction first

Use $d=20$, $m=649$ sampled points per line, $`Q\ge65536`$ the prescribed power of four, $`B=Q^{80}`$ and $k=B^2$ copies per present chain. Grant the [incident cost guarantee](decoding-all-incident-lines-of-the-affine-syndrome-prism.md#how-many-line-costs-can-be-charged-twice) and the [field-anchor list substitution](field-anchors-for-the-protected-bit-on-paired-sat-syndromes.md#actual-bits-and-the-rate-gain). The following rational choice avoids dependence on the floating point display of the radius.

```math
 \delta=\frac{31}{32}\cdot 2\frac{27}{64}\left(\frac{63}{128}\right)^{18},
 \qquad \tau=0.053667618054,\qquad
 \lambda=(1-\tau)m\delta\frac{Q-m+1}{2Q}.
```

Direct integer comparison gives $`\tau^2>2(m-1)\delta(1-\tau)`$ and $`\lambda>0.0007140338454`$. A rank-one normalized word belonging to a genuine selection has support $S$ of size at most $`\eta B`$, where $`\eta=649/2^{20}<\lambda`$.

[The public routine](../experiments/correcting_the_dense_support_before_both_public_field_verifications.py) takes a proposed binary word with optional erasures on **all $B$ dense positions**. Fill omitted zero forms by zero. Suppose it has $e$ errors and $u$ erasures against the indicator of $S$, with

```math
                           2e+u<\lambda B .
```

1. Pass the prediction directly to `FieldAnchors.candidates`. This uses the line and point scores on the binary observations. No chain representative is required for this step. At least one proposal encodes the true word by the strict list bound.
2. Re-encode each proposal. Canonically lift it and compare the result against the **normalized target** $`\sigma`$. This is different from the homogeneous check applied internally by the final verifier. Any bad shift is skipped.
3. Put $k/2$ ones on the first half of each proposed active chain, zero everywhere else, giving $x$. For the proposed normalized lift $D$, require $`|x|,|x+D|\le t`$. Test $s=Mx$ by the original two calls and keep only a double verification.

For the genuine proposal both endpoints pay $`k|S|/2\lt kB\lambda/2`$ on the chains. The remaining canonical lift costs at most $3000 B^2$ off the chains by [the original size accounting](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#paying-for-all-physical-positions). Both words therefore fit the budget. The physical threshold guarantee applies to each, so step 3 accepts on or before this proposal. In particular a hard prediction within the stated $0.0003570169 B$ radius suffices. On arbitrary inputs even a correct prediction of a normalized word can fail step 3 if it is too heavy.

The search is polynomial on either outcome. Grant the [fixed-order list and interpolation bounds](verifying-a-public-pair-without-a-supplied-lift.md#clocks-and-the-decision-reduction). The preliminary pass has no physical chain sweep and at most $`Q^{39}+1`$ point thresholds. Each uses polynomially many proposals at fixed order. Re-encoding, lifting and checking one target take polynomial time. Each final call uses at most $k+3$ chain thresholds, each with the same point bound and list work. Failure simply exhausts the list. This is a uniform reduction from prediction to acceptance. It also works with a polynomial list of predictions, by trying them all.

## Cost of using the guess directly

Write $G$ for the guessed active chains. Use the same $x$ on $G$, but compare to the **true** normalized lift $D$. In units of $k/2$ the two chain charges are

```math
              |G|,\qquad |G|+2|S\setminus G|=|S|+|S\triangle G|.
```

The second is always at least the first. This [earlier identity](../lean/PublicPairSplit.lean) gives the original $0.000095 B$ bound using $`\eta`$. Here is a refinement for a selection, using the actual affine samples.

For the [selector polynomial](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#deterministic-distance-amplification-by-affine-samples) $P$, a point has nineteen argument and form pairs $`(x_i,h_i)`$ followed by the final argument $z$. Its field symbol is

```math
                   P(z)\prod_{i=1}^{19} \langle h_i,P(x_i)\rangle ,
```

where the brackets denote the binary dot product in the printed basis. A random point is nonzero with probability $`a\le p_*=2^{-19}`$. Retain every origin and direction, even zero direction. Distinct sampled slots are independent in pairs since any two determine origin and direction.

For three distinct slots condition on the evaluation arguments alone. On one axis a root makes a simultaneous hit impossible. Otherwise the first two form variables are independent uniform vectors. The third is a field linear combination with both coefficients nonzero. Its dot product against its nonzero evaluation therefore involves both previous blocks by nondegeneracy. Over the binary field the resulting functional cannot be zero or either earlier functional. If dependent, it equals their sum, so two earlier ones force zero. If independent, all three ones cost $1/8$. This holds also for coincident evaluation arguments. The nineteen independent blocks give joint probability at most $`p_*^3`$. This calculation averages over all form directions, including zero, and does not assume three independent samples.

By third-order inclusion-exclusion, the chance that any of the $m$ slots is active is at most

```math
 ma-\binom m2a^2+\binom m3p_*^3
 \ \le\ H=mp_*-\binom m2p_*^2+\binom m3p_*^3 .
```

Indeed $`(m-1)p_*<1`$. At the outer polynomial argument $`\xi=0`$ only the first slot contributes. At every other argument a nonzero evaluation requires some active slot. Exactly half the final binary functionals detect a nonzero field element. Hence

```math
          |S|/B\le\rho(Q)=\frac{(Q-1)H+p_*}{2Q}.
```

The gap $`\lambda-\rho(Q)`$ increases with $Q$, since $`(1-\tau)m\delta(m-1)/2>(H-p_*)/2`$. At $Q=65536$ it lies strictly between $0.00009549097$ and $0.00009549098$. This proves the stated direct-split guarantee, using the same off-chain allowance. For a given $Q$, the last integer error covered from this estimate alone is $`\lceil B\lambda\rceil-1-\lfloor B\rho(Q)\rfloor`$. The next integer loses this sufficient test. It need not force a decline.

## Recount from the literal rows

The [independent physical check](../experiments/check_both_verified_words_at_one_more_wrong_prism_chain.py) uses the [shortened control](../experiments/verifying_a_public_pair_without_a_supplied_lift.py) of `5ce4818e`. There are 3,144,952 distinct row positions with three different entries per row, each column used three times. The little-endian int32 array has SHA-256 `22655cf1c38edadffc222836f09606c8168b104f800b3b2cec94697ab56e352b`. The program records the word submitted at the literal check and independently sums each raw row modulo two.

A small equality calculation certifies the minima without trusting what the decoder failed to find. In a homogeneous difference, the three taps in a five-column group equal the same binary sum and sum to zero, so all vanish. The row at one layer and its two mixed successors equate lanes zero and one with their respective successors. Their local parity equates lane two also. Collapse each lane and replace the taps by a common zero vertex. In this specific file the remaining 214,627 prefix rows give only unary zeros and binary equalities. The two connected components have sizes 91,937 including the zero vertex and 50,402 including the marked column. A checked nonzero kernel word $Z$ realizes the second component. Thus each target has only two possible patterns on the two primary cores and all chains. Extra pairs and padding cost nonnegative amounts and can be zero here.

* The two one-point spikes in the original sixteen-site control are outside its shortened product code. They exercise the verifier at marks zero and one, giving verified costs $(55296,62640)$ and $(55296,62642)$. They are not used for the prediction theorem.
* For the heavy target the two patterns cost 786,240 and 786,242, both above $2t=786238$. At $s=0$ the first call returns `(0, verified, 1)` and the second `(0, decline, 3)`. Testing the output bits alone would accept a nonexistent pair.
* Add errors outside both a spike and the support of $Z$. With 1,290 false positives on sign one, both calls verify at 385,536 and 392,882. One additional false positive raises the costs to 385,792 and 393,138, exceeding $t=393119$ on the right. Its other pattern costs 1,132,976. The actual statuses become verified and decline. Both signs and replacement of 216 extras by 216 misses give the same respective right costs for each sign.
* For the corrected split use the symmetric rank-one table `SmallTable.words[3,3]`. Its support size is 1,056. Its alternative normalized pattern costs 786,240 and changes the mark. Choose 400 false positives outside both supports, or delete 400 active bits. Before correction the right minimum is 408,642 in both cases. With only the noisy dense word, the public shift and the printed verifier data, the preliminary pass restores the intended support. Both final statuses are `verified` at the first cut, with marks zero and one. For the heavy control, giving its exact normalized table as a prediction still yields no pair.

Run `python3 -B experiments/check_both_verified_words_at_one_more_wrong_prism_chain.py` at `d8d6f31e` and `python3 -B experiments/correcting_the_dense_support_before_both_public_field_verifications.py` at `e27134df` with NumPy. The former also checks both integer endpoints at three field sizes, 1,536 four-element form cases, 7,500 form tests at order 65,536 and a deliberately dependent triple. These are finite replays. The order-twenty conclusion uses the proved cost and list estimates.
