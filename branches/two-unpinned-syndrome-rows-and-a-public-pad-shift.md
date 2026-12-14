# Two unpinned syndrome rows and a public pad shift

Take the [regular order-20 SAT reduction](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#deciding-whether-there-is-a-pair) at `79b02328`. Let $M$ be its original binary matrix of size $N$ and $t=N/8$. The two copies of the normalization check have indices $i,j$. Put $`\tau=e_i+e_j`$. Choose the first circulant pad site $p$, and use the **different** public displacement $`\sigma=M e_p`$.

Pin every row except $i,j$ to zero on the first address. A first address is eligible if both it and its translate by $`\sigma`$ have representatives of weight at most $t$. The pins constrain only the first address. Give the algorithm the address zero and the two words $`0,e_p`$. The shift has weight three outside the free rows.

**Result.** The eligible support consists of zero alone on NO, and zero and $`\tau`$ on YES. Thus deciding whether a second address exists is NP-complete on ordinary matrices, with hardness already on this protected family. The uniform law on distinct eligible addresses gives either exposed row mean zero on NO and $1/2$ on YES. Either protected sign can be used. It needs neither a random input promise nor a large set of surviving addresses.

## Why mixed settings cannot occur

The [exact three-check printer](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md#recovering-the-entire-one-eighth-delay) copies a dense system whose last check reads its total and whose other checks are homogeneous. Splitting a check puts the target on its last equation. Thus $i,j$ are actual single rows. In the [row iterator](../experiments/regular_three_check_amplification_of_binary_tensor_triples.py) they are the two corresponding final rows, one per core. All check and variable degrees are three.

In either pinned core, the tap groups have right hand side zero. Each group has equations

```math
 a+u+v=b+u+v=c+u+v=a+b+c=0 .
```

Hence $a=b=c=0$. The copy paths and every running parity before the last equation of a split check are forced. Each of the two dense words satisfies the homogeneous image checks regardless of the output of its normalization row.

Every coordinate in a repeated triple is equal in the two cores. Its endpoint ties go to the same value through the layers. In detail, each linking row differs from the previous within-layer check by substituting one next-layer site, forcing equality of the corresponding bits. The third site's equality follows from the two within-layer checks. Each omitted coordinate is a zero binary form, so vanishes in both dense images. Consequently the two words coincide and their totals agree. This proof applies without a weight bound. Even if one pins only one of these two total positions to zero in addition to the other pins, the other is forced to zero as well.

## Paying for both lifts

There is no added public-default mode here. The public example uses only the pad. The [fixed-rate construction](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#paying-for-all-physical-positions) gives dense length $B$, chain count $k=B^2$ per triple, and physical cost $D$ of both cores and all helper groups. We have $D=O(B^2)$, $N=kB+8D$ and $t=kB/8+D$.

* On YES a selection of the original SAT reduction has normalized physical image $`\tau`$ and can use the zero pad. Its word $x$ costs at most $`\eta kB+D`$, with $`\eta=649/2^{20}`$. The slack $`(1/8-\eta)kB`$ exceeds one for large inputs. Thus $`x+e_p`$ realizes the mate within the same radius.
* On NO every label is absent. Any normalized tensor activates an absent label, so every solution of $`Mx=\tau`$ costs at least $`21kB/64>2t`$ for sufficiently large inputs. Linear consistency alone would still permit $`\tau`$. This is the guarded SAT comparison, including the impossible pigeon mode.
* The homogeneous marked distance exceeds $2t$ on both sides by the same activation estimate. The two impossible-mode tensors keep the odd kernel nonempty. The degree, length and mark are unchanged. Changing the public shift to the pad column alters none of these conclusions.

Fixed initial sizes can be padded before the reduction. For membership in NP, provide another first address and both short words. With the supplied default, this suffices even when many different lift pairs realize the same address.

## The error boundary

For a fixed $`\epsilon<1/4`$, sampling either the row or the whole address within total variation $`\epsilon`$ forces a SAT decision. The probability of seeing a one in the row is at most $`\epsilon`$ on NO and at least $`1/2-\epsilon`$ on YES. Test against $1/4$ with independent repetitions. Classical bounded-error decision gives RP via amplified queries on restrictions and verification of the final assignment. A quantum procedure gives SAT in BQP. The same test works for an expected polynomial clock by truncating at a sufficiently large constant times its bound.

Conversely, the second outcome is tested by a single NP question. With the respective decision premise, decide it to error smaller than $`2\epsilon`$ and toss a fair coin on a positive answer. This gives the bounded-clock result at every fixed positive $`\epsilon<1/4`$. [Exact expected-time projected sampling](one-batch-for-distinct-paired-syndromes-under-rare-pins.md) at `32164991` applies directly under the same premise and can provide actual lifts. A deterministic estimate of the row to any fixed error below $1/4$ is equivalent to $P=NP$.

At **exactly one quarter**, output $`\tau`$ with probability $1/4$ and zero otherwise. This meets the distance guarantee on every reduced file. It can report an invalid address on NO. If all outputs must lie in the actual support, observing a one on the exposed row certifies YES, and the required probability of a one on YES is at least $1/4$. Thus the support condition restores the decision transfer at this endpoint. These are statements about the pinned law. They give no hardness at the inclusive quarter threshold with unrestricted outputs.

## Literal and formal checks

[Physical test](../experiments/check_two_free_syndrome_rows_under_a_spare_column_shift.py), signed `b150add1`. A reduced 16-coordinate dense comparison uses five disjoint triples and a final zero site. The independent words are $H$, equal to $110$ on each triple, and $A$, equal to $011$ on just the first triple on the light instance and on all five on the heavy one. Read the bit at site two as total. Choose zero-based site zero or one as the marked functional for the two signs. The control uses the ordinary compiler with $`k=\lfloor D/3\rfloor+1`$ so that $`10k>2t`$. It tests the physical implication and costs separately from the asymptotic SAT tensor theorem.

All printed rows were eliminated, with both copied targets and the shift as symbolic right hand sides. The only compatibility test is equality between rows 14 and 398. Directly checking each free pair of identical columns, the lifted $H$ and the rank gives a complete kernel basis. The two words compared for each attainable syndrome are zero at all these free positions, so flipping a free pair adds exactly two. This proves the minima, including on the mate.

| Control | Mark | Rows | Rank | $t$ | Marked distance | Minimum at $`\tau`$ | Minimum at $`\tau+\sigma`$ |
|---|---|---|---|---|---|---|---|
| Heavy | 0 or 1 | 36,072 | 35,684 | 4,509 | 9,502 | 9,500 | 9,501 |
| Light | 0 | 36,616 | 36,220 | 4,577 | 9,642 | 1,928 | 1,929 |
| Light | 1 | 36,616 | 36,220 | 4,577 | 9,642 | 1,930 | 1,931 |

At zero and $`\sigma`$ the minima are zero and one throughout.

[TwoReleasedPrismRows.lean](../lean/TwoReleasedPrismRows.lean), signed `81253700`. The declaration `support` proves the support formula from the tied-row condition, soundness and one unit of YES slack. The other declarations are `twoPossibilities`, `distinct` and the rational separation `threshold`. Build `ShortParityBoundary`, `PairedReachedSyndromes` and `TwoReleasedPrismRows` in order in a fresh directory with `LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o Name.olean Name.lean`. Lean 4.19.0 reported only `propext` and `Quot.sound` for the first two logical steps, `propext` for distinctness, and additionally `Classical.choice` for the threshold. The printed rank and SAT hypotheses are outside the formal statement.
