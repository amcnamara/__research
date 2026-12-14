# Two independent taps for the pinned prism sampler

The [copied-total test](two-unpinned-syndrome-rows-and-a-public-pad-shift.md) at `7c216c3e` leaves two original rows unpinned. They must agree on every first address. Its two possible uniform laws have total variation $1/2$, so a fixed coin meets the inclusive $1/4$ error goal when invalid outputs are allowed.

Here two original unpinned rows can give a gap of **$`3/4`$**. The first address is zero on NO and uniform on all four settings on YES. The public example is always zero, with a nonzero displacement given by one pad column. Every matrix is square with exactly three ones in each row and column. The delay is one eighth of its final size. One marked coordinate takes value one on some kernel word, and all such kernel words weigh more than twice the delay.

The TV threshold on these **two possible laws** is $3/8$. In particular the inclusive quarter now suffices for SAT decision without a validity guarantee. A single unpinned row with a displayed address can never give this last implication by separation of distributions alone. Its possibilities are the point mass at that address and the fair law, both within a quarter of the same biased coin.

## One control for both total checks

Use the [regular SAT construction](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#deciding-whether-there-is-a-pair) at `79b02328` with a fresh designated input forced to **zero** in the real mode. Equivalently choose the marker for the value absent in the real mode, exchanging the two label names if needed. In each core the normalization functional reads the total. The marker reads the marked label's diagonal. The impossible pigeon mode supplies normalized tensors of *both* marked values. Their difference is homogeneous and marked.

Grant the [order-20 estimates](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#every-active-contraction-pays-again). Write $B$ for the dense length and $`\eta=649/2^{20}`$. A real selection has weight at most $`\eta B`$. An active absent label costs at least $21B/64$. This applies to a marked direction with total zero and to every normalized word on NO. The omitted positions in the regular printer are zero on both fibers.

Use the [regular ternary printer](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md#recovering-the-entire-one-eighth-delay). Make the terminal equation of the normalization check unary before inserting any taps. If the last parity has two or three inputs, compute it into a fresh helper by one or two binary XOR gates and require that helper in a new unary row. Every new decoded bit occurs in its defining equation and the next equation. Each gate adds one coordinate and one extra row relative to the old terminal equation with the unary requirement included. Choose the helper count before computing the copy lengths. Fill all spare incidences as in the printer. The two unary rows now have two empty positions each.

A five-coordinate group normally supplies three zeros. In one group per block use these four equations instead, with $q$ the first *syndrome* entry of the group.

```math
 a+u+v=q,\qquad b+u+v=c+u+v=a+b+c=0.
```

Over the binary field the equations are equivalent to $a=0$, $b=c=q$ and $u+v=q$. Permute only the external sockets of the taps, sending $b,c$ to one empty position in each of the two copied unary rows. All other taps there and elsewhere are zero. One unpinned row therefore sets **both** totals. Its least additional cost in the group is three when $q=1$, realized by setting $b,c,u$ to one. All five positions are already in the budget.

## Doubling with a single protected coordinate

Write $D$ for the combined width of the two cores and all tap groups per block, recalculated after splitting the last row. Use $k=B^2$ layers. Each block has $N=kB+8D$ coordinates and delay $t=kB/8+D$. The additional constant number of helper bits leaves $D=O(B^2)$. Even charging all of $D$, an activated real selection with a pad singleton costs at most $`\eta kB+D+1\lt t`$ for all sufficiently large sizes. Pad the source for the finitely many smaller sizes. Every marked homogeneous word, and on NO every activated word, costs at least $`21kB/64>2t`$ in the repeated triples alone.

Take two such blocks of the same input. The new delay is $T=2t$. An untouched direct sum would let a marked word occur on one side alone. In each block the interior marker has a defining check and two spare incidences. They give two ties to the marker of the twin core. Keep the first tie of each block. In the other two ties exchange the second marker endpoints across blocks. The associated taps are still zero. Degrees remain three. The four markers must agree, and conversely this agreement and the old local constraints suffice. There is a marked kernel word by doubling the same homogeneous marked lift. Every marked kernel word costs more than $2t$ **in each block**, hence more than $2T$. Keep just the first marker as the designated bit.

Pin the first syndrome to zero except at the two tap rows, one per block. The mate differs by the column of the first circulant pad site. This column has three ones outside the free positions. The zero word and this singleton give the displayed pair.

* On NO even one activation exceeds $T$.
* On YES either block can use zero or a normalized real lift. Their markers agree at zero in all four settings. Toggling the pad singleton in the first block gives the mate within budget.

Thus all four distinct addresses occur on YES, regardless of the numbers of lifts. The marker orientation matters. If every true normalized selection instead has marker one, an off-diagonal setting requires either a marked homogeneous block or a normalized block with the absent zero label. Each exceeds $2t$. The diagonal pair of settings still works. This choice returns the previous half-gap.

## Decision and the boundary coin

Read the OR of the two syndrome entries on the first address. At TV error $`\epsilon`$, even allowing arbitrary invalid answers, the event probability is at most $`\epsilon`$ on NO and at least $`3/4-\epsilon`$ on YES. At the inclusive quarter the bounds are $1/4$ and $1/2$. For every fixed $`\epsilon<3/8`$ independent repetitions around threshold $3/8$ suffice. Expected polynomial clocks can be truncated with an arbitrarily small constant loss. Classical bounded-error decision yields RP by amplification on restrictions and checking the final witness. A quantum procedure gives SAT in BQP. Conversely decide the existence of a second address, an NP predicate, and sample the indicated law. A decision error of at most $`4\epsilon/3`$ suffices at any fixed positive error. The [arbitrary-pin sampler](one-batch-for-distinct-paired-syndromes-under-rare-pins.md) also supplies the exact expected-time comparison.

At $3/8$ the midpoint between zero and the uniform four-point law works, using three fair bits. This is sharp for a single file-independent coin on these alternatives. A sampler required to return valid outputs would face a different test.

## Checks

[Literal checker](../experiments/check_two_tied_marks_with_two_released_syndrome_taps.py), signed `d8bae9cc`. Replaying the original reduced fixtures and their joined matrices in a clean archive tests all rows, both marker choices and the three changed pad checks. The old unary in each block is already present. Exact binary elimination permits every formal right hand side, including all eight combinations of two free bits and the displacement. The free-pair columns coincide. These disjoint flips and the one marked direction account for the full kernel dimension. Every selected base word has no pair at 11, so none of those independent flips can reduce its cost. Comparing both marked choices gives the exact minima below. The mate adds one in each case.

| Dense control | Size | Rank | Delay | Marked distance | First minima in order 00, 01, 10, 11 |
|---|---|---|---|---|---|
| Heavy, either orientation | 72,144 | 71,369 | 9,018 | 19,004 | 0, 9,503, 9,503, 19,006 |
| Light, marked value absent | 73,232 | 72,441 | 9,154 | 19,284 | 0, 1,931, 1,931, 3,862 |
| Light, marked value present | 73,232 | 72,441 | 9,154 | 19,284 | 0, 9,643, 9,643, 3,866 |

Before the exchange the single-block marked words weigh 9,502 or 9,642, below twice the corresponding joined delay. Afterward each violates both exchanged checks.

[LinkedSyndromeTaps.lean](../lean/LinkedSyndromeTaps.lean), signed `78c6ff06`. Build `SparsePrismWeights` and `LinkedSyndromeTaps` in order using `LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o Name.olean Name.lean` under Lean 4.19.0. `tap` uses `propext`, `tied` is axiom-free, `support` and `distance` use `propext` and `Quot.sound`, and `threshold` also uses `Classical.choice`. The formal argument assumes the single-block bounds and validity relation. The growing SAT construction and its asymptotic estimates are separate from the finite and formal checks.
