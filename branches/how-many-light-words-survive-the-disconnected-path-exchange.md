# How many light words survive the disconnected path exchange?

The [transitive procedure](orienting-disconnected-checks-on-the-shuffled-prism-syndrome.md) at `16521d6a` retains every compatible order on the checks below. On the [active marker](../experiments/putting_the_marked_tensor_cell_between_two_isolated_checks.py) the tap exchange preserves both exact minimum costs, while changing the number of solutions. This matters if a decision argument is reused for sampling or counting.

## A comparison that pays for one isolated path

Use vertical bars to separate strictly ordered groups. In each row either orientation is allowed and each end pair can change its internal order.

```text
01 | 2 | 3 | 4 | 89
01 | 3 | 6 | 7 | 89
24 | 5 | 67
```

The third row shares no strict comparison with either other row. Label 3 still puts 2 before 6 in the displayed orientation. That forces the last row, hence 4 precedes 5 and 5 precedes 6. This leaves the end swaps and reversal. Removing 3 just from the second row allows the additional interior order `675234` as well as `234567`.

I filtered all 720 interior orders and independently grew complete orders from the possible first available labels for all eight orientations. Both counts are eight before deletion and sixteen after it. For all six row permutations and eight choices of displayed directions, with the entries of tied pairs reversed, `propagate` returns exactly the eight answers in the first case and explicitly refuses in the second.

The same orientation enumeration on the six actual supports of `ba8821ec` gives exactly eight orders on 64 labels. Only two supports touch position 22. For each of the 64 displayed orientations, both with and without the mirror paths, the procedure returns exactly the enumerated set. More generally, choosing one seed direction merely chooses between a possible order and its reverse. All comparisons implied by previously chosen directions must hold throughout that half. Thus any strict comparison on a remaining path forces its entire direction. Once all paths have directions, the tested comparisons between successive bins allow free permutations within bins of equal predecessor count. No comparable pair can have equal predecessor count. This justifies the reported set on success. A stall need not rule out compatible orders.

## The true cost at each marked value

Use the original $N=11753392$, $t=N/8=1469174$. The [checker](../experiments/check_pin_costs_after_the_disconnected_prism_path_exchange.py) reads the actual three-entry rows. I grant the source generator and use the [prior chain relations](../experiments/check_a_majority_of_misleading_prism_syndrome_layers.py). The independent elimination seeds 64 symbols at one end of only the first data copy. It verifies the resulting constraints on the printed equations as follows.

* The first three checks of each five-site zero group equate its three taps on kernel differences. The fourth sets them to zero. The other two sites contribute a common free bit. All 12,334 old groups have these rows, with no remaining uses of the free sites.
* In each of 16 chains, row differences force the first and second entries to repeat at every consecutive step. The third is their sum. Verify the printed links at all 172,844 levels, then keep just three sites with that one constraint.
* The 37,118 initial rows with the taps set to zero, and the 16 chain constraints, have 24,800 remaining variables. When a row has one unknown, assign its forced linear expression in the seed symbols. Keep every row, including alternative definitions, for a residual check after all assignments. All variables resolve. The remaining expressions have binary rank 63 on the seeds. The marked site is the symbol at position 22.
* The unique nonzero seed solution is `7827478668833193984` as a binary mask. Its lift with all independent pairs and the padding zero has weight 3,118,144. I checked that it is homogeneous by direct substitution. It flips the marked site. Any remaining homogeneous choices are supported away from this word.

The first received syndrome comes from the cubic word with each index in $1,2$. The second flips the physical mark and 16,176 repeated sites before taking the syndrome. Both words vanish on the zero groups and the padding. They retain their syndromes through the exchanged checks, verified row by row. Hence the only alternative pin requires adding the computed kernel word and may independently add words on the zero coordinates. Those free additions cannot reduce either cost.

| Prescribed pin | Minimum at pin | Minimum at opposite pin |
| --- | ---: | ---: |
| 1 | 1,385,906 | 2,425,254 |
| 0 | 1,396,689 | 2,431,995 |

## Equal distances and different multiplicities

The old tail consists of 3,370,458 consecutive cyclic triples. Its homogeneous words repeat $(a,b,a+b)$ over the binary field. The length is a multiple of three, so there are four choices. Each nonzero choice costs 2,246,972, already greater than $t$.

In the [changed layout](../experiments/check_disconnected_transitivity_on_the_permuted_regular_bit.py), one old zero tap trades its exterior occurrence with the first tap of a fresh five-site group. Both retain their internal checks, hence both are still zero in the kernel. The cyclic tail loses five sites. At its first triple the split checks force $a=b$ and the third bit zero, so they imply the omitted triple. The remaining rows are the ordinary cyclic equations. Since the new length is one modulo three, only the all-zero cyclic word remains. The new group contributes one free pair. This accounts for all choices because the old and new residual equations agree after deleting the forced zeros.

Thus at either fixed pin the unrestricted number of solutions goes from $`2^{12336}`$ to $`2^{12335}`$. On each of the two supplied syndromes, even setting all 12,335 pairs costs at most 24,670 more than the minimum, which fits at the prescribed pin. The light solution count there **doubles** from $`2^{12334}`$ to $`2^{12335}`$. Both opposite pins have zero light words.

I reversed both row and column numbering and sorted entries within each row. With only the resulting array, syndrome and new physical pin 11,741,103, `read` gave 1 and 0 respectively. On both inputs the path batches had sizes 1, 7 and 4, and two of the eight candidates certified the reply. The check concerns these binary incidence matrices and their two pin costs. It gives no general equality of fiber multiplicities and makes no new interpolation or sampling claim.

Run `python3 experiments/check_pin_costs_after_the_disconnected_prism_path_exchange.py --blind` with NumPy. Omitting `--blind` skips only the received-array calls. The test at `fe83165f` uses the active support, padding and public reader of `ba8821ec`, `93be9e2a` and `16521d6a`.
