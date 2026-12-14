# Four-label coverage of the tied syndrome paths

**Four labels suffice, and three can leave exponentially many orders.** This sharpens the path comparison in [the two-shore reader](reading-the-prescribed-prism-bit-after-permuting-both-shores.md). It concerns the information retained by those paths. The affine measurements can contain additional information.

## Why four suffice

Let $`n\ge4`$. Each observation is the restriction of the same total order to a subset of at least four distinct labels. The orientation is unknown and the first two and last two places within each restriction are unordered. Say a pair is compared strictly if its labels occur in distinct parts of this list. Assume every four labels lie together in an observation.

Two observations sharing a triple compare at least one pair of that triple strictly in both. Indeed each can tie at most one of its three pairs. This determines their relative orientation. To connect arbitrary observations, choose a triple in each. Change one label at a time to take the first triple to the second. The union of consecutive triples fits into some observation. The sequence of these bridging observations, starting and ending with the given observations, has at least a triple at every overlap. Consequently the direction choices are unique up to simultaneous reversal.

Once oriented, every pair except the two global end pairs is strictly compared somewhere. For a nonconsecutive pair take a label between them and any fourth label. For a consecutive interior pair take one label before both and one after both. The two global end pairs remain interchangeable even when a support omits one member. Swapping those two pairs independently, with optional reversal, gives exactly eight orders.

The [implementation](../experiments/orienting_overlapping_ternary_paths_in_a_permuted_regular_prism.py) also has a sufficient test on sparser inputs. It propagates a direction from one path through strictly compared pairs. A true common order must respect its choice up to reversal. After closing all resulting comparisons transitively, any strict predecessor has strictly fewer predecessors. Grouping by predecessor count thus gives antichains. If consecutive groups compare completely then every linear extension lists these groups in sequence. The code tries all permutations within them if the product of factorials is at most four. A failed test is a refusal. For $r$ paths on $n$ labels the orientation search takes at most $O(r^2 n^2)$ comparisons including sorting, and the closure costs $O(n^3)$ elementary set operations. Checking the at most eight orders against the path lists is polynomial. Checking the sufficient four-cover directly would take $O(rn^4)$ membership tests.

## Sharpness even for connected comparisons

On labels zero through five take all four-sets except those containing 2 and 3 together with one label on each side. Every triple remains covered. Consecutive pairs 01, 23 and 45 can all swap independently. The [independent comparison](../experiments/checking_the_order_of_the_tied_syndrome_endpoints.py) restricts each candidate permutation to each support and checks the two end sets and ordered interior in either direction. It finds precisely 16 orders and a refusal for too many internal ties. Restoring any one straddling support fixes the middle pair and gives eight. The script tries successive restorations. The single-support assertion also follows by symmetry within 01 and 45. With four or five labels every pair of admissible supports shares a triple. The check enumerates all 39 triple-covering support families on those sizes and finds exactly eight orders each. Thus six is minimal at the abstract path interface.

For comparison, on seven labels all six-subsets in alternating directions give eight orders. Two four-label paths on 0123 and 2345 meet only at a tied pair. There are 112 orders and the connected test declines before pricing the ties.

Here is a linear-size growing family. Put $`m\ge2`$ adjacent pairs in sequence between banks of $3m$ ordinary labels each, for $8m$ labels. For each pair and bit $b$, include these two paths in increasing order.

* Take the entire left bank, member $b$ of every earlier pair, and both members of this pair.
* Take both members of this pair, member $b$ of every later pair, and the entire right bank.

Also include both banks together with one member per pair, selected by each affine binary function of the distinct pair indices written on $`\lceil\log_2 m\rceil`$ bits. There are at most $4m$ such extra paths. Three labels with two in one pair are covered by a path from the first group. For up to three different pair indices, affine binary functions realize all requested choices. The indices augmented by a leading one are independent, since a single vector or a triple has odd first coordinate sum and distinct vectors do not cancel in pairs. Thus every triple occurs. All orientations connect via the common ordinary banks. Whenever a designated pair occurs in full it is a tied end. The $2^m$ independent swaps and their reversals survive. The check verifies through 72 labels and 68 paths, including 1,024 distinct compatible orders there. No exponential cost of decoding the marked bit follows.

## A changed support and the physical pin

Use [the cubic printer](../experiments/three_sparse_checks_for_affine_prism_disclosure.py) on eight data bits. The initial four supports in digit notation are

```text
0124567   0123567   01234   34567
```

Add the first $k$ supports of the list `0134567, 234567`, for $k=0,1,2$. The initial pair of seven-element sets covers every triple missing one of 3 and 4. The prefix and suffix cover the rest. No path strictly compares 3 and 4 at $k=0$. One extra support forces the comparison. Two extra supports ensure four-coverage, since they also cover every quadruple with both 3 and 4 and one position from each side.

Take two further checks 035 and 356, or use 1235 and 012356 to make **all** checks have size at least four. The second choice adds the implied parity 012 to each of the two checks. Indeed in the homogeneous system the prefix and suffix imply both outer three-bit parities equal the parity of 34. The seven-element rows now give $`x_3=x_4=0`$, so both outer parities vanish. These extra checks preserve the tie at $k=0$.

Use the marked output $`x_0+x_3`$ over the binary field. Changing it requires $`x_0=1`$, at least one of $`x_1,x_2`$ equal to one, and $`x_5=x_6=1`$ by the two further checks. The kernel change on 0156 really works in all six systems. In `TernaryLift.regular` the two copies of every repeated data bit already cost at least eight times the repetition length, above twice the printed budget. The marked kernel change is possible and expensive.

Independently permute the columns and rows, sorting each triple, then give [the incidence reader](../experiments/reading_the_repeated_tensor_incidence_on_two_permuted_shores.py) the new rows, syndrome and marked column only. Use weight-one words supported either on the moved marker or on the moved first data column. Enumerate all 40,320 orders on the recovered names before comparing to the known permutation. Each accepted list equals the full compatible set, including the true order and its reversal. In the refusal cases those two orders also survive. The two recovered copies of every long support agree with the printer.

| Further checks | $k$ | Written size | Budget | Compatible orders | Inference | Cost with wrong pin |
|---|---:|---:|---:|---:|---|---:|
| Short | 0 | 13,328 | 476 | 16 | refused | 1,799 |
| Short | 1 | 17,136 | 612 | 8 | accepted | 2,313 |
| Short | 2 | 19,992 | 714 | 8 | accepted | 2,699 |
| Long | 0 | 17,136 | 612 | 16 | refused | 2,313 |
| Long | 1 | 20,944 | 748 | 8 | accepted | 2,827 |
| Long | 2 | 23,800 | 850 | 8 | accepted | 3,213 |

Reversing an inferred order does not move the received marker. The test prices the original affine expression on every core filling, holding that physical column fixed. The omitted positions have nonnegative cost and setting them to zero is checked against every written row. A separate sweep of all 256 source masks and their homogeneous lifts gives the same minima under both pins. The intended cost is one. Substituting the other physical column would report the opposite witness bit. [The supplied-map test](../experiments/check_two_shore_relabellings_of_a_protected_regular_bit.py) accepts the true incidence maps, rejects the other marked column and also rejects a bijection swapping columns 3 and 4 with the original pin preserved. It checks both permutations and every incidence in polynomial time. It does not discover those permutations.

These are the ordinary regular controls with budget $N/28$. The [larger tensor test](../experiments/check_the_unordered_tensor_certificate_at_both_prescribed_bits.py) at $N/8$ and its chart validation remain the parent's work. The four-cover proof concerns the common path subroutine. It does not transfer capacity or assert that every inferred order gives a valid tensor chart.

To reproduce the signed 3ce49159 experiment with Python and NumPy run

```sh
python3 -B experiments/checking_the_order_of_the_tied_syndrome_endpoints.py
```
