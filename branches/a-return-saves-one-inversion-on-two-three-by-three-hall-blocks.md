# A return saves one inversion on two three-by-three Hall blocks

**Two free three-by-three blocks need eleven positive runs. Each block alone needs six.** For $`t\ge0`$ independent singleton permissions after this pair, the exact worst chain cost is $11+t$. The minimum number of shared NOT gates is therefore $`\lceil\log_2(11+t)\rceil`$. Forbidding returns to an abandoned block instead gives $12+t$ and $`\lceil\log_2(12+t)\rceil`$. At $t=5$ these are four and five NOT gates. The saving recurs at every $t=2^j-11$ for $`j\ge4`$.

This contradicts additivity of the individual costs even for fully free, equal, complete blocks. The [two free four-by-four blocks](eighteen-hall-runs-when-either-block-can-be-revisited.md) require nine plus nine. The [rooted result](every-independent-permission-after-two-rooted-hall-blocks.md) works through arbitrarily many independent permissions. Its grid argument would need a new hypothesis to include the pair of squares below.

## Input and comparison

Both shores of side $n=6+t$ induce cliques. In order along the cross diagonal there are two independent three-by-three permission matrices and $t$ single cells. Every cross permission below that diagonal is present and every one above it is absent. The input consists of all $18+t$ independent positive bits. On any graph with an $(n+1)$-clique, output the membership bits of one such set. The lower bound permits arbitrary outputs elsewhere. The upper gives zero there.

Measure runs of consecutive identical positive answers along chains deleting permissions. A legal report has a well-defined block tag. Its first selected row block equals its last selected column block. A smaller first row index would use a forbidden cell, and a larger one would leave at most $n$ names. The tagged block contributes at least one more than its side size. Trim any surplus by a fixed local order, keeping the tag. This cannot increase runs. Conversely, add all earlier columns and all later rows to any such local answer. These operations are the [ordered-block extraction](hall-witness-switches-on-ordered-triangular-block-hosts.md).

If a tag may never return, use the [priority argument](expensive-single-permission-deletions-in-the-ordered-hall-clique-relation.md#when-the-selector-may-never-return-to-a-previous-block). At the full input regard the selected tag as first. Wherever its block still allows a report the tag must stay first, since otherwise erasing all other blocks forces a return. Hold the other blocks full and take a worst local chain, then empty that block and repeat. Different tags cost different runs. This proves the additive lower for this convention, including when the local names depend on all outside bits. The reverse bound uses priority in any fixed order.

## A lower bound allowing returns

For a local mask $x$ let $p(x)$ be zero for an empty menu and otherwise the minimum over local answers of one plus the greatest price after deleting a required edge. For any fixed selector, $L$ at an input denotes its maximum number of runs starting there. Its value cannot rise on deletion, and a change of report forces a strict drop. Thus $L$ dominates the sum of local prices. Whatever the answer, delete an edge of it dropping its local price by at most one. Continue until all menus are empty.

The [checker](../experiments/check_eleven_hall_runs_on_two_free_three_by_three_blocks.py) verifies all local facts on the 512 masks. A full three-by-three block has price five. Each one-cell puncture has price four, and two punctures in the same row or column have an intersection still of price four. For a puncture the unique four-set common to all price-four restrictions avoids both endpoints of its hole. Call this its favorite. Different holes give different favorites.

Against any fixed companion of total price $K$, two such aligned punctures cannot both have level $4+K$. Otherwise the common intersection forces the same answer. Every price-four restriction of each also preserves it, so their distinct favorites exclude a local choice. For a common companion choice, delete an edge dropping its price by at most one. Both levels fall, so both punctures again meet the price floor and the new companion price is $K-1$. At zero this is impossible. This is the [simultaneous companion argument](a-fixed-row-before-the-hall-switch.md).

A full block therefore costs at least $6+K$. If it met the floor $5+K$, a companion choice could be handled by the same descent. A local choice uses two aligned cells, since its required rectangle has positive dimensions summing to four. Deleting either cell would put both punctures at the forbidden floor. With no companion this gives six. With one other full block and $t$ singleton cells it gives $11+t$.

## The selector on all inputs

Number the nine bits of each matrix from zero in row-major order. Number the row vertices zero to two and the column vertices three to five. The four-set 27 requires the square of bit positions 0, 1, 3 and 4. Choose it on A if possible. Otherwise choose it on B if possible. Once both squares have a hole use the following residual table. These stages are irreversible on a descending chain even though the block tag can return.

The residual on one axis has 480 masks. Replace each by the union of the required cells of all legal four-sets. This gives 122 masks, in increasing integer order. Every legal four-set remains legal and deletions still go down the order by inclusion. A signed byte per ordered pair selects a four-set in A if positive, in B by absolute value if negative, and neither if zero. The checker includes the 14,884 bytes compressed with zlib. Their uncompressed SHA-256 is `d463225caf11382545ec9cc261babb7cca12884bb6b1284016ca872a01792830`. The table was found by a SAT search on the reduced ordered pairs with levels from $p(x)+p(y)$ through $p(x)+p(y)+1$ and equality of the reports on equal-level comparable pairs. Only the table is needed to verify the theorem.

Here is the part that breaks a proposed extension of the [three-peak induction](every-independent-permission-after-two-rooted-hall-blocks.md). Order the four punctures cyclically by positions 0, 1, 4, 3. On their product all sixteen levels are nine. These are the local A answers in decimal.

| A hole against B hole | 0 | 1 | 4 | 3 |
| --- | ---: | ---: | ---: | ---: |
| 0 | 54 | 54 | 54 | 54 |
| 1 | 54 | 45 | 54 | 45 |
| 4 | 45 | 45 | 45 | 45 |
| 3 | 54 | 45 | 54 | 45 |

A meet replaces a puncture by the intersection of two cyclic neighbors. On a horizontal meet the level is nine in the two constant rows and eight in the two alternating rows. On a vertical meet it is nine when the incident entries agree, eight otherwise. Double meets all have level eight. The graph joining corners through level-nine meets has **two** components. Their reports are 54 and 45. The cheap rows and double meets use 46 and 53. Thus a common report on all high meets cannot be inferred here. The rest of the table proves this pattern extends all the way to the empty input.

The checker reconstructs the named seven-sets and evaluates them on the actual six-by-six host. It recomputes the exact maximum length in increasing mask order from all one-cell deletions. Each positive mask starts at one and takes the maximum of each child's length plus one for a changed report. Negative masks have length zero. Refining any longer deletion into single cells cannot decrease the number of runs. This gives the following exhaustive receipt.

| Check | Count |
| --- | ---: |
| Input pairs | 262,144 |
| Negative inputs returning zero | 61,009 |
| Single deletions | 2,359,296 |
| Deletions staying positive | 1,683,504 |
| Such deletions changing the answer | 531,284 |
| Maximum after both squares have holes | 9 |
| Maximum with either block alone | 6 |
| Maximum on all inputs | 11 |

One attaining chain starts with hexadecimal masks 3ffff, 2ffef, 2dfef, using the low nine bits for A. Its first three seven-sets are fb, 7d8, 17d in hexadecimal, with tags A, B, A. Zero remains available as the output only when both menus are empty. Using the pair first and then the first enabled singleton supplies the $11+t$ upper bound.

## Why this changes the gate budget

With $q$ shared NOT gates on a chain, each new NOT can at most double the number of intervals with constant inverter outputs. In each existing interval its input is monotone, so it changes at most once. Every ordinary positive wire is monotone within each final interval. The output has constant weight on positive inputs, hence is constant there on each interval.

Conversely the table costs only a fixed number of gates independent of $t$. A positive threshold for each level is the disjunction of its minimal masks. Record each such mask's answer alongside its conjunction. At the exact level every enabled minimal mask has the same answer by comparability. Merge these unary levels and the singletons by positive sorting. The shared inversion decoder needs $`\lceil\log_2(11+t)\rceil`$ inversions since zero can be merged with one on the positive domain, and the ordinary first threshold gates the output off elsewhere. Reversing the sort obtains the complementary level bits for free. For the priority comparator, use the two individual six-run tables with exactly the same decoder. The construction is polynomial in the stated input length and applies to this prescribed host. No lower bound on unrestricted computation follows.

## Signed outputs at the change of budget

The [second checker](../experiments/check_a_return_saving_one_inversion_on_twenty_three_permissions.py) emits both circuits using the same decoder. For each it interprets the actual binary gates in batches and compares all 22 output bits and their 22 opposite bits on **all 8,388,608 inputs**, including zero on both fields when there is no positive witness. The low nine bits encode A and the next nine B. The last five are the separate singleton permissions. The counts include the two constant entries.

| Selector | Unsigned entries | With opposite names | Shared NOTs | Attained runs |
| --- | ---: | ---: | ---: | ---: |
| First live block | 2,210 | 3,310 | 5 | 17 |
| Returning pair first | 57,333 | 58,433 | 4 | 16 |

The inversion saving costs more ordinary gates in these two constructions. The lower bound concerns only inversions. On the positive domain the output has weight twelve, so sorting the chosen names and reversing the comparator tape gives the opposite bits without further inversions.

The returning selector changes tag from B to A when hexadecimal input 7effef becomes 7edfef. The two twelve-sets ffd8 and 2ffd each produce a 2,784,348-bit word satisfying all 7,146,576 original numbered clauses on its own input. The earlier word fails exactly clause 7,145,144 on the later input, which deletes the zero-based cross cell $(4,15)$. The physical test adds two isolates to the two eleven-vertex shores. Filling and reading the original clauses is separate from pricing the 44 membership outputs.
