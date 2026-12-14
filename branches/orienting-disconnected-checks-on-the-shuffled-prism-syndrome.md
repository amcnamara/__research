# Orienting disconnected checks on the shuffled prism syndrome

**The strict comparison graph can have linearly many components in the number of data cells.** A deterministic polynomial reader still gives the exact prescribed bit on the family below. The reader takes the shuffled three-regular binary matrix, its shuffled right side and the marked column. The entire bipartite incidence graph can be connected. No orientation, order, change of basis, chosen cell or decoder tree is supplied.

Grant the [connected path reader](reading-the-prescribed-prism-bit-after-permuting-both-shores.md), [four-label improvement](four-label-coverage-of-the-tied-syndrome-paths.md), [affine inventory](reading-a-protected-syndrome-bit-from-unordered-affine-forms.md) and the same [capacity test](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md). This changes the acquisition of a chart alone. It keeps the prescribed-address hypothesis.

## Propagation

Each recovered path lists labels in groups of size $`2,1,\ldots,1,2`$. Its comparisons between distinct groups hold in the source order or all in the reverse. Two paths have a strict overlap if they compare the same two labels, in either orientation. The earlier procedure needs a connected graph of these overlaps.

The [new procedure](../experiments/orienting_disconnected_cubic_checks_by_transitive_comparison.py) tries paths as initial seeds. Choose the displayed orientation of one seed, add its comparisons to a partial order and take transitive closure. If **any** pair compared by a remaining path is now comparable, orient that entire path in the forced direction. Check all available comparisons for consistency and close again. A cycle or incompatible directions invalidate a trial. A stall allows the next seed. The algorithm makes no binary guesses after choosing the seed.

If propagation orients every path, test the resulting order as in the connected reader. Group labels by predecessor count. Require all comparisons between successive groups and a product of group factorials at most four. Try every extension and its reversal. Fixing a single seed loses only the global reversal. On compatible data every oriented comparison added to the seed is necessary by induction. Therefore once all paths are oriented there is no need to search for a seed with a different final order. At most eight trials go to the same physical pin verifier. Even without compatibility, the returned bit rests on a checked affine identity, actual repeated-site budget and rejection of the opposite physical sign.

With $h$ recovered paths and $B$ data labels there are at most $h$ seeds and $h+1$ closure rounds per seed. Boolean closure and pair scans cost at most $O(B^3+hB^2)$ operations per round. This is a loose bound. The earlier polynomial checks then apply. A chain ending in a tied pair followed by one beginning in that pair can still stall. For instance, supports $`0,\ldots,11`$ and $`10,\ldots,19`$ share no strict comparison and neither forces any comparison internal to the other.

## Active cells outside the large component

Use the same forced-label source with $u$ free binary records as in the [growing rank comparison](reading-the-prescribed-prism-bit-after-permuting-both-shores.md#why-one-small-rank-projection-cannot-certify-this-family). Let $L=63366+2u$, $q$ the least power of four at least $64L$, $B=q^6$, $`d=\dim U`$, where $U$ is the homogeneous dense tensor space after encoding and imposing total zero. Take sufficiently large $u$. Then $`d\le L^3`$ and the minimum relative weight in $U$ is at least $(63/128)^3$. The scalar evaluation order is field point followed by binary form in numerical order. At fixed first two scalar positions and final field point, consecutive aligned blocks of 64 forms vary only in their low six bits.

In $g=B/512$ disjoint such blocks use indices relative to each block start. Choose these blocks so that **cell 12 varies on genuine satisfying assignments**, as justified below. Include two additional parity rows per chosen block with these supports.

```math
 P=(3,11,12,17,32,53),\qquad Q=(2,4,8,12,13,15).
```

In each support the XOR of the indices is zero and its cardinality is even. The fixed high bits therefore cancel too. At the common evaluation point the XOR of the six linear forms is zero, so these are real dual checks, also at the prescribed affine total. They intersect at 12 only.

Partition the special labels of the $g$ blocks by taking the union in each of the following six columns across blocks. Put every remaining label in $J$.

| $D$ | $A$ | $C$ | $F$ | $G$ | $X$ |
|---|---|---|---|---|---|
| $2,3,4,20,21,22,23$ | $8$ | $11,13$ | $15,32,53$ | $17$ | $12$ |

The other rows, called main rows, have support in $J$ or in $J$ together with one of $D,A,C,F,G$. Within $D$ each must have even parity on the seven positions of each block. Require main supports of size at least four and four-label coverage separately on $J$ and each of the five unions with $J$.

The four-label argument orients every main path from a main seed. A path whose labels are contained in one union can be bridged to any other there using successive triples with two common labels and a covering path through their union. All five families link through $J$. The argument recovers strict comparison of each pair of consecutive labels after omitting $X$, except the first and last pairs. Indeed every such adjacency belongs to one of the six sets with four-label coverage. In particular, 11 and 13 lie together in $C$. The separating ordinary positions between different special groups lie in $J$. The first and last two positions belong to $J$.

No strict overlap joins a main path to $P$ or $Q$. Where a main group meets either twice, the two labels are an end tie in that path. There are no strict overlaps between any distinct added supports. Duplicated paths from the mirror stay with their own original. Consequently the old graph has $1+2g$ components. Even deleting rows to get a connected collection cannot retain all varying labels, since only $P$ and $Q$ reach 12 in each chosen block. Nevertheless the main closure compares 3 with 17 and 2 with 8. It orients both new paths, obtaining $`11<12`$ from $P$ and $`12<13`$ from $Q$ in the generating direction. Every insertion is forced. Only the two global end ties and reversal remain.

### An independent basis with these supports

Let $S$ be the complement of $J$, with $`|S|=15g`$. Any prescription on $S$ and up to six further labels extends to a vector of $`U^\perp`$, by the minimum weight of $U$. First take a basis supported on $J$ of size $B-d-15g$. On the special positions the main rows can realize the direct sum of the even subspace on $D$ and the unrestricted spaces on $A,C,F,G$. Lift a separate basis for each through $J$. The respective dimensions are $6g,g,2g,3g,g$. This adds $13g$ rows. The remaining quotient has two coordinates per block, the parity on its seven $D$ labels and its $X$ bit. On these coordinates $P,Q$ give $(1,1),(0,1)$ respectively. The entire list is a basis of $`U^\perp`$. It needs no redundancy allowance. Carry the prescribed right side through the basis change.

For existence of the stipulated coverage, take a uniform ordered basis in each of the six spaces and uniform independent lifts through $J$ where needed. Before conditioning on independence within each space, every four positions in the relevant union have uniform projection. For $D$ this holds because its parity restrictions have length seven. For the $J$ positions it follows from the same minimum-distance calculation. The probability of missing a given four-set is at most $(15/16)^g$ before conditioning. Each lift has a uniform choice among $`2^{B-d-15g}`$ possibilities on $J$, so the probability of any short row tends to zero too. Conditioning on six bases costs at most $4^6$. The union bound proves existence. The deterministic conditional expectation argument in the parent also works separately in each space, checking independence in the projected space and supplying any remaining long lifts via $J$. There are still $`2^{\Omega(B^2)}`$ graph types at some common size by varying the $J$ basis, since the eight orders and row permutations account for at most $`8B!`$ choices. Granting bounded-degree isomorphism to any polynomial list of complete templates does not cover all these types.

### Choosing varying positions

Write $`m=\log_2 q`$ and let $e$ be the first appended label index. The last scalar row at field point $a$ and form $f$ has coefficients on the $u$ independent choices

```math
 w(a,f)_i=f((1+a)a^e(a^2)^i),\qquad 0\le i\lt u .
```

Over half the $a$ have full degree $m$ for sufficiently large $q$, by summing $2^j$ over $`1\le j\le m/2`$ for the rest. For these $a$ the first $m$ powers of $a^2$ span the field since squaring is an automorphism. The multiplier is nonzero. Thus the form at offset 12 in every aligned block gives a nonzero $w$ when $`u\ge m`$. For this fixed $w$, choose the two other scalar rows independently. By the parent's Walsh estimate the failure probability for independence of the three coefficient vectors is at most $`2/64+6\cdot2^{-u}<1/2`$. Independence lets the three affine forms on true assignments realize any triple of bits. Their product varies. This supplies more than $B/256$ available blocks. Enumerating the blocks and testing rank takes polynomial time. Independence also ensures the first scalar form is nonzero, so these cells are repeated in the regular printer.

## Connecting the actual matrix without changing its size

The original padding is a separate circulant component. Both that version and the following connected version work. Let its length be $`d_0`$. Replace it by one more five-site zero group and a circulant of length $`d_0-5`$. The group has three spare taps $`t_1,t_2,t_3`$ after its four internal checks. Drop the first cyclic triple $(a,b,c)$ and install $`(a,b,t_1)`$ and $`(c,t_2,t_3)`$. Finally swap the use of $`t_1`$ in the first new check with the use of an old tap outside its zero group. This preserves row and column weight three and the number of rows. Both taps still have their original internal checks and are forced to zero on kernel differences.

The long consecutive run of surviving cyclic triples connects all its sites. The new padding touches the core through the exchanged taps. Main support overlap connects every ordinary data group, the extra paths connect the $X$ sites, and the marker, carries, mirrors, repetitions and all old zero groups have incidences there. Thus the two-shore incidence graph is connected. No additional twin pair occurs in the broken circulant. Removing taps contributes only one binary tie and one unary pin there. No ternary row has all three boundary sites because the unique row on those three was removed. No spurious path or terminal is created.

All regular witness lifts used here are zero on the old padding, the new padding and the taps before perturbation. The projected homogeneous equations on the original data and the counts of repeated sites are unchanged. The protected distance and margin therefore persist, including the earlier allowance for perturbations. The two regularizations have identical $N$ and $t=N/8$.

## What the comparison rules out

The earlier rank argument applies without changing a repeated coordinate, even though the parity basis and $N$ change. With $`u\ge3r+9`$ no single projection of rank $r$ on the repeated part proves rejection by its visible weight, even counting the extra sites as before. The [independent slice test](../experiments/check_tree_width_after_pinning_the_shuffled_cubic_syndrome.py) at 8d59ef69 strengthens the comparison on the same free records. For $`m\ge14`$ and $`u\ge m`$, exceptional ordered pairs consume at most $4/512$ by its multiplicity estimate. A projection that can price the wrong witness above $t$ must retain more than $27/512$ of some good slice. A balanced split there retains more than $9/512$ on each side. Each side loses at most eight of the $u-2$ directions seen after fixing the two scalar factors. This forces at least $u-18$ shared dimensions for an exact support tree. At $u=64$ this is 46. The change of basis affects neither the free evaluations nor the two lifts.

The [signed tree analysis](when-a-small-decoding-tree-misses-both-pinned-cubic-costs.md) at 079bc26d also prices exact cancellation at $`m\ge22`$, $`u\ge2m+12`$. Its bound on surviving regular copies, canceled pairs, exceptional positions and all auxiliary sites is $`(31/512)kB+8D_0+kB/q`$, writing $`D_0`$ for the size parameter in $`N=kB+8D_0`$. This remains below $N/8$ here. The auxiliary count includes the entire modified padding, and every regular affine equality is tested on the same free records as before. This stronger result applies to exact support representation after grouping. A one-bit computation on the promised addresses can use different information.

## Evidence

The old direct ordered comparison refuses the shuffled matrices. For the restored references grant the full original layout and undo the padding change too. On the following words the carried addresses in that order are identical. Both the ordered capacity and the earlier nonlinear reference give the correct bits with this assistance. The old strict-overlap acquisition itself declines.

* [First complete replay](../experiments/check_disconnected_transitivity_on_the_permuted_regular_bit.py) at 93be9e2a, $N=10401824$, $t=1300228$. The two test words cost 1,226,474 and 1,236,009. The latter flips the mark and 14,304 repeated sites. The procedure gives one and zero respectively on both ordinary and connected padding. The inserted position in this small example is omitted.
* [Active marker replay](../experiments/putting_the_marked_tensor_cell_between_two_isolated_checks.py) at ba8821ec, $N=11753392$, $t=1469174$. Only the two extra data checks visit dense position 22, which controls the actual marked site. Independent merging of columns meeting at a check gives exactly one component on each shuffled matrix. One and zero were returned at 1,385,906 and 1,396,689, with 16,176 repeated-site changes in the second case. The 12 received paths were oriented in batches of one, seven and four. Two of eight trial orders certified tensors. The finite kernels have small rank, so the earlier low-rank tests are granted.
* [Field slice](../experiments/check_disconnected_parity_supports_on_a_cubic_field_slice.py) uses $63366+128$ labels and $q=4194304$. Fix the first two points and forms as $(2,1),(4,2)$ and take point 8 for the last mode. The two fixed forms and ten low form bits have rank twelve on the free choices. After setting the first two values to one all linear words on the first 1,024 forms occur. The XOR-zero relations used here are therefore the entire dual on that slice. From 64 through 1,024 cells in powers of two, the test generates full independent bases on the slice and finds 3, 5, 9, 17 and 33 strict components. In every case the eight final orders include the true one. This tests genuine restricted labels, without allocating the growing full instances.

```sh
python3 -Bu experiments/check_disconnected_transitivity_on_the_permuted_regular_bit.py ordinary
python3 -Bu experiments/putting_the_marked_tensor_cell_between_two_isolated_checks.py
python3 -Bu experiments/check_disconnected_parity_supports_on_a_cubic_field_slice.py
```
