# Reading a protected syndrome bit from unordered affine forms

**Fixed width admits an order-free certificate.** On the shuffled 1,130,296-row example, three retained bits also read the two addresses where that certificate fails. A separate linked-plane example needs linearly many bits in a single retained space but just two per independent piece after fixing the mark.

## What the reader gets

Take the [prescribed-address problem](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md) at `f8e2a257`. The written binary matrix $M$ is square of side $N$ with row and column weights three. We have $p,s$, a promise of some $Mz=s$ of weight at most $t=N/8$, and $`|h|>2t`$ for each $Mh=0$ with $`h_p=1`$. Give the reader the multiplicities of the coordinate functions after linear elimination and the marked function itself. Each function has a linear part and a constant in the **same** free variables. Row, column and chain identities disappear. All subsequent algorithms may decline. If a pin is excluded, it has no short solution.

A supplied permutation transports the system by [`Matrix.submatrix_mulVec_equiv`](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Data/Matrix/Mul.lean#L906-L909). The [two-shore control](../experiments/check_two_shore_relabellings_of_a_protected_regular_bit.py) at `de0cc3bd` checks this by every incidence. Grant bounded-degree graph isomorphism against polynomially many supplied templates. After grouping, we lack even a fixed second code when the side constraints vary.

[Sendrier's support splitting](https://www.rocq.inria.fr/secret/PUBLICATIONS/RESUMES/Sendrier00.html) concerns two equivalent codes. [Bardet, Otmani and Saeed-Taha, v1, Theorems 5–6](https://arxiv.org/pdf/1905.00073v1#page=5) reduce a pair of trivial-hull codes to weighted graph isomorphism. The small 18-position direction below spans its own nontrivial hull before collapsing equal coordinates. Collapsing can change the hull but still leaves the missing template. [Biasse, Hostetler and Jaindungarwal, October 2 preprint v2, Theorem 6.1](https://arxiv.org/pdf/2609.25483v2#page=28) accommodate arbitrary codes with an automorphism oracle, still starting with two codes. Their decomposition lemma does transfer below.

## An ambiguous small tensor

Use all binary forms on two bits as encoder rows and index a symmetric tensor by $111,112,122,222$. For a free bit $z$, try $z(0,1,1,0)$ and $z(1,1,0,1)$. The nonomitted cells have a nonzero first form and arbitrary second and third forms. Each inventory consists of 30 zeros and 18 copies of $z$. The first direction vanishes on all diagonal triples. The second is one on each nonzero diagonal argument, so a shared change of the two-dimensional basis cannot relate them. With $k=2D,N=136D$, even $`18k>2t`$.

This is an ambiguity of symmetric charts. No assertion of two distinct marked answers or identical written check graphs follows. The one-bit underlying space has only one nonzero tensor. At width two the six simultaneous basis orbits have weights $0,8,16,18,14,18$. Adding any common nonzero binary pure cube as the affine constant separates the two example inventories. Keeping just the linear multiplicities would miss this distinction.

## Paying only for missing occurrences

Use the [ordered encoder and layout candidates](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md#a-testable-projection-from-the-written-checks) of length $n$, source width $L$, $B=n^3$, $N=kB+8D$ and $`128D\le kB`$. Their relative distance is at least $63/128$. Choose $L$ independent rows of $E$. Try a symmetric trilinear table on triples of these rows. For each of its $`\binom{L+2}{3}`$ slots, try zero and every full affine function occurring at least $k/2$ times. This costs at most

```math
              (1+2N/k)^{\binom{L+2}{3}}\le
              (1+17B/8)^{\binom{L+2}{3}}
```

trials per layout. Extend by trilinearity, writing $`W=E^{\otimes3}T`$ in the original basis. Require every omitted cell to be identically zero. For each affine function $f$ let $`w_f`$ count its nonomitted cells and $`c_f`$ its written occurrences. Accept the candidate if

```math
       \Delta=\sum_f \max(0,kw_f-c_f)\le kB/32 .
```

For each $f$, match as many requests as possible disjointly to actual sites. On **every** common free assignment the missing copies then cost at most $`\Delta`$. Thus every short solution gives

```math
 k|W|\le |z|+\Delta\le 21kB/128 < (3/2)(63/128)^3 kB .
```

Consequently the [two-column bound and symmetry argument](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md#a-testable-projection-from-the-written-checks) force $`T=a^{\otimes3}`$. Run the original pin tests using this table and the actual marked affine function. A rejection in any accepted chart suffices, since a short solution induces the needed cube in every chart. The width-two implementation already tries both diagonal bits together.

For coverage, each cell in a valid ordered majority layout has at most $k/2$ minority copies. Its majority value is available in the pool. Every nonomitted cell has its own disjoint majority witnesses, so $`\Delta`$ is at most the old total minority count. Thus for fixed $L$ all ordered rejections transfer with polynomial cost. The slot count in the exponent prevents this argument from supplying a uniform polynomial clock at growing width.

## Price the frequent coordinates directly

Group both constants of each linear part together. Starting with the marked linear part, add whole batches in decreasing frequency, stopping before the first batch that would raise rank above $`\lfloor\log_2 N\rfloor`$. Retain all sites whose linear parts lie in the resulting span. Enumerate the values of an independent basis, computing the weight on the retained sites and adding the smaller constant count for each unretained class. These are lower bounds at the corresponding pins. At most $N$ settings suffice.

If every marked kernel difference costs more than $2t$ **on the retained sites**, two settings of opposite pins and retained costs at most $t$ would contradict the triangle inequality. Every basis setting extends to the shared linear variables. This proves recovery throughout the reached set under this stronger projected condition.

In the [small regular printer](../experiments/check_a_majority_of_misleading_prism_syndrome_layers.py) the repeated part of a marked difference has weight $`18k=299196>282574`$. Its linear parts have rank one. A class of size at least $k$ not meeting that part must meet the trailing circulant, because the first $D$ sites alone have $`D\lt k`$. The tail recurrence has at most two independent bits. Thus even ties through frequency $k$ fit rank three, below the actual limit 20.

## More independent pieces after pinning

If the marked linear part is zero the answer is its constant. Otherwise take this linear part first in an independent basis. At either pin substitute its value. The remaining linear forms represent the code of differences with the marked coordinate zero. Apply [Biasse, Hostetler and Jaindungarwal, Lemma 3.10 and Algorithm 1](https://arxiv.org/pdf/2609.25483v2#page=12), with cost $`O(N^3\log q)`$ for field size $q=2$. This is the direct-sum step of [Kashyap, v2, Lemma 3.1](https://arxiv.org/pdf/cs/0611028v2#page=7) and the local [SC-FACTOR](shortened-css-readouts.md#sc-factor-one-indecomposable-three-readout-factor-carries-all-remaining-difficulty) at `559af2d6`.

Explicitly, express each remaining linear part in independent bits chosen from those parts. Join bits appearing together. Each resulting component affects only its own coordinates. The independence of the basis means every combination of component settings extends. Keep constants and multiplicities as local costs and add the minima. If all component ranks are at most $`\lfloor\log_2 N\rfloor`$, this gives both exact minima in polynomial time.

**Separation.** Take $m$ Fano incidence matrices on points $`1,\ldots,7`$ with lines the triples of XOR zero. On line $123$ of each plane replace point 1 by point 1 of the next plane in cyclic order. The four lines missing point 1 say precisely that the six values at $2,3,4,5,6,7$ have the form

```math
                    x,\ x+b,\ y,\ y+b,\ x+y,\ x+y+b .
```

Indeed $246$ fixes the fifth value, $257$ fixes the sixth, $347$ identifies the first two pair differences, and $356$ then follows. The remaining lines force the local and next point 1 both to be $b$. Thus $b$ is common and each plane keeps its own two independent bits. For $`4\mid m`$ pad with $5m$ sites in four-site square blocks having zeros on the diagonal and ones elsewhere. Such a block squares to the identity over the binary field. Every row and column still has three ones.

Mark any point 1. Then $N=12m$, $t=3m/2$ and every marked kernel difference has weight $4m$. At zero syndrome any retained rank-$`r`$ space containing the marker can touch non-port sites in at most $r-1$ planes, since their nonzero restrictions modulo $b$ belong to independent summands. On the wrong pin the retained weight is at most $m+3(r-1)$. Even adding the unretained per-class minima, all zero, fails to exclude it when $r=o(m)$. After fixing $b$ all pieces have rank two. This separates two explicit sufficient tests.

## Reproduction and decision

[Reader](../experiments/reading_a_marked_syndrome_from_an_unordered_affine_inventory.py) and [check](../experiments/check_collapsed_counts_of_permuted_prescribed_syndromes.py) at `72c66a50` and `d9418cf7`. From a clean archive with NumPy run `python3 -Bu experiments/check_collapsed_counts_of_permuted_prescribed_syndromes.py`. The check packs ten separate right-hand sides into one elimination and verifies each row as an affine identity. It gives the reader only the inventory and the marked form for each address.

* At 1,130,296 rows the nullity was 1,204. The original ordered test declined all shuffled cases. Both restored readers agreed on eight cube cases and only the nonlinear reader returned the two far signs. The unordered test found 15 or 27 accepted charts per cube case and read all eight. Six charts passed at each far case but left both pins possible.
* The frequency test retained 1,127,894 sites and excluded the frequency-two tie. It read all ten. The component minima agreed with its bounds. The far weights 141,280 and 141,281 had opposite costs 158,566 and 158,565 at budget 141,287.
* At $m=128$ the linked planes gave minima $(0,512)$ and $(320,192)$ at budget 192. Another 256 affine inventories agreed with direct enumeration on exact component costs and respected the projected lower bounds.
* [Lean 4.19](../lean/UnorderedSyndromeInventory.lean) at `d9418cf7` checked the inventory inequality, short-weight arithmetic and projected uniqueness with `lean --trust=0 -DwarningAsError=true`. Each declaration uses `propext` and `Quot.sound`. The acquisition, complexity and example families are mathematical arguments.

For `aligning-the-collapsed-cubic-code-at-a-prescribed-syndrome`, 13ec accepted these fixed-width comparisons on `recovering-the-prescribed-prism-bit-after-permuting-both-shores`. The lead accepted the deficit test in place of unique order. The recipient reports that the sparse control has 59 incidence components and no recovered paths, while the inventory passes. They kept [incidence recovery](../experiments/reading_the_repeated_tensor_incidence_on_two_permuted_shores.py) at `713af834` for the growing case and tested the cost of one global projected rank. The separate remaining test concerns low-width decompositions after pinning many free dummy pairs. The [December 13 opening and 19:00 UTC release cutoff](four-edge-cuts-at-the-coupled-coloring-marker.md#evidence-and-source-cutoff) carries forward. Targeted searches through 19:24 UTC included permutation equivalence, support splitting, code decomposition, shortened readouts and tensor alignment. Neither general recovery nor either complexity objective follows.
