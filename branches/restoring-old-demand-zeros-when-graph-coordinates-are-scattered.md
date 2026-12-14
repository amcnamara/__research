# Restoring old demand zeros when graph coordinates are scattered

December 14, 2026. The [anonymous pad calculation](when-evaluation-orders-disagree-on-a-zero-pad.md) needs the physical partition of *every* block. Here the input names a fraction of the old-zero pads individually. All remaining coordinates can be scattered together, even across the graph and padding boundary. On the [generated family](certifying-linear-check-support-at-both-demand-primes.md) there is a deterministic polynomial algorithm recovering each old zero of a supplied kernel word. It also locates every nonfree coordinate in its correct public block. Individually free coordinates can cross boundaries without changing the answer.

The input at prime $q$ is the check matrix with the public layer parameters, and for each named pad its evaluation index and unordered set of column numbers. Inside these pads even an independent invertible linear recoding is allowed. Outside them allow any signed permutation. The hidden permutation may be different in each arm. **The two public evaluation schemes index the same old graph edges.** The result charges that convention. It supplies no search for a covering pair and assumes generation.

One can name all old-zero pads, or just $`2k-1=16d-1`$ consecutive ones starting at a multiple of $`q^3`$. Here $d$ is the edge count after joining with the twelve-clique, $`D=256d`$ the block count and $`k=D/32`$ the lower degree count. Such an interval fits in each public run of at least $`127d`$ zero pads. The [implementation](../experiments/restoring_graph_blocks_from_numbered_pad_measurements.py) has three steps.

1. Recover the two evaluation messages from the named pads.
2. Shorten at those pads and isolate the private local rows on the remaining coordinates.
3. Cancel old symbols in pairs and triangles. Locate terms of the resulting functionals by small interpolation tests and subtract the evaluations from the measured word.

## Recovering two separate messages

Write $P$ for the named pads, $m$ for the block length and $`\ell=m/500`$ for the local dimension. The section dimensions are $`s_1=4\ell`$ and $`s_2=495\ell`$. The upper section has $K$ complete degrees and a prefix of $r$ rows of degree $K$. Projection of the kernel to $P$ has rank

```math
 \ell\lvert P\rvert + k s_1 + K s_2+r .
```

Read off $K$ and $r$. By the [parameter choice](certifying-linear-check-support-at-both-demand-primes.md#two-evaluation-spaces), $`2d\le K\lt D/100`$ since $`31Dm/4000-2ds_2=dm/250`$ exceeds the old dimension. A word on the pads supported on just one pad is local by interpolation. Thus the independent local subspaces there are also known.

For each layer solve for arbitrary blockwise base-linear maps from its evaluation symbols on $P$ to the received pad blocks, requiring that every polynomial basis row give a word in the projected kernel. Include the actual upper prefix. A lower input cannot produce upper output. For any chosen pad prescribe its lower symbol and vanish at $`K+1`$ other pads. The upper polynomial must vanish identically. Thus the projection on the upper quotient at the chosen pad kills every lower input.

The converse needs care. The upper input can have an output in the larger lower *degree range*, and the two alphabets differ. The following calculation rules this out.

### No mixing from the upper alphabet to the lower

Use the true coordinates just in this proof. Let $`x_i,y_i`$ be the lower and upper evaluation points at a named pad. If the lower part survives, there are base-linear maps from the upper field into the lower field taking every upper polynomial of degree below $K$ to the evaluations of a lower polynomial of degree below $k$. Work inside a common finite extension. Expand the maps in powers $`z^{q^u}`$ for $`0\le u\lt s_2`$, with coefficients in that extension. This representation holds for maps into the common extension by the same invertible power-basis matrix as in the [translated-point proof](calibrating-a-reversed-sign-at-every-ordered-demand-group.md#a-base-linear-map-on-the-evaluation-alphabet).

A nonzero component with power $`\sigma(z)=z^{q^u}`$ gives polynomials

```math
 F_j(x_i)=c_i\sigma(y_i)^j,\qquad 0\le j\lt K,
 \qquad \deg F_j\le k-1 .
```

Indeed apply the basis matrix inverse to the tests $`aX^j`$ with $a$ ranging over a basis. At more than $`2(k-1)`$ points the identities $`F_0F_{j+1}=F_1F_j`$ are polynomial identities. Write $`F_1/F_0=U/V`$ in lowest terms. The ratio is nonconstant since at least two distinct upper points survive. Divisibility by $`V^{K-1}`$ gives

```math
 F_j=C V^{K-1-j} U^j,\qquad
 \max(\deg U,\deg V)\le\left\lfloor\frac{k-1}{K-1}\right\rfloor\le4,\qquad
 \deg C\le k-K\le6d.
```

At any zero of $`F_0`$ in this sample, $`F_{K-1}`$ also vanishes, so $C$ vanishes. Except at those at most $`6d`$ points, $`R=U/V`$ sends $`x_i`$ to $`\sigma(y_i)`$.

Write $t$ and $z$ for the two power-basis generators in lower and upper order. On the aligned interval discard the last incomplete cube of at most 124 points in the first three base-$`q`$ digits. For any of the three steps $`1,t,t^2`$, removing all surviving starts leaves an independent subset of the full cycles, of size at most two fifths of the interval. Thus each step has at least

```math
 (16d-1)-124-6d-\frac25(16d-1)\gt8
```

starts, already for $`d=66`$. The corresponding increments of $R$ are $`1,\sigma(z),\sigma(z)^2`$. These are identities of rational functions because after clearing denominators the degree is at most eight.

A finite pole would have at least $`q^2`$ translates by 1 and $t$, more than the denominator degree. So $R$ is a polynomial of degree at most four. Its difference from $X$ is invariant under translation by 1. A nonconstant invariant of degree below $q$ is impossible, since it is constant along every orbit of size $q$. At three, subtracting a multiple of $`X^3-X`$ accounts for degree three, and degree four is excluded by its nonzero cubic difference. At five only a constant remains. Thus $`R=aX+bX^3+c`$ with $`a+b=1`$ and $`b=0`$ at five. The other two increments require

```math
 \sigma(z)=at+bt^3,\qquad \sigma(z)^2=at^2+bt^6,
 \qquad ab(t^3-t)^2=0.
```

Since $`t^3\ne t`$, this puts $`\sigma(z)`$ in the smaller field, impossible for a generator of degree $`s_2\gt s_1`$. Hence no upper input can produce a lower symbol. The complete inputs already test all possible values of each local map.

### Reading the messages

Within a layer, apply the translated-point argument on the named interval. The same increment count works after losing one root. Modulo local directions each solution acts by a common field multiplier, after undoing the true upper rotations on the upper layer. A nonzero multiplier preserves the prefix space by inclusion and dimension. The true lifts are solutions. Choose in each map basis a solution giving a nonlocal output on the constant polynomial 1. Its images together with the local rows on the pads form a basis of the projection. Reduce a measured word against this basis to read its two coefficient lists. The resulting constant multipliers are harmless. At every index $i$, the space $`E_i`$ of linear forms on these lists given by *one local evaluation* of the two layers is known. Unknown nonzero field rotations act invertibly at that site.

Lift each nonlocal basis row arbitrarily to a whole received kernel word by elimination. Any linear functional killing the private directions on the named pads and killing all words zero there can be expressed on the two lists by evaluating it on these lifts.

## Detecting the private subspace without a grouping

Shorten on all the named pads. Both evaluations disappear, leaving a space $W$ on the other coordinates. It is the direct sum of the private local spaces and the old words. Every nonzero old word activates at least eleven blocks. A nonzero padding scalar repeats at least $`127d`$ times. For graph differences, if two labels of the twelve-clique differ then at least eleven clique edges have nonzero difference. If all those labels agree, any different vertex meets all twelve.

In an active block the shifted local vector is nonzero on at least $`m/10`$ coordinates, since each local vector has at least that many zeros. This property survives a signed permutation. Hence **every word of weight at most $m$ in $W$ is private**. The converse holds for a basis by taking single-block local rows.

To find their span compute a systematic basis of $W$ on free columns. Try every basis row and every pair combination up to scalar. Keep those of weight at most $m$. To see sufficiency, fix one hidden block. The restrictions of its free coordinates contain an injective image of the local space. Their total count is at most $`\ell+1`$, since on that block only one old scalar can be added. So the image of the local rows on these coordinates is a whole space or a hyperplane. A hyperplane has a spanning set on at most two coordinates at a time, by solving one nonzero coefficient against each other coordinate. Elsewhere all free coordinates of a local row are zero. The systematic basis therefore reconstructs a spanning set using just the tested pairs. This step uses the systematic basis, since two arbitrary basis rows need not suffice.

## Locating each measured direction

Take a systematic basis of the annihilator of the recovered private span on the unnamed coordinates. Each basis functional $f$ lives on a **single** unknown block. Indeed the annihilator splits as a direct sum on the true blocks. Its unique vector with one free coordinate equal to 1 and the rest zero belongs to that summand. There are $`m-\ell`$ such functionals per block. In the true representation each is a sum of two terms.

* Its restriction $`b_f`$ to $W$ is zero or a multiple of one old symbol.
* Its evaluation part $`a_f`$ is a nonzero element of $`E_i`$ at the owning block $i$. It is nonzero because the two sections complement the local rows. Different basis functionals in one block have independent evaluation parts by the same fact.

Compute $`b_f`$ directly on $W$ and normalize the first nonzero value to one, scaling $f$ as well. Every active old position has some nonzero restriction because the old constant lies outside the private space.

When the restriction is zero, evaluate $f$ on the chosen lifts. Otherwise combine functionals with a relation on their restrictions. Equal normalized restrictions give differences. Three pairwise distinct nonzero directions with a dependence give a three-term combination. All such relations can be tried by enumerating at most three indices and nonzero base-field coefficients. The combination kills $W$, so its lift values are exactly the sum of its evaluation parts with those coefficients. Its support among the $`E_i`$ is precisely the set of owning indices, even when two terms belong to the same block, by independence within each block.

Any six different $`E_i`$ are in direct sum, by independent interpolation in both alphabets at up to six points. Thus for each combination there is a unique minimal support among sets of at most three positions. Find it by testing membership in the spans of increasing sizes. Intersect the resulting supports for combinations containing $f$.

* A zero restriction already gives a singleton.
* At a free scalar pad, use differences with two other scalar pads.
* At a graph edge, take two triangles through it sharing no other edge. Two distinct other clique vertices suffice. For each other edge in those triangles there is an available representative. The three restrictions are distinct projective directions because the graph is simple, and their suitably oriented sum vanishes.

The intersection is the true index. One may stop once a singleton is reached. The supports of the actual annihilator vectors locate the individual physical coordinates as well. A coordinate missing from them all is a private unit by double annihilation. Fill the remaining slots arbitrarily with these units. No observable old symbol changes.

For each active index choose one representative. Cancel its restriction by a representative at another index or by a triangle on distinct indices. Decompose the measured combination on this **known** support. The summand belonging to the chosen index is exactly its evaluation part when its coefficient in the combination is one. Subtract it from the actual reading of the representative. The remainder is its old symbol up to scale. At sites with no nonzero restriction the answer is always zero. Every operation is polynomial, including basis construction, the at-most-three-position searches and the public extension arithmetic of cost $`q^{O(m)}`$.

## Evidence and limits

The [controls](../experiments/check_demand_zeros_after_cross_block_coordinate_exchanges.py) first compare the [earlier triangle](reading-the-old-zero-set-after-losing-the-order-in-each-demand-block.md#counterexample-and-controls) under two swaps at each prime. Exchanging coordinates 0 and 1 inside one block preserves the ordered reader. Exchanging 0 and 8 makes its image dimension fail. On the 14-dimensional shortening, the pair search recovers eleven private dimensions. The first seven active coordinates change from 0 through 6 to 1 through 6 together with 8. The eight named pads are too few for the new two-message proof. The new chart code refuses these small trials with intersecting proposed labels.

For a positive test replace the triangle by the six edges of a four-clique. Blocks have length ten. The two extensions have degrees four and five, each with six complete coefficients. The short local row has six positive and four negative entries. In the second trial it is instead a unit. Each prime receives independently sign-flipped and globally shuffled columns. The reader gets just eleven unordered sets of ten per prime with the public pad indices. The table counts how positions of annihilator vectors were obtained. The control tries triangle relations first.

| Blocks | Local row | Prime | Single | Pair | Triangle | Private slots assigned differently |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 28 | Six positive | 3 | 71 | 54 | 28 | 0 |
| 28 | Six positive | 5 | 69 | 56 | 28 | 0 |
| 28 | Unit | 3 | 0 | 99 | 54 | 17 |
| 28 | Unit | 5 | 0 | 99 | 54 | 17 |
| 30 | Six positive | 3 | 85 | 58 | 28 | 0 |
| 30 | Six positive | 5 | 79 | 62 | 30 | 0 |

At 30 blocks an additional old-zero pad in each arm is hidden in the scattered collection. Every nonfree position is correct. In the unit case exchanging two free sites across graph blocks preserves every check and every measured output. Each trial verifies a fixed nonzero scale on every active old position across all old coefficient choices with sampled evaluation terms. All 50,625 joint old masks per trial are correct, with 17,472 covers. Exchanging the first two edge names in just one arm changes 3,200 cover decisions. This last intervention violates the shared public convention. It prices a mistaken alignment without proving ambiguity for two admissible interpretations.

Signed `d33cd3659` and `57b430f62` supply the tests and implementation. These finite runs test reduced parameters. The [Lean checks](../lean/PivotPairsInAShortenedDemandSpace.lean) at `4c5edd9f0` verify the hyperplane pair formula and inclusion, the support bound and the three-shift algebra. The field decomposition, graphic relations and algorithmic proof above remain mathematical arguments. The clean archive used Lean 4.19.0 and Mathlib `c44e0c8ee` at trust zero with warnings as errors.
