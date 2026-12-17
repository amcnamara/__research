# One uniform occurrence check paired with a genuine reading

December 17, 2026. BIAS, r1878, family 947.

Could short hashes work even on [dense occurrence products](what-sparse-weights-would-reveal-before-address-hashing.md)? I kept the **entire** table of exact counts under the compressed checks, allowing any bounded postprocessing of it. An independent projection can lose a genuine bit even with all those numbers. Changing just the correlation with the measurement, keeping both marginal laws, restores exactly that bit on the same two signed tests. There is a residual parity to pay on the general input.

## Input to the count calculation

Start with any proper old ternary formula on $n$ sites with unique word $x$. For each $i$ add private $`a_i,b_i`$ tied by six proper clauses on $`x_i,a_i,b_i`$. Exclude the six triples other than $`(0,0,1)`$ and $`(1,1,0)`$. In particular the all-positive clause is present. The extended old word is
```math
                        X=(x,x,\mathbf1+x).
```
Use [the genuine generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) with this old formula, using $`t=26k`$ measured bits. Padding forced to zero causes no problem. Write $`Q_0`$ for the affine offset and $`Q_x,Q_a,Q_b`$ for the three blocks of independent uniform columns. The true address is
```math
                z=Q_0+Q_b\mathbf1+P x,\qquad
                D=Q_a+Q_b,\quad P=Q_x+D .                       \qquad (1)
```
Let $H$ be a short linear map into $s$ bits from occurrence positions that vanishes on equal copies of every site. Equivalently its columns on each site sum to zero. Write $\sigma$ for all negative positions. A choice of a nonzero truth triple at every clause gives a vector $v$. Count by $Hv$ and the address read from $`v+\sigma`$ using one fixed representative per site, even when the repetitions disagree. Choose representatives on the private pair in the same all-positive clause. The hash target is $`h=H\sigma`$.

Here is the information restriction. Supply the old formula and the **counts for every output**, including every possible measured address. Do not label the individual local choices by which of the two private positions was used. One can even supply the projected local lists without these labels. Supply $h$, $`Q_0,Q_x,D`$, the columns of $H$ on the old sites and any other information invariant under the swaps below. The score may use the proposed address. In particular it may be unbounded computationally, though its values must be in $`[-1,1]`$. The numbers in the count table themselves can be computed by convolution in $`2^{O(s+t)}\mathrm{poly}(n,m)`$ bit operations for $m$ clauses.

This is a proposed intermediate operation on the generator side. The actual public input permits reading **more**, including the labelled private measurement columns. Such a reader is outside the negative result.

## Pricing exactly what the target reveals

For each $i$ swap columns $`Q_{a_i},Q_{b_i}`$, and swap the corresponding positions in each of the six clauses' hash columns. These are changes of the sampled columns. The signed formula stays fixed. Each local nonzero truth triple is permuted bijectively by the coordinate swap, including the two representatives in the all-positive clause. Thus all the projected lists and all the counts stay identical. The choice of *which* hash bucket represents the old consistency test can change.

Take a reference draw of the matrices, then make independent fair swaps at the $n$ sites, recorded by $\eta$. The independent uniform matrix law is preserved. Write $`c_i`$ for the negative positions at $`a_i,b_i`$ together and $`c_i'`$ for their swapped vector. For these fixed reference matrices put
```math
  L_i=H(c_i+c_i'),\qquad
  h_{\mathrm{new}}=h+L\eta,\qquad
  z_{\mathrm{new}}=z+D\eta .                                      \qquad (2)
```
Here $`L_i`$ is column $i$ of $L$. The target change is additive because the supports of different swaps are disjoint. The same is true for the address change, since the two private values differ at each site.

Give the reader even the reference matrices and $x$, retaining just the uncertainty about $\eta$. Conditional on the observed target, the true address is uniform on a translate of $`D\ker L`$. For
```math
                    d=\mathrm{rank}\binom{L}{D}-\mathrm{rank}(L)
```
the maximum true-minus-independent-uniform gap under this extra information is exactly $`2(1-2^{d-t})`$. Use the score $+1$ on that translate and $-1$ elsewhere. For an independent hash the matrix $D$ is uniform independently of $L$. For $d$ to be smaller than $t$, some nonzero combination of the rows of $D$ must lie in the row space of $L$. A union bound gives
```math
               |\Delta|\le 2(2^t-1)2^{s-n}.                       \qquad (3)
```
This applies to several independent projections stacked to total height $s$. In particular the gap is exponentially small for one logarithmic projection and linearly many private pairs. This argument does not require any support estimate. It allows the original unknown $x$ to have already been solved, highlighting the cost of the information discarded by this particular calculation.

## Leave both marginal laws alone

For $`1\le s\le t`$ write $B$ for restriction to the first $s$ bits. Draw the genuine measurements as before. Draw $H$ uniformly **conditioned** on
```math
                   Hc_i=BQ_{b_i},\qquad Hc_i'=BQ_{a_i}
                            \quad(1\le i\le n).                   \qquad (4)
```
In each group of six clauses the sign arrays on the two private sites differ, each nonconstant and neither the complement of the other. This gives two independent vectors modulo constant copies, and different groups are disjoint. Hence all $`2n`$ vectors used in (4) are independent in the quotient. The right-hand sides are independent uniform, so the hash itself is exactly uniform, with the conditioning achieved by ordinary linear elimination. The simultaneous swaps still preserve the joint law.

Now $`L=BD`$. If $D$ has full row rank then $d=t-s$. The hash target less its known old-site part gives $`BQ_b\mathbf1`$ directly, with no reference sample. Thus on trials where $Px$ can be computed by the old solver one can recover the first $s$ bits and use equality on those bits for a gap $`2(1-2^{-s})`$. In particular one bit gives gap one. The improvement uses only the target and the invariant data, so the large table can be discarded here.

The residual in (1) is a **fresh uniform parity system on the unknown word**. The paired construction does not solve that part. Indeed given a fresh $P$, sample $`Q_a,Q_b`$ independently, set $`Q_x=P+Q_a+Q_b`$, and form (4). These matrices have exactly the required law. Translate any proposed reading of $Px$ by the known offsets in (1). This preserves the true and the independent substitute experiments. A general winning score here would already work on the original source. Conversely a visible original-word solver can always read the raw labelled columns and both private values directly, without this comparison.

## Exact tests

The [checker](../experiments/coupling_an_occurrence_check_to_the_genuine_measurement.py) links the eight old positions of the [translated cycle](recovering-a-genuine-address-from-small-odd-syndrome-support.md#near-the-cutoff-with-no-small-linear-span) to 16 new positions. These are small exact controls with five measured bits. It uses zero columns on the unchanged sites of the hash in both trials. The two uniform laws here are on the remaining private columns. It checks all 1,024 one-group hash assignments under both sampling rules, each with multiplicity four. For a representative draw at each of two genuine measurement settings it checks all 256 swaps, including the actual counts for all 64 output labels via the invariant local lists.

| Check | Conditional address dimension | Joint target and address support | Best signed gap with reference |
|---|---:|---:|---:|
| Independent | 5 | 64 | 0 |
| Paired one-bit | 4 | 32 | 1 |

With `--full`, each of the two prints uses 1,152,924 signed names and 4,782,787 clauses. The unchanged-site solver recovers the word 43, the two full readings are 4 and 5, and the transported diagonal parity gives one and zero respectively. Both complete words at each reading satisfy all received clauses. The column and rank proof is handwritten. Neither the test nor (3) rules out an algorithm exploiting labelled raw measurements on arbitrary old inputs.
