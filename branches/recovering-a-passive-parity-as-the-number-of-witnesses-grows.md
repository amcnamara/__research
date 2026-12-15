# One passive parity example at growing witness counts

A public signed proper ternary formula on $n$ names has $M$ unknown satisfying words. Give a cap $K$ with $`1\le M\le K`$. Suppose the [original odd-power tag](one-witness-from-the-average-over-forced-histories.md#every-point-of-a-small-affine-hull) decodes odd sums through the largest odd number at most $K$. The tag already has this capacity for any fixed multiple of $`\log n`$ at sufficiently large $n$.

From [ordinary independent observations](passive-parity-examples-with-the-verifier-in-view.md#what-the-receiver-gets) with mean signed agreement at least $`c\gt0`$ on forced histories, construct $`K^2`$ streams. Each output consumes **one observed history and its one reply**. Each stream has uniform binary inputs of length at most $`D+(K-1)n`$, for tag length $D$. Some stream has a nonzero direction decoding a true word with positive coefficient at least

```math
 \frac{pc}{M2^{M-1}}\ \ge\ \frac{3c}{32q K2^{K-1}},
 \qquad q=2^{\lceil\log_2(n+2)\rceil}.
```

Here $p$ is the probability of force under the ordinary law. Grant the [existing lower bound](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced) for every satisfiable source. If $K$ is logarithmic and $c$ inverse polynomial, the reduction to parity learning with independent classification errors has polynomial overhead. **The learner remains external.** The bound permits every affine dependency between the actual solutions. Neither the number of solutions nor their order is needed by the procedure.

## Two products test force

Keep the two independent indices below $q$ and all $`q-1`$ independent uniform binary affine rows. The active width $m$ equals the first index unless the second is below four, when it is zero. Write $`Ax=a`$ for the active rows. Mask $h$ is uniform on the full tag coordinates, $z$ is the independent polarity and $b$ the one recorded answer. The response may depend on all history coordinates, including the unused rows. Let $`x_i`$ range over the solutions, each counted once, and write

```math
 D_i=Ax_i+a,\quad I_i=1_{D_i=0},\quad
 \chi_i=(-1)^{h\cdot E(x_i)},\quad s=(-1)^{b+z}.
```

Write $W$ for the solution index set. The signed agreement on forced histories, extended by zero, is

```math
 Z=s\left[\prod_{i\in W}\left(1-I_i\frac{1-\chi_i}{2}\right)
           -\prod_{i\in W}\left(1-I_i\frac{1+\chi_i}{2}\right)\right].
```

The first product requires no negative survivor, the second no positive one. In an empty bucket both equal one. If the survivors disagree both vanish. For $`T\subseteq W`$ let $`I_T`$ be the product of the corresponding survival indicators, and define $`E_U=\bigoplus_{i\in U}E(x_i)`$. Expanding gives

```math
 Z=s\sum_{\varnothing\ne T\subseteq W}
 \frac{(-1)^{|T|+1}}{2^{|T|-1}} I_T
 \sum_{U\subseteq T,\ |U|\ {\rm odd}}(-1)^{h\cdot E_U}.
 \qquad (1)
```

All even terms cancel. The odd terms for a given $T$ have total absolute weight one. These expansions are for analysis. The receiver never enumerates $T$ or $U$.

## Make one stream

Let $J$ insert $n$ bits into the mask at the linear positions, so $`J(g)\cdot E(x)=g\cdot x`$. Choose the stream **before** getting an observation. Its indices are

```math
 1\le k\le K,\qquad 0\le r\lt k,\qquad
 w\in\{0,e_1\}\subseteq\mathbb F_2^r ,
```

with only $`w=0`$ at rank zero. Thus there are $`2k-1`$ streams for size $k$.

1. Read the pins with the blank public template. Independently sample $`B\in\mathbb F_2^{m\times(k-1)}`$ uniformly. If its rank differs from $r$, emit an independent fair label and a fresh uniform input of length $`D+rn`$. End this observation.
2. On matching rank write $`B=LC`$ where $C$ has $r$ basis rows determined only by the row space, and $L$ has $r$ independent columns. The specific choice below makes $`C\mathbf1`$ zero or $`e_1`$. Keep every frame of that rank regardless of the stream's $w$.
3. Draw a fresh uniform $m$-bit selector $v$. Emit one mask and label

```math
 \left(h+J(A^\top v),\ A^\top L\right),
 \qquad b+z+a^\top v+a^\top Lw+(k+1\bmod 2).
 \qquad (2)
```

Each column of the second block is a separate $n$-bit mask. With no columns the block and its sign are absent. The first block is uniform even given the active matrix and selectors. At fixed full-column-rank $L$, the second block is uniform over all its entries by uniformity of $A$. This assertion averages over $A$, including matrices of deficient rank. It never conditions on full rank of the supplied hash. The label can depend arbitrarily on the mask.

Use reduced row echelon basis rows first, taking the corresponding pivot columns of $B$ as the frame $L$. If some basis row is odd, swap the first such row to the front, then add it to every other odd row. Apply inverse column operations to $L$. This preserves the product and gives the required parity. Sampling and eliminating use polynomially many bits and operations in $`n,q,K,D`$. No rejection loop or subspace atlas is involved.

## Pool row spaces at fixed rank

Fix a term in (1) with $`k=|T|`$. Choose one $`i_0\in U`$ and order the other $`k-1`$ members of $T$. Let $X$ have these other words as its rows, and $`D_{\rm rest}=AX^\top+a\mathbf1^\top`$ have their residuals as columns. Put $`x_*=\bigoplus_{i\in U}x_i`$. Because $U$ is odd,

```math
 Ax_*+a=\bigoplus_{i\in U}D_i,\qquad
 I_T=1_{Ax_*+a=0}\,1_{D_{\rm rest}=0}.
```

This equality holds even if $`x_*`$ happens to equal a different solution. In the two indicators use independent uniform character tests $v$ and $B$. The first indicator is the average sign for $`v^\top(Ax_*+a)`$, the second for the entrywise binary inner product $`\langle B,D_{\rm rest}\rangle`$.

For every dimension $r$ let $`\mathcal S_r`$ be the set of $r$-dimensional subspaces of $`\mathbb F_2^{k-1}`$. Write $`C_S`$ for the normalized basis of $`S\in\mathcal S_r`$. At fixed width, conditioning on any rank $r$ of positive probability gives two facts.

* $S$ is uniform on $`\mathcal S_r`$.
* $L$ is uniform over ordered independent $r$-frames in $`\mathbb F_2^m`$ and independent of $S$.

Indeed for each $S$ the map $`L\mapsto LC_S`$ bijects those frames with all matrices of that row space. The number of frames is $`\prod_{j=0}^{r-1}(2^m-2^j)`$. In particular the **relative weight of a space at a given rank is independent of the width**. The rank probability can vary with width and remains inside the stream.

At fixed $S$ the second indicator's phase exponent becomes

```math
 \langle LC_S,D_{\rm rest}\rangle
   =\langle A^\top L,(C_S X)^\top\rangle+a^\top L C_S\mathbf1 .
```

Write $`f_{k,r,w}(e,Y)`$ for a stream correlation, the mean sign from the label in (2) plus the inner product of the emitted mask with $`(e,Y)`$. It includes the zero contribution in expectation from fair replacements. For fixed $S$ use the stream with $`w=C_S\mathbf1`$. Its retained frame has exactly the required law, since **every sampled row space** supplies the same frame law. The stream has no access to this fixed $S$, to $X$ or to the requested frequency.

Consequently the exact expansion after averaging is

```math
 \mathbb E Z=
 \sum_{\varnothing\ne T\subseteq W}
 2^{1-k}\sum_{U\subseteq T,\ |U|\ {\rm odd}}
 \sum_{r=0}^{k-1}\frac{1}{|\mathcal S_r|}
 \sum_{S\in\mathcal S_r}
 f_{k,r,C_S\mathbf1}\big(E_U,(C_S X)^\top\big),
 \qquad k=|T| .
```

The reply and the full history are held fixed in the auxiliary character identity, before averaging over observations. No independence assumption on the observed reply is required. The $`k+1`$ flip in (2) absorbs the alternating sign in (1). Even if directions coincide, all displayed weights are nonnegative. Per $T$ they sum to $k$, since the row spaces are **averaged** and the ranks are **summed**. Summing sizes over subsets gives $`M2^{M-1}`$ by counting a chosen member and the other members separately. The forced mean gives the asserted coefficient. Every displayed first direction block starts with a one and is an odd sum of distinct solution tags.

## What the receiver still has to pay

Use the full version of [Feldman, Gopalan, Khot and Ponnuswami, Lemmas 1–2 and Theorem 8](https://cs.nyu.edu/~khot/papers/hs-parity-monomial_SIAM.pdf#page=10) for [the earlier projection step](removing-the-seed-from-passive-replies-on-two-satisfying-words.md#turning-a-useful-coefficient-into-the-promised-noise-model). This result applies once a useful coefficient of a uniform example law is known to exist. It supplies no transformation from the original correlated hash and recorded answer to such a coefficient. Prior checks covered passive agnostic parity, noisy parity, heavy Fourier coefficients, random matrices of fixed rank and rank-metric character sums. The finite-field factorization used above is elementary. The step beyond the [three-word calculation](removing-public-hash-rows-from-passive-replies-with-three-witnesses.md) is retaining all dependent selectors with only two right-side signs at each positive rank. Novelty is open.

Suppose a learner returns the parity direction with probability at least two thirds using at most $H$ examples on a uniform input with independent identically distributed classification errors. Errors are independent of **all** input blocks. Require the guarantee at every noise sign mean at least the displayed lower bound using $K$. Cap running time too, including on inputs outside the promise. For each stream try independent random projections of the new example space with $`l=\lceil\log_2(64H^2)\rceil`$ rows. For precision, a projection here draws a binary matrix $P$ once per trial and adds $`P^\top y`$ to each example with fresh uniform $`y\in\mathbb F_2^l`$, flipping its label by the parity of $y$.

The useful direction survives with probability $`2^{-l}`$. Given survival, the expected residual squared Fourier mass is at most $`2^{-l}`$ by pairwise independence at distinct nonzero directions and Parseval. The constant is removed. With probability at least a half the distance in total variation across $H$ examples from the independent-error law is at most $`1/8`$, by the square-root bound for one example and the product bound. The useful coefficient itself is unchanged. Therefore $`O(H^2)`$ capped trials per stream suffice for constant success on a satisfiable source. This costs

```math
 O(K^2H^2)\ \text{learner calls},\qquad
 O(K^2H^3)\ \text{ordinary observations}.
```

Charge fresh bits for every projection, conversion and replacement, polynomial binary linear algebra per sample, the learner's clock for every attempt and a tag decode and verification on every return. Decode the first block using the original capacity $t$. Reject malformed outputs and check the old signed clauses on each candidate. This verification also prevents success on a negative source. Neither the receiver nor the learner gets another answer at a chosen history. This argument admits quantum processing of classical samples. It gives no coherent example access.

As usual one can recover the original formula from $`8\binom n3`$ old clause positions and the history from the prefix. If producing the two full signed layouts, charge $`8\binom N3`$ slots per layout on the $N$ body names, along with all pin construction, completions and checks. A verified source word need not survive the particular hash that supplied an example.

## A rank that cannot just be discarded

Use four solutions on three old names, written as integers in bit order. One source keeps $`(0,1,2,3)`$, a plane, the other $`(0,1,2,4)`$, affinely independent. Each is printed by forbidding the other four assignments with proper signed clauses. The same conversions use $`K=4`$ on both.

| Active rows | Plane survivor sets | Independent survivor sets | Selector counts by rank for three auxiliary columns |
|---:|---:|---:|---|
| 0 | 1 | 1 | 1, 0, 0, 0 |
| 1 | 8 | 16 | 1, 7, 0, 0 |
| 2 | 12 | 16 | 1, 21, 42, 0 |
| 3 | 12 | 16 | 1, 49, 294, 168 |

An affine equation vanishing on three points of this plane vanishes on the fourth. At width three test the reply

```math
 b=z+h\cdot E(0)+1+\sum_{j=1}^3 (D_j)_j ,
```

where $`D_j`$ refers in order to the three nonzero words. Elsewhere use a fair reply. For independent words, after disclosing the three row constants and fixing the mask shift, the only remaining random sign beyond the shifted first character is the trace of the raw three-by-three matrix. The shift does not change its character at word zero. Any two fixed linear combinations of the rows leave this sign fair. Indeed choose a nonzero column orthogonal to both selectors and add it to one matrix column at a position where its diagonal bit changes. This involution preserves the disclosed data. The census verifies all 2,857 nonempty combination and output cells.

At width three, the exact contributions to $`\mathbb E[Z\mid m=3]`$ from ranks zero through three are

```math
 \begin{aligned}
 \text{independent} &\quad (0,0,0,1/32768),\\[0pt]
 \text{plane} &\quad (0,0,-11/8192,1/8192).
 \end{aligned}
```

For the independent points the full term has the factor $`2^{-3}`$ and all four residuals vanish with probability $`2^{-12}`$. On the plane the lower rank term even changes the sign of the total. Only the independent case with the stated reply is a positive-bias example. This test fixes the linear combinations independently of the raw matrix. A receiver allowed to inspect the matrix and compute its trace is outside this obstruction. Direct inspection of all eight assignments solves both small signed sources.

## Reproduction and limits

[Run the checker](../experiments/recovering_a_passive_parity_as_the_number_of_witnesses_grows.py) at `0900bab2a` with Python and NumPy. Through width three it verifies every auxiliary matrix factorization, the equal frame distributions, the rank averages on all residual tuples and uniform raw outputs. The comparison to force covers every active affine row list, all 1,024 tag masks and both signs by the sign identity. The signed calls include both polarities, disabled rows, inconsistent and repeated equations, both trial bits and a negative source. Of 8,832 signed checks, 1,614 pass as prescribed. The 35,328 transformations use 11,438 retained and 23,890 replacement pairs. All 128 odd supports on an eight-solution source decode, including sums involving zero. Further binary factorizations through 127 selector columns test the implementation alone.

[Lean 4.19](../lean/GrowingPassiveParity.lean) checks `GrowingPassiveParity.expand`, `oddMass` and `rankCost` for arbitrary finite sets. From the adjacent Mathlib checkout use `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/GrowingPassiveParity.lean`. Each declaration reports `propext`, `Classical.choice` and `Quot.sound`. The matrix averaging and learning reductions are mathematical arguments.

The proof pays exponentially in the witness cap in the reciprocal bias. It gives no impossibility for larger caps, no general reverse conversion and no algorithm for independently noisy parity. Constructing a suitable passive source on arbitrary public formulas is still open.
