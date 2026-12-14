# Charging only the changed interval in a Schmidt order conversion

The [whole-sweep conversion](changing-the-wire-order-between-compressed-dense-scores.md) passes the unequal-rank check. Its union bound is sharp even at arbitrarily small, unequal tails. A different implementation can avoid paying for many cuts by preserving completed prefixes and carrying the remaining exact matrix into a single boundary site.

## Check by concatenation

Write $`e_r(S)`$ for the sum of the marginal eigenvalues after the first $r$ on sites $S$ of the true normalized state. For $`S=AB`$ and $`T=AC`$ use disjoint site groups $A,B,C$. Take leading subspaces of dimensions at most $r,s$ on $S,T$. Extend their basis matrices to the union by the respective identities, obtaining isometries $U,V$. The projections $`P=UU^*`$ and $`Q=VV^*`$ may fail to commute.

Put $`W=[U\ V]`$. The positive spectra of $`WW^*-I`$ and $`W^*W-I`$ are identical. The latter matrix has zero diagonal blocks and off-diagonal blocks $`U^*V`$ and its adjoint. Thus the positive part of $`P+Q-I`$ is a contraction whose trace is the nuclear norm of $`U^*V`$. For each pair of original basis vectors, the corresponding overlap block factors as a product of two matrices with Frobenius norms one, by contraction of the common index of $A$. Its nuclear norm is at most one by Cauchy–Schwarz against an arbitrary contraction. Embedding and summing blocks costs at most $rs$. In the eigenbasis of the union marginal this positive part has diagonal weights in $`[0,1]`$ of total at most $rs$. Its expectation is therefore bounded by the sum of the leading $rs$ eigenvalues. Taking expectations of $`P+Q-I`$ gives

```math
 e_{rs}(S\cup T)\le e_r(S)+e_s(T).
```

## Equality and small losses

Start with the [symmetric equality state](changing-the-wire-order-between-compressed-dense-scores.md#noncommuting-equality) on $A,B,C,D$ and give $C,D$ one extra letter $d$. For $`d\ge2`$ take the unnormalized amplitudes

```math
 \sum_{a,i=0}^{d-1} (|a,a,i,i\rangle+|a,i,a,i\rangle)
 +\sum_{a=0}^{d-1}|a,a,d,d\rangle.
```

The leading vectors on $AB$ and $AC$ are still the diagonal sums on the first $d$ symbols. With $v$ the corresponding unnormalized sum on each space, the Gram matrices are $`I+(d+3)vv^*`$ and $`I+(d+2)vv^*`$. On $D$ they give $`2(d+1)`$ repeated $d$ times and one $d$. The extended leading bases have nonzero overlap singular values $`1/d`$, so the projections do not commute. The two losses are $`d^2-1`$ and $`d^2+d-1`$ in units of the total mass $`2d(d+1)+d`$. The union loss is their sum.

Tensor an unnormalized diagonal pair of dimension $r$ between private sites of $B,D$ and a pair of dimension $s$ between private sites of $C,D$. The nonzero normalized marginal spectra repeat $r$ and $s$ times respectively with masses divided by those same factors. The union spectrum repeats $rs$ times with that divisor. Thus equality holds at arbitrary positive ranks. Removing one position at the union loses another $`2(d+1)`$ units out of $`rs(2d(d+1)+d)`$. The integer check at $`(d,r,s)=(2,2,3)`$ gives $`18+30=48`$ out of 84 and a loss of 54 at rank five.

For small tails use instead the following five amplitudes, with integer $`K\ge 2`$.

```math
 K^2|0000\rangle+|1100\rangle+|1010\rangle+K|0201\rangle+2K|0022\rangle.
```

Before adjoining the same two pairs, the marginal on $AB$ has one block on $`00,11`$ and remaining nonzero entries $`1,K^2`$. On $AC$ the remaining entries are $`1,4K^2`$. The respective blocks are

```math
 \begin{pmatrix} K^4+4K^2&K^2\\ K^2&1\end{pmatrix},\qquad
 \begin{pmatrix} K^4+K^2&K^2\\ K^2&1\end{pmatrix}.
```

Each has one eigenvalue strictly between zero and one and the leading eigenvalue of its marginal. Both leading vectors have two positive components, hence the two nonzero singular values of the extended overlap are strictly between zero and one. The union loses $`5K^2`$ by direct reduction on $D$. The individual losses together lie strictly between $`5K^2+2`$ and $`5K^2+4`$ out of $`K^4+5K^2+2`$. Thus the ratio approaches one at vanishing tails. Interchanging $B,C$ shows that neither coefficient can be decreased with the other fixed. After adjoining the pairs a rank of $`rs-1`$ loses at least $`1/(rs)`$ of the normalized mass. These cuts can occur in the insertion schedule by changing block order $`A,B,D,C`$ to $`A,C,D,B`$. Immediately after inserting $C$ the first three blocks are $`A,C,B`$. Encode letters in binary with unused strings at zero amplitude. This is a sharpness claim on the specified cuts, without a bound on every internal bit cut of these examples.

## An interval sweep

Use one-based indexing. At stage $`i=1,\ldots,n-1`$ move the next requested wire from current position $j$ to $i$ by the [original exact rotation](../experiments/changing_the_wire_order_between_compressed_dense_scores.py). Use the [rational span calculation](compressing-many-dense-sign-phases-under-a-true-state-tail-bound.md#rational-transfer-and-length-control) only at cuts

```math
 i,\ldots,b,\qquad b=\max(i,j-1).
```

Include one cut for an identity stage so that its prefix is ready for later use. At the start use the Gram matrix of the already completed prefix of length $`i-1`$ and identity carry on that bond. After cut $b$ multiply the remaining carry into site $`b+1`$ exactly. Leave subsequent sites untouched.

The completed prefix is a product of the original rounded basis matrices. Its Gram stays within the required half-unit bound since no later insertion changes it. The suffix Gram at each active cut still contracts the original remaining cores of the rotated chain. These are exactly the two inputs to the local projection proof. Changed bonds are all projected and the boundary multiplication leaves later bonds unchanged. Hence the stored widths are bounded by the larger of the incoming width and $`32/\tau^2`$, with at most a factor four during rotation. At completion every proper bond has been processed.

For bit lengths, give each core one common denominator. Sum over cores the bit lengths required by the denominator or largest absolute numerator, taking the larger for each core. The rotation only copies entries or inserts zeros. Each left inverse uses a Gram built from rounded prefix bases and the new rounded columns. Its common denominator and numerators have polynomial bit length by the dyadic grid and determinant bounds, independent of the incoming unrounded suffix. Each output core through site $b$ in the interval is rounded. Only the boundary core takes an unrounded product. Its height is at most the **sum** of the incoming heights on sites $i$ through $`b+1`$ plus a polynomial for the inverses and logarithm of the number of paths. The number of paths is at most a polynomial bond bound raised to $`O(n)`$. Thus total height grows additively over polynomially many insertions. Intermediate contractions and the bounded powering test have polynomial bit cost as before.

## Which old cuts are paid

Write $`S_k,T_i`$ for the old and target prefixes. Number the original wires in old order. For stage $i$ let $`L_i`$ be the increasing list of remaining wires before the requested one, and $`L_i^-`$ this list with its last member dropped if present. The first charged cut is $`T_i`$. Each further cut is $`T_i\cup S_k`$ for one successive $`k\in L_i^-`$. The last member of $`L_i`$ goes to position $j$, just beyond the final changed bond. A sufficient total squared-tail budget at rank $rs$ for this conversion is

```math
 \sum_{i=1}^{n-1}\left(e_s(T_i)+
 \sum_{k\in L_i^-}\big(e_s(T_i)+e_r(S_k)\big)\right).
```

For the [full circuit comparison](changing-the-wire-order-between-compressed-dense-scores.md#budget-for-the-complete-circuit) one may set both endpoint ranks equal to its common parameter. Substitute this expression for the conversion charge, counting even identity stages in its step count for the threshold and precision. There are no more than $`n-1`$ projections per stage and no last-site rounding here. The [squared-error recurrence](adding-true-schmidt-tails-across-noncommuting-sign-sweeps.md) applies to each such projection. Other hypotheses and the panel failure bound are unchanged. This changes a sufficient simulation promise. It supplies no lower bound on verified SAT mass.

## Repeated and avoidable charges

Take a pair of two-bit registers $B,D$ with diagonal amplitudes $`K,K,1`$ at labels zero through two. Append a Bell pair $X,C$ and $h$ zero bits. Target $C$, all zero bits, $X$, then interleave $B,D$ from the least significant bits. At rank two the old order loses $`\delta=1/(2K^2+1)`$ only just after $B$. The target has zero tails since the cut between the paired bits has just a two-by-two amplitude matrix. At each of the first $`h+1`$ insertions, the cut after the displaced $B$ splits the Bell pair too. It loses $`\delta`$ at rank four. Even this local schedule can pay a linear number of repetitions in its sum of true tails. This need not reflect the actual accumulated error.

Conversely reverse $h$ product bits before an untouched pair of three-bit registers with diagonal amplitudes $`K,K,1,1,1`$. At rank two each of the five internal cuts of that suffix loses at most three units by dropping the last three terms. The interval budget charges them only once. Full sweeps each pay at least one unit at rank four in the middle of the suffix, for at least $`h-1`$ units. At $`h=512`$ and $`K=2048`$ these costs, divided by 8,388,611, are on opposite sides of $`1/65536`$, the squared budget for accuracy $`1/8`$ absent other tail charges. This compares the two proofs of accuracy and leaves other simulation strategies open.

Run `python3 -B experiments/checking_crossing_orders_on_the_changed_interval_only.py`. The [check](../experiments/checking_crossing_orders_on_the_changed_interval_only.py) verifies the Gram identities and all 60,948 interval projections across the 5,040 orders of seven sites. On the first family with $`K=64`$ and three zeros, the original and local converters use 48 and 27 projections respectively. Local measured TV is below $`8\cdot10^{-13}`$ at threshold $`1/4096`$ and below .000123 at $`1/32`$. With 63 zeros the local run uses 327 cuts and discards two directions at the latter threshold. These are diagnostic thresholds. On the second family the 14-site replay processes 34 cuts versus 91 full-sweep cuts. The 512-bit comparison uses the exact suffix spectrum.
