# Changing the wire order between compressed dense scores

The classical sampler for [long sequences of dense quadratic signs](compressing-many-dense-sign-phases-under-a-true-state-tail-bound.md) can change its site order between phases. Each sign may have its own supplied order of low real cut rank. For a change of order the extra hypothesis concerns the Schmidt tails of the true state in the two endpoint orders only. The algorithm receives just the old chain and the permutation. It constructs the new chain and keeps track of the original names.

The key estimate is an upper bound on the **squared** tail of a union of overlapping regions. We first prove it and give an equality example where the two leading projections do not commute.

### A product rank and a sum of losses

For a density matrix on labelled sites and a subset $S$, let $`e_r(S)`$ be one minus the sum of the largest $r$ eigenvalues of its marginal on $S$, padding with zeros. For a pure global state this equals the squared Frobenius tail of the amplitudes at the cut. For any two subsets $`S,T`$ and positive integers $`r,s`$,

```math
 e_{rs}(S\cup T)\le e_r(S)+e_s(T).
```

The zero-tail case follows from [Cadney et al., Theorem 1](https://arxiv.org/pdf/1308.0539#page=4) by purifying and using complementary cuts. For the conversion we need the estimate with nonzero tails at the same product rank. The [work on matrix products under permutations](https://arxiv.org/pdf/2410.19541#page=2) studies rank control over all permutations. Only the two supplied orders will enter our bound.

Work on the union with common sites $A$ and private parts $`B,C`$, so $`S=AB`$ and $`T=AC`$. For leading projectors on those subsets, write $`P,Q`$ for their extensions by identities on $`C,B`$ respectively. Define $`H=P+Q-I`$ and take its positive part $`H_+`$.

**The trace cost.** For two orthogonal projections, $`\mathrm{tr}(H_+)=\lVert PQ\rVert_*`$, the sum of singular values. To see this diagonalize $`PQP`$ on the range of $P$. Each unit eigenvector $u$ of eigenvalue $`0\lt c^2\lt1`$ gives a plane with the second unit vector $`v=Qu/c`$. They span a common invariant plane since $`Pv=cu`$ and $`Qu=cv`$. Planes from different chosen eigenvectors are orthogonal. In such a plane the two projections each have rank one, $`PQ`$ has one nonzero singular value $c$, and $H$ has eigenvalues $`\pm c`$. Eigenvalues zero and one of the compression and the remaining complement give the commuting cases, with cost one only for a common retained direction.

Choose orthonormal bases $`u_i`$ of the retained space on $`AB`$ and $`v_j`$ on $`AC`$. The overlap matrix of the extended bases has the same nonzero singular values as $`PQ`$, by multiplication on the two sides by isometries. Its block for $`(i,j)`$ has entries

```math
 M_{ij}(c,b)=\sum_a\overline{u_i(a,b)}\,v_j(a,c).
```

Every summand for fixed $a$ is an outer product. Its nuclear norm is the product of the two row norms. Summing over $a$ costs at most one by Cauchy–Schwarz and normalization. Each embedded block still has this cost, so the triangle inequality gives $`\mathrm{tr}(H_+)\le rs`$. This uses the actual overlap of tensor factors. A bound on the squared singular values alone would lose the desired coefficient.

**The mass.** Write $`\rho`$ for the marginal on the union. Since $`0\le H_+\le I`$, in an eigenbasis of $`\rho`$ its diagonal weights lie in the unit interval with sum at most $`rs`$. Their weighted mass cannot exceed the sum of the largest $`rs`$ eigenvalues. On the other hand

```math
 \mathrm{tr}(\rho H_+)\ge \mathrm{tr}(\rho H)
   = 1-e_r(S)-e_s(T).
```

This proves the estimate. Purifying and applying it to complements gives the same bound on the intersection.

### Noncommuting equality

For $`d\ge2`$, take four $d$-level sites and normalize

```math
 \sum_{a,i=0}^{d-1}
 \left(\lvert a,a,i,i\rangle+\lvert a,i,a,i\rangle\right).
```

The squared normalization factor is $`2d(d+1)`$. At $`AB`$ and $`AC`$ the unnormalized marginal is $`I+(d+2)vv^*`$ with $`v=\sum_a\lvert a,a\rangle`$. At the fourth site it is $`2(d+1)I`$. Hence the two leading masses are each $`(d+1)/(2d)`$ while the union has top mass $`1/d`$. Taking both ranks one gives equality. Each extended leading basis has $d$ vectors. Their overlap matrix is $`I/d`$, so the projections do not commute and the nuclear norm cost is exactly one. The trace of $`PQ`$ is only $`1/d`$.

The [Lean checks](../lean/CrossingSchmidtSupports.lean) verify the row norm sum and the fractional mass bound given the ordered cutoff. They also retain the earlier weighted comparison. On the same plane, for $`a,b\ge1`$ with $`a+b=ab`$, the positive eigenvalue $x$ of $`I-a(I-P)-b(I-Q)`$, if present, satisfies

```math
 x^2+(a+b-2)x+1-(a+b)c^2=0,\qquad x\le c^2 .
```

Summing this weaker comparison uses squared cosines and charges $`a e_r(S)+b e_s(T)`$. The unweighted nuclear norm argument above improves it. Lean 4.19 checked all three declarations at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The two-projection decomposition, tensor overlap and physical conversion are mathematical arguments.

### Build the new order without guessing a state

Index positions from one. Write $`S_k`$ for the first $k$ old labels and $`T_i`$ for the first $i$ target labels. In step $i$, find the next requested label at position $j$ and move it to position $i$, preserving the relative order of the other labels. Skip an identity. This operation has a public matrix product of bond at most four. It uses a cyclic shift of the wires from $i$ through $j$.

At $i$ guess the moved bit $u$, emit it and store the pair consisting of $u$ and the input bit of the current site. At each intervening site emit the stored second bit and replace it with the new input bit. At $j$ check that the old input equals $u$, emit the stored second bit and close. Exactly one internal path survives on each input. Multiply the corresponding small transition matrices into the existing cores and sum the old physical bit. This obtains the amplitudes in the new order **exactly**, with crossed bonds multiplied by at most four. It preserves norm. The lookup and maintenance of the label map take at most quadratic time per conversion. The transformation represents reindexing. If implemented by ordinary adjacent exchanges the same shift takes $`j-i`$ swaps, at most $`n(n-1)/2`$ over the conversion.

After each insertion use [the rational projection sweep](compressing-many-dense-sign-phases-under-a-true-state-tail-bound.md#rational-transfer-and-length-control) in that new order. It obtains all prefix directions from the current cores and ordinary suffix contractions. Neither a leading projector of the true state nor a tensor network combining an old and a guessed target chain is required.

### Count every occurrence

Fix one conversion of an unchanged normalized state. Set

```math
 A=\sum_{k=1}^{n-1}e_r(S_k),\qquad B=\sum_{k=1}^{n-1}e_r(T_k).
```

After step $i$, every prefix of length $`l\le i`$ is $`T_l`$. A longer prefix equals $`T_i\cup S_k`$ where $k$ is the old position of the last of the $`l-i`$ remaining labels taken in their old order. These $k$ are distinct at a fixed step, and are less than $n$ for proper prefixes. Use rank $`r^2`$ at every new cut. By the union estimate each longer prefix costs at most $`e_r(T_i)+e_r(S_k)`$. Over the whole path there are at most $n$ uses of any old cut and at most $`(n-l+1)+(n-1-l)`$ uses of each target cut $`T_l`$. This pays even the skipped identities. Thus the total squared tail charge of all insertion sweeps is at most

```math
 n A + 2n B .
```

One may instead execute **each adjacent swap** as a norm-preserving update with its own sweep, paying for the extra work. During insertion $i$ a cut before the moving wire takes a prefix of the old list after deleting $`T_{i-1}`$, appended to this fixed target prefix, or is itself an earlier target prefix. A cut containing the moving wire takes a prefix of the old list after deleting $`T_i`$, together with $`T_i`$. The same union argument applies with empty-prefix cost zero. A conservative total for this variant is $`n(n-1)^2(A+B)/2`$, since each of the at most $`n(n-1)/2`$ swaps pays for every one of its $`n-1`$ cuts. This bound is for the prescribed schedule. An arbitrary sequence of adjacent swaps can be exponentially worse.

### Budget for the complete circuit

Take the [unitary sampler](compressing-many-dense-sign-phases-under-a-true-state-tail-bound.md#full-simulation-and-verification) with a polynomial list of public orders, arbitrary rational one-site gates up to scale and dense quadratic signs of bounded real cross rank in their own orders. Include conversion from the supplied initial chain if needed. Use the incoming physical label map to index each local gate. After each score step, including its local rotations, charge $`C_t`$ equal to the sum of true squared tails at rank $r$ in its own order. At each change $u$ evaluate the endpoint charges $`A_u,B_u`$ on that same true state at the change, before any further gates. This is a condition for the proof only.

Let $M$ count the scores plus the nonidentity insertions, at least one. Use rank parameter $`r^2`$ and set the scalar tolerance and spectral threshold to

```math
 \alpha=\frac{\epsilon}{128Mn},\qquad \tau=\frac{\alpha}{r}.
```

Grant [the cumulative squared-tail argument](adding-true-schmidt-tails-across-noncommuting-sign-sweeps.md) at `67a8d2617`. It allows unrelated right singular spaces at successive steps. Each insertion is an exact unitary update followed by an ordinary sweep, so its additional charge before projection is zero. Each real score still pays its panel error, local scale cost and sweep. The previous union bound on failed panels and midpoint precision budget apply with $M$ steps. A sufficient condition for complete measured TV error at most $`\epsilon`$ is therefore

```math
 \sum_t C_t +\sum_u (n A_u+2n B_u) \le (\epsilon/32)^2 .
```

In the individual-swap variant count each swap in $M$ and substitute its schedule bound. The explicit insertion has at most four parallel copies of the old bond at a cut and uses integer transitions. After the sweep each bond is at most $`32/\tau^2`$. The earlier dyadic length argument remains valid because each new uncompressed chain is made with one local insertion or one sign diagram between successive roundings. The running time is polynomial in the public description, $r$ and $`1/\epsilon`$ at fixed real cut rank. One can cap every step and reject on a failed input check. Verified mass at least $p$ on all YES, with $`\epsilon=p/2`$ and inverse-polynomial $p$, would suffice for RP as before, subject to these cut promises and an original polynomial verifier. There is no guaranteed mass on unrestricted formulas.

### Labelled tests

Run `python3 -B experiments/changing_the_wire_order_between_compressed_dense_scores.py --physical`. The [signed converter](../experiments/changing_the_wire_order_between_compressed_dense_scores.py) uses no target chain and no entangled-pair metadata. It checks the noncommuting equality by constructing and reducing the integer purification at dimensions 2, 3, 4, 8 and 16. It also checks all 21,600 cut occurrences, including identity stages, in the 720 permutations on six sites. In a separate weighted test its 21 interval moves agree with every one of 64 input amplitudes per move. The initial random generator at seed 711 allowed an all-zero last core and the reader rejected the zero vector. The reported control draws its signed entries from the six nonzero integers of magnitude at most three.

For $k$ entangled pairs, reverse the order of the pair blocks, leaving each block intact. The true Schmidt rank is two to the number of split pairs. Both endpoints have peak two, direct insertion and its individual exchanges have peak four, while going via all first sites followed by all second sites costs $`2^k`$. Checked at $`k=2,6,12,24`$. At the middle separated cut the spectrum is flat, so small discarded mass still needs exponential rank. Special knowledge of the pairs allows direct relabelling. This comparison isolates the order used by the chain converter.

On six pairs put a negative relative sign on the first pair's double-one component. The old input consists of the signed two-site factors. Ten nontrivial insertions, equivalent to 60 adjacent exchanges, peak at stored bond four and raw bond 16. They give exact measured TV zero after the following dense sign and Hadamards. Use the negative sign just at all zero, recognized by the printed [isolated-label square](sampling-a-dense-score-on-an-already-correlated-state.md#original-verifier-and-failed-controls). Before normalization the Walsh sums have magnitude 62 on the 64 labels whose pairwise XORs are one in the first physical pair and zero elsewhere, and two on all others. The checker compares all 4,096 labels to a separate integer transform.

Restore original labels before the previous low-six XOR high-six XOR 34 decoder. The 64 completions on each 577,080-clause file give masses $121/1024$, $121/512$ and zero. Dropping the permutation map instead gives $1/1024$, $1/512$ and zero. These probabilities score the entire law.

Finally, take six sites with amplitudes $`2^{31},2,3,1`$ on integer words 0, 5, 3, 14 and zero elsewhere, then normalize. Each rank-one cut has squared tail at most $`14/(2^{62}+14)`$ because of the first term. Alternate eight times between natural order and zero-based order $`(4,0,2,5,3,1)`$. Use the leading power of two for initial rescaling and the diagnostic thresholds $`\tau=\alpha=2^{-18}`$. Over 32 insertions the converter actually discards two directions and finishes at bond one. The same dense flip and Hadamards give TV below $`1.4\cdot10^{-9}`$ against direct calculation. The unique and double probabilities of the true law are within $`2\cdot10^{-10}`$ of $1/64$ and $1/32$. This sparse input has a cheap direct measurement and tests repeated nonzero approximation.
