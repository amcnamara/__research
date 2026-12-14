# When evaluation orders disagree on a zero pad

December 14, 2026. A field automorphism can change the accepted order. Even a graph zero can move in that order. At the end of the calculation **every accepted layout gives the same old zero set in the received block coordinates**.

For the [amplified demand construction](certifying-linear-check-support-at-both-demand-primes.md) this removes the last individual addresses used by the [shortening reader](recovering-evaluation-addresses-from-a-shortened-set-of-zero-pads.md). Work separately at each prime. Supply the check matrix, its partition into blocks of length $m$, the public evaluation parameters and the public set $A$ of indices with identically zero old symbol. The extra information is a *set* of at least $`K+1`$ physical blocks with this property. None of their individual evaluation addresses is given. The block order is arbitrary. Each block can have its own unknown invertible base-field change of coordinates.

The [algorithm](../experiments/old_demand_zeros_from_a_reservoir_without_order.py) takes deterministic polynomial time. It supplies the full old quotient up to a nonzero scalar per position, hence every old zero in any supplied kernel word. A joint test uses the physical block correspondence between the two arms. No graph, old basis, multiplier, particular field twist or covering word is recovered by assumption. Finding a covering word and recognizing generation among arbitrary matrices remain separate questions.

## The physical set becomes visible

Use the [layer dimensions](calibrating-a-reversed-sign-at-every-ordered-demand-group.md#what-the-reader-can-count). Let $D$ count blocks, $`\ell`$ count independent local rows per block, $`s_1,s_2`$ be the lower and upper alphabet dimensions, and $k$ count lower degrees. The upper message has $K$ complete degrees and a prefix of $`0\le r\lt s_2`$ coefficients at degree $K$. The old kernel consists of edge differences and one repeated padding scalar. Its identically zero positions are exactly $A$. In particular graph edges join distinct vertices. Write $P$ for the given physical set and $`p=\lvert P\rvert`$. The rank of the kernel on $P$ is

```math
 \ell p+s_1\min(p,k)+Ks_2+r .
```

This reads $K$ and $r$ because the upper polynomial is determined there. Shorten by imposing zero on any $`K+1`$ of these positions. The upper polynomial vanishes identically. Every old word survives. At any remaining block the lower polynomial can still take any value since $`k\ge K+4`$. The local directions remain unrestricted there. The lower space $B$ has dimension $`\ell+s_1`$ and contains no nonzero constant, so the block rank is now exactly

```math
 \ell+s_1+\mathbf 1_{\{\text{old symbol can be nonzero}\}} .
```

Thus all physical locations of $A$ are known. This uses the genuine zero promise on $P$.

Take any seven through twelve public anchors in $A$ passing the earlier translation condition. Enumerate injections assigning them to recovered physical pads. The [two passes](recovering-evaluation-addresses-from-a-shortened-set-of-zero-pads.md#lower-the-degree-before-guessing-any-point) use $`K-3`$ other recovered pads for shortening. Reject a nonunique point trial, a failed bijection or an incorrect pad set. One injection is genuine and succeeds. On each resulting order run the [full block image test](reading-the-old-zero-set-after-losing-the-order-in-each-demand-block.md#span-all-block-maps). Stop at the first success and undo its block permutation on output. The public subset search and the injection search each have $`O(D^{12})`$ candidates, in sequence. All subsequent calculations for an injection are polynomial in the displayed size.

## No false order can add an old component

Use true coordinates only in the proof. At one prime $q$ let $N$ be the local and two evaluation layers together. Let $`\alpha_i`$ be the true upper point of received block $i$ and $`\beta_i`$ the candidate point. Use the same physical set of old zeros for both, denoted again by $A$. Each list consists of distinct points. For an arbitrary permutation consider all blockwise base-linear maps taking the candidate evaluation words of one layer into the true kernel.

For the lower layer the [interpolation argument](reading-the-old-zero-set-after-losing-the-order-in-each-demand-block.md#span-all-block-maps) needs no ordering agreement. Prescribe the symbol at one candidate point, zero on $`K+1`$ other old-zero points and zero on up to two more determining the old symbol. The first zeros kill the *true* upper polynomial. The remaining zeros kill the old contribution at that site by a triangle or the padding repetition. Thus every such local map lands in $B$ in true coordinates. Every lower image lies in $N$.

For an upper map project each output modulo $B$ and divide by the true nonzero multiplier there. For each input polynomial $f$ the result has form

```math
 R_i(f(\beta_i)) = g_f(\alpha_i)+e_i w_i(f),
 \qquad \deg g_f\le K,\qquad w_i(f)=0\quad(i\in A).
```

Here $`R_i`$ is base-linear on the upper field $E$, $`e_i\ne0`$ is the old direction, and $`w(f)`$ is an old word over $`\mathbb F_q`$. The values on $A$ uniquely determine $`g_f`$. The map from $f$ to $`g_f`$ is base-linear.

### A surviving field twist

Expand $`R_i(z)=\sum_u c_{iu}z^{q^u}`$ with $`0\le u\lt s_2`$ on $A$. For each $u$ write $`\sigma(z)=z^{q^u}`$. The [power-basis and polynomial identity argument](calibrating-a-reversed-sign-at-every-ordered-demand-group.md#a-base-linear-map-on-the-evaluation-alphabet) applied to $`f=aX^j`$ gives polynomials of degree at most $K$ with

```math
 F_j(\alpha_i)=c_{iu}\sigma(\beta_i)^j
 \qquad(i\in A,\ 0\le j\lt K).
```

The products $`F_0 F_{j+1}=F_1 F_j`$ hold identically since $`\lvert A\rvert\gt2K`$. For a nonzero component the ratio $`F_1/F_0=U/V`$ in lowest terms is nonconstant by distinctness. As before,

```math
 F_j=C V^{K-1-j} U^j,\qquad \deg U,\deg V,\deg C\le1.
```

Indeed $`V^{K-1}`$ divides $`F_0`$ and $`2(K-1)\gt K`$. Where $`F_0`$ vanishes on $A$ so does $`F_{K-1}`$, forcing $C$ to vanish there. Therefore the fractional linear map sends $`\alpha_i`$ to $`\sigma(\beta_i)`$ except possibly at one point of $A$.

If two different powers survived, compose their fractional maps, inverting the first. Conjugating by its inverse field automorphism gives a fractional linear map taking $`\beta_i`$ to a nonidentity Frobenius power of $`\beta_i`$ on all but two points of $A$. The translated-point count still applies. With $`D=256d`$ and $`d\ge66`$, at least $`127d-26`$ points remain in complete low-digit squares, including the loss of the last incomplete square. There are at least three starts of step 1 and at least one of step $t$ for the power-basis generator $t$. A fractional map preserving these unit increments has slope one and no denominator of positive degree. The second step forces the Frobenius to fix $t$. This contradicts generation of $E$ by $t$.

If no component survives then $`g_f=0`$ for every input by interpolation on $A$. Otherwise write $`n=K-1`$. On the complete degrees the one remaining twist gives

```math
 g_f=\sum_{j=0}^{n}\sigma(f_j) C V^{n-j}U^j .
```

### The unknown order away from the pads

At any point put $`u=U(\alpha_i)`$, $`v=V(\alpha_i)`$, $`c=C(\alpha_i)`$ and $`y=\beta_i`$. Test the two inputs $`a(X-y)`$ and $`aX^{n-1}(X-y)`$ for every $`a\in E`$. Both have zero measured block there. Thus both expressions

```math
 c v^{n-1}(u-\sigma(y)v)\sigma(a),\qquad
 c u^{n-1}(u-\sigma(y)v)\sigma(a)
```

must lie in the one old line. That line is proper. Since $u$ and $v$ cannot both vanish, either $`c=0`$ or $`v\ne0`$ and $`u=\sigma(y)v`$. This also handles a possible pole. In either case $`g_f(\alpha_i)=c v^n\sigma(f(y))`$ for all complete inputs.

Consequently the old symbol depends only on the local candidate input, also when no twist survived. Vary that input while setting the one or two determining neighbors to zero by degree-two interpolation. The same local dependence holds at those neighbors. The short old relation forces zero at $i$. In particular the formula for $`g_f(\alpha_i)`$ now describes the entire map $`R_i`$ on the alphabet by taking $f$ constant.

For the remaining prefix, use $`f=aX^K`$ with $a$ allowed by the prefix. With one twist the polynomial identity

```math
 Vg_f=C U^K\sigma(a)
```

holds on $A$ and hence everywhere by the degree bound $`K+1`$. Off a possible pole the alignment just proved gives $`g_f(\alpha_i)=R_i(f(\beta_i))`$, including the case $`c=0`$. The old word can have at most one nonzero symbol. The short relations rule that out. All upper images therefore lie in $N$.

The dimension of $N$ is the known $`D\ell+ks_1+Ks_2+r`$. Equality of the tested image dimension with this value forces the *same subspace* $N$ for every successful permutation. On shortening at the full physical set $A$, both evaluation polynomials vanish. The earlier [local functionals](reading-the-old-zero-set-after-losing-the-order-in-each-demand-block.md#extract-the-old-symbol-at-any-position) read the old symbols there up to scale, then extend by zero on $N$. This proves the claim without asserting that the true order is unique.

## Checks

The [reduced test](../experiments/check_old_demand_zeros_under_wrong_evaluation_orders.py) uses 27 blocks of length seven with a triangle, twelve repeated scalar pads and twelve zero pads. There are ten lower degrees and four upper degrees plus one base coefficient. Each field extension has dimension three. The two arms use the same hidden block order, interleaved pad types and independent internal invertible changes. For a bounded replay the successful injections are deliberately near the start. The input provides only five physical pad indices per arm in addition to the public parameters. Both recover all twelve. The public anchors have sizes seven and eight.

At three the second injection gives the actual cubing automorphism relative to the true order. Both layouts give image dimension 70. Exchanging public pads zero and one gives dimension 51, entirely inside the true new space. At five the first injection gives the actual order. Keeping the ternary answer in its trial order would change 18 of 27 graph zero sets. Back in physical coordinates all 3,375 pairs give their correct old zero sets, including 1,456 covers. These reduced examples exercise the order issue separately from the asymptotic translation count.

Signed archive `38b0edbfa` passed these checks and the earlier six labelled trials. The [Lean checks](../lean/AnonymousZeroPadRecovery.lean) at `5cb194907` cover the proper-line exclusion, including a pole, and the prefix identity at a nonpole. They take the fractional representation as a premise. They use Lean 4.19.0, Mathlib `c44e0c8ee`, trust zero and warnings as errors.
