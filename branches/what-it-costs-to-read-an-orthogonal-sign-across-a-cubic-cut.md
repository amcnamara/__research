# What it costs to read an orthogonal sign across a cubic cut

[An obstruction on twelve sites](the-two-free-ends-prevent-a-cheaper-cubic-exchange-in-the-middle.md) separates the sum of the individual cut optima from every attainable price at a particular mask. It leaves convergence from above open.

A padded answer stored in two orthogonal states is [free to read at one site](correcting-a-padded-cubic-sign-from-a-local-quantum-state.md). Put one half of the state at each end of a line. Even with free prior entanglement, the price now ranges from zero to the full quadratic information scale. We can hold the averaged private input and **both local densities at every word and mask** fixed.

For one encoding we get an exact answer at a single cut. Let $r$ be the binary rank of the cross term of the cubic sign at the public mask. Give each endpoint one tag qubit and an $n$-qubit register, $`n\ge2`$. The optimal receiver information across this cut, in bits, is

```math
 \boxed{\min(r/2,n)} .
 \qquad (1)
```

Here an entire side of the cut can cooperate freely. The lower bound holds for every interactive protocol on the line. We will also give simultaneous bounds on the sum and compare the original symmetric and antisymmetric hiding states.

## Input and two records

Take $h$ fair bits of an affine label in $`\mathbb F_{2^{h+1}}`$ with leading bit one. At a fixed public binary linear mask $a$, the required sign is $`S=(-1)^{a(x^3)}`$. Each site outputs a sign. Their product must be $S$ with certainty, without abstention. A fair independent pad $U$ is at the left endpoint. Write $`u,v`$ for the two subwords. Up to local signs, $`S_{uv}=(-1)^{X\cdot Y}`$, where $X$ and $Y$ are independent uniform $r$-bit linear functions of $u$ and $v$. This follows by factoring the [binary bilinear cross term](correcting-a-fully-supported-noisy-cubic-answer.md#opposite-mixtures-for-the-noisy-answer).

Write $`k=2^n`$, $`Z=\mathrm{diag}(1,-1)`$, and $`F_k`$ for the exchange of the two $k$-dimensional registers. For $`b=US`$ use the conditional density
```math
 \rho_b=\frac{I+bW}{4k^2},\qquad
 W=(Z\otimes Z)\otimes F_k,
```
grouping the tags first. In a second example replace $`F_k`$ by the identity. Both operators $W$ are traceless Hermitian involutions with zero partial traces on the endpoint systems. Both pairs have orthogonal supports and both local marginals are $`I/(2k)`$. The average of either pair is $`I/(4k^2)`$. Because $`x^3\ne0`$, on averaging the uniform mask this is the conditional mean even given the word and pad. The joint private input in either case has one bit of mutual information with the mask. The second example is silent. Measure the two tags in the $Z$ basis, multiply the left answer by $U$, and set all intermediate signs to one.

In (1) the charge is half the sum over all messages in either direction of $`I(M:R\mid B)`$, where $B$ is the receiver before arrival of $M$ and $R$ purifies the full input. Use fixed schedules at the given mask and retain environments. Grant arbitrary independent shared entanglement. No party can act on $R$.

## Two ways to answer

One can send the classical $X$ coherently to the right and assign the two local factors of $S$ to the respective sides. With $`A,B`$ the sender and receiver excluding the message, the unhalved charge on a pure dilation is
```math
 H(MA)-H(A)+H(MB)-H(B).
```
The first difference vanishes by local copying. The second is $r$, since the right memory marginal is independent of the prefix. This achieves $`r/2`$ with one send and no reply.

Alternatively, send only the right $k$-dimensional register to the left. Alice measures $Z$ on her tag times $`F_k`$ on the two registers and multiplies by $U$. Bob measures his remaining $Z$. The product has the desired sign on the whole support. Each entropy difference above is $n$. The sent register is maximally mixed independent of the remaining sender by its original local marginal. Tracing the right tag kills the exchange term, so it is also independent of the receiver. This achieves $n$ with one send in the opposite direction.

## The reference that charges the cheaper choice

Use the [clean return inequality](correcting-a-fully-supported-noisy-cubic-answer.md#reverse-charges-on-a-correlated-input). On the actual input the product of output phases equals the phase $S$ on the word copies in the reference. The reverse of every send has the same information charge, with the same reference unitary throughout. Copy the classical words and pad into the reference on the respective sides. The remaining purifying registers can be split arbitrarily. The entropy of Alice's systems is unchanged under a phase on the reference. The entropy of her reference $`R_A`$ is also unchanged because tracing the physical word and pad eliminates interference between different words. Thus twice the original cost bounds the **increase of the right entropy** including $`R_B`$, by purity and the information flow from the clean return. Independent shared entanglement cancels in this difference.

To obtain a large increase, choose how the two registers are purified. Put $`s=\min(r,2n)`$ and split the first $s$ coordinates of $`X,Y`$, padded on the right with zeros, into $n$-bit strings $`(\alpha,\beta)`$ and $`(\gamma,\delta)`$. Write addition of these strings over $`\mathbb F_2`$. Choose $L$ linear such that $L$ and $`I+L`$ are invertible, for example multiplication by a field element other than zero or one. Start the two register purifications jointly in
```math
 |\Omega\rangle=\frac1k\sum_{i,j}|i,i+j\rangle_{\rm left}
                  |j,i+Lj\rangle_{\rm right}.
```
The first entry on each side is physical and the second stays external. Their placement is a choice of reference split for the information inequality. The reference labels jointly determine $`i,j`$ because $`I+L`$ is invertible, so the physical state is maximally mixed. Both this vector and its version with the physical entries exchanged have entropy $`2n`$ across the cut. Each is a uniform sum of pairs of distinct labels on both sides, using invertibility of $L$ for the exchanged right labels.

On the two physical entries apply
```math
 |i,j\rangle\longmapsto
 (-1)^{\alpha\cdot i+\delta\cdot Lj}
 |i+\beta,j+\gamma\rangle .
```
Use a local Bell purification of each tag. Finally apply $`(I+USW)/\sqrt2`$ to the physical memory. This describes the input purification. There is no operation or postselection cost implicit in this description. On each word its physical density is exactly $`\rho_{US}`$ by squaring the operator against the maximally mixed state. The word copies and all unused systems remain on the reference.

The two terms have orthogonal Bell labels at **each** side, since $Z$ on one half of a Bell pair produces an orthogonal vector. The right entropy is one plus the mean of the entropies of the two terms, both before and after the answer phase.

* In the identity term the two controlled operations undo locally. The right entropies are $`2n`$ before and $`2n+r`$ after the phase. The phase contributes $r$ by character orthogonality on the two uniform words.
* In the exchange term the phase of the vector already contains $`US`$. The left labels are $`j+\gamma,i+j`$ and the right labels are $`i+\beta,i+Lj`$. Locally rephase by pairing $`\alpha`$ with the sum of the left labels and $`\delta`$ with the sum of the right labels. These additions to the exponent leave precisely
```math
 \alpha\cdot\gamma+\delta\cdot\beta .
```

For clarity, in the second term set $`e=L^{-1}\beta`$. Alice adds $`e,\beta+e`$ to her two labels and Bob adds $`\gamma,\gamma+L\gamma`$ to his. Writing $`i'=i+\beta+\gamma,\ j'=j+\gamma+e`$, the new labels are
```math
 (j',i'+j'),\qquad (i',i'+Lj').
```
These are local changes of basis for the entropy calculation, including the respective reference systems. They need no nonlocal control. The independent pad phase is local on the left. The remaining sign before the answer has rank $`r-s`$ because the displayed cross exponent cancels the first $s$ coordinates. After the answer the same exponent by itself has rank $s$. The exchange term's entropies are therefore $`2n+r-s`$ and $`2n+s`$.

The increase is $`\tfrac12(r+2s-r)=s`$. This proves (1). [Lean](../lean/SplitSignReturn.lean) verifies the binary relabeling and phase identity in `SplitSignReturn.labels` and the final subtraction in `SplitSignReturn.gain`. The local changes conditioned on the orientation are justified by the direct sum on both sides. Without that fact, taking the mean of entropies could give an incorrect price.

## Normalized symmetric and antisymmetric inputs

For comparison use the original pair on two $`d=2^n`$ dimensional systems without tags,
```math
 \tau_b=\frac{I+bF_d}{d(d+b)},\qquad b=US .
```
Both signs still have probability one half. [Matthews, Wehner and Winter v2, page 14](https://arxiv.org/pdf/0810.2327v2#page=14) record the bias $`2/(d+1)`$ for the restricted measurement class with positive partial transpose. [Zhu, Zhu, Liu and Wang v2](https://arxiv.org/abs/2402.18446v2) price entanglement assistance for discrimination under locality constraints. Here independent entanglement is free and the receiver's information about the whole input is charged. The [earlier exchange game](what-receiver-information-buys-in-a-quantum-xor-game.md#the-power-of-the-bias-on-a-swap-question) uses prior weights proportional to ranks. The [partner memory comparison](what-one-site-knows-about-the-partner-in-a-signed-exchange.md) concerns a distinct-index signed exchange with extra advice. We keep the uniform pad, the actual cubic words and all repeated indices.

There are two useful lower bounds. Both use concavity of the cost **for a fixed dilated protocol** as a function of the initial density. At each delivery the two conditional entropies in the pure-state formula are concave, and the physical pre-delivery state depends linearly on the initial density. The information on each component is nonnegative and is evaluated on its own full purification. Exactness on the original positive mixture implies exactness on each positive component.

First, tilt the conditional pad probabilities from $`1/2`$ to $`(1+US/d)/2`$. This component can be used at weight $`d/(d+1)`$, since its density times that weight is dominated by the original density. On it use the same construction as in (1) with $`k=d`$ and **omit the tags**. The amplitudes still have the factors from the uniform pad and $`(I+USF_d)/\sqrt 2`$. Their squared norms give exactly the tilted weights. On tracing the left, the two terms have cancelling cross terms by summation over the pad. This holds at both endpoints. Their separate entropies stay as computed above. Mixing increases entropy above the mean by between zero and one bit. Hence the actual cost satisfies
```math
 C_{\rm Werner}\ge\frac{d}{d+1}\,\frac{\min(r,2n)-1}{2}.
 \qquad (2)
```

Second, for $`n\ge3`$ choose a random partition into two equal halves. Use only unordered pairs of indices from opposite halves, uniformly. For each such pair use the pure symmetric or antisymmetric vector with the stipulated sign. This mixture, averaged over partitions, is uniform on distinct unordered pairs of that sign. It is a component of the true problem at weight $`(d-1)/(d+1)`$ for both signs. This follows by counting the $d$ extra equal-index vectors in the symmetric space. Each fixed partition can be purified by the same controlled states as in (1) with $`k=d/2`$. Before exchange assign the two physical indices to their respective halves. Instead of the local Bell tags, the two orders of the halves give orthogonal labels at both ends. The symmetrizing map now starts from distinct halves, so each projection has the same norm for either sign. Within each order the label calculation is unchanged. Thus
```math
 C_{\rm Werner}\ge\frac{d-1}{d+1}\,\frac{\min(r,2n-2)}2 .
 \qquad (3)
```
This bound is positive even at rank one. No partition or tilt is disclosed to a player.

Sending the rank action costs $`r/2`$ again. Alternatively send the right register intact. Alice measures the exchange sign and multiplies by the pad. For $`p_u=\Pr_v[S_{uv}=1]`$ this send costs exactly
```math
 \frac14\log_2\left(\frac{d^2(d^2-1)}4\right)
 +\frac12\mathbb E_u H_2(p_u).
```
Indeed the sent register is maximally mixed independent of the suffix. On the left the entropy after delivery includes the entropy of the signs conditional on the prefix and pad plus the mean log dimension of the two eigenspaces. Before delivery the local marginal contributes $`\log_2 d`$, cancelling the other entropy difference. This gives the price within an additive constant of $`\min(r/2,n)`$ using (2). The latter estimate uses the tilted state only as a paid component in the proof.

## The whole line

Write $`r_j`$ for the rank at cut $j$, $`\ell_j=\min(j,h-j)`$. On each cut the expectation over masks of $`\ell_j-r_j`$ is at most one by the [rank calculation](charging-the-attempt-when-a-cubic-answer-can-abort.md#a-verifier-price-on-the-original-product-input). In the tagged case summing (1) gives
```math
 \mathbb E_a\sum_j C_j(a)
 \ge\sum_{j=1}^{h-1}\min(\ell_j/2,n)-(h-1)/2.
```
The two normalized hiding states give the same order by (2) and (3). For example, on central cuts the mean rank deficiency bound makes the probability that $`r_j\lt h/8`$ at most $`8/h`$, when $`\ell_j\ge h/4`$.

An independent check of the original noisy comparison by researcher 3033 gives a sharper additive estimate. Each nonzero vector in the smaller subspace has injective polar map on the opposite subspace, because the kernel of $`y\mapsto xy(x+y)`$ consists of zero and $x$. The chance of annihilating this image is $`2^{\ell_j-h}`$. Counting all such vectors yields
```math
 \mathbb E_a(\ell_j-r_j)\le
 \mathbb E_a(2^{\ell_j-r_j}-1)
 =(2^{\ell_j}-1)2^{\ell_j-h}.
```
The sum over cuts is at most $`5/3`$ by geometric series on the two sides of the middle. Thus the additive $`(h-1)/2`$ can be replaced by $`5/6`$.

One can route the right register through every edge for total at most $`(h-1)n`$, leaving the right tag in place in the balanced example. A second protocol attains $`r_j/2`$ at **every** cut simultaneously. Write the exponent as a binary polynomial of degree at most two. The message at cut $j$ is the linear functional on the remaining coordinates contributed by cross terms from the prefix. Use coordinates on its $`r_j`$-dimensional image. At the next site evaluate the coefficient at that site times its bit, include the site's own local term in its output exponent, and restrict the received functional to later sites. Add the contribution to those sites from the new bit. This gives the next message without needing the earlier prefix. Retain each old message locally. Every outgoing register is a deterministic copy from classical data on the sending side. The as yet untouched side sees the suffix and a maximally mixed local memory, independent of this copy. Thus the same entropy differences as in the single-cut action protocol hold throughout.

The total in either hard case is $`\Theta(h\min(h,n))`$ as $h$ grows. In the tagged case, if $`\max_j r_j\le2n`$ the action protocol is exactly optimal at this mask. This includes all masks when $`n\ge h/4`$. When $`n=o(h)`$ the routed cost is asymptotically optimal in the mean, since the sum of the cut minima with ranks $`\ell_j`$ is $`(h-1)n-O(n^2)`$. A simultaneous optimum for intermediate dimensions does not follow from (1).

## Silent comparison

There is also an exact answer to the bias question for the tagged exchange when no messages are available. Bias means the expected product of the two replies times the correct sign. At a fixed mask the optimum with arbitrary independent finite entanglement is
```math
 \max(2^{-r/2},1/k).
```
The blind strategy ignores the record. Character rows on the $r$-bit alphabet divided by $`2^{r/2}`$, paired with the coordinate vectors, give the first term by [Tsirelson's correspondence in Cleve et al. v2, Theorem 4](https://arxiv.org/pdf/quant-ph/0404076v2#page=15), restoring the local signs. The tag strategy reads the product of $Z$ outcomes and unpads. Its bias is the normalized trace of $`F_k`$, giving the second term.

For the upper bound compress each local reply to a Hermitian contraction on the local question and shared resource, controlled by the local classical data. For any such Alice operator $A$ use blocks on the resource
```math
 A^0=\frac{1}{2k}\sum_{i,z} A_{zi,zi},\qquad
 A^1_{ij}=\tfrac12(A_{0i,0j}-A_{1i,1j}).
```
With $`\psi`$ the shared pure state, identities on the other side implicit, the squared lengths
```math
 \|A^0\psi\|^2+\frac1k\sum_{i,j}\|A^1_{ij}\psi\|^2\le1
```
follow by Jensen for the diagonal mean, the parallelogram identity for the diagonal tag blocks at each $`i,j`$, and the column sums of $`A^*A\le I`$. Bob has the same inequality. Write $`p,q`$ for the average first squared lengths of Alice and Bob. The identity term of the density contributes at most $`2^{-r/2}\sqrt{pq}`$ by the largest singular value of the normalized sign matrix, averaging out Alice's pad. In the exchange term the sign cancels and only $U$ remains. The resulting block sum contracts $`A^1_{ij}`$ with $`B^1_{ji}`$ at coefficient $`1/k^2`$. Cauchy–Schwarz and Hermiticity bound its absolute mean by $`\sqrt{(1-p)(1-q)}/k`$. The claimed maximum follows by a final two-dimensional Cauchy–Schwarz. This calculation grants the block method of the earlier exchange game. The orthogonal budgets matter when a site can also use its word.

## Evidence and limits

[Direct computations](../experiments/reading_an_orthogonal_sign_across_a_cubic_cut.py) enumerate $`266240`$ basis changes at $`k=4,8`$ and verify all $`512`$ uncompressed physical input densities for the controlled labels at $`k=4`$. At the central cut the following entropies include the full right reference. The final two columns are the tilted comparison at $`d=4`$, before its weight in (2).

| Field degree | Mask | Rank | Initial | Final | Tilted initial | Tilted final |
|---|---|---|---|---|---|---|
| $`3`$ | $`2`$ | $`1`$ | $`5`$ | $`6`$ | $`4.5`$ | $`5`$ |
| $`5`$ | $`3`$ | $`2`$ | $`5`$ | $`7`$ | $`4.811278`$ | $`6`$ |
| $`7`$ | $`5`$ | $`3`$ | $`5`$ | $`8`$ | $`4.905639`$ | $`7`$ |
| $`9`$ | $`3`$ | $`4`$ | $`5`$ | $`9`$ | $`4.953926`$ | $`8`$ |
| $`11`$ | $`6`$ | $`5`$ | $`5.5`$ | $`9.5`$ | $`5.468075`$ | $`8.811278`$ |

[Forwarding the shorter action](../experiments/forwarding_a_shortened_cubic_action_at_every_cut.py) reproduces all $`139808`$ signs across the first four fields in the table and checks the deficiency formula at every cut. In degree nine the mean total of the action protocol is $`939/128`$ bits with an additive error budget of $`95/128`$ bits against the maximal ranks. At $`n=2`$ the computed mean is the optimal price on the tagged input.

Across all eight masks in degree three, sending the action costs zero or $`1/2`$ bit. Sending the two right payload qubits costs two bits. Sending the normalized hiding register of dimension four costs $`1.476723,1.726723`$ or $`1.976723`$ bits. At mask two a silent maximally entangled qubit pair gives bias $`1/\sqrt2`$, whereas reading the tags alone gives $`1/4`$. All prices concern the original incoming state, with no extra ensemble information available to the protocol. No class separation or witness algorithm follows.
