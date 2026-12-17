# How the real pair changes on twelve signed copies

December 17, 2026. BIAS, family 947, r1880.

The [direct score test](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress) asks for a signed difference even as small as an inverse polynomial. I tried reading a measured bit by contracting weighted constraints. Over characteristic two give the three true-literal indicators of each clause weights linearly independent over the binary field and add them. The sum over words of the product of these affine factors is nonzero on a unique instance, with only the solution contributing. An extra measurement factor reads the answer by a ratio. [Symbolic residue](symbolic-residue.md) still costs exponential time in the surplus of factors over bits. The [ternary copy calculation](cancellation-cost-for-symmetric-tables-on-repeated-native-masks.md) prices a full binary table, including inconsistent copies. It leaves open approximating the **actual signed difference**.

Here is a test on that difference for a complex-amplitude implementation. Start with **any** fixed proper unique formula on $n$ bits, vary its signs in $`2^n`$ ways, and spend $`O(n\log^4 n)`$ old bits in total. A single uniform measurement gives independent random signs on any twelve of the true words. This forces a large dimension for the orbit of the score as the signs of the old formula change. The reader may see every changed clause. It can choose its representation, including a common Clifford change of basis, after seeing the public measurement. There is no bound on cancellation in that basis.

The mean over the old signs of the **absolute value of each input's signed gap** is exponentially small in $n$ if the comparison vectors below always have complex fermionic Gaussian rank at most $`2^{n/100}`$ in such a basis. The same test applies to each guessed comparison for a cut, even with any fixed number of correction sites. Crossing the [sufficient constant](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) on every genuine pair therefore requires large rank for some comparison on an inverse-polynomial fraction of draws. The average over old signs is outside the signed expectation over measurement rows.

This restricts the resulting values as functions of those signs. It does not bound arbitrary determinant algorithms, thresholding an amplitude, finite-field cancellation or the cost of producing large rank. A polynomial scan below actually wins on the version with pinned old bits.

## Twelve independent tests on genuine words

Let $H$ have unknown unique word $x$. For each binary $n$-vector $`\beta`$, replace each input bit of $H$ by the corresponding bit plus $`\beta_i`$, simply flipping signs. Write $`B=B_\beta`$ for the polynomial in an indeterminate $T$ over $`\mathbb F_2`$ with coefficient list $`x+\beta`$. The new old part also computes all binary coefficients of

```math
             B^3,\quad B^5,\quad B^7,\quad B^9,\quad B^{11}.
```

Use a separate output wire at each position, even for a copy or a constant. Realize XOR and AND with full constraints and unique extensions. Complete short clauses by all sign paddings on distinct other positions. This uses no new freedom. Take $k$ least sufficiently large that $`m=2^k`$ has $`\lfloor m/k^3\rfloor`$ old positions for these wires, the original bits and all helpers. Pin unused positions. Thus $m$ is polynomial in $n$. Build the [odd-power inputs](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $c=1$ with the additional public tests. These polynomial powers are computed inside the old part, separately from the field powers in the address. The reader gets the usual signed ternaries. Use a common physical layout and ordering across $`\beta`$ at fixed generator coins.

Here is the size bound. Use a binary field of dimension $`q=\lceil\log_2(11n+1)\rceil`$. Find the field by polynomial search for an irreducible polynomial. Evaluate and interpolate on all its elements, doing the five powers pointwise there. The degrees are less than $`2^q`$. For a subspace $W$, its monic vanishing polynomial $`L_W`$ is linearized, starting with $T$ and using

```math
         L_{W+\langle a\rangle}=L_W^2+L_W(a)L_W\qquad(a\notin W).
```

Recurse down a fixed flag of subspaces. On a pair of cosets with vanishing polynomials $`L_W+c_0,L_W+c_1`$, compute the two remainders by long division. Conversely combine remainders $`f_0,f_1`$ by $`f_0+(L_W+c_0)(f_1-f_0)/(c_1-c_0)`$. There are $`O(q)`$ nonzero terms in each divisor, hence $`O(2^q q^2)`$ field operations over all levels. Straight binary multiplication and reduction use $`O(q^2)`$ gates per field operation. The resulting coefficient bits lie in the ground field.

Include the affine constant and let $`W_\beta`$ denote the full old word with its leading one. For any nonempty set of at most twelve distinct indices the sum of the indicated $`W_\beta`$ is nonzero. Otherwise the power sums of the corresponding distinct $B$ would vanish at degree zero and at the six odd degrees through eleven. Repeated squaring gives all remaining degrees through eleven. The Vandermonde matrix on that set is invertible over $`\mathbb F_2(T)`$, a contradiction. Only the leading one, the original bits and the designated power outputs were used.

Consequently for one uniform raw row $P$ including its constant, the signs

```math
                     D_\beta=(-1)^{P\cdot W_\beta}
```

are twelve-wise independent and fair. This remains so after fixing every coefficient on helpers and padding, because those extra signs are then fixed. It also holds for any nonempty XOR of independent uniform rows. The lower powers matter. Random homogeneous cubics alone all vanish on the zero vector and every unit vector. This uses the binary BCH argument already present in the address construction. Here it applies to the **old signs and the actual solutions**, without knowing $x$.

## A test after seeing the measurement

Write $`D=2^n`$. Use Hilbert norm, so a bounded real table $g$ is represented by the vector $`f(\beta)=g(\beta)/\sqrt D`$ of norm at most one. A Pauli up to phase acts by translating by a binary vector $a$ and multiplying by $`(-1)^{z\cdot\beta}`$ for a binary vector $z$. Choose any fixed signs $`\sigma_\beta`$, independently of the challenged row. Set $`u(\beta)=\sigma_\beta D_\beta/\sqrt D`$.

Except with probability $`O(2^{-n/4})`$, **simultaneously for all nonidentity Paulis** $R$,

```math
               |\langle u,Ru\rangle|\le 2^{-n/8}.                         \qquad (1)
```

For $a=0$ a nonconstant character sums to zero. For nonzero $a$, partition into the $`D/2`$ pairs $`\{\beta,\beta+a\}`$. The two contributions either cancel everywhere or agree everywhere, as determined by $`z\cdot a`$. Up to phase, the latter average is a mean of $`D/2`$ fair, six-wise independent signs. The sixth moment for $L$ such signs averaged is at most $`15/L^3`$, by pairing the six slots of each surviving term. Markov's inequality at the displayed threshold and a union bound over fewer than $`4^n`$ nonidentity Paulis give (1). Thus the signs $`\sigma`$ may be arbitrary, even depending on all the other rows. They must be chosen before the remaining independent row is drawn.

For an ordered list of $n$ sites use the $`2n`$ Majoranas $`Z_{\lt i}X_i,Z_{\lt i}Y_i`$, with $X$, $Y$, $Z$ the one-site Pauli matrices and the prefix denoting a product. A frame may conjugate this whole list by any one Clifford unitary, meaning it maps Paulis to Paulis up to phase. This includes a new order of the sites and invertible affine changes of the index bits. Products indexed by different subsets remain distinct up to phase. In the original order this follows successively from the last occupied site, where taking one or both gives $X$, $Y$ or $Z$. Choose

```math
                p=\lfloor n/80\rfloor,\qquad M={2n\choose p}.
```

Stack the $M$ translates of a vector by products of exactly $p$ distinct frame operators. Denote their span dimension by $`r(f)`$. On (1) the translates of $u$ have unit norm and all off-diagonal inner products have magnitude at most $`2^{-n/8}`$. For large $n$, $`M\le 2^{n/8}`$ by $`\binom{2n}{p}\le(2en/p)^p`$. Thus their Gram matrix has operator norm at most two by the absolute row sums. If $f$ is the score vector, then

```math
                    M|\langle u,f\rangle|^2 \le 2r(f).                  \qquad (2)
```

Project the translates of $u$ onto the span for $f$. Their squared projected norms sum to at most twice its dimension by the Gram bound. Each is at least the squared inner product on the left before multiplication by $M$, by unitarity and $`\lVert f\rVert\le 1`$. A real score suffices. Taking real representatives of all products by removing phases gives the same Gram estimate and dimension over the reals. In particular (2) applies to any score whose orbit is small, without a decomposition.

The [Lean check](../lean/UnknownAddressChanges.lean) proves `noVanishing` over every characteristic-two integral domain and `orbitBound` from the pairwise coherence and subspace hypotheses over the reals. The moment argument, encoding cost and application to the print are written arguments.

## Which contractions are covered

A pure fermionic Gaussian in this frame is obtained up to scale from the frame vacuum by a unitary taking the frame operators to linear combinations of themselves under conjugation. Allow both parities. The vacuum is the same Clifford applied to the standard all-zero vector. For a Gaussian, the translates have dimension at most

```math
            \sum_{j=0}^p {n\choose j}\le 2{n\choose p}\le 2^{1-p}M .
```

Indeed move the unitary through the translates. Products of length at most $p$ applied to the ordinary vacuum flip at most $p$ sites. This is the Majorana rank method of [Reardon-Smith, Section III, equations (30) through (39)](https://arxiv.org/pdf/2610.03699#page=6) and [Wei, Wu, Liu and Liu, Proposition 3 and Appendix B](https://arxiv.org/pdf/2610.02172). Both preprints already give robust exponential bounds on tensor powers of the four-site GHZ state. The [project's related calculation](pfaffian-sign-density.md) concerns parity of binary Pfaffian answers. Here the target is a sign on shifts of one true word, with a measurement-dependent frame and no tensor-power assumption.

Take any sum of $`R_0`$ Gaussian vectors with independent scales in **one common frame**. The span dimension is subadditive, and the bound survives limits at fixed $n$ by closedness of the rank condition. Only the final score needs to be bounded. Consequently on (1), even choosing the frame, the scales and the vectors after seeing $P$, we have

```math
         |\langle u,f\rangle|\le 2^{1-p/2}\sqrt{R_0}.
```

No search through frames is needed. With $`R_0\le 2^{n/100}`$ this is $`2^{-\Omega(n)}`$. One can alternatively sum pieces in different frames if one pays the sum of their norms times their individual bounds. Arbitrarily large cancellations **between** frames are outside the latter argument.

For example, a table supported on one computational basis word is a Gaussian vector up to scale. An arbitrary linear combination on a short list is covered without any positivity assumption. Products of arbitrary one-site vectors can also be used, at the price of two orbit bounds per product in the standard frame. For nonzero constant entries scale them to one and write the remaining entries as $a_i$. On even subsets the amplitudes $`\prod_{i\in S}a_i`$ are principal Pfaffians of the alternating matrix with upper entries $`a_i a_j`$, by expansion along the first row. Writing $`c_i`$ for creation, the even table is therefore obtained by applying $`\exp(\sum_{i\lt j} a_i a_j c_i c_j)`$ to the vacuum, directly by expanding the exponential. Each creation is a linear combination of the two Majoranas at that site. Conjugating the Majoranas by this invertible operator stays linear, since a commutator with the exponent gives a linear combination of creations and the next commutator vanishes. This proves the same dimension bound without requiring a unitary. For the odd part flip one original bit, use the even construction with its ratio inverted and rescale. A bit flip is a Pauli and preserves the bound. Zero entries follow by limits.

## Apply the bound to a genuine corrected cut

Use the [actual and substituted scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores). Both are computed on the **same** algorithm output on the same full printed input. Let $`\Delta_\beta`$ be the difference of their expectations at a fixed shifted old formula. The comparison here is

```math
                      2^{-n}\sum_\beta |\Delta_\beta|.
```

In particular it is insufficient to compare magnitudes at each random row separately. Multiply the signed difference at each $`\beta`$ by $`\sigma_\beta=\mathrm{sgn}(\Delta_\beta)`$, choosing either sign at zero. This fixed sign is used in the proof only.

Here is the precise rank hypothesis. Use the [one-row reduction](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word). Group by the returned correction support $J$ of size at most $h$ and telescope through the $`26k`$ replaced answers. For each $J$ use its own reservation, one untouched share per bit, avoiding copies and all internal readings on that share. Freeze everything except the one challenged row $P$ in the current step, with tapes coupled across $`\beta`$. Draw the same law for the public coins at each $`\beta`$. Use a common convention on malformed inputs and run the clock even on draws failing a public check. The old formula is the only part whose input signs have to change.

For each possible guess $w$ of the other aggregate bits and the at most $h$ early readings, form the whole vector indexed by $`\beta`$ of

```math
                 g_{J,w}(\beta)= (S_0-S_1)/2 .
```

Here the two scores try the challenged answer zero and one using the **same** returned cut at that $`\beta`$. Include the distinctness event separately on each side and score zero for a support mismatch. The input given to the algorithm is recompiled for the row $P$. The comparison is evaluated using the guessed bits at all $`\beta`$, including those where the guesses are wrong. Require the normalized vector for each **fixed** guess to admit the dimension bound above, for example through $`R_0\le 2^{n/100}`$ in a common frame. This condition can be imposed on expectations over the reader's own coins instead. Different guesses, steps, supports, tapes and row values may all use different frames. Each vector is evaluated on all old variants.

For each $`\beta`$, the correct guess $`w_\beta`$ is independent of $P$ under this freeze. In particular no earlier address chain has any direct second use in the late raw rows. Common entries of the ordinary parity cancel and the challenged prefix chain is absent from $J$. For the correct guess the step's signed difference is $`D_\beta g_{J,w_\beta}(\beta)`$, by subtracting the mean of the two tried responses. So the contribution for a fixed $w$ uses the signs $`\sigma_\beta`$ multiplied by $`{\bf1}_{w=w_\beta}`$. Such a table in $`[-1,1]`$ is an average of fixed sign tables independent of $P$. Apply (1) and (2) to each, then average. The exceptional draws cost at most their probability by the score bound.

There are polynomially many supports and steps and at most $`2^{26k+h}`$ guesses. This proves

```math
                   2^{-n}\sum_\beta|\Delta_\beta|\le 2^{-\Omega(n)}.
```

More generally add the sum over supports, steps and guesses of the probabilities of violating the rank hypothesis. A norm approximation error by a vector of norm at most one also costs at most its magnitude per term, since $u$ has norm one. In particular an inverse-polynomial signed gap in the mean above forces an inverse-polynomial probability of violating the rank bound for some fixed comparison. For cuts that achieve the sufficient constant on every promised input, the [transfer to the actual pair](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) gives at least $`m^{-1}`$ with a common orientation at each $`\beta`$, counting all public failures unconditionally. This contradicts the displayed estimate. For a direct bounded address score the same argument just replaces one row at a time, with no support correction.

## Control

The conclusion cannot exclude arbitrary use of the signs. Take $H$ to consist of proper paddings of pins fixing all its bits to zero. After any shift recover those pins by collecting all complete paddings. Guess the signed guard as zero. Propagation determines the old word, private and marker positions, powers, addresses and all equal array readings. Guess one further coordinate in both signs. A differing cell fixes all other differing cells by the pair relations as in the [one-edit control](one-changed-sign-at-the-genuine-sat-address.md#gates-and-signs). Check both resulting words on every signed clause and return a coordinate where they differ. This is a polynomial scan with no promised ordering, and it wins on every legal print of this subfamily. Even a generating-side signed score can just output the correct sign of the measured row after propagating the pins. Its complexity on the old signs exceeds the orbit bound despite its easy evaluation.

The mathematical restriction is on the contrast across formulas. There is no bound here on an unrestricted public algorithm which solves each formula and then produces the contrast. Neither direction of the class comparison follows.
