# Forward cubic attempts with a common positive rejection

[Coherent control with the prepared phase fixed](controlled-forward-queries-to-a-positive-cubic-attempt.md) has the same sharp order for these laws. It needs a separate comparison because bypass can measure the fixed phase.

Consider the [cubic spread test](coherent-collision-testing-at-the-original-herald-rate.md) at parameter $`k\ge8`$. Require constant-error discrimination between close-pair probability $`C\ge1/k`$ and $`C\le2^{-24}/k`$ on retained labels. The rate $`p\gt0`$ can be known and identical on both sides. In a sufficiently wide field, independent measured attempts and even arbitrary joint measurements of prepared copies have the same worst-case order $`\Theta(\sqrt{k}/p)`$. Under the forward simulation theorem specified below this remains true with **forward queries alone**. All amplitudes of the hard prepared words are real and nonnegative. The entire preparation uses the actual $`3d`$-bit tape, with one fixed failed word.

The [inverse-access test](coherent-collision-testing-at-the-original-herald-rate.md) instead uses $`O(k^{1/3}/\sqrt p)`$ queries and does not require controlled access to the unknown preparation. That comparison allows any completion of a preparation unitary. Here the lower bound concerns a tester required to work on every completion, with no inverse, controlled oracle, transpose or conjugate. The other columns need not be real or nonnegative.

## Hard laws on the original chart

Use $`q=2^d`$ for odd $`d\ge3`$, $`N=q^2`$, and the public labels $`y_x=(a,h,ah(a+h)+1)`$ for $`x=(a,h)\in\mathbb F_q^2`$. The visible output shift moves the graph off the all-zero word. Take $`R_0=(0,0,e)`$ with $`e\ne0,1`$. Fix a uniformly random $s$-subset $A$ of the $N$ inputs once for the whole experiment, and prepare

```math
 |\psi_A\rangle=\sqrt{1-p}\,|R_0\rangle+
                  \sqrt{p/s}\sum_{x\in A}|y_x\rangle .
```

The observer may compute and clear the herald from the visible word itself. At $`s=k`$ exact repeats alone give $`C\ge1/k`$. For $`s=L=2^{\lfloor3d/2\rfloor}`$,

```math
 \mathbb E_A C \le 1/L+3/q.
```

Distinct uniformly chosen points have at most $`3(q-1)`$ close neighbors out of $`q^2-1`$ choices. We condition the large ensemble on $`C\le2^{-24}/k`$, changing any averaged state in trace distance by at most $`2^{24} k(1/L+3/q)`$.

For definiteness suppose

```math
 q\ge 2^{38}k,\qquad q\ge 128\sqrt k/p .
 \qquad (1)
```

The first condition makes the conditioning cost less than $`1/1000`$. Measured upper bounds follow from the [no-collision test](detecting-cubic-information-cost-from-visible-collisions.md#counting-every-attempt), taking $`n=\lceil64\sqrt k\rceil`$ successful labels with $`\lceil2n/p\rceil`$ attempts.

## Keeping different counts coherent

Grant [Giurgica-Tiron and Bouland, Theorem 1](https://arxiv.org/pdf/2312.09206v1#page=2) for fixed-copy subset moments in their asymptotic regime. The large common rejection here couples **different** successful counts in a positive pure state. For $t$ copies the norm of the averaged block from zero successes to one is

```math
 \sqrt{tp(1-p)^{2t-1}s/N}.
```

In fact each of the $t$ possible positions contributes the same uniform direction on the $N$ labels, multiplied by its mean amplitude. Counting successes first can change distinguishability. The displayed square root also prevents bounding the disturbance of counting by a universal multiple of the corresponding squared weight when that weight tends to zero.

Here is a finite bound on the joint average $`\rho_s=\mathbb E_A(|\psi_A\rangle\langle\psi_A|)^{\otimes t}`$. There is one density matrix $`\sigma`$ independent of $s$ such that

```math
 D_{\rm tr}(\rho_s,\sigma)\le\sqrt{2e_s},\qquad
 e_s=\binom t2p^2/s+4tp\,s/N .
 \qquad (2)
```

The bound below uses $`t\le N/2`$, which suffices under (1).

For each $`0\le j\le t`$, use the orthonormal vectors $`|D_S\rangle`$ indexed by $j$-subsets $S$. Each is uniform over all $`(t)_j`$ words with these distinct successes in arbitrary positions, padded by failures. Write $`(n)_j`$ for the falling factorial. Let $`\sigma`$ put weight $`\beta_j=\binom tj p^j(1-p)^{t-j}`$ on the maximally mixed state in this block.

Inside the block project onto the vectors $w$ whose sum over supersets of every proper lower-size set is zero. Write $`P_j`$ for this projection, taking $`P_0=I`$ on the failure block. It suffices to impose the conditions on $`(j-1)`$-subsets, since summing over those containing a fixed smaller set $D$ repeats each entry containing $D$ exactly $`j-|D|`$ times. Hence

```math
 \mathrm{rank}(P_j)\ge\binom Nj-\binom N{j-1},
```

with the second term zero for $`j=0`$. Take $P$ the direct sum of these projections, zero outside the indicated blocks.

**Cross terms.** The average between $S$ of size $j$ and $T$ of smaller size depends only on $`S\cap T`$, apart from fixed normalization, since it uses $`\Pr(S\cup T\subseteq A)`$. Its contraction against $w$ vanishes. Indeed every function of $`S\cap T`$ is a linear combination of inclusion indicators from subsets of $T$. [PositiveSubsetLayers.annihilate](../lean/PositiveSubsetLayers.lean) checks this cancellation by induction.

**Equal sizes.** Fix $T$ of size $j$ and choose an injection $`\phi:T\to[N]\setminus T`$. For an $S$ of size $j$,

```math
 \Pr(S\cup T\subseteq A)
 =\Pr(T\subseteq A,\ \phi(T\setminus S)\subseteq A)
```

by equality of the required cardinalities. For a given $A$ containing $T$, the second requirement is $`D\subseteq S`$ for $`D=\{x\in T:\phi(x)\notin A\}`$. Summing $`w(S)`$ gives zero unless $`D=T`$, in which case it gives $`w(T)`$. [PositiveSubsetLayers.diagonal](../lean/PositiveSubsetLayers.lean) checks this step. The surviving event has probability $`(s)_j(N-s)_j/(N)_{2j}`$. Therefore the compressed average has block

```math
 P_j\rho_s P_j=
 \frac{\beta_j}{\binom Nj}
 \frac{(s)_j}{s^j}\frac{(N-s)_j}{(N-j)_j}P_j .
```

Interpret it as zero for $`j\gt s`$. Thus $`P\rho_s P\le\sigma`$. Within each count, lost weight relative to $`\beta_j`$ is at most

```math
 \binom j2/s +4j s/N .
```

Indeed the first ratio loses at most the repeat bound. When $`j\le s`$, the second ratio is the probability of avoiding a fixed set of size $j$ when filling the $`s-j`$ remaining positions out of $`N-j`$, losing at most $`j(s-j)/(N-j)`$. The rank fraction loses at most $`j/(N-j+1)`$. For $`j\gt s`$ the repeat bound suffices. The binomial first and second factorial moments now give $`\mathrm{tr}(P\rho_s)\ge1-e_s`$.

To control the original off-diagonal terms, purify $`\rho_s`$, project the system by $P$, and add a purification of $`\sigma-P\rho_s P`$ in a fresh orthogonal environment. This purifies $`\sigma`$ with overlap $`\mathrm{tr}(P\rho_s)`$ against the original purification. The pure-state trace distance and contraction under discarding the environment prove (2). This projection is an analysis device, independent of the hidden subset.

## From positive copies to forward queries

Take $`t\le\sqrt k/(16p)`$. Then $`t\le q/2048`$ by (1). For either $`s=k`$ or $`s=L`$,

```math
 e_s\le 1/512+\tfrac14\sqrt{k/q}\lt 1/450.
```

Thus both ensembles are within $`1/15`$ of the common reference before conditioning. This already proves the lower bound for arbitrary measurements on copies.

For forward-only queries use [Isogai, Yoshida and Murao, v2 Theorem 3.3](https://arxiv.org/pdf/2609.38403v2#page=17) as an external preprint result. It supplies a channel independent of the unknown state which, from $t$ copies, approximates the algorithm's output averaged over the Haar completion of that first column. The same completion is used every time. The state belongs to a known $`q^2+1`$ dimensional subspace orthogonal to the blank in ambient dimension $`q^3`$. Thus the theorem's condition and trace error are

```math
 tq^2\lt q^3-1,\qquad tq^2/(q^3-1)\lt 1/1000.
```

No increase of the original tape dimension is needed. The two final averaged states have trace distance at most $`2/15+3/1000`$ after including conditioning. Any algorithm accurate to error $`1/3`$ on every permitted input would give a gap at least $`1/3`$. This proves the claimed order in forward queries under the stated theorem. The copy comparison and the inverse-access upper bound do not use this theorem.

## Separation on the tape itself

Use direct open flags and choose rank allowance $`k+1`$. Each small-support word is a sum of at most $`k+1`$ product terms, so $`\Delta=0`$. Each large-support law has retained entropy $`\lfloor3d/2\rfloor`$, even after restricting which subsets are allowed. By the [finite aligned estimate](the-entropy-above-a-free-subfield-in-a-cubic-verifier.md#the-price-including-the-selected-information), for $`\log k=o(d)`$ and $`\log(1/p)=o(d)`$ the large laws require $`\Delta/p\ge3d/2-o(d)`$. This distinguishes a true cost on both families, without concluding that all possible low-cost states have a particular support size.

[The checks](../experiments/positive_subset_tapes_across_different_herald_counts.py) use literal nine-bit graph words and omit only unused basis rows. For three copies on eight candidate labels with $`p=1/8`$, support sizes two and five give cross-count norms $`0.219283`$ and $`0.346718`$. Distinguishability in trace distance falls from $`0.232402`$ to $`0.134172`$ on measuring the count. The common projection retains $`0.899902`$ and $`0.782322`$. With two copies on sixteen candidates and $`p=1/36`$, the distances are $`0.046569`$ and $`0.010379`$. These small tests exercise the coherence calculation.

Separately, at $`d=4097`$, $`k=2^{26}`$, $`p=8194^{-2}`$, integer arithmetic verifies the bound through $`34376517632`$ calls. The actual log fee in the aligned estimate, including the cut record, is below $`573`$ bits. Thus the large laws need $`\Delta/p\gt4096`$ while the small ones have zero. This is an analytical comparison. Only the two finite incidence steps were checked in Lean. Neither state preparation from a public instance nor a general decision procedure follows.
