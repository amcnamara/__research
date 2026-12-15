# Alternating matrix words give local signs near unit bias

Use [the common-list comparison](removing-entanglement-from-a-near-perfect-common-list.md) at `ed27e84fd`. This is an independent finite proof with a dimension-independent rate. The key step is to combine all short paths between unfilled directions in **one** signed sum. Keeping the defects as positive contractions permits a smooth update even when their ranks change.

## Statement

The input is a Hermitian quantum XOR game matrix $M$ of trace norm at most one and two lists of square matrices $`X_i,Y_i`$ on the respective question spaces, which can have different dimensions. The lists have the same index set. On **each** side the sum of the row squares $`X_i X_i^*`$ and the sum of the column squares $`X_i^*X_i`$ are at most identity, and likewise for $Y$. Suppose

```math
 \left|\mathrm{Tr}\left(M\sum_i X_i\otimes Y_i\right)\right|\ge 1-\delta .
```

For $`0\lt\varepsilon\le1/4`$ take

```math
 L=\lceil64/\varepsilon\rceil,\qquad N=\lceil1024\ln(1/\varepsilon)\rceil,\qquad\space
 2\sqrt\delta\,(64L^2)^N\le\frac{\varepsilon}{1000L^2}.\space
 \qquad (1)
```

Then there are **Hermitian unitaries on the original spaces** with bias at least $`1-2\sqrt\varepsilon`$. No communication or shared auxiliary state is needed. In particular, writing $`\omega`$ for the unentangled bias,

```math
 1-\omega\le \exp\left(-\Omega(\sqrt{\ln(1/\delta)})\right)\space
 \quad\text{as }\delta\downarrow0 .
```

Indeed the required log reciprocal gap in (1) is $`O(\ln^2(1/\varepsilon))`$. A sufficiently small positive constant times $`\sqrt{\ln(1/\delta)}`$ can therefore serve as $`\ln(1/\varepsilon)`$. At gap zero, compactness of the two unitary groups for each fixed game gives an actual perfect answer. This is a sufficient estimate. It does not establish the square-root rate for classical questions. The number of words can be exponential in $L$.

[Regev and Vidick, pages 7–8](https://arxiv.org/pdf/1207.4939#page=7) ask about these near-one comparisons. By [their Lemma 4.16](https://arxiv.org/pdf/1207.4939#page=21) the result covers near-perfect strategies using maximally entangled states. The correction to the upper comparison at `4fc467249` matters here. All four bounds must hold on the same lists. We use no inference from arbitrary prior entanglement.

The prior check included noncommutative Grothendieck rounding, approximate representations, equivalence of projections and quantum matching. [Naor, Regev and Vidick, version two, Theorem 2.3](https://arxiv.org/pdf/1210.7656v2#page=17) give a half comparison with slack for general complex tensors. [Paddock, version five, Corollary 1.3](https://arxiv.org/pdf/2203.02525v5#page=4) starts with strategies for classical questions and ends with a maximally entangled state. Here the trace normalization, the two true purifications and a dimension-free estimate on their discrepancy matter. No priority claim is made.

## Two simultaneous agreements

By Cauchy–Schwarz the tensor is a contraction. Normalize $M$ to trace norm one for now and rotate one list by a scalar phase to give positive real score. Complete each side to equality in both row and column bounds, pairing added entries with zeroes on the other side. This uses [the equal traces of the two deficits](near-perfect-quantum-xor-games-from-two-matrix-bounds.md#common-lists-and-their-self-adjoint-completion).

Let $`\psi`$ purify $`|M|`$ and set $`\phi=\mathrm{sign}(M)\psi`$ with the reference untouched. Both are unit vectors. It suffices for the following construction to take arbitrary unit vectors with real tensor overlap at least $`1-\delta`$. Suppress identity factors on the other party and reference. For a pair of lists acting from vector $s$ to vector $t$, define

```math
 D_{s,t}(A,B)^2=\space
 \sum_i\left(\|A_i s-B_i^*t\|^2+\|A_i^*t-B_i s\|^2\right).\space
 \qquad (2)
```

In particular $`e=D_{\psi,\phi}(X,Y)\le2\sqrt\delta`$ by expansion and both square sums. The orientation on Bob's side in the first difference is essential.

For two consecutive pairs with all four bounds, take the lists of all products in the same written order. Their row and column sums are bounded by identity by summing from the inside out. Their discrepancy is at most the sum of the two discrepancies. Indeed if $`(C,D)`$ takes $s$ to $t$ and $`(A,B)`$ takes $t$ to $u$, then

```math
 A_i C_j s-D_j^* B_i^* u\space
 = A_i(C_j s-D_j^*t)+D_j^*(A_i t-B_i^*u).
```

The column bound for $A$ and row bound for $D$ pay for the extra indices in squared norm. Apply the opposite calculation to the adjoints and use the triangle inequality for the two arrays together. This proves the rule with no factor for the number of letters. Taking adjoints exchanges the endpoint vectors. For a singleton bounded by a scalar larger than one, rescale it first.

## One improvement

Maintain contractions $V$ and $W$ on the two spaces with

```math
 \alpha=D_{\psi,\phi}(V,W),\qquad \eta=e+\alpha,\qquad\space
 P=I-V^*V,\qquad Q=I-VV^* .
```

Use primes for the corresponding defects on Bob's side. Treat $P$ as acting from $`\psi`$ to $`\psi`$, and $Q$ from $`\phi`$ to $`\phi`$. The product rule gives discrepancy at most $`2\alpha`$ for each pair of defects. Suppose

```math
 p=\langle\psi,P\psi\rangle\ge\varepsilon,\qquad\space
 \eta\le\varepsilon/(1000L^2).\space
 \qquad (3)
```

We will decrease $p$ by at least $`p/1024`$ with new total error at most $`64L^2\eta`$.

First put $`a=\langle\psi,(P-P^2)\psi\rangle`$ and $`b=\langle\phi,(Q-Q^2)\phi\rangle`$. Then $`|a-b|\le2\alpha`$. In $`a=\langle V\psi,VP\psi\rangle`$ replace $`V\psi`$ by $`W^*\phi`$, commute $W$ through $VP$, and replace $`W\psi`$ by $`V^*\phi`$. The result uses $`VPV^*=Q-Q^2`$.

If $`a\ge p/64`$, replace $V$ by $`V(I+P/2)`$ and likewise for $W$. On each squared singular value $s$,

```math
 s+s(1-s)\le s(1+(1-s)/2)^2\le1 .
```

This increases $`\|V\psi\|^2`$ by at least $a$, and the new discrepancy is at most $`5\alpha/2`$ by the product rule applied to $V$ and $VP$. Henceforth assume $`a\lt p/64`$.

## The alternating paths

Write $`\Phi(R)=\sum_i X_i R X_i^*`$ and $`\mathcal F(R)=V^*\Phi(R)V`$. For $`1\le t\le L`$ use all words defined recursively by

```math
 H_0=P^2,\qquad G_t=X_{i_t}H_{t-1},\qquad H_t=V^*G_t .
```

At length $t$ use every possible tuple of $t$ indices. The symbol for a word will also denote the resulting list. The two row bounds, summed even over lengths, are

```math
 \sum_{t=0}^L\sum H_tH_t^*=\sum_{t=0}^L\mathcal F^t(P^4)\le I,\space
 \qquad \sum_{t=1}^L\sum G_tG_t^*\le I .\space
 \qquad (4)
```

Indeed $`P^4\le P=I-\mathcal F(I)`$ telescopes. Applying $`\Phi`$ gives the second bound. Both hold on Bob's side as well. For either concatenated list the discrepancy against its partner is at most

```math
 \sigma=(2L+4)\sqrt L\,\eta\le6L^2\eta
```

when lengths run from one to $L$. This follows by the product rule at each fixed length and addition of squares between lengths. No tracial state is assumed.

Let $`m_t=\sum\|H_t\psi\|^2`$. This decreases with $t$ by the column identity and contractivity. Moving the full array for lengths one through $L$ to Bob costs at most $`\sigma`$ in norm. The reversed adjoints there have squared norm at most one on $`\psi`$ by (4). Thus

```math
 m_L\le(1+\sigma)^2/L\le 2/L\le p/32 .
```

The path mass ending in the other defect obeys

```math
 \sum_{t=1}^L\sum\|Q^2 G_t\psi\|^2\space
 =\langle\psi,P^4\psi\rangle-m_L-\space
 \sum_{t=1}^L\sum\|(Q-Q^4)^{1/2}G_t\psi\|^2 .\space
 \qquad (5)
```

Indeed $`m_{t-1}-m_t=\sum\langle G_t\psi,QG_t\psi\rangle`$. In the last term of (5) move the $G$ words to Bob as before, now onto $`\phi`$. The leading positive contraction remains on Alice and commutes with the moved words. Hence the square root of that entire term is at most

```math
 \sigma+\sqrt{\langle\phi,(Q-Q^4)\phi\rangle}\space
 \le\sigma+\sqrt{3b}\le\sqrt p/4.
```

Here $`Q-Q^4\le3(Q-Q^2)`$, $`b\le p/64+2p/1000`$ and $`\sigma\le 6p/1000`$. Similarly $`\langle\psi,P^4\psi\rangle\ge p-3a`$. The left hand side of (5) is therefore at least $`(9/10)^2p`$.

## Combining the paths without a projection cutoff

Make a list $Z$ using one copy of each end defect in place of two,

```math
 Z_{i_t,\ldots,i_1}=Q X_{i_t}V^*X_{i_{t-1}}\cdots V^*X_{i_1}P .
```

For $`t=1`$ use $`QX_{i_1}P`$. The row sum of the entire list is at most $Q$ by (4) with $`H_0=P`$ and the two exterior $Q$ factors. Its column sum is at most $P$ by telescoping $`m_{t-1}-m_t`$ on an arbitrary input with $`H_0=P`$ and using $`Q^2\le Q`$. Its partner $`Z'`$ on Bob's side has the same bounds with primes. The discrepancy is at most $`\sigma`$ for the entire list, and the words in (5) are precisely $`QZ_i P`$ with a single index for each word.

Choose independent fair signs, the same for both lists. Put $`K=\sum_i s_i Z_i`$ and similarly $`K'`$ on Bob's side. We have

```math
 \mathbb E\|QKP\psi\|^2\ge (9/10)^2p,\qquad\space
 \mathbb E\left[(K^*K)^2\right]\le 3P .
```

The first assertion is orthogonality of the signs. For the second, each noncrossing pair sum is at most the column sum by both list bounds. The crossing sum is bounded above by the nested one by Cauchy–Schwarz on $`Z_i^*Z_j v`$ and $`Z_j^*Z_i v`$ for arbitrary $v$. Subtract twice the positive diagonal contribution to account for coincident indices.

Clip the singular values of $K$ at four to give $T$, and similarly get $`T'`$ from $`K'`$. The inequality $`(s-4)_+^2\le s^4/16`$ yields

```math
 \mathbb E\|(K-T)P\psi\|^2\le 3p/16,\space
 \qquad\space
 \mathbb E\|QTP\psi\|^2\ge (9/10-7/16)^2p .
```

For the second inequality use the triangle inequality in mean square and $`\sqrt3/4\le7/16`$. Also

```math
 \mathbb E D_{\psi,\phi}(T,T')^2\space
 \le\mathbb E D_{\psi,\phi}(K,K')^2\le\sigma^2.
```

To check both adjoints at once, put the two Hermitian dilations with lower blocks $`K,K'`$ on the different sides of $`(|00\rangle\psi+|11\rangle\phi)/\sqrt2`$. The squared discrepancy there is exactly half the sum in (2). The two dilations commute, so scalar clipping to $`[-4,4]`$ cannot increase it in their joint eigenbasis. Oddness gives exactly the clipped lower blocks. These flags are used only for the estimate.

Outcomes of discrepancy greater than $`20\sigma`$ have probability at most $`1/400`$, including the case $\sigma=0$. They contribute at most $`16p/400`$ to the mean gain since $`\|P\psi\|^2\le p`$. Fix one remaining outcome with

```math
 \|QTP\psi\|^2\ge ((9/10-7/16)^2-16/400)p\gt144p/1024 .
```

Update the two contractions with a common sign,

```math
 V_{\rm new}=V\pm QTP/12,\qquad W_{\rm new}=W\pm Q'T'P'/12 .
```

Both choices are contractive. In the square on an arbitrary vector $x$, the absolute cross term before scaling is bounded by

```math
 |\langle Vx,QTPx\rangle|=|\langle VPx,TPx\rangle|\space
 \le4\|Px\|^2\le4\langle x,Px\rangle .
```

The square of the correction before scaling is at most $`16\langle x,Px\rangle`$. The two costs use at most $`2/3+1/9`$ of the missing square. Choose the sign maximizing the new square on $`\psi`$ for Alice. Averaging the two signs cancels the cross term, so this choice increases it by more than $`p/1024`$. Applying the product rule to $`Q(T/4)P`$ gives

```math
 e+D_{\psi,\phi}(V_{\rm new},W_{\rm new})\space
 \le \eta+(20\sigma+16\alpha)/12\le64L^2\eta .
```

This proves the improvement under (3). The scalar checks in [Lean](../lean/AlternatingCornerGain.lean) cover `AlternatingCornerGain.contraction`, `boost` and `gain`. They take the matrix and mean-square estimates as hypotheses.

## Extracting actual signs

Start at $`V=W=0`$. By (1) the discrepancy condition in (3) holds through $N$ steps. Stop as soon as $`p\le\varepsilon`$, which must happen since $`(1-1/1024)^N\le\varepsilon`$. Then

```math
 \mathrm{Re}\langle\phi,(V\otimes W)\psi\rangle\space
 =\mathrm{Re}\langle W^*\phi,V\psi\rangle\ge1-\varepsilon-\alpha.
```

This is the finite two-vector conclusion. For the normalized game it is the real part of the score. Each contraction is a convex combination of unitaries by replacing singular values by random signs of those means. Fix one unitary pair with at least this real score.

For completeness, use [the local phase rounding](removing-entanglement-from-a-near-perfect-common-list.md#hermitian-signs-for-the-original-game). In the local eigenbases the diagonal entries of the positive and negative parts of the normalized game form a probability law on entries and signs $s$. If the two phases at one entry are $`u,v`$, use signs of $`\cos(u+\theta),\cos(v-\theta)`$ with uniform angle $`\theta`$. For the absolute principal argument $z$ of $`s e^{i(u+v)}`$ the mean signed loss is $`2z/\pi\le\sqrt{2(1-\cos z)}`$. Thus some fixed angle has signed loss at most $`\sqrt{2(\varepsilon+\alpha)}`$. Restoring the trace norm costs at most $`\delta`$, giving total loss at most $`2\sqrt\varepsilon`$ by (1). The auxiliary reference, flags and signs indexing paths do not enter the two measurements.

## Checks on finite obstructions

[The independent script](../experiments/returning_along_alternating_matrix_words_in_a_quantum_xor_game.py) exercises the operations on the following inputs.

* Two signed sectors each have odd size $`d=3,5,9,17`$. On Alice take the two copies of each cyclic skew edge divided by $`\sqrt2`$. Bob has one extra dimension with its own unmatched list entry paired against zero. He takes opposite signs on the two sectors. Use the difference of the two maximally entangled projectors divided by two as the game. Apply independent complex changes of basis and also try a $0.04$ radian phase on the last row of each sector on Bob. Every linear combination on Alice is singular. Start with one direction missing from each sector. No one-letter path reaches it, while the squared length-two mass is $`1/(2d)`$. There are $192$ random draws across the eight controls. A deliberate coherent choice on $64$ scaled copies forces clipping. After the update and ten singular-value boosts, unitary completion and a scan of the phase intervals give score one to numerical precision in every case. The game itself has a perfect strategy even when the supplied list is perturbed.
* With a single identity letter and the unilateral shift on $d$ coordinates as the current matching, $P$ is the last coordinate and $Q$ the first. A word first hits at length $d$. The initial missing mass is $`1/d`$ on the maximally entangled input. The script verifies this through $`d=65`$. A length independent of the missing mass would fail for this update.
* The last three tests have nonprojective defects, complex matrices and up to six letters per word. They check the two-sided discrepancies, leakage and both correction signs, including nonuniform Schmidt weights.

These tests force particular intermediate operations. They do not run the enormous sufficient enumeration in (1). The argument uses the same input vectors at every occurrence of a word and gives no uniform circuit cost or class implication.
