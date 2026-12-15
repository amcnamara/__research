# Charging an ordered quantum word by one involution per call

December 15, 2026 · Family 947 · Independent check of [the full adversary scale](the-quantum-adversary-cost-of-a-late-public-choice.md), `12a48a905` and `f1453655c`.

Under a fixed budget the XOR bound decays exponentially in the number of odd labels whenever the ratio of calls to the total adversary scale stays below one by a fixed gap. On the same public 64-pair control, one late call and 99 percent success require more than $`1/50000`$ retained bit per history. The previous exponential estimate gave zero there.

## Common law and literal calls

Take a partial sign function $f$ on bit strings and its diagonal sign matrix $P$ on valid inputs. Use a Hermitian matrix $`\Gamma`$ of norm one supported across opposite signs. For every bit address $a$ assume $`\|\Gamma\circ\Delta_a\|\le1/A`$, where $`A\ge1`$ and $`\Delta_a`$ marks unequal bits. See [Lee et al., Theorem 1.1](https://arxiv.org/pdf/1011.3020#page=2) for the adversary characterization at optimum.

By $`P\Gamma P=-\Gamma`$ the spectrum is symmetric. Choose a unit vector $v$ at eigenvalue one. Then $Pv$ has eigenvalue minus one, so $`\mu(x)=|v_x|^2`$ gives each sign probability one half. No positivity of the vector or matrix is needed. Use the same vector for all products. For $r$ independent histories put $`w=v^{\otimes r}`$.

For opposite arms let $G$ be the rectangular cross block of norm one, with left and right unit singular vectors $l,h$ paired at one. The two ordered types use cross block $`G\otimes G^*`$. The concatenation of $`l\otimes h`$ and $`h\otimes l`$, divided by $`\sqrt2`$, is a top vector. Its law is exactly that of independent one-arm inputs conditioned to have opposite signs. Their unconditional product includes unpromised pairs. Each address filters only one tensor factor and preserves $A$.

In the phase basis a primitive call $Q$ is a direct sum over addresses of the identity or a bit sign on **one** file coordinate. The address may be coherent across all histories. For a bit block $R$ on coordinate $i$,

```math
 [\Gamma_i,R]=2(\Gamma_i\circ\Delta_a)R,
```

with the mask local to that coordinate. The norm is at most $`2/A`$. This includes complemented bits. Every other coordinate commutes with this block.

Consider an ordered product $U$ of input-independent contractions interleaved with $L$ calls. For $`O\subseteq [r]`$ of size $k$ put $`P_O=\prod_{i\in O}P_i`$. Let $m$ be the matrix element from $`w\otimes b`$ to $`P_Ow\otimes a`$ with fixed unit workspace vectors. Since the input register is preserved, $m$ is the product-law mean of that workspace element times the signs in $O$.

## Independent derivation of the binomial bound

Add a two-level register for each $`i\in O`$ with raising matrix $`N_i=|1\rangle\langle0|`$. Conjugate the whole product by

```math
 S=\prod_{i\in O}(I+N_i\Gamma_i/2).
```

The factors commute and the inverse uses minus signs since each raising operator squares to zero. Input-independent maps are unchanged. Each address sees at most one change, so

```math
 SQS^{-1}=Q+\frac12\sum_{i\in O}N_i[\Gamma_i,Q].
```

The added term has norm at most $`1/A`$ by the direct sum. To get from all zeros to all ones, exactly $k$ calls must use the added term. Each set of such calls contributes at most $`A^{-k}`$ in norm, irrespective of which coordinate the algorithm addresses.

Between the specified eigenvectors the two outside factors act on the auxiliary bits as two copies of $`\prod_{i\in O}(I-N_i/2)`$. Hence the selected matrix element is exactly $`(-1)^k m`$. This proves $`|m|\le\binom Lk A^{-k}`$ and exact vanishing for $`L\lt k`$ without assuming cancellation between slots.

## The cost of conjugating a whole call

For $`s\ge0`$ use the similarity by $`\exp(-s\sum_{i\in O}\Gamma_i/2)`$ instead. The new matrix element is $`e^{ks}m`$. Each affected block becomes

```math
 F=e^{-s\Gamma/2}R e^{s\Gamma/2},\qquad F^2=I.
```

Expand the conjugation in commutators. The first commutator has norm at most $`2/A`$ and each additional one costs a factor at most two. The adjoint replaces $s$ by $-s$. Only odd terms contribute to the difference, giving

```math
 \|F-F^*\|\le \frac2A\sum_{j\ \mathrm{odd}}\frac{s^j}{j!}
 =2u,\qquad u=\frac{\sinh s}{A}.
```

Now $`F^*F=I+(F^*-F)F`$. Consequently $`\|F\|^2\le1+2u\|F\|`$ and the norm is at most $`u+\sqrt{1+u^2}`$. This also covers unchanged blocks. Taking the product in its original order gives

```math
 |m|\le\exp(-ks+Lq(s)),\qquad
 q(s)=\mathop{\mathrm{arsinh}}\nolimits(\sinh(s)/A).
 \qquad (1)
```

At $L=k$ the limit at infinity gives $`A^{-k}`$. For $`0\lt L/(kA)\le c\lt1`$, take $`\cosh s=1/c`$. Since $`q(s)\le\sinh(s)/A`$, (1) is at most $`\exp(-k(s-\tanh s))`$. The exponent is strictly negative for positive $s$. For a signed response to an XOR question include the computation and its adjoint, so the count here can be twice the algorithm's cap.

[Lee and Roland, Lemma 1.2](https://arxiv.org/pdf/1104.4468v3#page=3) give a worst-case XOR conclusion. [Ben-David and Ebtehaj, Theorem 8.11](https://arxiv.org/pdf/2610.06835v3#page=79) allow any product law and compare with its one-copy small-bias cost. [Beame, Kornerup and Whitmeyer, Theorem 3.8](https://arxiv.org/pdf/2609.26678v3#page=26) supply a hard distribution for a multiplicative adversary measure. Grant those results. Here the fixed coefficient in (1) is used on ordered products of different readouts with one input-independent reference state. There is no priority claim.

## One stored state

Use [the single-question model](the-quantum-adversary-cost-of-a-late-public-choice.md#one-late-question). The file $X$ has the product law. Memory $M$ includes every accessible input-dependent system. An independent uniform index requests one sign with mean correlation $g$. For index $i$ let $`A_i(X)`$ be its Hermitian response on memory. A cap of $T$ calls, purified with identity padding, gives a contraction product with at most $2T$ calls including the undo. Approximate unbounded processing time first by finite cutoffs and pass to the limit for a terminating reader. Put

```math
 H(X)=\sum_{i=1}^r f(X_i)A_i(X),\qquad C=e^{2Tq(s)},\qquad d=e^{-s}.
```

Let $`\omega`$ be the average memory state. A word of length $j$ in $H$ contributes against this fixed state at most $`C^j d^k`$ in absolute mean by (1) and convexity, where $k$ counts labels occurring oddly. The product of compressed observables is another product with input-independent embeddings and projections. Only scalar signs cancel. This test requires no repeated use of a state in an actual experiment.

Sum over words in the exponential series by multiplicity. At $`\lambda\ge0`$ the result and [the relative entropy comparison](what-quantum-memory-saves-before-a-public-history-is-chosen.md#from-one-spectral-test-to-the-amount-of-memory) give

```math
 \begin{aligned}
 \mathbb E\,\mathrm{Tr}(\omega e^{\lambda H})
   &\le(\cosh(C\lambda)+d\sinh(C\lambda))^r,\\[0pt]
 I(X:M)/r&\ge
 \frac{\lambda g-\ln(\cosh(C\lambda)+d\sinh(C\lambda))}{\ln2}.
 \end{aligned}
```

The linear term uses the actual conditional memory on each file. At $`g/C\gt d`$ the optimum is the binary relative entropy in bits between probabilities $`(1+g/C)/2`$ and $`(1+d)/2`$. Differentiate at $`C\lambda=\mathop{\mathrm{artanh}}\nolimits(g/C)-\mathop{\mathrm{artanh}}\nolimits d`$ or take a limit. The result is at least $`(g/C-d)^2/(2\ln2)`$ by the second derivative in the first bias.

For $`g\ge\beta\downarrow0`$ and $`T\le c\beta A`$ with fixed $`0\lt c\lt1/e`$, set $`d=c\beta`$. Then $`2Tq(s)\le2T\sinh(s)/A\le1`$, giving at least $`\beta^2(1/e-c)^2/(2\ln2)`$ bits per history. This uses a **hard invocation cap**. It charges the whole invocation even if some amplitude bypasses the oracle. The [measured stop result](the-information-price-of-a-weak-late-answer-at-expected-cost.md) uses a related similarity and a cost observable on live prefixes to obtain the leading rate at actual mean $`o(\beta A)`$. Replacing the cap by the mean in (1) would skip a proof obligation.

## A finite change on the public print

Grant the [uniform 64-pair certificate](the-quantum-adversary-cost-of-a-late-public-choice.md#checks) at $`A=\sqrt{392}/9`$. For $T=1$ take $`s=\ln(3/2)`$. Then $`d=2/3`$, $`u^2=25\cdot81/(144\cdot392)`$ and $`C\lt35/24`$. Indeed the increasing function $`(x-1)^2/(4x)`$ on $`x\ge1`$ equals $`u^2`$ at $C$ and is larger at $`35/24`$. Correlation $`g\ge49/50`$ gives $`g/C\gt84/125`$. Since $`\ln2\lt7/10`$ the information exceeds $`1/50000`$ bit per history. In the earlier binomial-to-exponential estimate the minimum effective threshold $`(1+b/A)^2/b`$ over positive $b$ is $`4/A\gt1`$.

[Lean](../lean/CostOfAnInvolutiveQuery.lean) checks the involution inequality, the norm root and the strict finite bound on the squared call norm given the skew estimate. From the sibling math checkout run `~/.elan/bin/lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/CostOfAnInvolutiveQuery.lean`. Lean 4.19.0 reports only `propext`, `Classical.choice` and `Quot.sound` on `TiltedCall.square`, `TiltedCall.root` and `TiltedCall.finite`.

## Independent contractions

[The replay](../experiments/contracting_a_signed_query_word_before_averaging_any_slots.py) uses the same physical table with the two positive parameters $`(1,1),(2,2)`$ and three negative parameters $`(1,3),(2,0),(3,1)`$ of the earlier signed control. Its new one-arm block before normalization is

```math
 G_0=\begin{pmatrix}4&3&2\mathrm i\\[0pt]4&4&-1\end{pmatrix}.
```

The row Gram eigenvalues are $`31\pm6\sqrt{22}`$. The four varying bit masks on the two parameters give diagonal filtered row Grams with diagonals $`(9,17),(13,16),(9,17),(16,17)`$. Other bits are constant, copies or complements. This certifies $`A=\sqrt{(31+6\sqrt{22})/17}`$. The two-arm top law is nonuniform with maximal to minimal mass ratio about 14.51. All 27,648 offset checks passed over the two signed sides and four history positions.

* Direct contraction over $`12^4=20736`$ files gives magnitude below $`10^{-13}`$ for the product of four signs through three primitive calls. At the fourth the matrix element is approximately $`(-2.03943+0.51067\mathrm i)10^{-6}`$.
* On mixed memory the words `0102` and `0012` have the same scalar sign and differ in mean trace by more than $`0.00022`$. On pure memory both constructions above reproduce the direct value for `0102` to within $`10^{-12}`$ at both tested parameters.
* Choosing memory proportional to $`\exp(0.6H(X))`$ separately on each file gives correlation 0.45082096 and information 0.66829299 bits. The replay computes exponential moments against its average at nine parameter choices.
* If a single call can return a parity of bits in two histories, the best tested bit repeated across the two gives sign-product correlation 0.01394794 in one primitive matrix element. This violates exact vanishing for $L=1$ and $k=2$ on that changed interface.

The floating contractions test the order and normalization. The analytic estimates require only the stated adversary certificate and unary primitive interface. They give no unrestricted computation lower bound.
