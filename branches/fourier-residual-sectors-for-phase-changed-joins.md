# Fourier residuals obstruct phase changes in the native dual decoder

On a connected bounded-occurrence extension of any connected signed NAE gap source, a covariant decoder has exponentially small probability of returning a comparison word below the original loss threshold when its input is a product of clause filters with uniform magnitudes on the three allowed labels. This holds for **all complex phases**, including phases chosen separately for every input and every clause. One earlier phase choice makes the noise syndrome exactly uniform. A finer measurement that the decoder preserves still detects a deficit. The same type of obstruction holds for product filters whose three allowed probabilities have a fixed positive lower bound, with a padding constant depending on that bound. The result concerns this project's retained-residual circuit for NAE. Decoded quantum interferometry is an established construction. [Original circuit](dual-channel-decoding-for-an-affine-bank-of-ors.md) · [Syndrome fidelity and phase-flattening construction](syndrome-fidelity-of-native-minimum-join-readout.md) · [Jordan et al., decoded quantum interferometry](https://arxiv.org/abs/2408.08292)

## Measure the residual register in its Fourier basis

Let $`W=\mathbb F_2^{2m}`$, let $H$ be the full-row-rank constraint matrix with target $b$, and put $`C=\ker H`$, $`J=H^\top`$, $`D=\mathop{\mathrm{im}}\nolimits J`$ and $V=W/D$. Identify $C$ with the characters of $V$. The input truth amplitudes $f(z)$ are normalized and supported on words with every two-bit clause label nonzero. The noise amplitude $A$ is their unitary Walsh transform. A covariant decoder satisfies $d(e+Js)=d(e)+s$. The state before the last Walsh transform of the word register is
```math
 |D|^{-1/2}\sum_{e,s}(-1)^{s\cdot b} A(e)\,|d(e)\rangle |e+Js\rangle .
```
Measuring the retained register in the Fourier basis then discarding its outcome preserves the output law. Choose linear representatives $l(p)$ for the syndromes $`p\in V`$. In the normalized quotient vector for $p$, the amplitude for Fourier residual $`\eta`$ is
```math
 \frac{(-1)^{\eta\cdot d(l(p))}}{\sqrt{|D|}}
 \sum_v (-1)^{v\cdot(b+\eta)} A(l(p)+Jv)
 =\frac{(-1)^{\eta\cdot d(l(p))}}{\sqrt{|V|}}
 \sum_{z:\,Hz=b+\eta}(-1)^{z\cdot l(p)}f(z).
```
The equality follows by summing the characters over $v$. All dependence on the decoder is in a sign on each cell. Label its sector by the affine coset $`R=\{z:Hz=b+\eta\}`$ of $C$. The joint law $Q(p,R)$ is the squared magnitude of the last expression. Its sector mass $`q_R=\sum_{z\in R}|f(z)|^2`$ follows by Parseval. Summing over $R$ gives the usual syndrome marginal.

For any specified output word, the triangle inequality applied to the final Walsh measurement in each sector gives probability at most
```math
 \Lambda=\sum_R \frac{1}{|V|}\left(\sum_p\sqrt{Q(p,R)}\right)^2 .
```
Thus $`\Lambda`$ is the sector-weighted mean squared fidelity of $`Q(\cdot\mid R)`$ with uniform. If only the character on $`T\subseteq V`$ is prescribed, for a linear subspace $T$, orthogonality replaces the summand by $`|T|^{-1}\sum_{B\in V/T}(\sum_{p\in B}\sqrt{Q(p,R)})^2`$. When $C$ and $f$ factor across pieces, so does $Q$ in product coordinates. For the event prescribing one character on each of a subset of full pieces, this gives the product of their local $`\Lambda`$ bounds. This calculation permits arbitrary global decoder coupling and target dependence. The only input requiring a product here is the resource across the pieces.

## One rigid piece has a deficit for every phase choice

Take all nine triples on five sites other than $ABC$. Its unique passing relative word has $A,B,C$ together, the other two sites opposite. Indeed some three sites must be monochromatic, and $ABC$ is the only possible triple. Its code $C$ of site comparisons has 16 words. In the $4^9/16$ affine sectors, let $`N_R`$ count allowed truth words, that is $`z\in R`$ with all labels nonzero. Exact sector frequencies for $`N_R=0,1,2,3,4,5`$ are respectively $4276,6095,4630,1216,155,12$. The checker partitions all $3^9$ allowed words and independently verifies binomial moments by the identity
```math
 16\sum_R {N_R\choose k}
 =\sum_{S\subseteq C,\ |S|=k}\prod_{i=1}^9(4-|\{c_i:c\in S\}|).
```
For a fixed $S$ the product counts translations that keep every translated word allowed. Each coset is represented by 16 translations. The zero sixth moment and the moments through five determine the entire distribution.

With uniform magnitudes, every three-word sector has mass $3/3^9$. Let its three words have complex phases $`e^{i\theta_j}`$. In $`Q(\cdot\mid R)`$ the bias of the character associated to the difference of words $i,j$ is $`(2/3)\cos(\theta_i-\theta_j)`$ by Walsh autocorrelation. The three pair differences are distinct, so each receives a single conjugate pair of contributions. Among any three phases some two lines through their points in the complex plane make an acute or zero angle of at most $`\pi/3`$ (sort the three angles modulo $`\pi`$). Thus one nonzero character has absolute bias at least $1/3$. Projecting onto this bit can only increase fidelity, by Cauchy–Schwarz on its two fibers. The conditional squared fidelity is at most $`(1+\sqrt{8/9})/2`$. All other sectors give an upper bound of one. Consequently every phase choice satisfies
```math
 \Lambda\le1-\delta,\qquad
 \delta=\frac{3\cdot1216}{3^9}\frac{1-\sqrt{8/9}}2
 \approx 0.00529982>1/512 .
```
In particular the spelling of the phases that places $i$ on one allowed symbol in each clause according to a spanning forest gives exactly uniform *marginal* syndrome. Its measured joint sector bound is approximately $0.83404446$. The proof of a strict deficit allows arbitrary phases even within this one whole gadget, as long as its allowed words all have the indicated magnitudes. [Independent enumeration and direct circuit test](../experiments/fourier_residual_sectors_for_phase_changed_joins.py)

## Consequence for a native loss threshold

Append $L=128m$ copies of the nine-clause piece one at a time to a source with $`m\ge1`$ clauses, sharing only one site with the existing graph at each join and using distinct incoming and outgoing sites in a piece. Orienting a perfect gadget word to match the attachment site always extends a source word with zero extra loss. Conversely every full word restricts to a source word of no greater loss. This preserves the minimum raw loss count. It multiplies the number of clauses by $1153$ and preserves bounded degree and connectivity. Comparison-word spaces factor over these joins because componentwise spin complements can reconcile their one shared site. The sector space and its conditional measurement law therefore factor for any product of the local clause resources.

Write $`Z_i`$ for the indicator that gadget $i$ passes. For every subset $S$, the projected bound gives $`\Pr[\forall i\in S:Z_i=1]\le(1-\delta)^{|S|}`$. For $`t>0`$, expanding the moment-generating product bounds $`\mathbb E\exp(t\sum Z_i)`$ by $`(\delta+(1-\delta)e^t)^L`$. A word with total raw loss at most the source threshold $m/4$ passes at least $(1-1/512)L$ gadgets. The optimized exponential Markov bound is $`\exp[-L\,D_{\rm KL}(1-1/512\,\|\,1-\delta)]`$, with binary relative entropy. It is exponentially small in $m$ on every YES, and the same conclusion applies to any smaller positive threshold. The gap fraction on the complete padded reduction stays constant when the old fraction is constant.

Suppose each allowed label has probability at least a fixed $`0<\epsilon\le1/3`$, with zero probability at the forbidden label, and allow any phases. Every three-word sector in a gadget now has mass at least $`3\epsilon^9`$. For the pair whose phases are within $`\pi/3`$ modulo $`\pi`$, the conditional absolute bias is at least $`\mu=(\epsilon/(1-2\epsilon))^9/3`$, using the largest possible sector mass $`3(1-2\epsilon)^9`$. Thus the same proof gives a uniform positive deficit $`\delta_\epsilon=3\cdot1216\epsilon^9(1-\sqrt{1-\mu^2})/2`$. Taking $`L=\lceil m/(2\delta_\epsilon)\rceil`$ again gives a constant-factor extension with exponentially small success for any such product input and any covariant decoder. Independent global mixtures of parameter choices obey each uniform bound whenever the realized resource factors with the stated lower limit.

## A bounded number of global phase controls

Allow a coherent phase multiplier $G(q)$ of unit modulus on the truth resource, with $`q=\sum_{j=0}^L h_j(z_j)\in\mathbb F_2^k`$. Here $`z_0`$ is the old source word, the other $`z_j`$ are the gadget words, and each $`h_j`$ may be an arbitrary local function into $k$ bits, including nonlinear functions. Fixed extra offsets can be absorbed in $G$. The multiplier can entangle all pieces. Expand it in binary characters with normalized coefficients $`\widehat G(u)`$. Parseval and Cauchy–Schwarz give $`\sum_u|\widehat G(u)|^2=1`$ and $`\sum_u|\widehat G(u)|\le2^{k/2}`$. Each character of $q$ is a product of the local signs $`(-1)^{u\cdot h_j(z_j)}`$. Each resulting normalized resource therefore factors over gadgets and has exactly the original magnitudes. The three-word calculation already allows arbitrary phases within a gadget.

Fix the decoder on the actual input, and let $M$ be its linear map from the truth resource through the unitary preparation and readout to the projected subspace passing the raw loss test. The same $M$ applies to every term of the expansion, even when the chosen decoder depends on the formula or the entire specification of $G$. If every product term has success at most $`p_*`$, the norm triangle inequality gives
```math
 \left\|M\sum_u\widehat G(u) f_u\right\|^2
 \le p_*\left(\sum_u|\widehat G(u)|\right)^2\le 2^k p_* .
```
For the equal-magnitude construction $`p_*=\exp(-128mD_{\rm KL}(1-1/512\,\|\,1-\delta))`$. Its exponent in bits per source clause is approximately $0.25901576$. Every $k=o(m)$ leaves exponential suppression, as does $k/m$ bounded strictly below this constant. The actual coefficient norm can yield a smaller cost. The same inequality applies to the fixed positive probability floor with its own padding and exponent. More independent phase information, or a different circuit, would require a further argument.

The magnitude hypothesis has an operational boundary. A local truth basis state on the displayed passing gadget configuration, together with an affine decoder, returns that configuration when run on the gadget because any projected affine input satisfying the target is fixed. The rigid padding is recognizable and can also be solved and reattached by spin propagation. On an arbitrary surviving verifier the team still has to construct useful concentrations or a different coherent operation without first knowing its witness. These bounds cover the specified circuit and direct measurement on its input graph. They give neither requested implication from $`P=\mathrm{BQP}`$ alone. Contemporary cycle-code work bounds imperfect decoding on other optimization instances, and recent threshold results treat random sparse linear systems. The calculation here bounds the native measured event through the sector law and explicit ternary gadget. [Apte et al., v2, November 2026](https://arxiv.org/abs/2609.40036v2) · [Augustino et al., v1, November 2026](https://arxiv.org/abs/2611.12718v1)
