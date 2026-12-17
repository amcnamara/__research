# When distinct measurement rows give the same advantage for every symbol

December 17, 2026. BIAS, family 947, r1882.

An inverse-polynomial signed gap on the [full word challenge](when-two-affine-tags-omit-opposite-parts-of-the-measurement.md) suffices for search. What if the row just measures a polynomial-size field symbol of the word? We could then try every row on a small support, using the old clauses to bias the selection.

Here is a sufficient price for this approach on actual pairs and a construction forcing a scale term. With field size $q$, a normalized bias $`q^{-1/4}`$ can occur **equally for every symbol** even when a proportion $`1-q^{-1/4}`$ of the paired signal comes from distinct rows missing only two binary dimensions. The upper bound by pairing is then attained. The same signed print also admits a change by one tap which compares two hypothesized symbols exactly. It remains to choose hypotheses using the source.

## A price for a chosen family of measurements

Use the [same code and weighted interpolation principle as in the guard test](list-decoding-excluded-guard-buckets.md). Pack a unique payload in a binary field of polynomial order $q$ as coefficients of a polynomial $X$ of degree at most $D$, with $`1\le D\lt q`$. Fix a basis and public zero padding. For each $z$ in the field, $`Y=X(z)`$ is a binary linear function of the payload. Put $`E=\mathbb F_2^{\log_2 q}`$ and use the chosen coordinates for the symbols.

At a position $z$, measure the first high bit as
```math
                         T=(W+G(U,V))\cdot Y
```
in the [signed family](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), with $`c=1`$. Here $G$ is any public bilinear map from $`E\times E`$ to $E$ and $`U,V,W`$ are independent uniform vectors in $E$. As before use the composed row on the payload, zero coefficients on auxiliary variables, and ordinary affine shares including all copies. The rest of the measured bits can be sampled once, with their answers guessed once across every position and challenge. Their $`2^{26k-1}`$ possibilities cost polynomial time. The field, the number of positions and the old tag circuits are all polynomial in the payload size. Choose the outer arity $`m=2^k`$ large enough to pay for all of them with polynomial overhead. This is a particular distribution of allowed rows. They need not be uniform on the whole payload.

For each position and fixed other coins allow a score of the form
```math
       \rho_z=\mathbb E_{U,V} (-1)^{G(U,V)\cdot X(z)}
                   A_z(U,V)\langle f_z(U),g_z(V)\rangle .
```
Use the [opposite hidden factors and same-print simulation](when-two-affine-tags-omit-opposite-parts-of-the-measurement.md#the-comparison). In particular the sign of $`W\cdot Y`$ can go into a hidden factor. Both vectors have norm at most one. The public score $`A_z`$ is bounded by one and simulable at the correct fixed guesses, without the solution. Include actual retention, support choices and failure weights in the hypothesis. The signs of $`\rho_z`$ need not be known or even consistent across positions. For simplicity take one joint draw of the freezes for the whole table. An inverse-polynomial probability of meeting the test below suffices.

For a row pair $`u,u'`$ define $`h=u+u'`$, $`G_h v=G(h,v)`$ and the public vector
```math
     a_{u,u'}(j)=\mathbb E_v A_z(u,v) A_z(u',v)(-1)^{j\cdot v}.
```
Form the nonnegative weights
```math
     B_z(y)=\mathbb E_{u,u'}|a_{u,u'}(G_h^\top y)|,\qquad
     K=\mathbb E_h\sqrt{|\ker G_h|}.
```
For a site-dependent map use its own $K$ at that site. Include the diagonal. The pairing and energy bounds are
```math
                  \rho_z^2\le B_z(X(z)),\qquad
                  \sum_y B_z(y)^2\le K^2 .                    \qquad (1)
```
The first follows by applying Cauchy outside the $u$ sum and expanding, just as in the [one-pair inequality](when-two-affine-tags-omit-opposite-parts-of-the-measurement.md#stop-after-one-pairing). For the second, Parseval gives $`\sum_j a_{u,u'}(j)^2\le1`$. Each nonempty fiber of the transpose has size $`|\ker G_h|`$ by rank equality. Thus before averaging, the Euclidean norm of the vector of absolute values indexed by $y$ is at most the square root of that size. Apply the triangle inequality. [RepeatedLabels.energy](../lean/ChargingRepeatedWalshLabels.lean) verifies the pullback and averaging bound for arbitrary finite maps, before dividing by the number of pairs.

We can center at any computable thresholds $`t_z\in[0,1]`$. Use $`B'_z(y)=(B_z(y)-t_z)_+`$. The [weighted interpolation test](https://www.site.uottawa.ca/~zhcheng/RS_soft_decision.pdf#page=4) of Koetter and Vardy, Theorem 3, recovers the payload if
```math
              \sum_z(\rho_z^2-t_z)_+
                  \gt \sqrt{D\sum_{z,y} B'_z(y)^2}              \qquad (2)
```
with inverse-polynomial slack. In particular for a common $K$, a sufficient mean square at zero threshold is $`K\sqrt{D/q}`$ plus slack. The actual norm in (2) can be better. For ordinary multiplication of symbols, $`K=1-1/q+1/\sqrt q`$. One can also take out the diagonal explicitly there, by setting the threshold to the common contribution of the diagonal.

For clarity, by (1) the score $`\sum_z B'_z(X(z))`$ is at least the left side of (2). Estimate all the $`q^3`$ entries of the public matrices by independent trials if needed. With entry error $e$ their pair products change by at most $`2e`$, and so do the centered weights. Thus the score changes by at most $`2qe`$ and the right side by at most $`2q\sqrt D\,e`$. A polynomial trial count and a union bound pay for any stipulated inverse-polynomial slack.

For the estimated table use multiplicities $`\lfloor M B'_z(y)\rfloor`$ with large polynomial scale $M$. The multiplicity cost, the sum of $`m(m+1)/2`$ over integer multiplicities $m$, is at most $`(M^2\sum (B'_z(y))^2+Mq^2)/2`$. There are at least $`s^2/(2D)`$ monomials of weighted degree at most $s$ for weights $`1,D`$, by summing the row lengths over the triangle. Taking $s$ just above the square root of twice $D$ times the cost leaves a nonzero interpolant. The rounding loss in score is at most $q$, and the extra degree is at most $`q\sqrt{DM}+1`$ above $`M\sqrt{D\sum (B'_z(y))^2}`$. Under (2) the integer score therefore exceeds $s$. Substitution of $X$ gives a univariate polynomial with more zeros counting multiplicities than its degree, hence zero. Extract all such linear-in-the-second-variable factors by the [same polynomial list procedure](list-decoding-excluded-guard-buckets.md), check padding, and verify each word directly. Use polynomially many independent freezes, both generator tests and the [same isolation and good-core payment](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word). Thus a uniform guarantee as in (2) for all sufficiently large unique sources would give $`\mathrm{NP}=\mathrm{RP}`$.

## A cubic phase

Now let $`q=\ell^4`$ where $`\ell=2^j`$. Identify $E$ linearly with four copies of the field of size $`\ell`$. Use $`\mathrm{Tr}`$ for its absolute trace. Write
```math
 \Phi(a,b,p,r)=\mathrm{Tr}\big((p+ar)(b+a^3)\big),\qquad
                       S(Z)=(-1)^{\Phi(Z)} .
```
Here $r$ is just the fourth coordinate. The phase has binary degree at most three. In particular $`a^4r`$ is bilinear. Use its third polar as the measurement,
```math
 \begin{aligned}
 G(U,V)\cdot Y={}&\Phi(U+V+Y)+\Phi(U+V)+\Phi(U+Y)+\Phi(V+Y)\\[0pt]
                 &+\Phi(U)+\Phi(V)+\Phi(Y).
 \end{aligned}
```
The right side is trilinear by third differencing binary monomials. Thus the coefficient computation does not use $Y$. Only an affine measurement of the payload is required.

For a fair independent bit $s$ put three gates in the old formula, where addition of bits means XOR,
```math
 \begin{aligned}
   P &=\Phi(U+V)+\Phi(U)+\Phi(V),\\[0pt]
   L &=\Phi(U+Y)+\Phi(Y)+s,\\[0pt]
   R &=\Phi(V+Y)+W\cdot Y+s.
 \end{aligned}
```
The first is a public constant and the latter two omit opposite arguments as required, with $`W,s`$ frozen. Then
```math
                  (-1)^{T+P+L+R}=S(U+V+Y).                     \qquad (3)
```
Every symbol gives mean exactly $`1/\ell`$. Indeed average $S$ first over $p$, leaving just $`b=a^3`$ with sign one. Each single hidden sign alone gives zero contribution after averaging $s$.

## Why repeated arguments do not explain it

For $`h=(c,d,e,f)`$ set
```math
             C(h)=\mathbb E_Z S(Z)S(Z+h).
```
At fixed first row and its translate by $h$, multiply the two identities (3) and average over $V$. The second hidden sign cancels. The two first hidden signs give a fixed multiplier of modulus one. Consequently for $`A_z(U,V)=(-1)^P`$ the absolute Fourier value entering (1) is precisely $`|C(h)|`$, independently of the proposed symbol.

Write $`s_0=b+a^3`$ and $`s_1=b+d+(a+c)^3`$. Summing over $`p,r`$ requires
```math
                      s_0=s_1,\qquad a s_0=(a+c)s_1 .
```
This uses nondegeneracy of the trace pairing. At $`c\ne0`$ both values are zero, leaving no residual phase. We need $`b=a^3`$ and $`d=(a+c)^3+a^3`$. The latter map of $a$ is affine with linear part $`ca(a+c)`$, so has fibers of size two on exactly half the field. At $`c=0`$ we need $`d=0`$ and the remaining sign is $`(-1)^{\mathrm{Tr}((e+af)s_0)}`$. Thus
```math
 C(c,d,e,f)=
 \begin{cases}
   \ell^{-2}\#\{a:(a+c)^3+a^3=d\}, & c\ne0,\\[0pt]
   0, & c=0,\ d\ne0,\\[0pt]
   1/\ell, & c=d=0,\ f\ne0,\\[0pt]
   {\bf1}_{e=0}, & c=d=f=0.
 \end{cases}                                                  \qquad (4)
```
All values are nonnegative, so
```math
                B_z(y)=\mathbb E_h C(h)
                  =(\mathbb E S)^2=1/\ell^2
                       \quad\text{for every } y .
```
This attains (1) with equality. The diagonal contributes $`1/q`$, while the $`c\ne0`$ part contributes $`(1-1/\ell)/\ell^2`$. The flat table has squared norm one per site. With $`D\ge1`$ its score $`\sqrt q`$ does not strictly exceed $`\sqrt{Dq}`$. Subtracting the common floor at each site leaves no preference.

To price the ranks, fix $h$ and polarize $`\Phi(Z+h)+\Phi(Z)`$. Its pairing is $`G_h`$. Separate the first two and last two coordinates. In these blocks the last diagonal block is zero, and the mixed block, using trace dual coordinates, sends $`(a,b)`$ to
```math
              B(a,b)=(ca^2+c^2a,\ cb+da).
```
For $`c\ne0`$ the binary kernel is the line spanned by $`(c,d)`$, so the binary rank of this block is $`2j-1`$. For $`c=0,\ d\ne0`$ the kernel consists of $`(0,b)`$, giving rank $j$. In both cases the polar pairing on the first block vanishes when restricted to the kernel. In the first case it is alternating on a line. In the second case there is no quadratic term involving only $b$. For a block form with upper left part $J$, a radical vector must satisfy $`Bx=0`$ and $`B^\top y=Jx`$. Every $x$ in that kernel works because $`Jx`$ annihilates the kernel, and the remaining choices form a coset of the kernel of the transpose. The whole rank is therefore twice the mixed rank. In particular it is $`4j-2`$ on the first case. Even using the worst bound on the remaining $`c=d=0`$ part,
```math
        K\le 2(1-1/\ell)+\ell(\ell-1)/\ell^2+\ell^2/\ell^2
                   \lt 4.
```
So the sufficient root mean square from (1) and (2) is of order $`(D/q)^{1/4}`$. This example explains a $`q^{-1/4}`$ term even at fixed degree. It does not settle optimal dependence on $D$.

## On the same physical pair

Use the [diagonal correction](when-two-affine-tags-omit-opposite-parts-of-the-measurement.md#a-physical-correction). Lift a uniform public group mask to the loops, choose a uniform target high image and a uniform loop, and use the correction with predicate $`T+P+L+R=0`$. Now five physical readings suffice, including the loop. Denote the number of walk steps by $n$ here, so the pointwise genuine success is
```math
                 \frac12+\frac{n}{2d_0 2^b}S(U+V+Y),           \qquad (5)
```
where $`d_0`$ is the number of loops and $b$ is the high bit length. A replacement by a fair first bit gives $`1/2`$. It recomputes all downstream gates at the new root and keeps the old tags. The two measured candidates both have to survive. Require the same public and generator tests as in the linked calculation. Give zero on failure. For the construction we can use layouts with fixed named roles and the recovered exact group quotient. Pick the other measurements and late coins once. Testing both candidate addresses for each choice of the bit, high lists, span, public geometry and nonzero endpoints involves the same data across the row table. The probability that both survive has the [same constant lower bound](when-two-affine-tags-omit-opposite-parts-of-the-measurement.md#a-physical-correction) up to the unconditional losses there, including the untested suffix premise. The score formulas describe the retained table. The corresponding expectation including failures carries the retention probability. Off-promise reader time is bounded by the same public caps with a default on failure.

For this use choose the signing and names of the early roles in a fixed convention, for instance the first four names for the four roles, followed by a table of publicly clamped gates
```math
                     D_\beta=\Phi(U+V+\beta).
```
The table of $q$ positions fits under the old padding. A choice indexed by a public $`\beta`$ can use just that tap, with no supplied genuine symbol. On this convention the reader sees just the arity and signed clauses. The dimension and padding schedule can be fixed as functions of the arity. The remaining names can be shuffled and signed. This exhibits actual pairs under that convention. Other signings can conceal the roles. Where a rule is applied to an arbitrary layout, the cost of any failed identification belongs in the score.

Fix two hypotheses $`\beta,\beta'`$ differing only in the $p$ coordinate. With probability one half each, add $`D_\beta`$ or $`1+D_{\beta'}`$ to the parity in the correction predicate. This adds just one position to the table on each tape. At the same measured pair the normalized mean in (5), now including the choice of the extra tap and averaging over the row arguments, is
```math
       \frac{ C(Y+\beta)-C(Y+\beta')}{2}
         =\frac{{\bf1}_{Y=\beta}-{\bf1}_{Y=\beta'}}{2}.         \qquad (6)
```
Equation (4) proves the cancellation including every repeated row. The fair-bit replacement still gives zero normalized signal. An arbitrary table of weights centered along every $p$ line is a linear combination of these differences with polynomial norm for polynomially bounded weights. For instance, fix one basepoint per line and take a difference to that basepoint for each other value. Normalize the sum by the total absolute coefficient and choose the term and its sign at that probability, rounding to negligible error if necessary. These identities can implement a proposed preference on the actual pair. They do **not** give samples of the success event to someone who has only the clauses.

This distinction also limits the obstruction. The table in (1) uses the displayed public profile and no extra choice. An algorithm may read all old clauses, select another profile, or solve the source outright. The calculation gives no lower bound against those algorithms.

## Verification

The [signed experiment](../experiments/a_cubic_measurement_with_the_same_excess_at_every_symbol.py) uses $`\ell=4`$ and $`q=256`$. It checks binary degree, all $`256`$ derivative maps by basis evaluation and enumeration, the sign autocorrelation directly, and all differences in (6) for the selected displacement $`32`$. The rank census at ranks zero, two, four and six is $`2,2,60,192`$. The sums of unnormalized autocorrelations in those classes are $`256,0,768,3072`$. Thus $`3072/4096`$ of the squared response is from the last class. The common real success averaged over row arguments at the reduced sizes is $`65/128`$.

Use four old payload bits, one per coefficient of a binary polynomial. At $`z=2`$ their evaluation in the chosen byte field is $9$. The reduced source fits a table covering the sixteen pairs of labels $`i,i+32`$ with $`0\le i\lt16`$. At $`U=109`$, $`W=133`$ and $`s=1`$, take $`V=5,18`$. The difference is one of the rank-six directions carrying positive autocorrelation. The two signed instances each have $`1110940`$ positions and $`4614878`$ clauses. The reader sees the actual clauses and arity. Its fixed signed roles are built into the rule. Generating-side checks verify the roles, both words, the eight distinct high images, and the value on every public tape. The first bit is inverted by changing one untapped constant share, then all early chains and late gates are replayed. Only the genuine pair has to satisfy the original clauses.

The original scores are $`15/32`$ and $`17/32`$. On each of the **same** prints, eight paired choices give $`1/2`$, four give $`15/32`$ and four give $`17/32`$. The choice at $`i=9`$ gives $`17/32`$ and $`1/2`$ respectively. Every corresponding fair replacement gives $`1/2`$. The averaged identity (6) concerns the full field, so neither single result is an estimate of the identity by itself. The small example uses explicit old pins to check the measurement and taps. Scanning those pins would already suffice there.

Lean 4.19 at trust level zero checks the repeated-label energy lemma with standard axioms. The code tests the two full reduced signed examples and finite field identities. The rank argument, transfer and asymptotic statements are mathematical proofs above. No uniform weighting procedure reaching (2) on unrestricted payloads is known from these steps.
