# Tangent words and constant derivatives of a cubic syndrome phase

Let $S$ be the binary syndrome span and $`f:S\to\mathbb F_2`$ an explicit multilinear polynomial of degree at most three in a chosen basis. Write $`D_u f(x)=f(x+u)+f(x)`$. On a preferred-parity block $e=(i,j,k)$ the first site is on the left and the last two are on the right. Write $`u_e=e_i+e_j+e_k\in S`$ for its unsigned ambient site vector and $`s_e`$ for its preferred sign. The Fourier word law has mean signed parity correlation
```math
           C=\mathbb E_e s_e\,\mathbb E_{x\in S}(-1)^{D_{u_e}f(x)} .
```
The edge average is with printed weights. On the [annotated source](prescribed-exceptions-in-near-parity-sat.md), a word of correlation above $`16\alpha`$ has native loss below $`1/8-\alpha`$. All constructions here return a physical word on the original instance and can check its raw loss directly. [Fair phase and syndrome characters](word-extraction-from-syndrome-phases.md)

## Constant derivatives

Identify the native directions with constant derivative by coefficient arithmetic. Their span $V$ consists entirely of constant-derivative directions, and their constants extend to a linear functional on $V$ since $`D_{u+v}f(x)=D_u f(x)+D_v f(x+u)`$. Extend that functional uniformly to all physical site variables by binary elimination. This matches the original Fourier moments on the constant-derivative rows and gives zero on every other row, which lies outside $V$. The mean $L$ of its signed parity score is the directly computable contribution of the constant-derivative rows. Success at $`L>16\alpha`$ admits deterministic extraction by fixing affine generator bits to maximize the conditional parity score.

A nonconstant quadratic has absolute bias at most $1/2$. Indeed squaring the mean and changing to a shift variable gives bias squared zero or $`2^{-\mathop{\mathrm{rank}}\nolimits B}`$, where $B$ is its alternating polar form. A nonzero polar form has rank at least two, and a nonconstant affine polynomial has zero bias. Thus if $`C>1/2`$, the remaining rows contribute at most $(1-p)/2$ with $p$ the mass of the constant rows and $`p\ge L`$. It follows that $`L\ge2C-1`$. In particular $`C>1/2+8\alpha`$ suffices without a rank bound on $f$. The measured $L$ criterion can hold well below that sufficient threshold.

## Tangent words with affine corrections

Choose any linear projection $P$ of the ambient site space onto $S$ that is the identity on $S$. Put $`l_i=Pe_i`$ and $`r_j=Pe_j`$, so $`u_e=l_i+r_j+r_k`$. Choose one right endpoint $k$ for every edge; $j$ denotes the other. For a seed $`x\in S`$, use the following bit values on the native sites, with signs obtained by exponentiating $(-1)$:
```math
 A_i(x)=D_{l_i}f(x)+L_i(x),\qquad B_j(x)=f(x+r_j)+R_j(x),
```
where the corrections $`L_i,R_j`$ are arbitrary affine functions. The actual edge bit $`A_i+B_j+B_k`$ is quadratic in $x$: the two right cubic translates share their highest-degree part. Its mean sign can therefore be evaluated exactly after any fixing of coordinates of $x$ by quadratic Gauss summation. Optimize the conditional expected parity score one seed bit at a time. The resulting word attains at least the **exact computed tangent mean**, with polynomial arithmetic even when the global cubic has large rank.

There is a linear synthesis test which recovers the full correlation $C$. On a particular edge translating the Fourier derivative argument by $`r_j`$ gives the pointwise identity
```math
 D_{u_e} f(x+r_j)= D_{l_i}f(x)+f(x+r_j)+f(x+r_k)+D_{l_i}D_{r_k}f(x).
```
The last term $`H_{i,k}(x)`$ is affine. Therefore require
```math
 L_i+R_j+R_k=H_{i,k}+o_e(H_{i,j}+H_{i,k}) \qquad (1)
```
as affine functions, with a separate unknown bit $`o_e`$ to choose the endpoint on every edge. Equating all coefficients gives one ordinary binary linear system in the corrections and these bits. Whenever it is feasible, the tangent mean equals $C$ exactly, since changing the translating endpoint on one row preserves its uniform-seed mean. An arbitrary high-scoring cubic with this test satisfied gives a deterministic word as soon as $`C>16\alpha`$. One elementary class is a phase separable into a polynomial of left coordinates and a polynomial of right coordinates in a compatible projection: the mixed derivatives then vanish. More generally, if supplied corrections and endpoints disagree with (1) on average seed-and-edge probability $`\delta`$, the loss in signed score is at most $`2\delta`$. Each affine discrepancy has failure probability zero, one half or one, so this diagnostic is exact.

There is a further unrestricted choice of left response when left degree is bounded as on the high-girth source. Keep only the right tangent bits $`B_j`$. For a given seed the optimum total parity score is the sum over left colors of the absolute signed incident right-pair sums, with the original weights. On one color the Walsh moments of all its signed pair scores after any seed prefix are quadratic Gauss sums: a product of pairs has an even number of cubic translates. Invert the Walsh transform on that color to compute its exact conditional absolute mean. This takes polynomial time for logarithmic color degree and in particular for fixed degree. Greedily fix the seed then read the maximizing left signs. The computed guarantee dominates the tangent mean with *any* chosen left affine corrections at the same right corrections. This calculation uses all actual incidences of the color.

A control exhibits corrections that change the computed edge score. Use one left site and three right sites, with a block at each right pair. Their span is the subspace of even total right parity. Project the last right unit direction to zero and keep the left direction and the first two projected right directions as a basis. Let $`f=x_1x_2x_3`$ and take the edge joining those first two right sites, so $u=(1,1,1)$. Its derivative has mean $1/2$; the uncorrected tangent row has mean zero. The affine correction $`H_{1,3}=x_2`$ restores the target mean. The full calculation below also includes cases where the orientations of several rows must be reconciled.

## Heavy Fourier labels from arbitrary-length prefix evidence

For a subspace $`U\le S`$ and linear functional $b$ on it, the **unconditional** probability that the measured syndrome character restricts to $b$ is
```math
        \Pr[\lambda|_U=b]=
        \mathbb E_{x\in S,h\in U}(-1)^{f(x)+f(x+h)+b(h)} . \qquad (2)
```
This follows by expanding the indicator in shifts, then using the derivative formula. In independent uniform coordinates of $x$ and $h$ the exponent in (2) has degree at most three even though both arguments now vary. The explicit pseudorandom generator for fixed-degree binary polynomials has seed length $`O_d(\log n+\log(1/\epsilon))`$ and deterministic polynomial enumeration cost at inverse-polynomial error. Use the generator at half the desired error when converting a Boolean-event probability to a sign expectation. This approximates (2) additively for an *arbitrary* prefix length. The same argument works at every fixed phase degree. [Viola, Theorem 2 and the explicit generator](https://www.cs.columbia.edu/~viola/papers/d.pdf)

Fix $`\eta\ge1/\mathop{\mathrm{poly}}\nolimits(n)`$. In a fixed basis of $S$, extend every surviving partial label both ways. Keep prefixes whose estimated probability is at least $`3\eta/4`$, using error at most $`\eta/4`$. Every label of mass at least $`\eta`$ survives; every retained prefix has true mass at least $`\eta/2`$. Hence there are at most $`2/\eta`$ at each depth. This lists a polynomial number of full syndrome characters covering every heavy one. It never divides by a small prefix probability.

For each listed character compute a physical word extending it by elimination. Its parity score is identical on every extension. If a heavy character exceeds $`16\alpha`$, this returns a witness below the native NO budget. More generally the physical Fourier measurement is uniform on the affine fiber of extensions of each character. If some listed fiber has inverse-polynomial *conditional* probability of improving the native raw threshold by fixed slack, use the [all-pass walk conditional-expectation extractor](verifier-walk-marginals.md#recovering-a-word-on-the-same-native-instance) on its independent affine generating bits. This also covers total inverse-polynomial successful probability on the heavy list at fixed slack. An individual physical word may have exponentially small probability merely from free fiber coordinates. Additive prefix estimates alone give no relative guarantee deep in a diffuse syndrome law. Producing a phase whose verified extractor works on every YES remains open.

The [finite checker](../experiments/tangent_words_for_cubic_syndromes.py) compares the tangent edge identities, the scalar affine-correction system, constant-derivative extraction and unrestricted-prefix probabilities with direct Fourier enumeration.
