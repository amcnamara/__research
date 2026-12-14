# A noisy cubic output with overlapping affine permissions

Let independent biased bits drive two layers. The first flags are free. Each later flag equals its own fresh bit times an affine permission on the first flags. Read two field elements $X,Z$ by an affine binary map of the physical flags. Even if every permission reads nearly the entire first layer and their rank grows linearly, **full retained input rate requires mean cubic error tending to at least half**, at polynomial length and inverse polynomial retention.

The reason is that either a small random change of enabled controls typically changes $X$, or the late layer carries little input entropy once the early tape is given. In the first case one can describe the change without listing the permissions. In the second case freezing the late **controls** exposes a single affine readout on the earlier flags. The price of the error word is paid only once. This also gives a depth bound.

## Statement

Allow $d$ control layers and $`m\ge1`$ independent Bernoulli controls, with arbitrary parameters including zero and one. A flag is its control times a binary affine function of previously generated layers' flags. In particular no flag reads its own layer. Let the attempt law be $Q$ on the whole tape and let $P$ be the law after keeping probability $`p\gt0`$. Any hidden tests are allowed, so $`pP\le Q`$. A fixed affine binary decoder reads $X,Z$ in a fixed basis of $`\mathbb F_{2^b}`$, with $`b\ge2`$. Put

```math
 E=Z+X^3,\quad \delta=\mathbb E_P\mathrm{wt}(E)/b,\quad
 u=\log_2(1/p),\quad \ell=\lceil\log_2(m+1)\rceil,\quad
 a=u+\log_2 b+2.
```

Write $`f(x)=h_2(2x(1-x))`$ for binary entropy of the mismatch of independent bits of rate $x$. Then

```math
 H_P(X)\le b f(\delta)+15d\ell a. \qquad (1)
```

Here $f$ is concave on the entire unit interval because the mismatch probability is concave and takes values in the increasing half of binary entropy. This includes conditional error rates above half. At polynomial length and inverse polynomial retention a fixed rate excess over $`f(\delta)`$ requires $`d=\Omega(b/\log^2 b)`$. For two layers, retention at such a fixed excess is at most $`2^{-\Omega(b/\ell)}`$ at polynomial length.

The [exact fair layer result](fair-cubic-label-entropy-at-any-guard-width.md) is stronger for exact outputs from fair controls and even allows unlimited width. The [enabled-decision bound](paying-only-for-dependence-on-enabled-guard-decisions.md) handles dependence at arbitrary depth on the exact graph. The [biased individual flag bound](testing-high-retained-input-entropy-on-biased-cubic-flags.md) and its [improved charge](a-biased-projection-for-the-half-rate-cubic-test.md) give a stronger half-rate obstruction on unguarded bits over much of the noise range. The [independent block redraw](testing-independent-small-blocks-against-a-noisy-cubic-output.md) needs unconditional independence across the chosen cut. If one early bit enables many later flags then a cut that separates them may fail this premise.

The [quadratic extractor preprint, Theorem 1.3](https://arxiv.org/pdf/2611.07266#page=3) changes the function applied to a source generated from uniform bits. Here the error test stays fixed. The useful comparison was fractional packing in a matroid, specifically [Edmonds, Matroids and the greedy algorithm, 1971, (39)–(44)](https://deltadbu.github.io/UCAS_algorithm_course/Lectures/Edmonds1971.pdf#page=6). It replaces a requirement of independent columns by a bound on the total weight inside every span. We need that change even when arbitrarily many light controls use repeated directions.

## Selecting enabled directions by weight

Freeze the earlier tape $A$ and call the fresh last tape $B$. Let $J$ contain exactly the enabled last controls. Their first-coordinate columns are fixed vectors $`v_i`$ of the decoder, with ranks denoted by $R$ on index sets. Give site $i$ the probability $`w_i\le1/2`$ of its rarer control value, with a fixed convention on ties. Write $`w(U)=\sum_{i\in U}w_i`$. Put

```math
 t=2\lceil u+\log_2 b\rceil .
```

Scan $J$ in a fixed order. Add an index to $S$ only if every subset $`U\subseteq S`$ of the enlarged set obeys $`w(U)\le R(U)`$. Stop at weight at least $t$ or after all candidates. Always $`w(S)\lt t+1/2\le2a`$. Both the set and the stopping alternative depend only on $A$. This is an existence argument. Exhaustive subset tests would suffice, and the entropy bound gives no efficient sampler.

**If the threshold is reached**, the projected sum on $S$ has largest atom at most $`(4/7)^t\le p/b`$ under its independent controls. To see this, scale the weight vector down to $`\lambda`$ of total $t$. For each subset its sum is at most the minimum of the rank and $t$. Thus $`\lambda`$ belongs to the base polytope of the vector matroid truncated at rank $t$. By Edmonds it is the mean indicator of a random independent set $I$ of size $t$. Fourier inversion at any point bounds its mass by the following expression, with $y$ uniform on the binary dual space and $`c_i(y)=1_{\{y\cdot v_i=1\}}`$.

```math
\begin{aligned}
 \mathbb E_y\prod_{i\in S}(1-2w_i)^{c_i(y)}
 &\le\mathbb E_y\exp\left(-2\sum_i\lambda_i c_i(y)\right)\\[0pt]
 &\le\mathbb E_{I,y}\exp\left(-2\sum_{i\in I}c_i(y)\right)
 =\left(\frac{1+e^{-2}}2\right)^t .
\end{aligned}
```

The product means only the factors with parity one. The last two steps use convexity and independence of the dual parities on $I$. Use $`e^2\gt7`$ and $`(4/7)^2\lt1/2`$.

**If the scan falls short**, all the omitted enabled columns together have rank at most $`2w(S)`$. Indeed choose $`U\subseteq S`$ maximizing $`2w(U)-R(U)`$. Comparison with the empty set gives $`R(U)\le2w(S)`$. For each missed $i$ some $`V\subseteq S`$ witnesses the failed insertion, so $`R(V\cup\{i\})\lt w(V)+1/2`$. Put $`j=R(U\cup V\cup\{i\})-R(U)`$. By submodularity, feasibility on the intersection and optimality against the union,

```math
 j\lt w(V)-w(U\cap V)+1/2
 \le (R(U\cup V)-R(U))/2+1/2
 \le j/2+1/2.
```

Thus the integer $j$ vanishes. Every omitted column lies in the span of $U$. [GuardedLayerRank.omitted](../lean/GuardedLayerRank.lean) checks the argument for any monotone submodular natural rank vanishing on the empty set, given the failed insertion witnesses.

In either case let $N$ count selected sites whose controls take the rarer value. Under $Q$ conditional on every $A$, $`\mathbb E_Q[2^N\mid A]\le\exp(w(S))\le\exp(2a)`$. Under any further retained sublaw of unconditional probability $r$ we therefore have

```math
 \mathbb E N\le \log_2(1/r)+4a.
```

A count followed by the sorted exceptional global indices costs $`\ell(1+N)`$ bits.

## When the selected weight is large

Call the threshold event $D$, and its complement $L$. Under $P$ write their masses as $`\alpha,\lambda`$ respectively, reusing the scalar $`\lambda`$ only after the packing argument. Subscripts specify conditional laws. Set $`u_D=\log_2(1/(p\alpha))`$ and $`u_L=\log_2(1/(p\lambda))`$, dropping null branches throughout.

On $D$ retain the earlier tape and all last controls outside $S$. Given these data draw the selected controls twice independently under the conditional retained law. Both completed tapes have law $`P_D`$. Let $`\beta`$ be the probability that their first outputs agree. For fixed retained data before the redraw, the unfiltered law of the selected controls is a product, since $S$ depends only on the earlier controls. More explicitly, denote the conditioning data by $y$ with attempt probability $`q_y`$. On $D$ let $`a_{yi}`$ be the attempt probability of retention with selected first sum $i$, given $y$. Its entries are at most $`p/b`$ by the atom bound. The [common-suffix inequality](../lean/CubicBlockCollision.lean) yields, with zero contributions for zero denominators,

```math
 p\alpha\beta=\sum_{y\in D} q_y\,\frac{\sum_i a_{yi}^2}{\sum_i a_{yi}}
 \le p/b,\qquad b\alpha\beta\le1.
```

Send only the two lists of exceptional indices. The symmetric difference gives the changed flags, since all the selected sites were enabled and their common default values cancel. The fixed columns therefore give both output differences $`v=X+X'`$ and $`w=Z+Z'`$. There is no need to send the earlier controls or the selected set. Given $`\Delta=E+E'`$, the first input solves

```math
 vX^2+v^2X+v^3=w+\Delta.
```

There are at most two roots if $`v\ne0`$, and we allow $b$ bits otherwise. For each error bit at fixed $y$ the mismatch probability is twice its conditional mean times one minus that mean. The [averaged mismatch inequality](../lean/CubicBlockCollision.lean), followed by entropy subadditivity, gives $`H(\Delta)\le b f(\delta_D)`$, where $`\delta_D`$ is the retained mean relative error on this branch. Thus

```math
 H_D(X)\le b f(\delta_D)+1+b\beta+2\ell(1+u_D+4a). \qquad (2)
```

The two sampled words need only exist as a coupling. No conditional sampling oracle is assumed.

## When the omitted columns have small rank

On $L$, given $A$, the selected exception list gives the selected contribution, including its known default. The omitted sum costs at most $`4a`$ more bits by the rank result. Also $`I_L(A;B)\le u_L`$ because the original tapes were independent and the retained divergence to their product is at most $`u_L`$. Therefore

```math
\begin{aligned}
 H_L(X)&\le H_L(X\mid A)+H_L(X\mid B)+I_L(A;B)\\[0pt]
 &\le 4a+\ell(1+u_L+4a)+u_L+H_L(X\mid B). \qquad (3)
\end{aligned}
```

The slack in the first inequality is $`I_L(A;B\mid X)`$ since $X$ is determined by the tapes. This step preserves the earlier input entropy that conditioning on $A$ alone would lose.

Given the **raw** last tape $`B=z`$, each last flag is zero or its complete affine permission. Substitute these into the decoder. The resulting map is affine in the earlier flags, even if many guards read the same names. Let $`p_z`$ be the probability of retention together with $L$ given that raw tape under $Q$, and $`u_z=\log_2(1/p_z)`$ on the positive cases. The earlier attempt law stays a product. The later tape under $`P_L`$ has mass $`Q(B=z)p_z/(p\lambda)`$, so

```math
 \mathbb E_{P_L}u_B=u_L-D_{\mathrm{KL}}((P_L)_B\Vert Q_B)\le u_L.
```

For two layers this leaves an unguarded biased source at each $z$. For any depth, apply (1) inductively with $`d-1`$ layers and the same upper bound $m$ on the number of controls. At depth zero the outputs are constant. By concavity of $f$ and the last divergence identity,

```math
 H_L(X\mid B)\le b f(\delta_L)+15(d-1)\ell(u_L+\log_2 b+2).
```

Multiply by $`\lambda`$. The overhead is at most $`15(d-1)\ell a`$ because $`\lambda\log_2(1/\lambda)\le(1-\lambda)\log_2 e`$ and $`a\ge3`$.

## Total charge

Pay one bit for the branch and average (2) and (3). The two error terms sum to at most $`b f(\delta)`$ by concavity. The log costs average to $`\alpha u_D+\lambda u_L=u+h_2(\lambda)\le u+1`$. The overhead in addition to the induction charge is bounded by

```math
 3+2\ell(1+u+1+4a)+4a\le15\ell a .
```

Here three covers the branch, the extra root bit and the weighted collision. The two list budgets absorb the single list plus mutual information on $L$. This proves (1).

## Growing overlap with almost all entropy in the earlier tape

Let $b$ be even and take a uniform $b$-bit first tape $A$. Set $`g_i=\bigoplus_{j\ne i} A_j`$. The binary all-ones matrix squares to zero at even width. Adding the identity therefore gives an involution of rank $b$, so $g$ has independent fair coordinates. Put six late controls at each direction, all with permission $`g_i`$ and first column the corresponding unit vector. With bias $`1/4`$ the full scan can select four per enabled direction. On $k$ such directions the projected sum of those four copies per site has largest mass $`(17/32)^k`$. At width eight, 70 of the 256 first tapes have four enabled directions.

For a nearly full-rate test change the late success parameters to $`1/(6s)`$ with $`s=\lceil\log_2 b\rceil`$. Give the first tape the identity first readout. Let $R$ be the vector of late control parities before enabling, with independent coordinates of probability $`r=(1-(1-1/(3s))^6)/2\le1/s`$. Take all attempts. If $T$ is the overall parity of $g$ and $`\mathbf 1`$ the all-ones vector, then in binary coordinates

```math
 X=T\mathbf 1+g\odot(\mathbf 1+R),\quad
 H(X)\ge b h_2((1-r)/2)-1,\quad H(X\mid A)=b h_2(r)/2.
```

Here the product is coordinatewise. The product vector has independent coordinates and is recovered from $X$ and one additional bit. Thus fixing the earlier tape loses all but a vanishing fraction of the entropy. Nevertheless the scan reaches the threshold whenever at least $`2s^2`$ directions are enabled, since their total weight is $`1/s`$ per direction and this fits the rank inequalities. This occurs with probability tending to one.

Whatever affine second readout is used, (1) forces the mean error rate to tend to half. For the check give every unit first column its own cube as second column and minimize mean error by a fixed offset. Exact enumeration at widths 4, 6 and 8 gives input rates about $0.9883$, $0.9935$, $0.9915$ and error rates $0.3580$, $0.4398$, $0.4631$. At width $`2^{24}`$ the entropy rate lower bound is $0.9988$ while the conditional rate is $0.1217$. This last comparison uses the formula only.

## Finite checks and limits

The [checker](../experiments/testing_noisy_cubic_outputs_with_one_layer_of_affine_permissions.py) runs 960 selections on 240 weighted vector lists. On four directions with three copies of weights $`1/2,1/4096,1/2`$ in that order on each, the omitted rank is four at selected weight $`2049/1024`$. The factor two in the rank estimate can be approached. In contrast sixteen fair copies of a single column have weight eight but projected maximum mass one half.

The two-layer test uses the four all-other permissions, first probabilities $`(3/4,1/4,1/2,3/4)`$, two fair copies of each unit column in the late layer and a ninth copy on the first direction with probability $`3/4`$. Each column carries its cube. The checker uses all 8,192 tapes. Holding late physical flags at their zero-input values would miss 5,600 changes of the first output. Substitution of the actual controls gives every affine table correctly.

* Without filtering, mean relative error is $`1523/4096`$. The threshold four branch has mass $`9/128`$. The 131,072 ordered redraws collide with conditional probability $`1/16`$.
* Keep only relative error at most half, with an additional half rejection when the first raw late bit is zero. The overall probability becomes $`4449/8192`$, and error $`308/1483`$. The same threshold-four selection has unconditional retained mass $`297/8192`$ on $D$. Its 61,952 redraws give collision probability $`1/11`$ and mismatch $`36/121`$. This smaller threshold than the general prescription is justified here by the exact peak $`1/16\le p/4`$.
* On the complementary filtered branch the input entropy is about $2.94685$. Conditioning on the earlier tape leaves $1.40250$ bits and conditioning on the later tape leaves $2.06189$. Their mutual information is $0.35961$. The branch log cost is $0.98041$ and the mean next log cost $0.86024$. Probability and root tests are rational. Entropy comparisons are numerical.

```sh
python3 -B experiments/testing_noisy_cubic_outputs_with_one_layer_of_affine_permissions.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/GuardedLayerRank.lean
```

Lean 4.19 checks the omitted-rank step with only the standard axioms. The remaining argument is a mathematical proof. This charges generating the measured pair before any subsequent challenge. It does not bound arbitrary circuits, or testing a single requested parity with later communication. It supplies no general class implication.
