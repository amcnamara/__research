# Unknown errors in the second cubic coordinate

How much classical information is required when the second output may miss the cube? The relevant allowance on a tree can be based on the **entropy of the errors that actually occur on success**. A separate restriction on the affine image uses the **number of errors permitted**. They answer different questions. For instance all 64 error strings occur in one six-bit test below, yet they have only 0.207 bits of entropy.

## Model

Keep a fixed subcubic tree on $`m\ge2`$ binary flags with any joint law. At each edge $e$ write $`U_e,V_e`$ for the sums of the flagged columns on either side. The common output is $`(X,Z)=c+U_e+V_e`$ in two copies of $`F=\mathbb F_q`$, $`q=2^b`$, with a specified binary basis. An event $R$ of probability $`p\gt0`$ retains some draws. It can use other randomness. Measure in bits

```math
 C=\sum_e I(U_e\,;\,V_e),\qquad
 H=H_R(X),\qquad E=Z+X^3,\qquad h=H_R(E).
```

Only the entropies with subscript $R$ condition on retention. In particular the cost uses the **original** joint distributions without receiving $E$. The approximate verifier may require $`\mathrm{wt}(E)\le r`$ and reject further. The information result needs no prescribed radius.

## Measured tree cost

Set $`g=1+\log_2(m/p)+h`$. For $`H/g\to\infty`$ the aggregate satisfies

```math
 C\ge(3/2-o(1))pH\log_2(H/g). \qquad (1)
```

For a Hamming radius $`0\le r\le b/2`$, one may take $`h\le\log_2\sum_{j=0}^r\binom bj\le b h_2(r/b)`$, where $`h_2`$ is binary entropy. The last bound also holds with $r$ the retained **mean** weight up to half the length, by subadditivity, concavity and monotonicity up to one half. Thus a sublinear mean error and $`H=\Theta(b)`$ suffice when $`m/p`$ is polynomial in $b$. For a fixed number of bit errors the leading coefficient on $`pH\log_2 H`$ remains three halves in that regime.

### Why the prices stay unconditioned

[Proposition 1.5 of Czerwinski and Pott, version 3](https://arxiv.org/pdf/2411.12911v3#page=3) relates almost perfect nonlinearity to the Sidon property of an exact graph. The cube is one example. Translating vertically by one fixed error preserves the property. At four field bits a single fixed error gives at most two ordered representations of each nonzero difference. Permitting one error at any location, including no error, raises this to **32** for a vertical difference and **34** for a nonvertical one. [Erasing a fixed subspace](what-a-cubic-verifier-can-still-charge-after-erasure.md) that contains all these errors erases the entire second coordinate.

The original [product estimate](measuring-information-between-cubic-partial-totals-before-selection.md#from-the-measured-likelihood-to-a-price-at-a-cut) really can fail on this union. Take both totals independent uniform on $`F^2`$, with $`2b`$ flags on each side and zero offset. For the original product test the integer $M$ is $b$. For a set of $V$ shifts the product mass is $`V/q`$, giving moment $V$ and violating the single-level bound $`4/2^b`$ as soon as $`V\gt4`$. Giving the actual error to the [conditional tree bound](charging-only-joint-record-information-on-a-cubic-tree.md) as an edge record also changes the problem. At this cut the original mutual information is zero. Given any one error, the marginals remain uniform but the joint entropy falls from $`4b`$ to $`3b`$, costing $b$.

Instead keep the prices $`w_e,M_e,W=\sum_e w_e`$ of the [exact tree proof](charging-information-on-a-tree-of-measured-cubic-totals.md#a-price-on-each-outcome) throughout. They use only the original cell probabilities and their marginals. In particular $`\mathbb E W\le C`$. For each error value $z$ of positive retained mass write

```math
 \pi_z=\Pr_R(E=z),\qquad p_z=p\pi_z,\qquad
 t_z=\left\lceil\log_2(6(2m-3)m(1+2m)/p_z)\right\rceil .
```

Apply the product likelihood argument to the event $`R\cap\{E=z\}`$ and the graph translated by $`(0,z)`$. At each edge $`\mathbb E[1_{R,E=z}2^{M_e-w_e}]\le6(1+2m)`$. After conditioning on that event the probability of any failure of $`M_e\le w_e+t_z`$ is at most $`1/m`$, using the usual suppression of degree-two vertices. Only the offset changes. No price table is recomputed.

Let $`a=\lceil\log_2(4m)\rceil`$, let $`L\ge1`$ be the common number of radii and take integer thresholds $`\lambda_z\ge1`$. Put $`D_z=10(a+t_z+2)2^L`$. With $z$ fixed the [exterior lists on a chosen boundary](charging-information-on-a-tree-of-measured-cubic-totals.md#encoding-the-possible-labels) now encode the label with the original per-sample length bound. This argument only uses the conditional expectation of the **same** $W$ and the failure guarantee just obtained. For $`\lambda_z+t_z\gt m`$ use the trivial $m$-bit flag description. Therefore

```math
 H_R(X\mid E=z)\le8+a+4(\lambda_z+t_z)+2D_z+
 \left(\frac2{3L}+\frac{D_z}{\lambda_z}\right)\mathbb E[W\mid R,E=z]. \qquad (2)
```

Write $`A=a+2+\mathbb E_R t_E=O(g)`$. For any real $`s\gt0`$ take $`\lambda_z=\lceil s(a+t_z+2)/A\rceil`$. Then $`\mathbb E_R\lambda_E\le s+1`$ and the ratio $`D_z/\lambda_z\le10A2^L/s`$ is bounded uniformly. Average (2) and use $`H\le h+H_R(X\mid E)`$ and $`\mathbb E_R W\le C/p`$. This gives

```math
 H\le h+8+a+4(s+1+\mathbb E_R t_E)+20A2^L+
 \left(\frac2{3L}+\frac{10A2^L}{s}\right)C/p .
```

Replacing the conditional expectation in (2) by $`C/p_z`$ before averaging would pay separately for every possible error. To obtain (1) put $`u=\log_2(H/g)`$, $`s=H/u`$ and $`L=\lfloor u-4\log_2 u\rfloor`$ for large $u$. Then $`A2^L=O(H/u^4)`$.

If just the support bound $`V\ge|\mathrm{supp}_R(E)|`$ is known, a common slack also works. Use

```math
 t=\left\lceil\log_2(6(2m-3)m(1+2m)/p)\right\rceil+\lceil\log_2 V\rceil.
```

Sum the moment inequalities over shifts **before** conditioning on retention. The resulting global failure rate is at most $`1/m`$. Send all flags on any failure and use the same boundary description on good draws. Averaging over $E$ thus gives (2) with left side $`H-h`$, common $`t,\lambda,D`$ and last expectation replaced by $`C/p`$.

For example take $`m=2b`$, $`p=1/b`$, $`H=b`$, and $`r=\lfloor b/1000\rfloor`$. The ball has log size at most $`0.012b`$ by the binomial bound $`(1000\mathrm e)^{b/1000}`$. Using $`L=1`$ and $`\lambda=\lceil b/20\rceil`$ gives a limiting lower coefficient on $`pb`$ of at least

```math
 \frac{1-.012-4(.05+.012)-40(.012)}{2/3+20(.012)/.05}\gt1/22 .
```

This is a positive fractional radius beyond (1). The finite substitution falls short of $`1/22`$ at $`b=2^{18}`$ and clears it at $`b=2^{20}`$. At the other extreme, for odd $b$ output uniform $X$ using independent coordinate flags and set $Z=0$. Cubing permutes the field. Radius $`(b-1)/2`$ gives $`p=1/2`$, $`H=b-1`$ and **zero** cost.

## A path retains the square

For a fixed order of the flags let $`C_{\rm path}`$ sum the same costs over proper prefixes. The [measured path calculation](measuring-information-between-cubic-partial-totals-before-selection.md#finite-statement) gives the following variant. Set

```math
 B_0=\log_2\left(\frac{(m+1)(m+2)}2(1+\lfloor m/3\rfloor)\right),\qquad
 G=\log_2\left(1+\frac{6(m-1)(1+2m)}p\right).
```

Then

```math
 C_{\rm path}\ge\frac p2\big(H-4h-B_0-7-3G\big)_+^2.
```

Indeed take the same minimizing pair and price level, called $B$ in the path proof, with constant edge records. Its entropy is at most $`B_0`$. Once $E$ is specified the pair count in the [minimum gap estimate](measuring-information-between-cubic-partial-totals-before-selection.md#why-the-minimum-must-be-large) holds by translation. Thus $`\mathbb E_R\Gamma\ge H-h-B_0-3`$ in that proof's notation. For $`A_*=\max(0,\max_e(M_e-w_e))`$, summing the translated moments on a single error gives

```math
 \mathbb E[A_*\mid R,E=z]\le
 \log_2(1+6(m-1)(1+2m)/p_z)\le G+\log_2(1/\pi_z).
```

Average to get $`\mathbb E_R A_*\le G+h`$. The [integer level charge](measuring-information-between-cubic-partial-totals-before-selection.md#one-gap-forces-many-levels) on each tape is still $`2W\ge(\Gamma-3A_*-4)_+^2`$. Jensen's inequality and $`\mathbb E_R W\le C_{\rm path}/p`$ finish the proof.

## How many independent directions are necessary?

Here there is a separate geometric restriction even if computing the flags is free. Fix any nonempty set $`\mathcal E\subseteq F`$ of allowed errors of size $V$. For the given columns let

```math
 L_0=\{v:(0,v)\text{ lies in the binary column span}\},
 \qquad d=\dim_{\mathbb F_2}L_0,\qquad \ell=2^d .
```

These are the vertical directions. Let $`M=|\mathcal E+L_0|`$ and $N$ count distinct inputs in the first coordinate for which some flags could pass the error check, ignoring further filtering or preparation constraints. Then

```math
 2^H\le N\le M+2\sqrt{qV}\le2^d V+2\sqrt{qV}. \qquad (3)
```

Thus if $`H=b-o(b)`$ and $`\log_2 V\le(1-\delta)b`$ with fixed $`\delta\gt0`$, we need $`d\ge b-\log_2 V-o(b)`$. In particular the number of flags is at least $`2b-\log_2 V-o(b)`$, since projection onto the input needs at least $H$ dimensions. This applies for any fixed relative Hamming radius strictly less than half. Even an arbitrary law of dependent flags cannot bypass this rank test.

### The discrepancy estimate

Choose a binary affine section of the column image over its input projection and extend it to all inputs as $`x\mapsto A x+a`$. At an attainable input the possible second coordinates are exactly $`Ax+a+L_0`$. Write $`f(x)=x^3+Ax+a`$. Let $`N'`$ count all $`x\in F`$ with $`f(x)\in\mathcal E+L_0`$. This relaxes the input projection, so $`N\le N'`$. The discrepancy below bounds $`|N'-M|`$. It need not lower bound $N$ if some inputs are unavailable.

Use unnormalized Walsh transforms and the nondegenerate absolute trace pairing. For $`\gamma\ne0`$ write

```math
 W(\gamma)=\sum_{x\in F}(-1)^{\mathrm{Tr}(\gamma f(x))}.
```

For clarity the needed classical Gold bound has a short direct proof. Square the sum and set the second input equal to $`x+u`$. After factoring terms independent of $x$, the inner character sum vanishes unless $`(\gamma u)^{q/2}+\gamma u^2=0`$. Indeed the linear part of the exponent is $`\mathrm{Tr}(\gamma u x^2+\gamma u^2x)`$. Squaring the coefficient shows either $`u=0`$ or $`\gamma u^3=1`$. At most four choices remain, so $`W(\gamma)^2\le4q`$, with $`2q`$ sufficient at odd $b$.

Let $B$ be the indicator of $`\mathcal E+L_0`$. Its transform vanishes away from the annihilator of $`L_0`$ by translation invariance. Hence

```math
 \begin{aligned}
 q(N'-M)&=\sum_{0\ne\gamma\in L_0^\perp}\widehat B(\gamma)W(\gamma),\\[0pt]
 q^2(N'-M)^2&\le M(q-M)\,4q(q/\ell-1)\le4q^3 V .
 \end{aligned}
```

The first inequality uses Parseval after removing the constant term and then Cauchy–Schwarz. The last uses $`M\le\ell V`$. Sparsity cancels the order of the subspace in the error term. [CubicErrorFourier.discrepancy](../lean/CubicErrorFourier.lean) checks this cancellation from the Fourier identity, the weaker Parseval bound $`qM`$, the support size and the Gold estimate. This proves (3).

### Attainability as an affine image

The matching leading rank is already supplied by [Alon, Dietzfelbinger, Miltersen, Petrank and Tardos, Linear Hash Functions, Lemma 2.1 and Theorem 6](https://theory.stanford.edu/~trevisan/cs174/linearhash.pdf#page=6). Use a surjective linear hash on $`\mathcal E`$ and its kernel as $`L_0`$. Here is the greedy argument to specify the cost. If the missing fraction of $`\mathcal E+L_0`$ is $u$, doubling by a random translate leaves expected missing fraction $`u^2`$. Some translate attains at most this. Append its direction to the basis, stopping upon coverage. Starting from the zero subspace, after at most

```math
 d_*=\min\{b,\lceil\log_2((b+1)q/V)\rceil\}
```

directions we cover the field. For the second bound the missing fraction is at most $`\exp(-V2^{d_*}/q)\lt1/q`$. For the cap $b$ the whole space works. The direct greedy implementation tries at most $`O(b q^2)`$ pairs of field elements. This is exponential in the bit dimension.

Take the $b$ unit columns for the input and the chosen basis for the second output. At each $x$ pick a representative in $`L_0`$ within an allowed error of $`x^3`$. All inputs pass with that choice of flags. This shows attainability of the **rank**, without any assumption on the cost of reproducing the necessary dependence. The information bound in (1) still applies when its premises hold. For instance, replacing the entire allowed error set by an arbitrary list of just one value **per input** is unsound. Taking that list to contain zero as the allowed second output at every input permits independent uniform inputs and zero cost. For odd $b$ the error then has $b$ bits of entropy.

## Independent biased flags

There is also a simple preparation restriction independent of vertical rank. If the flags are independent, even with different biases, put $`\mu=\max_x\Pr(X=x)`$ **before** selection. Then

```math
 p\le \Pr(E\in\mathcal E)
 \le V/q+2\sqrt{qV}\,\mu .
```

Indeed write $`\chi_a(x)=(-1)^{\mathrm{Tr}(ax)}`$. Translate the two outputs by the image of the modal flag vector including the offset. In these coordinates all joint character means are nonnegative, as products of nonnegative biases. For fixed second frequency $`\gamma`$, the sum over input frequencies of the absolute original means is therefore at most $`q\mu`$. By character orthogonality the translated sum equals $q$ times the mean of the translated second character restricted to zero translated input, with the probability of this restriction included.

For $`\gamma\ne0`$ the normalized Fourier coefficients of $`x\mapsto\chi_\gamma(x^3)`$ have magnitude at most $`2/\sqrt q`$ by the same squared-sum proof, allowing a linear term in the exponent. Expanding only that function gives $`|\mathbb E\chi_\gamma(E)|\le2\sqrt q\,\mu`$. The normalized Fourier coefficients of the error indicator have absolute sum at most $`\sqrt V`$ by Cauchy–Schwarz and Parseval. This proves the displayed estimate. In particular $`\mu=2^{-b+o(b)}`$ and a fixed radius fraction below half force exponentially small success. The stronger input premise here is a bound on the largest unfiltered mass. Retained Shannon entropy alone does not supply it.

## Reproduction

Run `python3 -B experiments/testing_hamming_errors_in_the_second_cubic_coordinate_on_a_tree.py`. [The checker](../experiments/testing_hamming_errors_in_the_second_cubic_coordinate_on_a_tree.py) uses the original product moment, the unchanged unfiltered tree tables and the actual translated exterior lists.

* On two uniform independent totals the four-bit test rejects the old single-shift product assertion at five allowed shifts. All five separate applications pass. Conditioning on error zero creates four information bits.
* Over four and five field bits with radii one and two, the two retained error entropies are 0.1529386 and 0.1697796 at retention $`245/256`$ and $`63/64`$. At six bits use the full set of 64 errors with one heavy zero. The retained error entropy is 0.2065887. The measured tree costs 34.0416009 bits and the integer price averaged per attempt is 4.5983047. All three runs use the actual per-word maximum slack to exercise the lists at small sizes. Across two thresholds there are 5,662 boundary tests and 3,714 direct-edge tests. These check geometry and label availability. They do not estimate the universal slack from data.
* The 360,256 Fourier tests enumerate all binary affine maps, subspaces and radii at two and three bits. Through eight bits they sample linear parts and subspaces, using every shift. The direct counts at all offsets for the exhaustive part and at zero offset for the sampled part agree with the transformed counts. Every tested discrepancy satisfies the bound. The greedy covering tests verify the decrease of the uncovered fraction at each step.
* On seven field bits use seven input columns and four vertical columns. For radius one, take either the basis with decimal entries 7, 25, 42, 75 of the binary Hamming code, or the first four unit columns. Uniform independent flags give success $`1/16`$ and zero unfiltered cost in both cases. The code admits all 128 inputs once each. The coordinate layout admits 48 inputs once and 16 five times, so the retained input entropy is only 5.54879494 bits. Selecting one word per attainable input uniformly instead gives success one and tree costs 29.8068055 and 30.9501828 bits on the same balanced 11-leaf layout.

The signed archive `a497ef3d0` passed the Python checks and `cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/CubicErrorFourier.lean` using Lean 4.19. The algebraic lemma depends on `propext`, `Classical.choice` and `Quot.sound`. All support, product and cell-price checks are integer computations. Printed information costs use floating point. The tree, path, Fourier and biased-source arguments beyond the algebraic lemma are written proofs. There is no unrestricted verifier or preparation lower bound here.
