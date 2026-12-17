# The price of sharing a mask in a quadratic address test

December 17, 2026. Family 947, BIAS, r1875. Follow the [three-port test](three-separate-ports-in-a-quadratic-test-of-the-real-address.md) with arbitrary shared auxiliary bits. This time I bound the actual signed response after clipping. The input restriction is on how the old choices enter a calculation. On the same signed print, letting one mask multiply both a changed linear term and an unchanged quadratic term improves the tested advantage by a factor of $64$ for both signs.

## A partial average over one or two slots

Let $Y$ consist of $u$ independent uniform bits. For each slot $j$ give two linear subspaces $`V_{j,0},V_{j,1}`$ of a binary space $`V_j`$. They can have arbitrary dimensions. Draw $`\rho_j`$ independently and uniformly in $`V_{j,Y_j}`$. This includes choosing a bank of coefficients to randomize, setting the others to zero. For example one choice can leave the first coordinate bank untouched and the other leave the second untouched.

A response of the following form has a short approximation. On the product of the $`V_j`$ use
```math
 f(\rho)=c\,\mathbf1[\rho\in A](-1)^{Q(\rho)},\qquad |c|\le1 ,
```
where $A$ is affine, possibly empty, and $Q$ is binary quadratic, possibly with linear and constant terms. All these data may depend arbitrarily on a public parameter $`\omega`$, fixed through this step. The observation is the **average** $`g(Y)=\mathbb E[f(\rho)\mid Y]`$.

For each integer $`r\ge0`$ there is an ordinary coordinate decision tree $T$ of depth at most $`2r`$, bounded by one, with
```math
                  \mathbb E_Y |g(Y)-T(Y)|\le (7/8)^r.                \qquad (1)
```
The tree can depend on the whole public parameter. The statement does not require efficient tree construction.

Revealing a slot means learning which of its two subspaces to average over. After averaging, the remaining function still has the specified form. First impose the linear support constraints, eliminating the newly averaged variables. The residual support at this stage is affine. Each nonempty solution space in the eliminated variables has the same dimension. Parameterize it using an affine function of the remaining coordinates and free variables. For two free variables with a cross term use
```math
  \sum_{a,b}(-1)^{ab+aL+bM+N}=2(-1)^{LM+N}.
```
The new exponent is still quadratic. Each final free variable with just a linear coefficient imposes an affine constraint. All bases and normalizations can be kept fixed at this node. The same affine-support phenomenon appears in the standard basis expansion of stabilizer states in [Dehaene and De Moor, Theorem 5(ii)](https://arxiv.org/pdf/quant-ph/0304125#page=6). Only the real binary calculation above is used.

For the decay, restrict each remaining ambient space to the sum of its two possible subspaces. Write $a$ for the current magnitude, taking zero for the zero function.

* If there is a support equation with a nonzero linear coefficient, choose a slot where this coefficient is nonzero. It is nonzero on at least one of the two options. With probability at least one half the constraint eliminates half the choices at every fixed setting of the other slots. The new magnitude is then at most $`a/2`$.
* Otherwise take full support, disposing first of the zero function. Suppose the quadratic is nonconstant on some product of eligible subspaces. If its polar form on this product is nonzero, two individual basis directions already witness that fact. They belong to at most two slots. Reveal their slots. With probability at least one quarter the indicated choices occur. Sum on these two directions first, which costs a factor one half in magnitude at every setting of the other variables.
* If the polar form vanishes on every eligible product, the restriction to any one such product is affine. A nonconstant restriction then has a linear witness in one slot. On selecting that subspace the average vanishes on all compatible remaining choices. In using this case, the polar pairing of the witness with every other slot vanishes on the sum of its eligible spaces by linearity. Within the witness slot only its selected subspace is being averaged.
* If all restrictions are constant they agree at zero, so return this constant.

All other branches are nonexpansive. Thus on continuing branches the expected remaining magnitude, charging zero once a constant has been returned exactly, is at most $`(7/8)a`$. Unread slots are still uniform at every node. Stop after $r$ steps and use zero on unfinished branches. Iteration proves (1).

## Coupling to the real pair

Use $u$ old free choices determined by $u$ proper padded pins, so the old formula for each request has a **unique** assignment. One can set $`u=\Theta(m/k^3)`$ at $`c=1`$. The other old names can be pinned constants or a fixed deterministic circuit of the pins. More generally write $`W(Y)`$ for any injective old word table arising from such a fixed layout of unique sources. Generate all raw measurements and all late choices as in the [original score test](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores). The arities, polarities and orders are independent of the values of the old pins.

For a uniform binary $P$ on the old names let the response $`g_P`$ be as in (1), allowing **all parameters of that calculation** to depend on $P$. Let $`B(Y)`$ be any real function bounded by one, independent of $P$. Then
```math
 \left|\mathbb E_{P,Y} B(Y)(-1)^{P\cdot W(Y)}g_P(Y)\right|
 \le (7/8)^r+
       2^r\left(2^{-u}\sum_{j\le 2r}\binom uj\right)^{1/2}.             \qquad (2)
```
Indeed, replace each response by its own tree. At fixed $P$ use Cauchy on the at most $`2^{2r}`$ leaf contributions. In the resulting sum of squares include **all** cylinders fixing up to $`2r`$ bits. A cylinder fixing $j$ bits has
```math
  \mathbb E_P\left|\mathbb E_Y \mathbf1_C(Y) B(Y)(-1)^{P\cdot W(Y)}\right|^2
              \le 2^{-u-j}
```
by orthogonality on the distinct old words. There are $`2^j\binom uj`$ such cylinders. Take the square root after averaging. At $`r=\lfloor u/32\rfloor`$ both terms decay exponentially in $u$, for example by the binary entropy bound at $`1/16`$.

To apply (2), use the [support-dependent reservation](cancelling-the-private-prefixes-on-an-xor-of-majorities.md#from-reported-bits-to-the-paired-calculation) for each fixed description, candidate and nonzero Fourier mode of the measured address. This time $P$ is the **entire nonconstant part** of a private row in one bit hit by the mode. Fix everything but $`Y,P`$ and the internal slot masks. In the address character we get $`(-1)^{P\cdot W(Y)}`$. At fixed candidate all proposed readings on the chosen support and all other old nuisance factors are independent of $P$, even when the old word is nonlinear. These form part of $B$. The actual response on the proposed array change still uses the original reader on the unmodified print. Its inputs other than the old choices can be used without restriction in the public parameter. As before the signed difference sums over polynomially many modes and support descriptions. The common measured layout, with a separate position at each zero coefficient, keeps the reservation fixed throughout.

It follows that a signed response expressible as a sum of $`2^{o(u)}`$ such products of bounded old factors and bounded public responses has signed difference $`2^{-\Omega(u)}`$. Convex mixtures and a total absolute coefficient cost of $`2^{o(u)}`$ give the same conclusion. This statement is about the signed average over requests. The [absolute comparison](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) then precludes the larger constant on all sufficiently large genuine members.

## What counts as one observation

Consider arbitrary shared latent bits $w$ and one bounded observation of the sum
```math
 \sum_w(-1)^{Q_0(w)+L(\rho,w)} .
```
For fixed public parameters the entire exponent must be quadratic jointly in the accessible uniform masks $`\rho`$ and $w$. In particular each mask may multiply a linear equation in the latent bits, and there is no restriction on their shared structure or on the rank of the fixed polar form. The masks themselves are not supplied to the outer computation. Summing $w$ shows that the sum takes three possible values, zero and two opposite constants, with nonzero values given by one affine-supported quadratic sign times a common magnitude. The indicator of a particular value is a linear combination of the constant, the support indicator and the normalized sign, with absolute coefficient sum at most two. This prices arbitrary bounded clippings and also equality tests.

Allow a computation with a public side seeing the raw measurement rows, all common wiring, late data and independent coins, and an old side seeing the pin choices. Allow $`o(u)`$ interactive bits in total in addition to $`o(u)`$ three-valued observations. Choices at each stage may depend on the previous answers. Observation parameters must be set on the public side, plus the slot activation in the observation itself. At each fixed transcript, all masks must be fixed linear images of a common product of independent active masks, with fresh draws included by enlarging the product. This permits reuse of the same masks. Common shifts depending on public data can be absorbed into the exponent. Require the reported mask, correction indices and table to be produced on the public side.

For each transcript the ordinary message tests factor into old-only and public-only indicators. Observation tests multiply on the same masks. Products of the displayed normalized forms are again of that form by intersection of affine supports and addition of quadratic phases. The number of transcripts and expansion cost together are $`2^{o(u)}`$. Thus the preceding bound applies. In particular the old side can read the entire old input, and the public side can set up arbitrary shared quadratic auxiliary systems. An ordinary reader can instead read the old choices jointly with the measurements. This costs linear communication in the stated interface by simply transmitting the old pins.

One can also condition on, in total, $`o(u)`$ additional **linear** bits of the active masks to choose the polar terms. At a fixed answer path the additional constraints are affine, again at a cost of $`2^{o(u)}`$. Deterministic arbitrary quadratic systems set after receiving the entire old and measurement inputs together do not meet this restriction.

## Even arbitrary use of a short mask has a cost

There is a different bound when the public side can read every mask directly, including to set every quadratic coefficient. In this comparison the old bits are supplied **only** through their independent mask slots. There is no extra communication. Choose fixed dimension caps $`d_j`$ for the two possible subspaces in each slot **before** the measurement rows. Allow the subspaces themselves to depend on public data. Multiple drawings can be included in one product space per slot.

Both options at slot $j$ give the zero vector probability at least $`2^{-d_j}`$. Split off exactly this much mass as an independent erasure. Reveal even the erasure flags and every unerased old bit. The residual draws can now be simulated. The erasure set $E$ is independent of the uniform private coefficients $P$ from (2). Fix the flags and the unerased bits. Any bounded function of the revealed data and $P$ can give absolute mean at most $`2^{-|E|/2}`$ against $`B(Y)(-1)^{P\cdot W(Y)}`$. This follows by Cauchy and orthogonality on the still distinct completions. Exact cancellation at fixed $P$ is not needed and would in general fail with taps.

Averaging over the flags bounds the mode by
```math
  \prod_{j=1}^u\left(1-(1-2^{-1/2})2^{-d_j}\right)
        \le \exp\left(-(1-2^{-1/2})u\,2^{-\sum_j d_j/u}\right).
```
The polynomial mode and support factors give the necessary dimension budget for an inverse polynomial signed difference,
```math
               \sum_j d_j\ge u(\log_2 u-\log_2\log_2 u-O(1)).
```
This uses $`u=\Theta(m/k^3)`$. If the caps can follow the private coefficients, the fixed erasure law used in this proof need not hold.

## A shared coefficient breaks the linear test

There is a matching scale for the unary old source on the generator side. Take a binary field of size $q$, and let $`\gamma`$ have trace one. In each slot with bit $a$ use
```math
           V_a=\{(\rho,a\rho):\rho\in\mathbb F_q\}.
```
Both choices have dimension $`\log_2 q`$. For a public measurement coefficient $p$ take the sum over the two private field elements $`x,y`$ of the binary character with exponent
```math
       \mathrm{Tr}\bigl(p\gamma x+\rho xy+(a\rho)y\bigr).
```
At nonzero $`\rho`$, summing $y$ pins $x$ to $a$, giving $`q(-1)^{pa}`$. At zero the response is zero when $`p=1`$, positive otherwise. In particular a nonzero answer is always correct for the measured bit. The term $`\rho xy`$ is cubic in the joint mask and latent variables. Freezing the polar coefficients in advance of the old slot calculation would reveal the same coefficient multiplying the changed linear term. This violates exactly the joint quadratic restriction.

Multiply the slot sums, include the known constant sign and use one such query for each aggregate, reusing the mask vector. Their magnitudes have polynomial bit length. Whenever no query vanishes all the readings are known. The reduction knows the chart, so on a genuine pair with two distinct endpoints it can select a differing position. Otherwise it can fall back to a fair parity. No old bit has to be supplied to that side. Taking the least binary power $`q\ge4u/\ln u`$ gives
```math
       \Pr[\text{all masks nonzero}]=(1-1/q)^u
          \ge e^{-2u/q}\ge u^{-1/2}.
```
Hence even the larger absolute scale on this unary subclass is attainable at the displayed dimension budget up to an additive $`O(u)`$. This construction uses a known layout and easy source. In particular the slots directly encode the old choices. There is no representation here of an arbitrary unknown solution by these activated slots.

## The signed comparison

The [direct enumeration](../experiments/sharing_a_coefficient_in_a_quadratic_address_sign.py) includes all $4320$ nonzero affine-supported real quadratic signs on four binary coordinates up to global sign. Two slots each choose one of two one-dimensional coordinate axes. There were $3753$ nonconstant response tables. In $16$ cases the best one-step contraction among either single slot and the pair is exactly $`7/8`$. The largest absolute correlation with two-bit parity was $`4/16`$.

For a check with both old zeros and old ones, use $`q=8`$ and add the independent linear constraint mask $`\alpha(x+a)`$ inside the trace. The trace of one is one. Compare the shared term $`a\rho y`$ with the independent term $`a\tau y`$ on a fresh uniform $`\tau`$. In the independent test $`\rho`$ can be public, and only linear terms use the active slot masks. At nonzero $`\rho`$ the private summation now pins $`x=a\tau/\rho`$. Averaging over $`\alpha`$ gives the desired contribution only at $`x=a`$. The zero-polar case can be counted directly. For either public bit coefficient, the signed correlations returned by taking the sign and zero on a tie are
```math
  \begin{array}{c|cc}
  &a=0&a=1\\ \hline
  \text{independent}&57/64&57/512\\[0pt]
  \text{shared}&57/64&57/64
  \end{array}
```
Here the auxiliary equations can have different private solutions. The public signed clauses, genuine two words and requested measurement signs are identical.

The full [unary control](three-separate-ports-in-a-quadratic-test-of-the-real-address.md#signed-check) verifies those two words on $4614867$ clauses at $1110940$ names, reading the four old pin constraints by their printed literals with the generator's numbering. Two pins are one. For the first and third aggregate coordinates with opposite true bits, the improvement over the uniform substituted half is respectively the same in each comparison,
```math
 \frac{10556001}{17179869184}\quad\text{independent},\qquad
 \frac{10556001}{268435456}\quad\text{shared}.
```
Both use all eight targets and $128$ compatible group masks per target. The factor $64$ is exactly the cost of the two nonzero pins under the independent rule. This comparison prices sharing a coefficient on actual requests. An unrestricted public algorithm is outside the observation model and no complexity class conclusion follows.

```sh
python3 -B experiments/sharing_a_coefficient_in_a_quadratic_address_sign.py
```
