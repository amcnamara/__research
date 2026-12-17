# Three separate ports in a quadratic test of the real address

December 17, 2026. Family 947, BIAS, r1875. The comparison is on the [actual and substituted words](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores).

A signed calculation on the small print gives a difference above $`0.00093`$ for each of two rows with opposite answers. The direct product law loses even on repeated unary restrictions. I prove a separate obstruction to paying by the second moment. **Any local quadratic device for three choices using three independent linear ports incurs a constant-factor charge**, under the sector and composition assumptions below. This leaves joint encodings and unrestricted public readers open.

## What the short calculation can measure

Fix the old formula with unique word $x$. The reduction knows its own layout, raw masks and signed renaming. It receives no hidden old assignment. Use one aggregate affine bit $`p_0+p\cdot x`$ of the measured root. A forecast with signed correlation $u$ can be scored on the [loop groups](one-public-parity-law-with-equal-gain-at-every-legal-address.md#the-check-on-the-weights). On a checked chart use a uniform target root $z$ and choose a uniform group parity conditioned to give the indicator of agreement of the forecast with that bit of $z$ on the target change $`V_z`$. Toggle a group where that change is one to enforce the condition. Lift to a parity of the whole physical groups. All other high changes give fair responses by binary linear independence of two distinct nonzero vectors. The high change is independent of the low suffix. With $`2^b`$ possible roots the genuine separation probability on this fixed print is
```math
  \frac12+\frac{u}{2^{b+1}} .
```
A uniform substituted root gives exactly half for either forecast. This identity assumes every high change has the indicated chart. A declined print can use fair guessing, retaining no signed difference there. When averaging, the factor multiplying the conditional score is the probability of acceptance. The procedure uses generator information for targeting. The calculation gives no anonymous recovery of that information.

The idea was to replace a joint sum over unobserved readings by a signed quadratic response. In the [October 25 ETH preprint, preview](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L730-L771), separating groups after fixing the measurement tuple still charges the tuple count, the within-group enumeration and Taylor orders through $`\lfloor3nR/Q\rfloor`$ in that source's notation. That computation supplies no polynomial clock for these forecasts. [Deterministic NC Quadratic Root Counting in Characteristic Two, Theorem 1](https://arxiv.org/pdf/2609.12669#page=2) does give the cost of one quadratic over a fixed binary field. Here all varying extension fields are expanded into bits. One can also check the evaluation directly.

Let $T$ be a vector of binary quadratic polynomials on $N$ bits, including the output register and auxiliary tests. Assume $N$ is even for convenience. The desired output is $`y=(x,0)`$. A uniform mask $`\lambda=(p,\rho)`$ gives
```math
 G(\lambda)=2^{-N/2}\sum_w(-1)^{\lambda\cdot T(w)} .
```
To sum a pair of bits $`a,b`$ occurring as $`ab+a\ell+bm+n`$, with the remaining functions independent of these two bits, replace the phase sum over the pair by $`2(-1)^{\ell m+n}`$. The exponent is still quadratic. An affine residual is immediate. All arithmetic uses polynomially many bits. Orthogonality gives the exact signed mean and second moment
```math
 \delta=\mathbb E(-1)^{p\cdot x}G=2^{-N/2}|T^{-1}(y)|,\qquad
 C=\mathbb E G^2=2^{-N}\sum_v|T^{-1}(v)|^2 .
```
The known affine constant just flips the output sign. The second-moment comparison uses $`\delta^2/C`$. Indeed clipping at $B$ loses at most $`C/B`$ in the unscaled signed expectation. For positive $`\delta`$, a dyadic $`2C/\delta\le B<4C/\delta`$ would leave correlation at least $`\delta^2/(8C)`$ after division by $B$. A small ratio alone gives no upper bound on every bounded use of $G$.

There is a special cost for a linear output register. After a change of variables write $`T(a,b)=(a,F(a,b))`$ for a surjective linear first register. For fixed $`\rho`$ let
```math
 H_\rho(a)=2^{-N/2}\sum_b (-1)^{\rho\cdot F(a,b)} .
```
Its magnitude is constant on an affine subspace $`L_\rho`$ and zero elsewhere, allowing empty support. Eliminate pairs in $b$ as above. The remaining linear coefficients in $b$ are affine functions of $a$, and all have to vanish. Since $`C=\mathbb E_\rho\sum_a H_\rho(a)^2`$, Cauchy applied to $`\delta=\mathbb E_\rho H_\rho(x)`$ gives
```math
 \frac{\delta^2}{C}\le
 \mathbb E_\rho\frac{\mathbf1[x\in L_\rho]}{|L_\rho|},
```
with the empty term zero. This is already the success probability of uniform sampling in the computed slices.

## A charge for three independent ports

Let $`\pi`$ be a linear projection of the device input $w$ onto its interaction coordinates, called ports. Allow an arbitrary quadratic vector $`B(w)`$ of local outputs. Let $`P_1,P_2,P_3`$ be subspaces of the port space whose sum is direct. Accepted inputs for choice $i$ must have $`\pi w\in P_i`$ and $`B(w)=v_i`$. Use these two conditions as the local definition of acceptance, with the following convention. No input with $`\pi w=0`$ has $`B(w)=v_i`$ for any $i$. Each choice has positive accepted count. Extra coordinates can record the local label in $B$. No equality of the three counts is assumed.

For a uniform local mask $`\rho`$ define
```math
 H(p)=2^{-N/2}\sum_{\pi w=p}(-1)^{\rho\cdot B(w)},\qquad
 A_i=\sum_{p\in P_i} H(p),\qquad
 d_i=\mathbb E_\rho (-1)^{\rho\cdot v_i} A_i .
```
Here $N$ counts only this device's bits. Each $`d_i`$ is its accepted count divided by $`2^{N/2}`$. Write $`d=\min_i d_i`$, $`r^2=\mathbb E\|H\|_2^2`$ and $`s_i=\mathbb E A_i^2`$. With $`\epsilon=2^{-16}`$,
```math
 r^2>(1+\epsilon)d^2\quad\text{or}\quad
 s_i>(1+\epsilon)d_i^2\ \text{for some }i.
```

Suppose all four upper bounds held. With probability at least $`1-768\epsilon`$, all three signed values $`(-1)^{\rho\cdot v_i} A_i`$ are at least $`15d_i/16`$, by their variances. In particular the affine support of $H$ meets all three axes. Let $j$ be the minimum dimension of its three intersections. The three direction spaces are independent, so the support has at least $`2^{3j}`$ points. Its common magnitude is at least $`(15d/16)2^{-j}`$ by the smallest intersection. If $`j\ge1`$ this costs at least $`2(15d/16)^2`$ in squared norm. The same holds for $`j=0`$ unless the support is one point, which must then be the origin. Consequently the event of the three bounds and support just at the origin has probability at least
```math
 2(1-768\epsilon)-(1+\epsilon)\frac{256}{225} > 0.83 .
```
On this event $`(-1)^{\rho\cdot v_1} H(0)\ge15d/16`$. Off it, even the absolute contribution to its expectation is at most $`d\sqrt{0.17(1+\epsilon)}`$ by Cauchy. The resulting positive expectation contradicts the zero accepted count at the origin.

For the composition claim take $u$ independent copies of the same device. All remaining outputs must depend only on the ports. Impose the same desired choice $i$ at every copy by requiring zero on the other sectors, with remaining outputs constant over $`P_i^u`$. In particular one may just report the port modulo $`P_i`$ in each copy. The desired count in normalized units is $`d_i^u`$. The collision sum $C$ includes all pairs with identical ports and matching local outputs, of total normalized weight $`(r^2)^u`$. It also includes all pairs with both ports in the desired sector in each copy and matching local outputs, of weight $`s_i^u`$. Use the larger lower bound, with no addition. Take a minimizing choice in the first alternative of the inequality, or its offending choice in the second. Then
```math
              \frac{\delta^2}{C}<(1+\epsilon)^{-u}.
```
This comparison holds for devices growing with $u$ when their design is common to all three requests. Choosing a different device after reading which port is forced, entangling the internal inputs across copies, or coupling outside their ports changes the hypotheses.

## The tested inverse ports

Take a field of size $`q=2^s`$. For each option $i$ use two field elements $`a_i,b_i`$. The output tests, desired to vanish, are
```math
 a_i^2 b_i+a_i,\qquad
 1+\sum_{i\text{ at one node}} a_i b_i,\qquad
 a_i a_j \quad\text{for incompatible choices}.
```
Include all within-node pairs as incompatible. These are quadratic in bits because Frobenius is linear. Read a selection bit by applying a binary linear functional taking one to one to $`a_i b_i`$. A nonzero port $`a_i`$ forces $`b_i=1/a_i`$, and a zero port leaves that private variable free. Exactly one option per node is selected on a valid input. Binary variable nodes and a three-way node per clause can express choosing the first true literal by pairwise exclusions with the relevant variable values, so a unique old assignment gives one choice pattern. A forbidden option can also be tested by reporting its port directly and requesting zero.

With $R$ options at $U$ nodes, the normalized desired count is $`(1-1/q)^U`$. This can stay bounded below. However, for every assignment of ports, independently varying all private variables at zero ports leaves the entire output unchanged. Hence
```math
 C\ge\mathbb E_a q^{|\{i:a_i=0\}|}=(2-1/q)^R.
```
The direct clipped test has a stronger problem. Give each of $n$ independent variable nodes a unary prohibition. This is a genuine old source after the ordinary deterministic ternary padding, using the pin in the local score. On each node the auxiliary masks on the two inverse tests, the sum, the edge and the forbidden port are independent uniform field elements $`u,w,v,e,l`$ via the trace pairing. Write $`\gamma`$ for the trace-dual element representing the selection functional on the option for one. At fixed measured coefficient $p$, summing the two private variables leaves allowed ports $`a,c`$ solving
```math
       ua^2=va,\qquad wc^2=(v+p\gamma)c .
```
When $`u,w,v,v+p\gamma`$ are nonzero each port has two possible values. This event has probability at least $`(1-1/q)^2(1-2/q)`$. In the resulting two-bit sum $e$ gives a fair cross coefficient. Independently $l$ makes the linear coefficient of the forbidden option fair. If the cross coefficient vanishes and this linear coefficient is one the sum vanishes. For $`q\ge8`$ this event costs at least $`1/8`$ of all masks even at fixed $p$. By independence across nodes
```math
 \Pr[G\ne0\mid p]\le(7/8)^n
```
for the entire measured mask. Any bounded signed return zero at a vanishing product loses its signal. This includes every single cutoff above, and any polynomial number of attempts whose conditional auxiliary masks still have the stipulated uniform law. The forbidden option itself is visible, so direct inspection escapes immediately.

## Signed check

The [program](../experiments/a_quadratic_sign_on_a_genuine_power_address.py) computes both the Walsh transform of the counts and a direct sum over the two sets of roots for every mask on each of the two unary conditions. At $`q=8`$, the trace itself reads the selection bit. The $131072$ cases give $`\delta=7/8`$ and $`C=267/64`$. Keeping just the sign, zero at zero, gives these means after multiplication by the true measured sign.

| Measured coefficient | Mean | Probability of a nonzero return |
| --- | ---: | ---: |
| $0$ | $`11809/32768`$ | $`20385/32768`$ |
| $1$ | $`2611/8192`$ | $`8943/16384`$ |

On the [prior reduced signed layout](one-conditional-loop-on-the-two-signed-words.md), generation seed $400$ and signed shuffle $847$, the score takes the four pin constraints from the physical ternaries using the generator's coordinates. It uses five aggregate affine masks $`(5,0,17,24,2)`$, with the low bit constant. The comparison uses the first and third as separate tests. The eight group changes agree across all four suffixes each. Of $2048$ target and initial-mask choices, $1152$ separate for a correct forecast and $896$ for an incorrect one. The independent verifier checks both endpoints on all $4614867$ clauses over $1110940$ names. The group change is $142$, root $1$, and the two actual measured bits are one and zero. In both cases the separation minus the substituted half is exactly
```math
 \frac{4299780042964819}{4611686018427387904}.
```
For $64$ repeated unary nodes with all measured coefficients one even the nonzero probability falls below $`1.5\cdot10^{-17}`$. This is a finite signed check and a failure of one composition on a growing source. It gives no uniform improvement on the [absolute comparison](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair).

The earlier one-literal comparison also depends on the source. The [independent signed neighbours](one-changed-sign-at-the-genuine-sat-address.md) at `887bd9139` and `451aa08c1` include $484$ trials excluding all eight images among $84256$ trials. Yet in all $`42128\cdot32^2`$ matched contexts the appropriate true polarity excludes none of the substituted images. Both scores are one half there, while a public sign scan recovers all $32$ choices.

```sh
python3 -B experiments/a_quadratic_sign_on_a_genuine_power_address.py
```
