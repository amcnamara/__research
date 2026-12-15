# Nearly cubic quantum reads to preserve one public choice

For the [indexed monotone terms](nearly-cubic-read-cost-from-one-indexed-monotone-term.md), a quantum algorithm with ordinary address access needs $`\Omega((n-h)^{3-\eta})`$ expected queries separately on four input laws. Here $n$ is the number of original names, $h$ the fixed prefix length and $`\eta\gt 0`$ any fixed loss in the exponent. Assume success at least two thirds whenever just one bit extends. The bound includes a law where **both** bits extend and one where **neither** does. In those cases require termination but impose no accuracy test.

A second version permits the coherent choice of one of many functions of bounded degree over $`\mathbb F_2`$. Charge the length of the address used on each invocation. The same four laws force the same exponent in total address cost. One coherent invocation with a whole mask register really can recover every activation. A classical scan and the existing receiver also work. These are restricted access results compatible with efficient search.

## The two clocks

The input is the original [fixed public pair](one-uniform-pair-for-all-clause-activations.md#the-public-positions), with the parameter choices and both marker trials of the indexed construction. The layout and history are public. Each variable clause position has one activation bit. The opposite convention gives its permission. The varying ternary right side gives that permission directly, since each signed contribution to an offset is either two or minus one. Three such contributions sum to zero modulo three. Disabling the clause adds ten. The quinary right side is unchanged. Both trials have the same clause data and different public pin data. No input-dependent state or preprocessing is free.

One ordinary query maps $`|j,z\rangle`$ to $`|j,z\oplus a_j\rangle`$ for these ordered bits. Addressing one bit of either printed trial by a known label has the same property needed below. Its value is constant or unary in one private input. The register needs logarithmically many address qubits. We allow arbitrary intermediate measurements, private randomness and workspace, and charge all input-dependent queries before the **measured** return. Input-independent computation is free for this count. A coherent branch that has not returned is still part of the computation. There is no postselection. Timing claims concern actual stopping probabilities.

For an integer budget $u$ and an answer $b$ let $`E_b(u)`$ denote the event of returning that answer by that budget. A worst-case cap forces the probabilities of these two events to sum to one on every input. Expected cost permits longer paths. The comparisons below explicitly control the sum on each law before turning it into a mean bound.

## One common set of laws

Use the [verified parameter calculation](nearly-cubic-read-cost-from-one-indexed-monotone-term.md#uniform-parameters-and-the-size-bound) for the construction of [Sherstov, Theorem 5.1, expanded version](https://arxiv.org/pdf/2209.01584v1#page=58). Let $f$ be its Boolean outer function on $B$ bits, with initial scale $t$, fixed recursion depth $K$ and $`\rho=(2/3)^{K-1}`$. Keep the same rounding and lists, with $k$ any fixed number of owners at least two. Start the induction at tolerance $`1/2-t^{-2}`$ rather than a fixed tolerance. The dictator still requires degree one. The loss per step in the proof via Theorem 4.5 is $`\theta^{-2}+2\Delta`$, with $`\theta\ge t`$ and $`\Delta`$ smaller than any inverse power. Thus at sufficiently large scales we can take

```math
\tau=(K+2)t^{-2},\qquad
D=\left\lfloor B^{(1-2\rho/3)/(1+\rho)}\right\rfloor,\qquad
\deg_{1/2-\tau}(f)\ge D.
```

By finite-dimensional approximation duality take a signed function on the outer cube with unit absolute mass, annihilating every real polynomial of degree below $D$, and pairing with $f$ above $`1/2-\tau`$. One derivation is to separate $f$ from the sum of the degree subspace and the closed uniform ball of that radius. Constants are annihilated. The positive and negative parts have mass one half each. Normalize these parts to probability laws $`\nu_1,\nu_0`$. Write

```math
a_i=\Pr_{\nu_i}[f\ne i],
\qquad a_0+a_1\lt 2\tau .
```

The last inequality follows by expanding the pairing as $`(1-a_0-a_1)/2`$. Condition each law on its correct value.

For each outer bit use a separate bottom group of $G$ columns with $k$ owners as in the [public compiler](nearly-cubic-read-cost-from-one-indexed-monotone-term.md#the-exact-positive-certificate). A one means a hit, a zero means none. In this proof each group actually has at most one hit. Given all outer bits, sample each group independently from its corresponding conditional law. Any common pair of such inner laws suffices for the individual-address proof. To obtain both results simultaneously use the balanced distribution specified below.

Denote the corrected, lifted laws by $`\mu_0,\mu_1`$. Use the two halves independently. On $`\mu_i\times\mu_j`$, bit zero extends precisely when $i=1$ and bit one precisely when $j=1$. Write the corner as $`ij`$. The distributions are existential. No efficient sampling or ability to see their source choices is assumed.

## The ordinary signed oracle

[Beals, Buhrman, Cleve, Mosca and de Wolf, Lemma 4.2](https://arxiv.org/pdf/quant-ph/9802049#page=5) bounds the real multilinear degree of the probability of an observed event by twice the number of queries. For $`E_b(u)`$ keep a return flag and stop before query $`u+1`$. Retain a separate unfinished outcome. One may defer the measurements and pad already stopped paths by queries on an invariant target. Equivalently each fixed instrument branch contributes unnormalized amplitudes of degree at most $u$, whose squared norms add. Truncate processing time as well if needed. Limits of probabilities on the finite cube preserve the degree bound and all the inequalities below.

Fix the other half. Every occurrence of a private bit, including its two trial encodings, is unary in one bottom entry. Average a monomial over the conditional group laws. Independence across outer locations makes this a product over the distinct groups touched, with each factor a function of just one outer bit. Every such function is affine over the reals. Multiple uses of a location never require independence within its group. Consequently $`E_b(u)`$ has mean given the outer bits of degree at most $`2u`$. For $`2u\lt D`$ the two unconditioned means are identical by the dual witness. Average also over the other half. Conditioning the varied half on correctness changes each mean by at most its discarded mass. Thus **on every edge of the four corners** the difference in early probability for either answer is at most $`a_0+a_1`$. This argument counts individual coherent reads without a communication overhead.

## Choosing a polynomial coherently

A real-degree argument by itself fails for a parity of many positions. Keep the same input, and now let one invocation select coherently among a list of Boolean polynomials of degree below $k$ over $`\mathbb F_2`$. A call returns one bit by XOR or uses it as a phase. The list is public given the measured history and may change with it. A lookup controlled coherently by additional workspace must include all of those alternatives in its list. In particular free classical adaptation cannot inspect the unmeasured quantum branch.

For the phase version charge $`\max(1,\lceil\log_2 L\rceil)`$ for a list of $L$ alternatives. For the bit version charge $`\lceil\log_2(L+1)\rceil`$. In the plus and minus basis for the target there are at most $`L+1`$ phases, including a common identity. These costs count address length at every invocation. They are within a constant factor of one plus the address length of a minimal binary encoding. They do not make the implementation from raw bits free.

**The inner distribution.** Apply [Sherstov, Communication Lower Bounds Using Directional Derivatives, Theorems 4.2 and 4.27](https://web.cs.ucla.edu/~sherstov/pdf/directional.pdf#page=58). Use a balanced distribution on no hit and unique hit with repeated discrepancy bounded by

```math
O\left(\left(\frac{k2^k}{\sqrt G}\right)^{1/2}\right).
```

An arbitrarily close approximation to the infimum suffices. The predicate convention can be reversed by complementing the corresponding outer coordinate. Independently lift the outer signed function using these conditional laws, keeping its sign. Write $`\Psi`$ for this lift before conditioning on correctness. Its absolute mass is one. A cylinder intersection is a product of $k$ indicators with factor $i$ independent of row $i$. For every such intersection $`\chi`$, the argument of [equations (109)–(111)](https://web.cs.ucla.edu/~sherstov/pdf/directional.pdf#page=60) gives

```math
|\langle \Psi,\chi\rangle|\le \lambda^D,
\qquad
\lambda=O\left(\left(\frac{k2^k}{\sqrt G}\right)^{1/2}\right).
```

Indeed Theorem 4.2 approximates the conditional mean of $`\chi`$ on the outer bits by a polynomial of degree below $D$ with this error. Pairing with the original signed function removes that polynomial. Our $`G=(2^k k\lceil\log_2 t\rceil)^2`$ ensures $`\lambda\le 1/2`$ eventually.

With one half fixed, any listed sign factors into $k$ signs omitting individual rows. Assign each binary monomial to a row it misses, exactly as in the [classical simulation](higher-degree-queries-at-a-single-forced-choice.md#from-a-communication-problem-to-one-pair-of-hard-laws). Products of any number of listed signs retain this form. Partition each factor by its two possible signs. This gives at most $`2^k`$ signed cylinder intersections **once for the entire product**. A separate factor for every time step is unnecessary.

**Adaptive lists.** Compare [Grillo and Marquezino, Fourier 1-norm and quantum speed-up, equations (25)–(31), v4](https://arxiv.org/pdf/1612.08070v4#page=10). Their fixed-query expansion bounds output coefficients by squared sums of path norms. Here the future lists and costs can depend on intermediate measurements. We give the needed accounting directly.

At each measured history retain the unnormalized state, purifying the initial state and refining all instrument outcomes by Kraus index. Write the state as $`\sum_i v_i\sigma_i`$, where the vectors are fixed for that history and the scalars are products of query signs. Put $`W=(\sum_i\lVert v_i\rVert)^2`$. Initially the weight is one. For an input-independent instrument with maps $`A_j`$, the sum of child weights is at most the parent weight. This follows by the triangle inequality in the Euclidean norm over $j$,

```math
\left(\sum_j\left(\sum_i\lVert A_j v_i\rVert\right)^2\right)^{1/2}
 \le \sum_i\left(\sum_j\lVert A_j v_i\rVert^2\right)^{1/2}
 \le\sum_i\lVert v_i\rVert.
```

For a coherent call of charged width $a$, resolve each vector into at most $`2^a`$ orthogonal address pieces and attach their signs. Cauchy–Schwarz gives an increase of at most $`2^{a/2}`$ in the sum of norms. Thus across a frontier the sum of $`W 2^{-\mathrm{spent}}`$ is at most one. Truncating at budget $u$, the sum of the early terminal weights is at most $`2^u`$. Dropping unfinished histories only decreases it.

Expand the squared norm at each early terminal. The sum of absolute coefficients of sign products is bounded by its weight, even before combining identical products. The difference in the two unconditioned probabilities of any early event is therefore at most $`2^{1+k+u}\lambda^D`$. The leading two accounts for normalizing the signed parts. Correct the two inputs as before. At budgets $`u\le D/2`$ the edge difference for each answer is at most

```math
\epsilon=a_0+a_1+2^{1+k-D/2}.
```

The proof handles measured stopping and different menus on different classical records. It does not treat a free input-dependent register as an instrument.

## The four stopping laws

Use $`u=\lfloor(D-1)/2\rfloor`$. In the ordinary count take $`\epsilon=a_0+a_1`$. The larger value just derived works in both counts. Suppose the required forced success is $p$. The event $`E_0(u)`$ has probability at most $`1-p`$ on 01, and $`E_1(u)`$ at most $`1-p`$ on 10. From any given corner the two distances to those opposite corners add to two. Compare each event along its own path and add. For either stated cost $C$, separately on **every** corner,

```math
\begin{aligned}
\Pr[C\le u]&\le 2(1-p)+2\epsilon,\\[0pt]
\mathbb E C&\ge (u+1)(2p-1-2\epsilon).
\end{aligned}
```

In particular if $`2p-1\gt 2\epsilon`$ no algorithm can always return within $u$. There is no deduction that every individual input takes that long. Since $`\epsilon=o(1)`$, the fixed-success claim follows from the [same scale comparison](nearly-cubic-read-cost-from-one-indexed-monotone-term.md#from-the-activated-term-to-four-costs). A list of at most polynomial size in $`n-h`$ spends at most logarithmic address cost per invocation. Choosing the exponent loss slightly smaller first gives the nearly cubic lower even in its number of invocations.

At the opposite extreme, index the list of **all parities** by the full subset vector on $S$ activation slots. A uniform superposition, a phase call and a Walsh transform return the activation vector exactly by [Cleve, Ekert, Macchiavello and Mosca, equations (3.8)–(3.9)](https://arxiv.org/pdf/quant-ph/9708016#page=7). This spends $S$ address bits in one call. Implementing that call by individual reads takes at most two per slot by computing, phasing and uncomputing. It also requires at least $`S/2`$ queries on arbitrary masks since the recovered mask gives full parity, whose exact real degree is $S$. On the indexed family ordinary reconstruction by scanning the varying slots and evaluating the saved term requests is already efficient. Charge the construction and checking of any full amplified presentation separately.

## A sharp one-query example on the actual addresses

In the [ordered fixture](../experiments/short_quantum_addresses_on_indexed_demand_trials.py) take a one-level selector with $m$ groups of span two, one output, width one and a one-entry list of color zero. The short option is the first position. The long option requires both positions. At each bottom position use three owners and two possible hit locations. At a first position keep the first location open at two owners and variable at the third. Close all other locations. In each half the resulting predicate is OR of $m$ bits. Each such bit controls two aliases in the printed data. A query to either copy is unary in the same bit.

Take an odd $`m\ge 3`$. Compare a live word uniform on the $m$ one-hot strings and the all-ones word with a mixture of the empty word and a uniform word of weight $c$, where

```math
c=(m+1)/2,\qquad w=m/c^2,\qquad
\Pr[\text{balanced component}]=w .
```

The two distributions match all products of one or two bits, including repeats. Single-bit means are $`2/(m+1)`$, and distinct-pair means are $`1/(m+1)`$. Hence every event of returning by one ordinary coherent read has the same probability on both distributions with the opposite half empty. Let $`D_b`$ be the probability on the all-dead input of returning $b$ by then. Giving the opposite half the live distribution makes this answer wrong. The mixture therefore forces $`(1-w)D_b\le 1-p`$. Summing yields

```math
D_0+D_1\le \min\left(1,\frac{2(1-p)}{1-w}\right).
```

Equality is attainable on this projected family, with correctness required for every nonempty word in the forced half. Choose a fair half and query a uniform superposition of its $m$ genuine variable slots and one fixed zero offset. Measure whether the state has left the initial ray. With $r$ hits in that half the detection probability is

```math
1-\left(1-\frac{2r}{m+1}\right)^2
 =\frac{4r(m+1-r)}{(m+1)^2}.
```

This is zero for none and at least $w$ for every nonzero count. On detection return that half. Otherwise with probability equal to the proposed dead upper bound return the opposite half. On the remaining paths perform a full scan. The only error on a forced instance requires choosing the live half, missing and returning early. Exact attainment uses arbitrary input-independent probabilities. Bounded fair coins can approach it from below. Removing the fixed reference would leave the all-ones word with an undetectable global phase.

The live law in this small example is **not** hard for a single full parity. Every supported word has odd weight. The stronger list proof uses genuine random inner groups, not this projection.

## Replay and separation of assumptions

At $`m=31`$ the test used 292 names, a one-bit fixed history, 32,855,840 public clause positions, 1,132 common required clauses and 1,488 private occurrences. The first two genuinely varying zero-based offsets were 21,874,627 and 21,874,691 on the two sides. Offset 31,481,563 supplies a common zero. Both trials, all 7,688 ordered within-half pairs of varying copies, four complete returned words on singleton and all-hit inputs, and the exact Walsh probabilities passed.

At $`p=2/3`$ the maximum early probability on the dead input is $`512/675`$. For the displayed algorithm the early probability on either forced mixture is $`267197/345600`$ and on the flexible product is $`605/768`$. Only the dead bound is claimed sharp. The [checker](../experiments/check_the_two_measured_quantum_clocks_on_public_trials.py) also recovered all 256 patterns on eight real slots by enumerating their parity-address transform.

On a separate 108-name fixture the first four phase choices control an intermediate measurement. One record stops. The other three select lists of two, four and eight possible quadratic signs. Expansion over all 15 terminal records agrees with direct amplitudes for all 64 choices of six private bits, producing 30 different laws. There are 594 zero event masses. For budgets two through five the sums of absolute coefficients after combining equal products within each record were 1, 3, 7 and 12. These small checks concern the exact algebra of the cost bound.

The formal control in [MeasuredActivationExits](../lean/MeasuredActivationExits.lean) covers the conditioning inequality, the four choices of starting corner, the expected-cost step, the dead ceiling and its elementary detection inequality. All five declarations passed on Lean 4.19.0 at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The polynomial and discrepancy arguments remain mathematical. The signed archive passed

```sh
python3 -B experiments/check_the_two_measured_quantum_clocks_on_public_trials.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/MeasuredActivationExits.lean)
```

The [earlier signed XOR access test](coherent-indexed-reads-of-signed-xor-clauses.md) prices approximating a full charge word. The [folded pivot comparison](quantum-clause-information-before-a-folded-pivot-query.md) allows an input-dependent memory sent before a fresh question. Here the receiver must retain one extension of a fixed prefix and has no advance information about the variable activations. The lower bound counts queries on a family with a direct polynomial-time solution. It gives no separation of unrestricted running times and no resolution under the external premise $P=BQP$.
