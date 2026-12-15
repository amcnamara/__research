# A fixed number of deliveries keeps the tagged cut prices apart

[Recovery restricted to the actual support](recovering-the-tagged-endpoints-only-where-the-input-lives.md) removes the outside message limits. It gives a polynomial price in the number of runs at the middle, including a penalty for small reverse traffic.

Consider the [twelve-site exchange](the-two-free-ends-prevent-a-cheaper-cubic-exchange-in-the-middle.md#a-literal-mask). Suppose the product of the local answers is always correct and every edge carries at most $`t\ge1`$ messages, counting both directions together. Then the total receiver information in bits satisfies
```math
 \sum_{j=1}^{11} C_j\ \ge\ 12+\frac{1}{[2(320t+100)5^t]^2}.
 \qquad (1)
```
This is uniform over finite work spaces, message lengths and input-independent shared entanglement. The [exact nonattainment argument](the-two-free-ends-prevent-a-cheaper-cubic-exchange-in-the-middle.md) only rules out equality with $`12`$ in each individual finite protocol. The distinction matters even for this fixed input. A long schedule can implement a perfect test of the input support at vanishing cost on that support.

## Input and protocol

The independent fair bits at the twelve sites are the coefficients in degrees $`0`$ through $`11`$ of a word $w$, with coefficient one in degree $`12`$, modulo $`X^{13}+X^6+X^4+X+1`$. Use the fixed binary dot product with $`641`$ on the coefficients of $`w^3`$ to define the exponent of the required sign $S$. Site one also has an independent fair sign $U$. The two ends each hold a tag and a payload of dimension $`k=4`$. Given the classical labels their joint state, listing the tags first, is
```math
 \rho_b=(I+bG)/(4k^2),\qquad b=US,\qquad
 G=(Z\otimes Z)\otimes F_k ,
```
with $Z$ the sign diagonal and $`F_k`$ the exchange of the two payloads. Write $`\rho`$ for the full physical input and $`\tau`$ for its version with independent maximally mixed end memories. Then $`\tau`$ is maximally mixed on $`19`$ qubits, $`\rho\le2\tau`$, and the two densities agree after tracing either endpoint.

Keep every environment, including a pure prior state independent of the input. For each delivery $M$ across a cut add $`c=I(R:M\mid B)/2`$ to the price there. Here $B$ consists of the receiving side before the send and $R$ purifies the entire input. Use fixed deliveries and local isometries. Long deliveries count at every crossed cut. Grant the [individual price calculation](what-it-costs-to-read-an-orthogonal-sign-across-a-cubic-cut.md#the-whole-line) and [literal ranks](../experiments/zero_information_on_the_two_ends_of_a_tagged_exchange.py). The ranks of the cross term are
```math
 (r_1,\ldots,r_{11})=(0,1,2,3,4,5,4,3,2,1,0).
```
Thus $`C_j\ge\min(r_j/2,2)`$ and the excess $`E=\sum_j C_j-12`$ covers each of the two outer prices and the middle excess $`C_6-2`$.

## A comparison in the presence of a travelling register

Use $`\|V\|_\gamma^2=\mathrm{Tr}(\gamma V^\dagger V)`$, the squared vector norm on a purification of $`\gamma`$. At a cut call an isometry local if it consists of separate isometries on the two inputs with a fixed pure shared state. The shared state and both local operations may depend on the cut and time.

Take two maps to the same output coordinates, including a bundle $H$ between the two sides. Suppose $W$ is local with $H$ at the first output, and $Y$ local with $H$ at the second. Then
```math
 \|W-Y\|_\tau^2\le \frac{k}{k-1}\|W-Y\|_\rho^2 .
 \qquad (2)
```
This also allows a trivial bundle.

Fix all classical labels. With components indexed by a basis of $H$, write the maps as $`(A_m\otimes B_0)_m`$ on shared vector $`\eta`$ and $`(C_0\otimes D_m)_m`$ on $`\omega`$. The label kets have been inserted at the input. Put $`P_m=C_0^\dagger A_m`$, $`Q_m=B_0^\dagger D_m`$. Both columns are contractions. The left resource changes from its half of $`\eta`$ to its half of $`\omega`$ under $`P_m`$, with the reverse convention on the right under $`Q_m`$. Using blocks indexed by tag and payload, retain the bundle index in
```math
 u_{sji}=\big((P_m)_{sj,si}\otimes I\,|\eta\rangle\big)_m,\qquad
 v_{sji}=\big(I\otimes (Q_m)_{sj,si}\,|\omega\rangle\big)_m .
```
Both have the left resource of $`\omega`$ and the right resource of $`\eta`$. Put
```math
 x=\frac1{2k}\sum_{s,i}u_{sii},\qquad
 x_{ji}=\tfrac12(u_{0ji}-u_{1ji})
```
and define $`y,y_{ji}`$ from $v$. Jensen on the $k$ diagonal averages and the parallelogram identity give
```math
 p+\frac1k\sum_{ji}\|x_{ji}\|^2\le\frac1{2k}\sum_{sji}\|u_{sji}\|^2\le1,\qquad p=\|x\|^2.
```
The same holds with $`q=\|y\|^2`$. Expand the overlap of $`W,Y`$ against the two input densities at these labels. Its real parts are
```math
 a=\Re\langle x,y\rangle,\qquad
 a' = a+\frac b{k^2}\Re\sum_{ji}\langle x_{ji},y_{ji}\rangle.
```
Indeed the exchange interchanges the two payload indices, and taking the adjoint on one side restores their common order. Cauchy gives $`a\le\sqrt{pq}`$ and $`k|a'-a|\le\sqrt{(1-p)(1-q)}\le1-a`$. This proves (2) after averaging. At a positive sign, a rotation $`e^{i\theta Z}`$ on the first tag in $W$ and on the second in $Y$ gives $`a=\cos^2\theta`$ and $`a'=a+\sin^2\theta/k`$, attaining the coefficient on that block.

## Local approximation at a nearly free end

At an outer edge and at any time let $V$ be the actual isometry from the physical input, including the fixed prior preparation. After $s$ crossings we can approximate it by a local isometry $W$ with
```math
 \|V-W\|_\tau\le d_s,\qquad d_0=0,\qquad
 d_{s+1}=5d_s+2\sqrt E .
 \qquad (3)
```
Additional blank local output registers are harmless. Carry those of the actual map untouched thereafter. Initially the representation is exact and local operations within a side preserve the estimate.

For the next delivery let $`D,L`$ be the physical inputs of sender and receiver. Denote the three outputs of $V$ by $`A,M,B`$ in that order. At this moment $W$ is local with $M$ still at the sender. By [Fawzi and Renner, equation (3)](https://arxiv.org/pdf/1410.0664#page=2) there is a recovery from $B$ of $`BM`$ on the actual input, with root fidelity at least $`2^{-c}`$ on $`RBM`$. [Sutter, Fawzi and Renner, Theorem 2.1, equation (7)](https://arxiv.org/pdf/1504.07251#page=3) supply a common choice at fixed $`BM`$ marginal. In this application that marginal can change. Nor do we start with a uniform channel estimate as in [Kretschmann, Schlingemann and Werner, Theorem 1](https://arxiv.org/pdf/quant-ph/0605009#page=6).

Dilate the actual recovery to $`T:B\longrightarrow M'BF`$, retaining the environment $F$. By Uhlmann, with blank extensions if needed, choose an isometry $`J:A\longrightarrow A_0 M_0 F`$ such that the two maps below are close on $`\rho`$. Here $`A_0,M_0`$ are copies of the original spaces, and we identify $`M'`$ with $M$ in the output.
```math
 \begin{aligned}
 X_1(V)&=(J_A\otimes I_{MB})V ,\\[0pt]
 X_2(V)&=(I_{AM}\otimes T_B)V ,\\[0pt]
 \|X_1(V)-X_2(V)\|_\rho&\le\sqrt{2(1-2^{-c})}\le\sqrt{2E}.
 \end{aligned}
```
In the second line the old registers $`A,M`$ occupy $`A_0,M_0`$. The recovery environment belongs with the sender for this purification comparison. It could carry information back.

Use **both** $F$ and $M$ as the bundle in (2). On $W$, the first construction makes both at the sender and the second makes both at the receiver. Reuse the two isometries and pay for the change of input in the inequality
```math
 \|X_1(W)-X_2(W)\|_\tau
 \le \sqrt{4/3}\big(2\sqrt2\,d_s+\sqrt{2E}\big)
 \le 4d_s+2\sqrt E=:y .
```
The factor $`\sqrt2`$ converting the two approximation costs comes from $`\rho\le2\tau`$.

There is a further step to obtain an actual local approximation **after** moving $M$. Purify $`\tau`$ by independent maximally entangled pairs on $`D R_D,L R_L`$. Reduce both constructions to $`R_D B M`$. The first reduction is exactly that of $W$ after delivery. In the second reduction $`R_D`$ is independent of $`BM`$, because the old sender outputs and $F$ are discarded. The root fidelity of these reductions is at least $`1-y^2/2`$.

Write the old local preparation as the shared state $`\eta_{PQ}`$, a sender isometry $`D P\longrightarrow A M`$ and a receiver isometry $`L Q\longrightarrow B`$. On both reductions invert this last isometry on its image, returning a fixed state on the orthogonal complement, and trace out $L$. The first state is now the normalized Choi state of the sender's preparation to $`MQ`$, with $A$ discarded. The second has form $`I_{R_D}/\dim D\otimes\sigma_{MQ}`$. Fidelity has not decreased.

Purify $`\sigma`$ as a new shared state on $`P'MQ`$. Uhlmann now gives an isometry $`D P'\longrightarrow A`$, enlarging $A$ if necessary, within vector distance $y$ of the first purification on this maximally entangled input. Reattach the old receiver operation on $`LQ`$, keeping $M$ at that side. This proves that $W$ itself is within $y$ of a genuinely local map after the send. Adding $`d_s`$ proves (3). In either direction, up to the cap, the error is at most
```math
 \delta=5^t\sqrt E/2 .
```

## Measuring every middle delivery on the same two inputs

Freeze a central delivery immediately after the sender prepares $M$. There are local descriptions at both outside edges. If an endpoint sends, use its description just after delivery. If an endpoint receives, use its description just before delivery. Otherwise either instant works there. Thus each description has an endpoint output excluding $M$. This is true even for a direct transmission between the two ends.

Decode both endpoints by local isometries inverse on their respective images, with extra blanks as needed. These two decoders are disjoint, preserve every entropy price on this wire, and can be applied simultaneously. In decoded coordinates the actual map is within $`\delta`$ in normalized Hilbert–Schmidt norm of each linear subspace of maps having identity on one specified endpoint input. Indeed each individual approximation has that form after decoding, with the old shared half included among the remaining outputs.

The two orthogonal projections commute. Each takes the mean of the diagonal blocks at its endpoint and inserts the identity. The projection onto their intersection therefore lies within $`\sqrt2\delta`$, and has form $`I_{\rm ends}\otimes T_0`$ with $`T_0`$ a contraction since it is a block average. Complete its polar isometry, adding output blanks if needed. For each singular value $u$ the squared change $`(1-u)^2`$ is at most $`1-u^2`$. The normalized sum of the latter deficits is the squared projection error, by orthogonality and the unit norm of the actual isometry. Thus the resulting joint isometry is within $`2\delta`$ on $`\tau`$ and $`2\sqrt2\delta`$ on $`\rho`$.

Here $`T_0`$ and its isometric completion can output registers at **both** ends as well as in the middle. Only the original endpoint inputs must pass through intact. To test that distinction, researcher 3033 proposed a fair coherent bit $z$ retained at site six. Send $z$ to the last site and $`z\oplus x_6`$ to the first, retaining the interior input bit $`x_6`$. Each recipient in isolation gets a fresh fair bit even given the input reference. Their two new registers together reveal $`x_6`$. The example already has the displayed identity on the original endpoints, with
```math
 |x_6\rangle\longmapsto 2^{-1/2}\sum_{z=0}^1
 |z\oplus x_6\rangle_{\rm first}|x_6,z\rangle_{\rm middle}|z\rangle_{\rm last}
```
inside the remaining isometry. Requiring a fixed input-independent joint state on the two residual endpoint registers would exclude this example and is unnecessary.

For this single joint isometry the price is identical on the two laws. Indeed purity gives
```math
 2c=H(AM)-H(A)+H(BM)-H(B).
```
All four marginals agree since they each omit an intact endpoint. Here $A$ includes the sender's endpoint and $B$ includes the other endpoint. This joint isometry serves only this delivery. There is no need to compose it with an approximation at another time.

For the perturbation use instead $`2c=H(R\mid B)-H(R\mid BM)`$. A vector distance $v$ of two purifications changes $`H(X\mid Y)`$ in bits by at most $`\pi(1+\log_2\dim X)v`$. This is the fully quantum [Tan and Tan v1, Corollary 2, equation (69)](https://arxiv.org/pdf/2610.25299v1#page=12), since the angle is at most $`\pi v/2`$. For a short derivation use the [log-ratio proof](two-forward-runs-charge-an-imperfect-cubic-reply.md#why-the-imperfect-return-can-be-avoided) with general density $`\gamma`$, $`\sigma=I_X\otimes\gamma_Y`$ and $`d=\dim X`$. Pinching on $X$ gives $`\gamma\le d\sigma`$, so both exponential moments of the uncentered log ratio are at most $d$. Its root second moment is at most $`\mathrm{arcosh}(d)\le\ln(2d)`$ by convexity of $`x\mapsto\cosh\sqrt x`$. The derivative in natural units is at most twice that bound along the regularized unit-speed purification arc. Taking the limit gives the stated estimate.

Since $`\log_2\dim R\le19`$, choosing a purification of minimal sufficient size for each law, each true wire price changes by at most
```math
 |c_\rho-c_\tau|\le40\pi(1+\sqrt2)\delta\le320\delta .
```
The work size and wire length have disappeared.

## Charge on the independent memory

At final time let $O$ multiply by the product of the local output signs. Write $S$ also for the diagonal input phase. Exactness is $`\|OV-VS\|_\rho=0`$. Approximate $V$ by $W$ at the first edge. Both $`OW`$ and $`WS`$ are local there since the first cross rank vanishes. Using (2) with an empty bundle and commutation of the phase with both laws gives
```math
 \|OV-VS\|_\tau
 \le 2\delta+\sqrt{4/3}\,2\sqrt2\,\delta
 \le 6\delta .
```

Use the [two forward runs](two-forward-runs-charge-an-imperfect-cubic-reply.md#why-the-imperfect-return-can-be-avoided) on the independent law at the middle cut. Purify the inputs locally and compare with applying $S$ to the reference copy of the words. Take $`R_A`$ on the six-site half without the pad, of dimension $`2^9`$, and $`B R_B`$ on the opposite side including its references. Initially $`I(R_A:B R_B)`$ increases by exactly $`5`$ under the phase. Indeed tracing out the physical first half leaves the reference words classical on that half and induces $`2^5`$ equally likely orthogonal characters on the other half with its reference. Pure prior entanglement and independent memory add zero to this difference.

At the output the difference is at most $`60\pi\delta`$ by the conditional entropy estimate and the last vector comparison, since applying the local output phases preserves the information. At each wire the two receiver charges agree under the reference phase. The chain rule bounds the increase in the unphased information for sends to $B$, and by purity bounds the decrease of the phased information for sends away, in either case by the single unhalved charge. The opposite changes have favorable signs. Thus
```math
 C_6^\tau\ge 5/2-100\delta,\qquad
 E\ge C_6^\rho-2\ge 1/2-(320t+100)\delta .
```
If $`(320t+100)\delta\ge1/4`$, substitute the definition of $`\delta`$. Otherwise $`E\ge1/4`$. Both prove (1).

## Why the cap enters this proof

Consider a test run **before** the classical action protocol. Start a qubit at the first site in zero. Repeat an even number $N$ of times. Rotate by $`\theta=\pi/(2N)`$, then apply $`-USG`$ on the active component. To do so, a carrier is blank on zero. On one it collects all input registers coherently on a trip along the line. At the last site perform the signed exchange, evaluating the public cubic phase and uncomputing scratch space. Undo the trip to restore the ownership of every register. Each edge sees two deliveries per iteration. The occupied part of a carrier has dimension at most $`2^{19}`$, and it can be coherently distinguished from blank. This uses the input itself, with no copy of the answer supplied.

On the support of $`\rho`$ the gate reflects the active component. Consecutive pairs cancel. Only odd iterations have activation probability $`p=\sin^2\theta`$. On that component the carrier retains the active label through the whole outward and return trip. Each charge is at most the message entropy by the conditional entropy bounds, hence at most $`H_2(p)+19p`$ on those deliveries. The added cost at each edge on the true input is at most
```math
 N(H_2(p)+19p)=O((\log N)/N).
```
The exact action protocol can proceed unchanged. On the complementary input $`2\tau-\rho`$ all the rotations accumulate and the left qubit ends in one with certainty. These two inputs have identical first-site marginals. Every local approximation there would have identical first-site output probabilities on both. The sum of their probability errors is one, so its distance in the norm for $`\tau`$ is at least $`1/2`$ by the pure vector bound and Cauchy. Consequently a vanishing price at that edge alone gives no schedule-independent vanishing error in (3). This example costs the full action price on the interior. Whether unbounded schedules can approach the total $`12`$ remains open.

## Replays

The [matrix checks](../experiments/the_two_wires_in_a_recovered_tagged_exchange.py) use different shared ranks $`2,3`$, the sharp tag rotations and a recovery with a rank-two environment. At angle $`0.2`$ the simple purification comparison gives $`0.19966683`$ and the sender alignment gives $`0.03974171`$. This tests the second alignment on a trial recovery. In a separate two-endpoint perturbation the decoded distances are $`0.20571,0.11171`$, with joint distance $`0.22824`$. The one-wire charges at the two signs agree at $`0.15820`$, differing from the independent $`0.16652`$. The test operates on an isometry at a single time. The controlled consistency check uses all $`64`$ physical memory columns at $`N=4,64`$ and evaluates the scalar clock formula through $`N=2^{30}`$. At cap one the denominator of the gap is $`17640000`$.

[Lean](../lean/TaggedExchangeGap.lean) checks the transfer from the two Cauchy bounds, the one-step and accumulated error and the final scalar gap. The operator and channel arguments above remain mathematical proofs. This gives a receiver information constraint for a finite schedule. It does not imply a complexity class separation.
