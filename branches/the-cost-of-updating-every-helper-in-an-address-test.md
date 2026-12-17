# The cost of updating every helper in an address test

December 17, 2026. BIAS, family 947, r1878.

For the [uniform pair experiment](one-random-pair-for-each-proposed-address.md) I tried to prove a signed gain using uniqueness. A proposed change to the old solution has to fail somewhere. The [average gain bound](when-an-average-address-gain-is-hard-to-certify.md) prices static proofs from clauses and squares. It leaves open granting **all these consequences of uniqueness at once**. The [fixed displacement test](when-every-wrong-address-survives-all-fixed-changes-to-a-word.md) works with degree on a given physical print. Its named products admit a correction using the old names themselves.

Here even a grant allowing arbitrary affine updates of all the deterministic helpers can cost exponentially much to use in a static proof. Changing the repair rule to degree two makes a linear-cost proof possible on the very same examples. Checking the actual old candidate is easy on those examples. The calculation concerns proving a gain from restrictions. It gives neither a lower bound on the time to find a witness nor the needed score on general inputs.

## Which inequality is available from uniqueness?

Use $c=1$ and the [genuine generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) with $`n=\lfloor 2^k/k^3\rfloor`$ old bits. Write $w$ for these bits, $x$ for their unique satisfying setting, $`L(w)=\sum_j p_j(w)`$ for the number of failed signed old clauses. For any self-map $T$ of the old cube, at $`w=x`$ we have
```math
 G_T(w)=L(T(w))-\mathbf1_{T(w)\ne w}\ \ge\ 0.
```

This is on the **unique old source**. The actual pair on a two-word print can be interchanged at no cost. I do not assert this inequality for an unpinned change of the full print.

Take any fixed public score $`g(Q,R,z)\in[-1,1]`$ including all attempts and failures. The $`t=26k`$ uniform affine measurements are $Q$, the other generator and score coins $R$ have the specified conditional law independent of a formal $w$, and $Z$ is an independent uniform substitute. Define
```math
 D(w)=\mathbb E\left[g(Q,R,Q(1,w))-g(Q,R,Z)\right].
```
The [linear optimization on random tag pairs](one-random-pair-for-each-proposed-address.md#pricing-the-response) is one choice. There is no restriction here on the cost of computing $g$. Only $`D(x)`$ is used as actual evidence for recovery.

Let $A$ be the sum of absolute Walsh coefficients on the old cube, with constant function one of norm one. Consider identities on this cube
```math
 \begin{aligned}
 J(D)-\eta &= \sum_i q_i^2+\sum_j p_j h_j + \sum_\ell G_{T_\ell} f_\ell^2,\\[0pt]
 C&=\sum_i A(q_i)^2+\sum_j A(h_j)+\sum_\ell A(f_\ell)^2,
 \qquad J(s)\in\{s,-s,s^2\}.
 \end{aligned} \qquad (1)
```
Averaging is allowed, charging the average. Include an arbitrary number of changes with arbitrary overlap. For each $T$ define
```math
 K(T)=\max_\lambda A\left((-1)^{\lambda\cdot T(w)}\right),
 \qquad H(T)=\left|\left\{\left.(T(w)+w)\right|_{\mathrm{pads}}:w\in\{0,1\}^n\right\}\right|.
```
Here and below binary additions are modulo two. The two banks of pads are specified as part of the construction. A character of the output of any affine map has norm one. Testing only the norms of individual output bits would give a different condition.

**Bound.** There exist allowed old formulas at all large sizes and a constant $`\xi\gt0`$ such that, whenever every change satisfies $`H(T)K(T)^2\le 2^{\xi n}`$,
```math
                    \eta\ \le\ 2^{-\xi n}(1+C).
                    \qquad (2)
```
In particular one can change any independent positions by fixed toggles and make any affine repairs of all other names, based on the entire word. The base itself may be updated by any affine map. The displacement on the pads can even vary over a subspace of dimension $`\lfloor\xi n\rfloor`$. No small support list is assumed for the proofs. An inverse-polynomial gain asserted in (1) still requires exponential cost.

## Two banks of addresses for the local tests

Grant [the common signed functional](when-an-average-address-gain-is-hard-to-certify.md#a-common-signed-table) of `5d040b42a` with no free list. Take the [majority block](false-addresses-in-the-leading-space-of-a-signed-clause-walk.md#a-hard-old-branch-with-a-single-real-setting) alone as a base on $r$ bits, of linear size in its graph. It has a switch $s$, a fixed lift at $`s=0`$ and no solution at $`s=1`$. The switch set to zero imposes the fixed bits by padded implications. On base strings $b$ the result gives a normalized linear functional $\mu$ supported at $`s=1`$, bounded by one on every character. In particular, viewing it as signed weights,
```math
 \|\mu\|_2\le1,\qquad \|\mu\|_1\le 2^{r/2},\qquad
 \mu(f^2)\ge-e^{-\alpha r} A(f)^2,\qquad
 |\mu(p_j h)|\le e^{-\alpha r} A(h)
 \qquad (3)
```
for every base clause, with an absolute $`\alpha\gt0`$. The first two assertions follow by Parseval and Cauchy. Norms on signed weights use sums over points.

Take two banks of $3M$ independent pads each, with $M$ a sufficiently large fixed multiple of $r$. In each, separate $M$ mask bits from $2M$ endpoint bits. Lock every pad $u$ to zero by the implication from $`s=0`$, padded on both signs of another name. Keep the old base clauses unchanged. The remaining additions are deterministic extensions of every base and pad setting. Write $`W(b,U)`$ for the entire extension at pads $U$.

For each bank encode the base and **that bank** by a systematic linear code of length $8M$ and distance at least $`\delta M`$ for an absolute $`\delta\gt0`$. The checks have linear total length. Here is an existence proof. Use a matrix of $4M$ checks with each column independently incident to six distinct uniform checks. A set of $j$ columns summing to zero touches at most $3j$ checks. The union bound at $`1\le j\le\delta M`$ is
```math
 \binom{8M}{j}\binom{4M}{3j}\left(\frac{3j}{4M}\right)^{6j}
 \ \le\ (C_0(j/M)^2)^j .
```
Sum up to $`\sqrt M`$, then above it using $`C_0\delta^2\lt1/2`$. The kernel has dimension at least $4M$. Use an information set and set surplus information positions to zero. Each binary parity check uses a chain of XORs and a final check. Thus there is exactly one codeword and set of partial readings given the inputs, although the checks need not be in solving order. The code and systematic positions may be given. No search for an asymptotically good code inside the decision procedure is required.

For a code bit $d$, take a mask $u$ in the **opposite** bank. Reuse each mask eight times. Take the two selectors $`h=d+u`$ and $`h=u`$, each with its own distinct unordered edge $`\{a,b'\}`$ of endpoint bits of that opposite bank. Use the following two ANDs per edge.
```math
                   v=ha,\qquad y=vb'.
```
For the $16M$ edges use sixteen cyclic matchings between two halves of the endpoint bits, with different offsets. This gives a simple graph of degree sixteen. A selector or code operand already available can be used as a name directly. Include **all** deterministic registers among the measured old bits. XOR and AND gates each exclude the four wrong ternary patterns individually, so one failed gate costs exactly one clause even off the graph. Use full polarity padding of short checks, so one failed short check also costs one. The inputs to each nontrivial gate use distinct names.

There are $`O(M)`$ names and clauses. Take the base graph order a small fixed fraction of $n$ and fit the banks and checks within $n$, imposing zeros on leftover positions. Thus $`r=\Theta(n)`$. Use these as the old clauses, before adding the actual guarded construction. The only old word has the fixed off lift, zero pads and the specified extension. At fixed $U$, the map $`b\mapsto W(b,U)`$ is affine because the ANDs use only pad endpoints as second inputs.

## Simultaneous correction is unlikely

As a comparison, [Arithmetic Sketching, ePrint 2023/1012, Definition 5](https://eprint.iacr.org/2023/1012.pdf#page=13) asks for manipulation detection after a common nonzero scalar and an additive offset. Over two elements that gives shifts. Here even the intermediate products are exposed to a response, and a different linear combination can be used for every output. We require a bound for each fixed base before averaging with signed weights.

Fix a base $b$, a proposed base $c$ and a pad displacement $e$, with $`(c,e)\ne(b,0)`$. They are fixed for this estimate. With $U$ uniform I claim
```math
 \Pr_U[T(W(b,U))=W(c,U+e)]\ \le\ K(T)\exp(-\rho M)
 \qquad (4)
```
for an absolute $`\rho\gt0`$. The binary $e$ in (4) is the proposed offset.

In one direction the code inputs change. At least $`\delta M`$ code bits change independently of the original pad values, in the sense that the set of changed bits is fixed. For each such bit exactly one of its two selectors changes, even if the mask itself changes. Select a constant fraction of the corresponding edges as an induced matching **in the whole edge graph**, using distinct masks. Greedily delete edges with an endpoint in the closed neighborhood of either selected endpoint, and edges using its mask. Each deletion step costs at most $`2\cdot17\cdot16+16`$ edges. This works because the code on one side is read from the opposite bank. Write $I$ for this matching, of size at least $`c_0 M`$.

For each edge let $`\sigma_i`$ be the sign of agreement on the required final product $y$. For every $`S\subseteq I`$,
```math
       \left|\mathbb E_U\prod_{i\in S}\sigma_i\right|
                 \ \le\ K(T)(3/4)^{|S|}.
                 \qquad (5)
```
Expand the character of the corresponding predicted bits of $T$ in characters of $W$. It suffices to bound one such character. First fix the source bank used for the code bits. The original selectors for $S$ are then independent fair bits because the masks are distinct. Expose their masks. On the edges of $S$ with original selector zero, leave the two endpoints of each edge unexposed. Fix every other pad.

The original inputs to $T$ are all affine functions of these remaining bits. Indeed, the original products on the selected edges vanish. Every other edge on this side uses at most one unexposed endpoint, by the induced matching condition. Its selector is fixed. In the reverse direction the code depends linearly on the still-free endpoints and the multiplying endpoints there are fixed. This verifies the claim even for all the internal gates. But **each required new final product** on a still-free edge is the AND of its two endpoints up to input translations. Its sign has absolute correlation $1/2$ with any affine character on the two bits. Multiplying these factors and averaging over the masks gives a factor $`3/4`$ per edge of $S$. This proves (5). Expanding the product of $`(1+\sigma_i)/2`$ over all edges bounds the chance of complete agreement by $`K(T)(7/8)^{|I|}`$, proving (4).

## From a pad experiment to an average over every measurement

Use the common signed functional
```math
         \Lambda(f)=\mathbb E_U\,\mu_b f(W(b,U)).
```
The old clauses retain (3) for this functional. The new checks vanish on its support because $`s=1`$ and the extension is correct. Pulling back to $b$ at fixed pads cannot increase a Walsh norm, since every character pulls back to a signed character. This also proves (3) for squares after extension.

Consider $`G_T f^2`$. Separate the base and pad-lock clauses of the **output** from the extension checks. Each of their violation indicators after $T$ has Walsh norm at most $`K(T)`$, because a wrong ternary pattern has norm one. Each nonnegative contribution times $`f^2`$ is a square, costing at most $`K(T)^2 A(f)^2`$ in (3).

For any fixed input pads, partition by the reported pad displacement. For each of the at most $`H(T)`$ choices, the output pads are now specified. All extension checks are affine equations on the output bits, including the ANDs since the second input of each is now fixed. Each failed equation costs exactly one clause. When at least one fails the output differs from the correctly extended input. Cancel the first failure against the subtraction in $`G_T`$. The remaining failures are counted positively, one indicator for each choice of the first failed check and one later failed check. Include the earlier successful checks and the pad conditions in that indicator. There are $`O(n^2 H(T))`$ terms. Each is an affine-system indicator on the output composed with $T$. Such an indicator before composition has norm at most one by averaging characters of the equations, even when redundant. Its square after multiplication by $f$ is handled as above.

The remaining subtraction requires a different output with **every** extension check correct. At a fixed base, take a union in (4) over at most $`2^r H(T)`$ proposed bases and offsets. The unchanged inputs are excluded because extension is unique. This union is why the proposed base need not be independent of the pads. Bound $`|f|`$ by $`A(f)`$, then use total variation in (3). Altogether
```math
 \Lambda(G_T f^2)\ \ge\space
 -A(f)^2 H(T)\left[O(n^2)K(T)^2 e^{-\alpha r}\space
                      +2^{3r/2}K(T)\exp(-\rho M)\right].
 \qquad (6)
```
One failure outside the rare set suffices because (6) allows exponentially small error. This differs from requiring exact nonnegativity with unlimited multipliers. Choose $`M/r`$ large enough for the second term, then $`\xi`$ small enough for both.

Finally the signed weights of $`\Lambda`$ have Euclidean norm at most $`2^{-3M}`$ by (3), since the extension includes all $6M$ pad bits. The [orthogonal address kernels](the-cost-of-selecting-a-restriction-on-the-actual-pair.md) give $`\sum_w D(w)^2\le 2^t-1`$, without requiring any fake input to satisfy the clauses. Indeed the functions $`2^t\mathbf1_{Z=Q(1,w)}-1`$ are orthogonal for distinct $w$ and have squared norm $`2^t-1`$. Thus $`|\Lambda(J(D))|\le 2^{1-3M}\sqrt{2^t-1}`$ since $`|D|\le2`$. Apply $`\Lambda`$ to (1) and decrease $`\xi`$ if necessary. This proves (2) simultaneously for every fixed public procedure, including the formulation with adaptive postselection of compact responses.

## One quadratic repair gets out

Change one independent pad $u$, leaving the base and all other independent bits fixed. Add the corresponding constant code and XOR differences to the linear registers. On an AND with old inputs $a,b$ and increments $i,j$ add
```math
                         i b+j(a+i)
```
to its stored output over the binary field. This preserves the gate error even for an incorrectly stored value. A first AND uses constant input increments, so its increment is affine. A final AND uses one affine increment and one constant, so its increment is quadratic. Every output therefore uses only a bounded number of original names. All parity checks keep their syndromes, including redundant checks. Only one pad lock can change. On the entire old cube this yields
```math
       G_T=L-s-2(1-s)u,\qquad
                  -s=G_T-L+2(1-s)u .
```
The last term is twice a padded lock violation. This proves $`-s\ge0`$ in (1) at linear cost **if the new change is admitted**.

There is a reader on this source with layout supplied. Set $`s=0`$, take the fixed bits, solve the two codes by elimination and form the gate extensions. Verify the candidate. Return the indicator that its measured address agrees with the proposal. Here $`D(w)=(1-2^{-t})\mathbf1_{w=x}`$ since distinct words collide with probability $`2^{-t}`$. Take $`J(D)=D`$ and $`\eta=1-2^{-t}`$. To derive the identity, first pay for $`-s`$ as above. On $`s=0`$, partition a wrong input by the first base or pad bit disagreeing with its lock. Each indicator is an affine restriction multiplied by its failed lock. When all these bits agree, take the first failed extension check, with all earlier checks imposed. Since the pads are fixed these are again affine restrictions. Multiply by the sum of that check's violation indicators. These disjoint terms cover all remaining wrong inputs, by unique extension. Negate them and scale everything by $`1-2^{-t}`$. This costs $`O(n)`$.

Thus small Walsh norms of the individual outputs, or even of arbitrary triples of them, cannot take the place of the full $`K(T)`$ condition in this bound. Here $`H(T)=1`$. The distinction arises from the **joint** need to update many final products. The same reader with the actual fixed off setting already obtains the gap, even before producing a proof of it. We have no substitute for this step on sources without a usable locked branch.

## Checks

[Finite tests](../experiments/repairing_the_helpers_after_changing_an_old_pad.py) at `95fd4d059` use two independent selectors with their stored products. Of $`4{,}194{,}304`$ pairs of affine predictions on all visible names, the best gets both required shifted final products on $49$ of $64$ settings. Both predictions can use data from the other edge. This attains the two-edge upper estimate exactly.

In the signed case use the four visible pins of the [earlier actual test](the-cost-of-selecting-a-restriction-on-the-actual-pair.md#checks-on-the-signed-formula), with the second bit as switch. The small code has distance two, using three disjoint parity checks on each side. Its edges are distinct pairs among ten endpoint bits per side. The test checks all individual shifts and 500 simultaneous shift samples, and verifies the quadratic repair on 1,200 correct or corrupted gate assignments. The extended old formula has 34 independent bits, 262 bits in total and 988 proper clauses. The full mode uses this actual extension and 25 raw measuring rows. Changing the first coefficient at the first pin changes the measured address from 13 to 12. In each print the two assignments pass all 7,133,847 signed clauses on 1,740,700 names. The [transported diagonal parity](../experiments/charging_an_affine_bucket_on_the_genuine_signed_pair.py) reads zero and one respectively. The small source tests the physical interface and the repair, with no claim of a lower bound at that size.

[Lean 4.19](../lean/ChangingOnePadOnASignedWord.lean) at `95fd4d059` checks the two-bit sign sum, the update on each AND, the simultaneous bound from the subset moments and the signed subtraction from per-base rarity. Trust zero, standard axioms. The code construction, isolation of unexposed endpoints, spectral costs and gain proof are handwritten. This is a restriction on one proof of a real signed gain. The general comparison remains open.
