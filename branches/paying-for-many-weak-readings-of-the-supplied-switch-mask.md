# Paying for many weak readings of the supplied switch mask

December 16, 2026. QBIAS, family 947. [The two projector test](what-one-additional-mask-phase-does-to-the-signed-walk.md) charged a particular terminal word. Here an arbitrary returned **sign** counts. The same mask can act throughout the computation. Controls can interfere, erase work, run backwards and share prior entanglement. The price below concerns a restriction on the interaction with the mask. It does not apply to a circuit that simply gives the mask bits to the program arranging the controls.

For $n$ independent directions in the supplied mask, allow total movement angle $`nF`$ on two fixed reflections, where $`F\to\infty`$ and $`F\le\mathrm{poly}(n)`$. On the family below the least total mask angle needed for positive inverse-polynomial conditional signed mean has first order
```math
                        \frac{n}{2\log_2 F}. \qquad (1)
```
Use an efficiently specified integer budget factor for the matching construction. For example $`F=n^a`$ rounded up at fixed positive rational $a$ gives $`n/(2a\log_2 n)`$. Angles are in radians with generators of norm one. A complete controlled sign by a single rotation costs $`\pi/2`$. The coefficient in (1) is one in **angle** units, even though the upper construction has to arrange all the physical selections using only the two fixed movements. It can also answer with a constant conditional advantage. We also give the corresponding statement counting complete rotations discretely instead.

The underlying instances are easy given unrestricted wiring. The hard issue for the full promise is how to choose the responses on nonlinear singleton sources. Here the cost in (1) persists even if the entire old solution has already been computed.

## Public meaning of the two inputs

Use the [four-site transfer](when-four-site-switches-carry-the-entire-forced-sign-problem.md). The old names are two auxiliaries and $n$ data bits. Pad the data to $`n'`$ names with $`n\le n'\le n+O(\log n)`$ for divisibility if desired. For each data position, including padding, use both clauses consisting of the two positive auxiliaries and either sign on the data position. Use legal affine rows pinning every bit, both auxiliaries at one, real data at $`x\in\{0,1\}^n`$ and padding at zero. The bucket is a singleton on every $x$. Its consistency graph is nonbipartite. The graphs at all $x$ are isomorphic by complementing changed bits, including permuting the two associated clause tables. Hence they have the same counts of vertices $M$, edges, switch sites $N$ and free choices in the dominant product. In particular $N$ is polynomial in $n$.

Use the printed order of binary unary entries, zero then one, followed by the remaining tables. Use a port pair of the unary vertex for **one** in each real data position. This selection is public. For example order the rings consecutively as in the constructor, and use their first port. The [ring parser](moving-the-public-word-while-checking-one-clause-at-a-time.md#matching-upper-from-the-public-clauses) recovers the graph. The [table reconstruction](paying-for-an-orientation-by-relations-on-the-recovered-tables.md#the-graph-can-be-read-in-both-directions) and the direct pins identify the full transversal, including either unary vertex's actual membership. Equal entries within a unary side are interchangeable and chosen together. Equivalently one can test a purported parse by reprinting. We need this fixed coordinate convention on a family of inputs. There is no promise of a preferred ordering of arbitrary FOUR inputs.

At the actual first power in the **new** supplied mask write
```math
 h=h_0+\sum_{i=1}^n s_i(e_{a_i}+e_{b_i}),
 \qquad (h_0)_{a_i}=0,
```
using those disjoint port pairs. This change of variables takes linear time on the indicated coordinates. For bookkeeping pack the undeleted coordinates of $`h_0`$ in order, skipping the $n$ cleared coordinates, which can be reinserted from the print. The remaining public fields $v$ comprise this packed string, the two width registers, the complete affine bank and the polarity. Under the unconditioned law $`v,s`$ are independent, with the same distribution at every $x$. Any use of the actual names to realize these coordinates is included in the clock. The data interface below receives the reindexed bits. It cannot learn the print from the physical positions omitted during packing. One can also permute the print to put those port pairs first.

Discard the events outside the [good width band or with an exceptional survivor](reading-the-mask-after-erasing-checks-on-a-nonbipartite-switch-graph.md#the-graph-the-seed-and-the-mask-coordinates), at conditional cost $`O(M2^{-M})`$. At fixed $`x,v`$ on the remaining histories, either none of the $s$'s are forced or all are, and in the latter case the required sign is
```math
                         b(x,v)(-1)^{x\cdot s}.
```
Indeed the chosen ring membership is $`x_i`$ on every remaining survivor. Take $`b=0`$ off this event during the lower comparison. No program needs to recognize it. The total forced probability at each $x$ is at least $`3/(32q)`$, where $q$ is the new width alphabet. In particular it is important to charge any conditioning **after** the calculation on independent $`x,s`$.

**Why omit the old addresses.** Number the vertices from zero, data positions from zero and physical sites from one. Before any permutation the first site of the marked pair at position $i$ is
```math
 a_i=1+3\sum_{v\lt 2i+5}(3M+\deg v).
```
The two unary vertices of each old bit contribute a fixed sum of degrees. At the remaining unary zero vertex for position $i$, the two signed clauses have fixed contributions, and the singleton pin disagrees precisely for $`x_i=1`$. Hence $`a_i(x)=a_i(0)+3x_i`$. Sending those addresses to the data operator would give it the entire string. Then an unrestricted local output on that side could supply the inner product sign for free, with the other factor handled by the controller.

An equivalent family puts the first two ports of **every** ring $v$ at $`2v+1,2v+2`$, followed by all remaining sites in order. The first port still identifies the order of the rings for parsing. Thus even public knowledge of these marked addresses leaks nothing about $x$. Only the program sees the rest of the print. The raw mask can itself be generated at the data interface from $s$ and the common fields.

## Interaction being priced

For fixed $v$ put the program and all of $x$ on the controller side. The data side can use $s$. Equivalently the controller can work on the entire print, including any guesses or precomputed solution, with just the indicated $s$ coordinates withheld. The registers can share any prior independent of $`x,s`$ at fixed $v$. Purify by giving the purifying work to either party. Local input-dependent preparations can be absorbed in the controller or in an initial data unitary before the interaction. A data unitary depending only on $`s,v`$ can be conjugated through the data operators and into the final data observable. For the lower bound this permits all three data operators to depend arbitrarily on $`s,v`$, fixed for the duration of the call.

Use Hermitian involutions $`R,S,O_s`$ on the data side. The first two implement movement, the last the mask reading. In the construction only $`O_s`$ depends on $s$, by the known formula
```math
                            O_s|y\rangle=(-1)^{s\cdot y}|y\rangle
```
on the $n$ marked mode bits. An action may be specified in a common data basis after a change of names or phases depending on $`x,v`$. This requires the **same** identification for the prior, every action and the output. For example a conjugation by a character fixes a zero initial mask and commutes with diagonal mask use. Permuting the forbidden parity atoms and conjugating the Gram test in [the preceding note](what-one-additional-mask-phase-does-to-the-signed-walk.md#operation-and-guarantees) this way permits gauge changes of the primary word. A mask interface permuted according to the solved word without transforming the other operations need not meet the condition.

On controller times data, allow arbitrary instantaneous controller gates and a time-dependent Hamiltonian
```math
 H(t)=D(t)\otimes I+A(t)\otimes R+B(t)\otimes S+C(t)\otimes O_s .
```
All four controller terms are Hermitian and can depend on $`x,v`$, with arbitrary work dimension. Use finite piecewise continuous bounded controls. Charge worst-case
```math
 P=\int(\|A(t)\|+\|B(t)\|)\,dt,\qquad
 K=\int\|C(t)\|\,dt
```
by common upper bounds on these integrals over the allowed programs. The controller-only term is free for this comparison. A programmable unitary on the two outcomes of a projector can be realized using its reflection and controller unitaries at bounded movement cost. For instance diagonalize the relative controller unitary, take a Hermitian logarithm with norm at most $`\pi`$, and use it times the projector. This is a representation for the lower bound. Our upper implementation uses only explicitly computable elementary controls.

Allow the final answer to be any controller sign, or the product of local signs with the other observable depending on $`s,v`$. The output observable is therefore $`L_x\otimes H_s'`$ with both factors contractions, suppressing $v$. The computation can keep every register and purify controller measurements, provided it respects the same operators and charges. Intermediate postselection without its success factor, fresh data-side instructions interleaved between the fixed involutions, and a joint readout with unpriced access to both inputs are outside the model. The complete public task imposes none of these interaction restrictions.

## From integrated angle to reduced words

We give the approximation in operator norm. It works directly on the propagator at the charged clock. The closest time comparisons include [Mochon, v2, equations (125)–(126)](https://arxiv.org/pdf/quant-ph/0602032v2#page=15) for continuous parity, [Cleve et al., Theorem 1](https://arxiv.org/pdf/0811.4428#page=2) on continuous to discrete queries, and [Chen et al., v1, Theorem 1](https://arxiv.org/pdf/2608.30629v1#page=3) on the gate cost of query-optimal time-dependent simulation. Grant those results in their models. A factorial tail by itself loses the leading coefficient, and a simulation by a general query circuit need not retain the two movement generators. We only need a finite approximation, with the same controller coefficients working for **every** substitution of involutions.

Scale just $C$ by $`z\in\mathbb C`$ and call the final propagator $`U(z)`$. Its entries are entire by the absolutely locally convergent ordered expansion. For every such substitution
```math
                              \|U(z)\|\le e^{K|\Im z|}.
```
This follows by differentiating the squared norm in time. Only the imaginary part of the coefficient of the last Hermitian term changes it. The statement also holds on an infinite-dimensional data space with bounded involutions, or by finite products and their norm limit.

For $`0\lt\theta\lt 1/2`$ put $`a=\cosh\theta`$. In the open unit disk use
```math
 z(w)=\frac{2aw}{1+w^2},\qquad
 q_0(w)=\frac{a(1-w^2)}{1+w^2},\qquad
 f(w)=e^{-K q_0(w)}U(z(w)).
```
Then $`\|f(w)\|\le1`$. Indeed $`\Re q_0\pm\Im z`$ have numerator $`a(1-|w|^2)(1+|w|^2\pm2\Im w)`$ over $`|1+w^2|^2`$, both nonnegative. At $`w_0=e^{-\theta}`$ the arguments are $`1`$ and $`\sinh\theta`$ for $z$ and $`q_0`$, respectively. Retaining the Taylor series through $j$ at $`w_0`$, then multiplying by $`e^{K\sinh\theta}`$, costs error at most
```math
             \frac{\exp(K\sinh\theta-(j+1)\theta)}{1-e^{-\theta}} . \qquad (2)
```
Use Cauchy's estimate on any circle of radius between $`w_0`$ and one and let its radius increase to one. Since $`z(0)=0`$, the retained coefficients involve at most $j$ occurrences of the mask operator. A large number of infinitesimal rotations costs no extra factor.

Also bound the number of movements. Pass to the interaction picture for the controller alone, retaining its final unitary. In the ordered expansion for $`U(z(w))`$ drop products of more than
```math
                  d=\left\lceil 10(P+3K+j+\log^4 n+1)\right\rceil
```
interactions before forming the coefficients. On $`|w|=1/2`$ one has $`|z|\le 3`$ and the scalar damping has modulus at most one. With $l$ interactions the absolute integral of the norm products sums to at most $`(P+3K)^l/l!`$. The tail is at most $`\exp(e(P+3K)-d)`$ by weighting each length by $`e^l`$. Thus the additional error is at most
```math
                (j+1)2^j\exp(K\sinh\theta+e(P+3K)-d).
```
Here only this coarse total-length cutoff uses a factorial tail.

Take $`\theta=1/\log n`$ and $`j=\lceil K\sinh(\theta)/\theta+\log^4 n\rceil`$ for sufficiently large $n$, with natural logs unless indicated. The two errors sum to $`\epsilon=n^{-\omega(1)}`$. For polynomial charges the resulting approximation $V$ is a finite word sum
```math
                  V(x,s)=\sum_{i=1}^W F_i(x)\otimes D_i(s).
```
The data factors are words in the three involutions, reduced by canceling adjacent equal letters. Cut a word at the mask letters. In each interval only an alternating sequence of the two movement letters remains. Counting lengths by weak compositions and allowing two starting choices even on empty intervals gives
```math
                    W\le(j+1)2^{j+1}\binom{d+j+1}{j+1}. \qquad (3)
```
A universal list can include zero controller coefficients. This bound is independent of the number of changes of control and the number of ancillary qubits.

If instead we count full selectable movements $P$ and mask calls $K$, we can use the exact word sum with $`j=K,d=P+K`$. Here a call uses an involution controlled on a controller subspace, with controller gates before and after. More generally a controller unitary on each eigenspace of the involution expands into a controller term times identity and another times that letter. Both descriptions preserve unitarity on arbitrary substituted involutions.

## Keeping the whole entangled work register

The following use of word cancellation is important. The dimension of the output space, the Schmidt rank of the prior and the number of distinct histories **before** reduction need not be small. Grant the free group orthogonality underlying [CCC 2022, Proposition 13](https://drops.dagstuhl.de/storage/00lipics/lipics-vol234-ccc2022/LIPIcs.CCC.2022.28/LIPIcs.CCC.2022.28.pdf#page=19). Here use three self-inverse letters. On all reduced words, let each letter either prepend itself or delete an identical initial letter. These are permutation involutions. Acting on the empty word, all the distinct reduced words give orthogonal vectors. Their adjoints also do. This works with a finite ball through length $d$ by fixing the positions with no partner at the outer boundary.

Substitute these involutions into the **same** approximation. Its norm is at most $`1+\epsilon`$ by the preceding uniform estimate. Evaluate it and its adjoint on a controller vector tensored with the empty word. Thus
```math
 \sum_i F_i^*F_i\le (1+\epsilon)^2 I,\qquad
 \sum_i F_i F_i^*\le (1+\epsilon)^2 I. \qquad (4)
```
Applying a bound only on the actual output state would not establish (4).

Now use the tensor-to-vector direction of [Tsirelson's comparison as in Cleve et al., Theorem 4](https://arxiv.org/pdf/quant-ph/0404076#page=15). For clarity we give the full two sums. Write $`\psi`$ for the common prior. For the mean response using $V$, index a direct sum by ordered pairs $`i,j`$. Use vectors
```math
 u_x=\left(\big[(F_i^*L_x F_j)^*\otimes I\big]\psi\right)_{ij},
 \qquad
 v_s=\left(\big[I\otimes(D_i^*H_s'D_j)\big]\psi\right)_{ij},
```
where each tensor product acts on $`\psi`$. Then the response is $`\langle u_x,v_s\rangle`$. One has $`\|u_x\|\le(1+\epsilon)^2`$, using the second sum in (4) over $j$, then the first over $i$. One has $`\|v_s\|\le W`$, using unitarity on the actual data. This is a calculation on the joint state. Replacing it by the product of its marginals can change the response.

At each fixed $v$, multiply the first vector by the required sign $`b(x,v)`$, divided by the actual forced probability at $x$. Its norm increases by at most $`32q/3`$. With uniform $`x,s`$, Walsh orthogonality and Cauchy–Schwarz now give
```math
 \left|\mathbb E_{x,s}(-1)^{x\cdot s}
   \frac{b(x,v)}{\Pr[\text{forced}\mid x]}
   \langle u_x,v_s\rangle\right|
 \le \frac{32q}3(1+\epsilon)^2 W 2^{-n/2}.
```
Indeed the squared norms of the normalized Walsh coefficients of $`v_s`$ sum to its mean squared norm. Average also over $v$. The true response changes by at most $`2\epsilon+\epsilon^2`$ on each history. Add the discarded conditional mass. The same bound on the mean over $x$ applies to **absolute conditional advantages** by absorbing one more sign for each $x$.

Suppose the reader attains inverse-polynomial conditional advantage everywhere. Equation (3) implies $`\log_2 W\ge n/2-O(\log n)`$. In the potentially cheaper regime $`K\le n/(2\log_2 F)`$, we have $`d=O(nF)`$. Use
```math
 \log_2 W\le \log_2(j+1)+(j+1)\log_2\!\left(\frac{2e(d+j+1)}{j+1}\right).
```
If $`K\le (1-\eta)n/(2\log_2 F)`$ for fixed $`\eta\gt0`$, then $`j+1\le (1-\eta+o(1))n/(2\log_2 F)`$. Inserting the latter upper bound by monotonicity costs $`\log_2 F+\log_2\log_2 F+O(1)`$ per interval. This contradicts the required size. The same lower price holds with discrete contacts. This derivation treats the two resources separately from the [earlier price of individually addressed checks](how-many-addressed-checks-change-the-public-switch-phase.md), which counted changes under a swap of two mask bits and allowed many other free operations.

## Matching movements on valid modes

For clarity choose $`L=\lfloor\log_2 F\rfloor`$, $`b=L-4\lceil\log_2 L\rceil`$, $`k=\lceil n/(2b)\rceil`$, and pad to $`n'=2kb`$ data bits. These choices concern sufficiently large $n$. Small sizes can use direct reading. In this section $b$ denotes a block width. The operator $`O_s`$ ignores the padding. Compute $x$ in the controller from the public unary pins and check the recovered solution. This computation does **not** use $s$.

Arrange a cycle of length $`2k\,2^b`$. Its vertices are independent sets of unary one-entries, so all have real switch words even if they fail the new affine rows. The sets can be computed in either direction without any guesses about the solution.

* Start at the empty set. For each consecutive block of $b$ positions, list the nonempty subsets in binary reflected Gray order, beginning just after zero. The first and last are singletons.
* Between consecutive blocks insert the pair consisting of the preceding last and the next first singleton. After the last block return directly to the empty set. This works also for $`b=1`$.

Each step changes exactly one membership. Vertices do not repeat. Use the two alternating perfect matchings as the fixed involutions $`R,S`$, taking identity outside the cycle. They can be implemented on the subset register by computing the index, making the matching exchange and uncomputing using the new index. Alternatively use one canonical full switch word for each set, verify the encoding by recomputation and exchange the two words. With the corresponding change of data basis this has precisely the same action on the accessed subspace. No local gate on an entire ring is assumed free in the circuit clock.

Use a control qubit selecting forward and reverse arms, both leaving the empty vertex. In each consecutive interval of $`2^b`$ steps on either arm the vertices strictly inside the interval run through the nonempty subsets of one block. The two arms together cover the $`2k`$ blocks. For a discrete query, move to the subset of the block specified by $x$, use the mask sign, and continue. Skip the sign for an empty request. These are controlled movements to locations computed independently of $s$. At most a constant times $`2^b`$ movements suffice per interval by padding with controlled skips. The arms meet at the opposite vertex. Their relative phase is $`(-1)^{s\cdot x}`$. Thus $k$ discrete controlled mask calls suffice. This grants the usual two-arm parity principle of [Farhi et al., v2, pages 2–3 and (19)](https://arxiv.org/pdf/quant-ph/9802045v2#page=2). The issue here is to realize the addresses of the queried parities using the same two physical movements.

## Weak contacts at speed one

A sequence of complete phase rotations would cost $`\pi k/2`$ in the continuous convention. To obtain leading coefficient one use a moving clock superposition. Compare [Childs, Gosset and Webb, Appendix E, Theorem 1](https://arxiv.org/pdf/1205.3782#page=29) on wave packet motion. We need an estimate for alternating short rotations, since a general simulation of the whole walk could overspend on movements.

Use positions $j$ on a line, separately in each arm. At clock $`j=0,\ldots,k`$ the data sit at the corresponding interval boundary on the cycle. At negative positions use the start and above $k$ use the final boundary. This is an encoding of clock basis vectors by the data positions **and** the controller clock. In the clock basis put the requested signs $`\sigma_j`$ on edges $`j,j+1`$ for $`0\le j\lt k`$ and $`+1`$ elsewhere. Include $`+1`$ for empty requests. We implement the following rotation on all even edges simultaneously, then all odd edges, repeatedly,
```math
             \exp(-i\tau\sigma_j X_j/2),
 \qquad X_j=|j\rangle\langle j+1|+|j+1\rangle\langle j|.
```

Gather the data from **both** interval endpoints, with controls on the arm and the clock. For a nonempty request use its requested vertex. For an empty request within $`0\le j\lt k`$, use the starting boundary of the interval, moving the other endpoint there. Even an edge with sign one needs matching data positions before rotating the clock. On the two exterior portions both endpoints already agree. In that representation apply the last Hamiltonian term with controller generator the direct sum of the active $`X_j`$'s, for duration $`\tau/2`$. This generator has norm at most one, since edges of a fixed parity have disjoint endpoints and the arms are orthogonal. Use controller-only rotations in the gathered basis for empty requests and exterior edges. Reverse the endpoint moves conditional on the **resulting** clock values. Thus the data follow the clock without leaving a transcript revealing its path. A controlled involution uses movement angle $`\pi/2`$ and a compensating controller phase. Gathering and returning cost $`O(2^b)`$ movement per layer, since every required movement starts at an endpoint of the requested interval. Starting over at the empty vertex on every layer could lose this price.

Here is an explicit error estimate. Take $`w=\lceil k/L\rceil`$, $`\tau=L^{-2}`$, and positions from $`-2w-4`$ through $`k+2w+4`$. Use $`t=k+2w+4`$ units of time, or $`t/\tau`$ pairs of layers. Conjugation by the cumulative product of the edge signs along the line makes all signs positive. The conjugation equals one to the left and the desired product to the right. Prepare the same packet in both arms, with ideal time-dependent vector at $u$ given by
```math
 \phi_j(u)=c_w(-i)^j f((j+w+2-u)/w),\quad
 f(x)=(\max(1-x^2,0))^3.
```
Choose $`c_w=\Theta(w^{-1/2})`$ to normalize at zero. The norm is also one at final time by integer translation. Initial support is strictly to the left and final support strictly to the right. Throughout, the nonzero positions stay at least two sites away from the ends. The controller amplitudes can be prepared by elementary binary conditional rotations from the sampled values and their squared sums, with polynomially many gates and bits. Encode the data positions by controlled movements once at the start and undo once at the end, for at most $`O(k2^b)`$ movement.

Write $`A,B`$ for the two unsigned edge sums on the line and $`H=(A+B)/2`$. On the ideal vector at any $u$, direct differencing gives
```math
 \|\phi'(u)+iH\phi(u)\|=O(w^{-2}),\quad
 \|\phi''(u)\|=O(w^{-2}),\quad
 \|H\phi(u)\|+\|(I+BA)\phi(u)\|=O(w^{-1}).
```
Indeed after removing $`(-i)^j`$, the generator $`-iH`$ takes half the previous sample minus half the next. The product $`BA`$ shifts by two sites in one direction or the other and negates the envelope. The pointwise estimates use the first two bounded derivatives of $f$ and then sum over $`O(w)`$ entries with normalization $`c_w`$.

For one pair of layers on this interior support the product equals
```math
                     I-i\sin(\tau)H-\sin^2(\tau/2)(I+BA).
```
The vector error against $`\phi(u+\tau)`$ is $`O(\tau/w^2+\tau^2/w)`$. The term of order $`\tau^2`$ has gained a factor $`1/w`$ from the smooth packet. Iterating by unitarity costs
```math
                       O(t/w^2+t\tau/w)=o(1).
```
This works uniformly for every sequence of signs by the conjugation. At the end the arms have the same packet up to the two products and this norm error. Read their relative sign in the controller, with mean agreement $`1-o(1)`$.

Mask angle is at most $`t=(1+o(1))k`$. Total movement angle is $`O(k2^b+t L^2 2^b)=o(nF)`$ by the choice of $b$. This proves the matching resource claim. Both layers and their inverses are polynomial-size controlled gates at the stated polynomial budgets. An arbitrarily small extra synthesis error, say $`2^{-n}`$ for the whole unitary, costs polynomially many bits. This estimate counts mask angles for specified controlled rotations as interaction primitives. A discrete compiler that replaces each short rotation by two full oracle calls pays those calls instead. In the public circuit a short rotation can use the computed parity, apply the desired gate and erase the parity. This takes ordinary polynomial time even with the larger number of weak contacts.

## Returning to the real histories

For the upper bound, the controller solves the new active affine system on the decoded product, taking any solution if one exists. It uses the actual width, both registers that select it, the inactive row positions in the public clock and the whole tag with its odd power positions. Verify the lifted word against the print and all active rows. On verified success multiply the arm sign by the sign for $`h_0`$ on this word including the polarity. The missing factor is exactly the arm parity, since all those mode bits are $x$. Use a fair sign on failure. On a forced history any verified word gives the correct answer with the stated arm accuracy. Conditional on forcing, except for the already charged $`O(M2^{-M})`$ mass, such a word exists within this product. Thus the conditional signed mean tends to one.

Arithmetic, branch records, print checks, mask lookup, failed calls and their inverses all cost polynomially in the public length on both polarities. Cap the parsing and allocation loops before any unbounded use on other inputs and return a fair bit on failure. Use controls to retain all computations until reversal. Inverting the whole preparation takes the same movement and mask costs. A clean phase using a forward and reverse call pays both again. The lower bound prices a single signed reader, with all of its internal reversals. The comparison concerns the first power directions indicated above. It does not restrict what is computed on the other positions, provided they do not leak the withheld shifts. For example treating the original uncleared second port coordinate as part of the controller input would break the argument.

This test also identifies which part **can** be arranged for general singleton images. Given an efficient pre-mask trial producing the verified old word with inverse-polynomial probability, the same two matching operations can read that part of the sign within the stated costs, conditional on producing the word. The old transversal need not come from pins for this direction. Primary unaries on different variables remain mutually compatible, and the clock does not use any other graph structure. Without additional primaries, distribute the positions as evenly as possible among the same even number of blocks. All widths then lie between one and the chosen block bound, so the cycle length remains even. The arms need the same number of blocks. Distances within them can differ, using controlled skips. Width one above the product dimension alone gives the [pre-mask transfer](when-a-visible-walsh-kernel-cannot-supply-the-public-sign.md#the-proposed-coherent-call) with the same constant loss up to $`1-o(1)`$. On our example this weaker charge is unnecessary.

The preparation of the old word on arbitrary singleton images is exactly where this upper argument stops. The result explains why allowing an arbitrary number of weak contacts, permitting the inverse, and dropping the final-word requirement do not remove the charge for this particular separation of inputs. Realizing (1) when the pins make the program easy does not establish that an efficient program exists on the full promise.

## Verification and comparisons

* [The two walks](../experiments/recombining_two_walks_over_the_supplied_mask.py) at `dc20713ba` checked all $`65536`$ target and mask pairs for eight directions with block width two. With `--print --large` the original named prints have $`75932`$ and $`278508`$ sites, $`202240`$ and $`740640`$ clauses. Every vertex of the cycles of lengths eight and sixteen gave a valid switch word. The selected histories use table parities to force a full transversal, root pins, and a constant test at widths $`23809`$ and $`86305`$. The constant can kill every word. On the live histories the discrete returns passed $`32`$ and $`512`$ signs including both polarities. This control sets masks above the first power and dormant rows to zero. Its widths are legitimate test points, without any claim that these histories are frequent.
* At the same target patterns the small continuous tests tracked the full data coordinate and both arms on every shift. Minimum signed correlations were $`0.9572244`$ and $`0.9244720`$ or greater. Reversal recovered the initial state within $`3\cdot10^{-15}`$ entrywise. A separate clock test in the invariant subspace at $`k=2048`$, $`w=187`$ used angle $`2426`$ with signed mean $`0.99999598`$ on the sampled mask. These finite tests use their displayed parameters, without asserting the asymptotic resource optimum at those sizes.
* With `--packed` the same walk test distinguished all $`64`$ six-bit pins by the original addresses. It then parsed all four two-bit pin strings after the fixed permutation, on $`22308`$ sites and $`59544`$ clauses with marked starts $`11,15`$. The root tests use width $`7141`$ with word-dependent pins. A separate bank uses only the $`12`$ table parities and the last pin's pair as $`h_0`$, with unused rows and higher powers zero. This entire bank, residue and pair of addresses are identical across the four prints. Each table must contribute exactly one vertex, so only the pinned transversal survives. All shifts have the predicted constant sign over its full product. Toggling one marked site makes the sign variable.
* A further check on `8a59ff607` used `literal(2, 1, x, s, 4, 6)` for all $`256`$ pairs of four-bit arguments, including every pattern of empty requests. It also used `literal(2, 2, x, s, 4, 6)` on the Cartesian product of $`0,1,155,255`$ with $`0,1,119,255`$. In both tests the minimum signed agreement exceeded $`0.92447`$ and the largest inverse error was below $`3\cdot10^{-15}`$.
* [The operator test](../experiments/checking_finite_words_in_a_weak_mask_rotation.py) at `818194bf6` compared $`512`$ paths reduced to $`40`$ words with a direct entangled calculation on $`256`$ pairs. The errors were below $`1.2\cdot10^{-15}`$. Replacing that prior by the product of its own two marginals changed one score by $`0.18330473`$. At integrated exposure eight with sixteen contacts the analytic coefficient test gave error $`2.73\cdot10^{-7}`$ or less, versus (2) about $`2.84\cdot10^{-6}`$. At exposure $`128`$, degree $`159`$, a commuting test gave error below $`2.51\cdot10^{-8}`$. The scripts reproduced their output from signed archives.
* [The Lean file](../lean/CoherentMaskDegree.lean) in the latter archive passes Lean 4.19 with `--trust=0 -DwarningAsError=true`. In `CoherentMaskDegree` the declarations `tilt`, `unit`, `estimate` and `cut` check the disk inequality, norm contraction given the exponential-type hypothesis, and the Banach-valued Taylor bound at every interior Cauchy radius. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The propagator and ordered expansion, passage to the limiting radius in (2), word count, two norm bounds (4), movement construction and public-law argument are handwritten.

The comparisons searched include continuous parity and interrogation, fractional query simulation, balanced word reductions, entangled inner product protocols and clock wave packets. The counting and angle argument is separate from ordinary communication lower bounds, since either term may involve arbitrarily many physical gates. Priority is open.
