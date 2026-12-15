# When two free ends preserve the entire middle charge

The [twelve-site calculation](the-two-free-ends-prevent-a-cheaper-cubic-exchange-in-the-middle.md) at `4a0eaedd3` passes an independent test with two nontrivial recovery environments. The separate endpoint representations suffice. Their residual systems together can carry an input bit.

Here is a sharp support version of the exact extension behind that argument. At each side of the cut take a classical label and a payload with basis indexed by the vertices of a common finite simple graph $G$ with at least one edge. Suppose that at every pair of labels $`a,b`$ the input support contains one vector per edge,

```math
 |a,i\rangle|b,j\rangle+\space
 c_{ab,ij}|a,j\rangle|b,i\rangle,\space
 \qquad \{i,j\}\in E(G),\quad i\lt j,\quad c_{ab,ij}\ne0 .
```

Coefficients may be arbitrary nonzero complex numbers, independently on every edge and label pair. Any extra support is allowed for the forward implication.

**The guarantee holds exactly for connected nonbipartite graphs.** The guarantee says that a cut of zero total price has a local representation with a fixed shared state on the **entire** input space at each fixed time. Also a perfect product of output signs prescribed by the labels is then correct on every payload state. For any other graph both implications can fail on the span of the displayed rays alone, for every choice of coefficients. An isolated vertex is part of the full input space in this assertion.

Use the parent's conventions throughout. Retain a purification of the full input, pure input-independent prior entanglement, fixed transmissions and every local environment. The price of each delivery is half the conditional mutual information of the message with that reference given the receiving side. No averaging across different protocols is used.

## From one marginal to every input

Use the parent's induction at a zero cut. Immediately before the next crossing the map on the two input spaces $`D,E`$ is given by local isometries $`V_D,V_E`$ applied to the data and a fixed pure pair on $`P,Q`$. The sender's isometry includes preparation of the message $M$. Denote by $`\Lambda`$ the resulting channel from $D$ to $`MQ`$ before applying $`V_E`$, tracing out the sender remainder. In particular $Q$ remains in the channel output.

[Beckman et al., Theorem 7](https://arxiv.org/pdf/quant-ph/0102043#page=18) assumes a bipartite unitary. At a delivery one has only a recovered marginal on a proper support. [Sutter, Fawzi and Renner, Theorem 2.1](https://arxiv.org/pdf/1504.07251#page=3) at zero conditional mutual information gives exact recovery on that state. Because the reference is complete, comparing its matrix elements in the Schmidt basis extends the identity to every operator $X$ supported on the input support, including cross terms. All Schmidt factors used there are positive.

Feed an arbitrary operator on $E$ together with the fixed marginal on $Q$ through $`V_E`$, the recovery and then a channel undoing $`V_E`$ on its image. Such an inverse channel acts by the adjoint isometry on the image and can send the complementary projection to a fixed state. The resulting channel $`\Gamma`$ from $E$ to $`E,M,Q`$ satisfies, in that output order,

```math
 \Gamma(\mathrm{Tr}_D X)=(\Lambda\otimes\mathrm{id}_E)(X)\space
 \quad\text{after permuting the output registers}.\qquad(1)
```

In particular $`\mathrm{Tr}_{MQ}\Gamma`$ fixes the linear span of the receiver partial traces. Keeping this identity uses more information than merely testing the kernel of the partial trace.

### Off-diagonal units suffice

Fix any one receiver label $b$. Take a sender label $a$ and the outer product of the rays for two distinct edges incident to a common vertex. The sender trace leaves a nonzero multiple of $`|b,i\rangle\langle b,j|`$ for the two other vertices $`i,j`$. Thus the receiver channel fixes the off-diagonal units along the graph of pairs with a common neighbor.

This latter graph is connected when $G$ is connected and nonbipartite. A walk between two vertices can be made even by detouring around an odd cycle. Take two steps at a time and erase repetitions. Each vertex has a distinct partner.

Take a Stinespring isometry $V$ for $`\Gamma`$ and write

```math
 V|b,i\rangle=|b,i\rangle x_i+y_i,\qquad\space
 (\langle b,i|\otimes I)y_i=0 .
```

All of $`M,Q`$ and the recovery environment enter the second factor. A preserved unit forces $`\langle x_j,x_i\rangle=1`$ by taking the corresponding output entry. The norms are at most one, so $`x_j=x_i`$ and both residuals vanish. [Lean](../lean/EndpointRaySteps.lean) checks this step and propagation along paths. The channel $`\Gamma`$ therefore appends a fixed state $`\sigma`$ on $`MQ`$ to every input in the receiver sector $b$. This also follows from a pure Choi marginal once the entire identity is known. Compare [Heinosaari and Miyadera, Proposition 10](https://arxiv.org/pdf/1608.01794#page=13) on channels compatible with the identity.

Now for any two sender basis vectors $`|a,i\rangle`$ and $`|a',j\rangle`$ choose one incident edge at each. Take the corresponding outer product with the receiver label still fixed at $b$. Its matrix element at the two selected neighboring vertices on the receiver side isolates a nonzero multiple of the desired sender unit. Applying (1) gives

```math
 \Lambda(Z)=\mathrm{Tr}(Z)\sigma\space
 \quad \text{on every sender matrix unit } Z .
```

Diagonalizing $`\sigma`$ in a Schmidt expansion of the sender preparation, the conditional remainder vectors indexed by the input basis and the positive eigenvalues are orthonormal. Indeed their inner products are the entries of this channel identity divided by the two positive square roots. These vectors give a new sender isometry. The receiver uses the other half of a purification of $`\sigma`$ and the previous $`V_E`$. This proves the induction step on arbitrary inputs. In the opposite direction the same ray description holds with reciprocal coefficients after reordering.

### Correctness on payloads outside the support

At the final time embed the two local input spaces with the two shared halves by the local isometries. Use only positive Schmidt indices. Let $`A,B`$ denote the product sign reflections on the two outputs. On each supported vector including the shared state, applying $A$ alone equals applying $B$ alone times the required label sign.

For a fixed edge, project the left output orthogonally off the embedded space with its prescribed label and either incident payload, allowing its shared half to vary. The term with $B$ vanishes. The opposite-side embedded vectors for the two payloads and all positive Schmidt indices are orthonormal. Thus $A$ preserves this two-payload space. The same argument holds for $B$. Intersecting incident spaces proves invariance of every individual payload space of degree at least two. A leaf has a neighbor of degree at least two. Removing that neighbor's invariant space inside the edge space works by self-adjointness. Thus every payload space is invariant.

Fix the labels. For every directed occurrence of an edge, the reflection on the left shared half at its first vertex and the reflection on the right shared half at its second vertex give the same vector on the shared state up to the prescribed sign. Both directions are present since both coefficients are nonzero. The common-neighbor paths propagate these equalities to all pairs of vertices. This gives correctness on every payload vector by linearity.

### The obstruction on all other graphs

If $G$ is disconnected, copy a nonconstant component indicator. If it is connected bipartite, use a color bit on the left and its complement on the right. The two functions coincide on every occupied matrix cell. This includes a single edge in dimension two and allows a component consisting of one isolated vertex. With isolated vertices one can choose the component containing an actual edge against the other components.

Coherently copy the sender function to a message, keeping the sender input. After tracing out the sender the same state could have been obtained by copying the receiver function. This equality holds for every supported matrix unit, since the two terms surviving a sender trace have identical sender indices. The receiver can reconstruct the delivery, so it has zero price on the true purified input. On unrestricted product basis states, that message communicates a nonconstant sender bit. It cannot have the local representation. Likewise the two local sign functions have prescribed product plus one on the support but fail on an unoccupied cell. These are guarantees about the specified support. Adding arbitrary extra vectors need not preserve these counterexamples.

[The exhaustive comparison](../experiments/check_support_rays_for_a_zero_information_transfer.py) tests all $`33861`$ nonempty simple labelled graphs on two through six vertices, including isolates. It extracts the off-diagonal units for complex, unequal weights in both orientations and compares with an independent coloring test and the connected components of the two copies of the occupied cells. On one antisymmetric triangle the partial traces already span dimension nine. The kernel test supplies zero independent constraints. On a five-cycle the partial traces span only $`15`$ of $`25`$ dimensions and the kernel constraints have rank $`20`$ of $`24`$. The preserved off-diagonal units alone still suffice in both cases.

## Two ends of the same line

At each instant, the first zero cut makes the marginal excluding the first site a channel on the remaining original data. The last zero cut does the same for the marginal excluding the last site. Thus two input laws agreeing on each of these marginals separately agree on every proper prefix and suffix of the evolving physical protocol. This holds even if the original joint endpoint record changes. Before and after each delivery every entropy in the full-reference price belongs to one such proper side. In particular for the remaining sender $A$, remaining receiver $B$ and message $M$ the unhalved price in bits is

```math
 H(AM)-H(A)+H(BM)-H(B).
```

The two equalities compare the same protocol. They never require a product state of the two recovery environments.

One can also undo the two endpoint isometries on their images at the same time since they act on disjoint output spaces. Each returns the original endpoint input with its reference intact. The remaining isometry acts only on interior inputs and may place residual systems on both endpoints. This follows by applying the two decoding identities to arbitrary product basis vectors and their cross terms. Neither individual residual can reveal the interior input, but the joint residual can. The [fixed-delivery comparison](a-fixed-number-of-deliveries-keeps-the-tagged-cut-prices-apart.md) retains these residuals in its quantitative argument.

### A direct two-environment contraction

Use mask $`641`$ of degree thirteen in the parent, with modulus encoded by $`8275`$. Add an independent pure pair between the endpoints with Schmidt probabilities $`1/5,4/5`$. At site six copy its word bit $x$ coherently into a parity with an independent fair bit $r$. Retain the input and a coherent copy of $r$. First send $r$ to the right end, then $`r\oplus x`$ to the left. The joint residual is

```math
 \frac1{\sqrt2}\sum_{r=0}^1|r\oplus x\rangle_{\rm left}|r\rangle_{\rm right}|r\rangle_{\rm center}.
```

Each delivery, also at a proper intermediate cut, is recovered by appending a maximally mixed qubit. For the second delivery trace the center and the right side, including the retained input and the first share. The sender trace kills cross terms of the pad, and each retained input value gives the same uniform marginal. The argument keeps the full reference. The two endpoints together read the central bit with certainty. They could not do so from a single input-independent three-party resource and only local operations for each of the three pieces on unrestricted input.

[The physical check](../experiments/two_endpoint_recoveries_with_one_shared_masked_bit.py) purifies both rank-$`32`$ conditional exchange states and the independent rank-$`64`$ replacement. It applies different dense unitaries to each endpoint record, its prior half and its share. The two recovery channels append halves of different Bell pairs and implement those unitaries. The check compares the full endpoint-reference operators by the Gram identity for the squared Hilbert–Schmidt distance. This contraction is conditional on each classical input. At each endpoint delivery, crossing between different values of the sender's word is killed by the retained word on the traced side. Crossing between receiver words is preserved by the same appending map. Both original signs, both values of $x$ and the independent replacement give squared residual below $`10^{-13}`$.

The program computes the cubed word by polynomial long division on all $`4096`$ labels. At every split it identifies the residual sign rows modulo constant sign and verifies that each update and sign adjustment is a function only of the old name and the next bit. This gives consecutive ranks $`(0,1,2,3,4,5,4,3,2,1,0)`$. At the middle, the left retains all six prefix bits and the input pad, so the action computed from them changes no left entropy. The right retains six suffix bits, and the $`32`$ action names are uniform and independent of its residual system at every suffix. The proper left residual can depend on $x$ and does so in the test.

| Law | Sender before | Sender after | Receiver before | Receiver after | Half price |
|---|---|---|---|---|---|
| Original | 11.7219280949 | 11.7219280949 | 10.7219280949 | 15.7219280949 | 2.5 |
| Independent | 11.7219280949 | 11.7219280949 | 10.7219280949 | 15.7219280949 | 2.5 |

Together with the replacement argument this yields the exact total lower bound $`12.5`$ when the endpoints cost zero, versus the sum $`12`$ of the separate minima. The operational lower bound uses the [clean sign return](correcting-a-fully-supported-noisy-cubic-answer.md#reverse-charges-on-a-correlated-input) on independent records after the extension proved above. The calculation here does not show a uniform positive excess when arbitrarily many nonzero-price transmissions are allowed.

## Three pairs without tags suffice on six sites

Use six independent word bits and an additional fixed leading one, in the polynomial basis modulo $`X^7+X^3+1`$ encoded by $`137`$. Dot the cubed word with mask $`72`$ to obtain the exponent of the sign $S$. Include the independent fair sign $U$ at the first site. Give the two ends one three-dimensional payload each. Use the triangle on the three payload indices, with edge probabilities $`p=(14,1,1)/16`$ in lexical order. At the sampled edge the shared record is

```math
 (|i,j\rangle+US|j,i\rangle)/\sqrt2 .
```

No extra tag or edge name is supplied. The record is the mixture of these three pure states. For either sign its single-site marginals have diagonal $`(15,15,2)/32`$. In particular replacing the record by the product of the two marginals preserves both proper-side input laws.

[The literal test](../experiments/six_sites_and_an_unmarked_triangle_of_exchange_rays.py) verifies the multiplicative orbit, the sign tables on every cut and all conditional delivery entropies. The cross ranks are $`(0,1,2,1,0)`$. Equivalently the cross sign tables have real ranks $`(1,2,4,2,1)`$, with that many distinct rows up to overall sign. As the cube over the binary field is a quadratic Boolean map after applying the mask, these normalized rows are distinct characters after removing a common column sign.

The classical action strategy attains half these cross ranks on all cuts. The sender retains every input and sends a deterministic new label. On the receiving side the message is uniform and independent of the suffix and its local record. Thus both outer prices are zero. Conversely if the outer prices are zero then the triangle extension applies to both of them. On the independent replacement the [same clean sign lower bound](correcting-a-fully-supported-noisy-cubic-answer.md#reverse-charges-on-a-correlated-input) forces at least half each cross rank. Hence two free ends force total price at least two.

There is a different strategy on the original record. The first site outputs $U$ and sends its payload to the last site, which reads the swap eigenvalue. Intermediate sites give positive signs. At each crossed edge the sender's entropy decreases by the single-payload entropy. The receiver's entropy increases by the entropy of the joint mixture minus that same single-payload entropy. In the **sum of conditional entropies** the sender contributes its entropy before the delivery minus that after it. The single-payload terms cancel. Since the pad is still at the left endpoint, the right side sees an equal mixture of the two signs, diagonal on the six ordered pairs. The price in bits at each edge is

```math
 \frac{1+H(p)}{2}=0.8342822216\ldots .
```

Thus the sum of the five **individual infima** is at most $`1.8342822216\ldots`$. Any protocol attaining them all would have both outer costs zero and total at least two. This rules out simultaneous attainment without asserting optimality of the payload strategy on the middle cut. The argument uses different records from the twelve-site tagged control. No limit on the number of transmissions uniform in the input size, approximate extension, or class implication follows.
