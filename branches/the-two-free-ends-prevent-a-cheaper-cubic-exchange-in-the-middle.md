# The two free ends prevent a cheaper cubic exchange in the middle

[A positive gap for bounded schedules](a-fixed-number-of-deliveries-keeps-the-tagged-cut-prices-apart.md) is uniform in all ancillary dimensions. A long, cheap support test shows why a schedule-independent extension to the entire input space requires a different argument.

The [individual cut minima for the tagged exchange](what-it-costs-to-read-an-orthogonal-sign-across-a-cubic-cut.md) need not be simultaneously attainable. There is a twelve-site example with minima summing to $`12`$ bits. Making **both outer cuts free** forces at least $`12.5`$ bits, attained by forwarding the classical actions. This rules out an exact total of $`12`$ with any finite schedule and any finite prior entanglement. A sequence with positive outer costs tending to zero is a separate question.

## Input and prices

Use the same public mask, independent word bits and independent fair pad $U$ at the first site. For a word $w$ with fixed leading coordinate one and binary linear mask $a$, the required product of local signs is $`S=(-1)^{a(w^3)}`$. No failures or rejection are allowed. The first and last sites hold tag qubits and payloads of dimension $`k=2^n`$, $`n\ge2`$. Conditional on the classical input their state is
```math
 \rho_{US}=(I+US\,W)/(4k^2),\qquad
 W=(Z\otimes Z)\otimes F_k ,
```
where $Z$ is the sign diagonal and $`F_k`$ swaps the payloads. The tags are listed first. Both marginals are maximally mixed. In a tag basis, the allowed payload vectors are the symmetric or antisymmetric space according to $`US`$ times the two tag signs.

Keep every local environment and use fixed transmissions at each given mask. The price at a cut is the sum of $`I(R:M\mid B)/2`$ in bits for all messages $M$ entering a side holding $B$, in either direction. The reference $R$ purifies the **full original input**. Allow pure input-independent entanglement of arbitrary finite dimension across all sites. Any separate local coins can also be purified. A send crossing multiple edges costs at each.

Grant the individual lower bound and both protocols in the [parent calculation](what-it-costs-to-read-an-orthogonal-sign-across-a-cubic-cut.md#the-whole-line). If $`r_j`$ is the binary rank of the cross term at cut $j$, the minimum there is $`\min(r_j/2,n)`$. A single classical action protocol attains $`r_j/2`$ at every cut at once. A single routed payload attains $n$ at every cut at once. In particular it costs $n$ even on a cut of rank zero. Removing either tag by tracing kills the exchange term, leaving the moving payload maximally mixed independently of either remaining side at the corresponding delivery. Sending back a register later cannot undo that earlier charge.

## A zero-cost cut on the original support

At a cut of total price zero, the evolution up through **any** fixed moment has the following representation on arbitrary input vectors, including vectors outside the support of the received density. For two input spaces $`D,E`$ on opposite sides there are local isometries and a fixed shared pure state such that
```math
 V|\xi\rangle=(V_D\otimes V_E)(|\xi\rangle_{DE}\otimes|\eta\rangle_{PQ}).
 \qquad (1)
```
These local isometries can act on a whole side. They need not be executable within the line at the original cost. This is a statement about the actual map and its marginals.

For background, the [semicausal unitary theorem of Beckman et al., Theorem 7](https://arxiv.org/pdf/quant-ph/0102043#page=18) concerns a bipartite unitary and a no-signalling premise. We have only a cost on a proper support and an isometric dilation with shared work. Use [Hayden, Jozsa, Petz and Winter v2, Theorem 3 and equation (11)](https://arxiv.org/pdf/quant-ph/0304007v2#page=4) for exact recovery at zero conditional mutual information. The needed step is to pass from that support to (1).

Induct on transmissions across this cut. The initial representation is immediate and side-local operations preserve it. Just before a delivery use $D$ for the sending input and $E$ for the receiving one, interchanging the roles as needed. Include the preparation of $M$ in $`V_D`$. Define a channel $`\Lambda`$ from $D$ to $`MQ`$ using $`V_D`$ with $`\eta`$, discarding the sender remainder. Here $Q$ is the other half of the shared state **before** applying $`V_E`$.

The conditional mutual information of this delivery is zero by nonnegativity. Therefore after tracing the sender, the joint state on $`R B M`$ can be recovered by a fixed channel on $B$ from $`R B`$. Let $`P_*`$ project onto the physical input support. Reading matrix elements in a Schmidt basis of $R$ and dividing by the positive Schmidt factors gives the same channel identity on every operator $`D_*=P_*D_*P_*`$, including off-diagonal units. If $`\mathrm{Tr}_D D_*=0`$, the initial receiving marginal, and hence its image under the pre-delivery representation (1), is zero. The recovered image must be zero. Remove the isometry $`V_E`$ from that equality. We have proved
```math
 D_*=P_*D_*P_*,\quad \mathrm{Tr}_D D_*=0
 \quad\Longrightarrow\quad
 (\Lambda\otimes{\rm id}_E)(D_*)=0.
 \qquad (2)
```

### Tests inside the support

Use $`a_0,b_0`$ for arbitrary local classical labels including the local tag in its sign basis and the pad where held. Denote the required swap eigenvalue at these labels by $`\lambda(a_0,b_0)`$. Flipping either tag changes it. Both sides of every cut contain exactly one tag. Every word and pad occurs.

1. For any two distinct sender basis vectors $`|a_0,i\rangle,|a_1,j\rangle`$, choose receiver labels separately so that both swap eigenvalues are positive. Use the outer product of the two supported vectors with the same payload on both sides in each vector, respectively $i$ and $j$. Its sender trace vanishes. The receiver matrix factor is nonzero even if the two receiver vectors are orthogonal. Equation (2) annihilates that off-diagonal sender unit.
2. With labels fixed at positive eigenvalue, repeat the test using the payload $`i+j`$ in one vector and $`i-j`$ in the other, writing $`i,j`$ here for distinct orthonormal kets. Both product vectors are supported. Their sender factors are orthogonal. After removing the off-diagonal terms this equates the two diagonal images within one label.
3. Hold the receiver label fixed while the sender label varies. For each sender label use the vector with payload
```math
 (|i,j\rangle+\lambda(a_0,b_0)|j,i\rangle)/\sqrt2,
 \qquad i\ne j.
```
The receiver marginal of its projector is independent of the sender label. Apply (2) to the difference of two projectors, and take the receiver block at $j$. This equates the sender diagonal images at $i$ across labels, even when the eigenvalue changed sign.

Consequently $`\Lambda(X)=\mathrm{Tr}(X)\sigma_{MQ}`$ for one density $`\sigma`$. This includes the receiver's shared half. A statement about $M$ alone would allow hidden correlations with that half. [Lean](../lean/TaggedExchangeSupport.lean) checks this implication from the three tests as a linear map identity over a field.

To finish the induction, diagonalize $`\sigma`$ on its support with eigenvalues $`s_i`$ and eigenkets $`|i\rangle`$. On input basis ket $`|u\rangle_D`$ the sender preparation with $`\eta`$ has form
```math
 \sum_i\sqrt{s_i}\,|a_{ui}\rangle_{\rm remainder}|i\rangle_{MQ}.
```
The channel identity on **all** matrix units gives $`\langle a_{vj}|a_{ui}\rangle=\delta_{uv}\delta_{ij}`$. Thus a new local isometry on the sender can map $`|u,i\rangle`$ to $`|a_{ui}\rangle`$. The receiver holds the other half of the new fixed shared state and applies the old $`V_E`$ on its data and $Q$, retaining $M$. This is (1) after the send. No restriction on which side sends first has entered.

## What the output must do off the support

A single zero cut already gives the following consequence. Replace the endpoint record by $`I/(4k^2)`$ independently of word and pad. The same physical protocol remains correct.

Indeed at the end of (1) let $`D_L,D_R`$ be the two local isometries with the shared state restricted to its Schmidt supports. Write $`A,B`$ for the local product sign reflections, including output ancillas. Correctness on the support implies
```math
 (A D_L\otimes D_R)|\xi,\eta\rangle
 = S (D_L\otimes B D_R)|\xi,\eta\rangle
```
for each allowed vector of a fixed word and pad. Fix a left classical label and choose a right label with positive swap eigenvalue. Every vector with the same unit payload $v$ on both sides is allowed. On the right-hand side the left output lies in the image of that fixed left label and payload with the left shared half varying. Project onto its orthogonal complement. Since the matching right vectors of a Schmidt expansion are orthonormal and every Schmidt coefficient is positive, $A$ preserves that entire left image. The same holds on the right. Every local label has a compatible partner.

In its input coordinates the restricted reflection therefore preserves every payload ray tensored with the shared half. Testing basis rays and pairwise sums shows it acts as the identity on payload and a fixed operation on the shared half for each local label. For **any** pair of labels, test a nonzero allowed payload vector, using an antisymmetric vector if necessary. This forces the desired product sign on the shared state independently of the payload. It now holds on the entire payload space. This proves correctness for the replacement input.

## Why both outer cuts suffice

Suppose the first and last cuts both have price zero. Apply (1) to each separately. In both the original and the replacement laws, the marginal on all sites except the first is the same, since tracing a whole endpoint kills the exchange term. By (1) these marginals agree at every instant of the actual evolution. The analogous statement holds with the last site omitted. In particular **every proper prefix and every proper suffix** has the same state on the two laws, both immediately before and immediately after any delivery.

For any cut let $`A,B`$ be the remaining sender and the receiver, excluding $M$. The unhalved price is
```math
 H(AM)-H(A)+H(BM)-H(B).
```
The terms are entropies of the full sides just before and after the delivery. All four agree across the two laws, for either direction and for a message crossing several cuts. This uses the two end representations on the same protocol. It does not choose different protocols at different cuts.

The replacement has only independent local records. Perfect computation on it costs at least $`r_j/2`$ at cut $j$ by the [clean sign return](correcting-a-fully-supported-noisy-cubic-answer.md#reverse-charges-on-a-correlated-input). Purify the words and independent records locally. The return inserts the sign phase on the uniform word superposition, adding $`r_j`$ bits of bipartite entropy by character orthogonality. The independent shared resource cancels. This proves the same lower bound on every original cut. In particular, whenever the outer ranks vanish, requiring both zero prices makes the action protocol optimal. If an interior rank exceeds $`2n`$, the sum of the individual minima cannot be attained.

## A literal mask

In the polynomial basis of degree $`13`$ take modulus $`X^{13}+X^6+X^4+X+1`$, encoded by $`8275`$. The word coordinates run from the constant term through degree $`11`$, with degree $`12`$ fixed at one. Take the binary dot product with $`641`$ on the cubed word and set $`n=2`$. [The replay](../experiments/zero_information_on_the_two_ends_of_a_tagged_exchange.py) checks the full nonzero multiplicative orbit, all $`4096`$ words and the rank profile
```math
 (0,1,2,3,4,5,4,3,2,1,0).
```
The unshortened payload route costs $`22`$. The action price is $`12.5`$, while clipping just the middle cost gives $`12`$. At the middle the cheaper individual delivery uses the record. Bringing the record across either otherwise free end evades the hypothesis that would force the middle to pay $`2.5`$. It also loses that end's individual optimum.

On the first, middle and last cuts the replay checks integer support relations in both directions, varying the bit nearest the cut on the sending side. The resulting sender blocks of dimensions $`16,32`$ have $`255,1023`$ independent trace-zero tests. On an outer cut the corresponding small-side block covers that whole sender. The proof handles arbitrary word labels on either side. The two $`64`$-dimensional conditional memory states each have rank $`32`$. Tracing either tag gives the original transport charge of two bits per delivery.

The same obstruction applies to exact attainment after averaging over a public uniform mask in this fixed field, since the exhibited mask has positive probability and no other mask can beat its own sum of lower bounds. The degree eleven mask $`6`$ control has ranks $`1,2,3,4,5,4,3,2,1`$. Its outside prices are positive and the argument leaves it open. The result concerns finite protocols and exact attainment, without a lower bound on the excess uniform in the number of rounds. No complexity class conclusion follows.
