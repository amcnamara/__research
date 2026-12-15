# One physical turn with many reference splits

The [interval comparison](recovering-the-tagged-endpoints-only-where-the-input-lives.md) at `e0b9f9e6a` retains the same replacement on both sides of a direction change. This survives a direct check at mask $`641`$, including the masked residual bit of [the two-end test](when-two-free-ends-preserve-the-entire-middle-charge.md). Changing the placement of reference qubits at the turn can introduce a fictitious drop. There is also a test across all $`496`$ optimal splits constructed below that has no term for the number of turns.

## What must stay fixed

Use the twelve-site tagged exchange in the parent. All word bits and the pad are independent and fair. Let $`\rho`$ be the physical input law, $`\tau`$ the product replacement, $S$ the required sign, $`C_j`$ half the total receiver conditional mutual information on edge $j$ in bits and $`E=\sum_j C_j-12`$. Keep the full purification, arbitrary independent shared pure resources, all work registers and a fixed finite schedule. The individual bounds give $`C_6\le2+E`$. The current fee is always measured on $`\rho`$.

For a fixed split $`R_A,R_B`$ of the untouched reference, and one fixed boundary, compare the purifications without and with the required phase on the word copies. Use

```math
 T=I(R:B),\qquad J=I(R_A:B R_B),\qquad D=J^S-J .
```

The word copies are orthogonal and the phase leaves the reference density unchanged. This holds initially by tracing the physical words, hence throughout. Also all physical marginals are unchanged. So $D$ is the increase of $`H(B R_B)`$ under the phase, equivalently the increase of $`H(A R_A)`$ by purity. Reversing the names of the halves and their references gives exactly the same $D$. Arbitrary local reference basis changes with the phase operator transported accordingly are harmless. A new split is a different test.

### The direction of recovery

For one interval oriented from $A$ to $B$, write $c$ for the full middle fee and $v$ for the part from $B$ to $A$. The increment of $T$ is $`2(c-2v)`$. Each transfer into $B$ adds the receiver conditional information, and each transfer out subtracts the other receiver's conditional information by pure-state duality.

For the parent estimate (2), use [Touchette v1, proof of Lemma 2, equations (6.1) and (6.2)](https://arxiv.org/pdf/1404.3733v1#page=17) on the reversed fixed segment. The time-reversed rates **into** $B$ sum to $v$ because each is measured on the corresponding full purification. On $n$ independent copies use the stated rates with vanishing error, then guess corrections of all teleportations into $B$. The remaining $B$ output is a channel on its final register alone by no signalling after summing all branches. Outgoing messages are unrestricted. The branch of correct corrections has probability $`4^{-n(v+o(1))}`$ and reproduces the simulated state. [Berta and Tomamichel v2, Proposition 2, equation (26)](https://arxiv.org/pdf/1502.07973v2#page=4) gives multiplicativity for pairs with a common untouched space even with different recovered registers. The one-copy **root** fidelity is therefore at least $`2^{-v}`$. Stinespring dilation and Uhlmann give isometries from the initial $A$ and the final $B$ to the corresponding opposite-time registers, with a common surplus register placed on different sides.

This distinction matters in the second interval below. Guessing a fresh signal with the fee computed in isolation would ignore side information. Guessing the forward signals instead can miss the guaranteed overlap.

Grant the parent's two simultaneous decoders. At each boundary choose one replacement $W$ within $`10\sqrt E`$ of the true map on the supported law. Retain its joint residual work. The preceding argument compares the **two true boundary states** using the identified surplus register. Inserting the two replacements into these isometries costs at most $`20\sqrt E`$ in vector norm on $`\rho`$. At fixed words and pad the candidates are two local maps on the endpoint memories. Their resources can differ, since each comes from the interior isometry at its own boundary. The [travelling register estimate](the-sharp-cost-of-moving-a-register-between-correlated-memories.md) applies with maximal correlation $`1/4`$. Hence the norm on $`\tau`$ is at most

```math
 \sqrt{4/3}\,(20\sqrt E+\sqrt{2v})\le24\sqrt E+2\sqrt v=:z .
```

This is the parent estimate (3). It does not approximate the true segment as a channel on the independent law.

On a replacement each physical side omits one intact endpoint, so changing from $`\rho`$ to $`\tau`$ changes $T$ by the same constant at either boundary. On $`\rho`$ the two errors in $T$ cost at most $`400\pi\sqrt E`$ by the parent's conditional entropy bound using nineteen reference bits. On $`\tau`$, use the decoder of $B$ and data processing twice. It loses at most $`11\pi z`$ on $`I(R_B:B)`$ and at most $`10\pi z`$ on $`J^S`$ if the two reference sizes are ten and nine bits, with the constants exchanged in the other orientation. The identity $`J=T-I(R_B:B)+I(R_A:R_B)`$ therefore bounds the drop of $D$ by

```math
 2(c-2v)+400\pi\sqrt E+21\pi z\space
 \le 2c+2845\sqrt E+132\sqrt v .
```

At the turn the two $T$ values need not agree. The two $D$ values do, using the same replacement and physical split. The initial value is five and the [final bound](recovering-the-tagged-endpoints-only-where-the-input-lives.md#comparing-successive-replacements) is $`755\sqrt E`$. For $r$ intervals with total opposite fee $`v_{\rm all}`$, summation yields

```math
 1/2\le E+1800r\sqrt E+66\sqrt{r v_{\rm all}}.
```

In particular if there is no opposite fee, $`E\ge(7200r)^{-2}`$ by separating $`E\ge1/4`$ and its complement. The price does not depend on the dimension of the unused work.

## A direct reversal at the middle

[The physical calculation](../experiments/turning_the_tagged_exchange_with_one_common_boundary.py) checks all $`4096`$ words by the polynomial mask. After local phases the sign is $`(-1)^{X\cdot Y}`$ on five bits per half. The fifth left coordinate is the bit at site six. Keep both local words and a coherent pad $r$ for that coordinate. Give the left the share $`r\oplus X_5`$ and the pad, the right the share $r$. In this section $r$ is just a bit. On a signal of angle $`\theta`$ send

```math
 \cos\theta\,|0\rangle+(-1)^{w\oplus r}\sin\theta\,|1\rangle
```

for the sending word coordinate $w$, using zero pad for the other coordinates. The script numbers coordinates from zero. The first interval contains one weak right signal, two perfect left signals and a partial left signal of angle $`0.23`$. The second contains a left signal of angle $`0.071`$ on that last coordinate and three perfect right signals. The perfect copies suffice to implement the phase by a product of local signs. The middle test groups each half locally, with no free routing claimed on the other edges.

The program contracts the Choi vector of each coordinate directly, keeping the two reference bits separate. The original support and product memory have equal one-party marginals at both signs, tested in two purification bases. Since each word is retained, conditioning on the local words and pad gives the same proper-side physical marginals for both laws. Thus the increments calculated on the product replacement are the true ones. The masked pair and the redundant pad stay present. Preparing independent pure pairs and moving a half with the forward bundle changes the ordinary entanglement across the cut but contributes zero receiver information and zero phase difference.

| Receiving side | Total fee | Opposite fee | Signed increment of $T$ | Directed overlap |
|---|---|---|---|---|
| Right | 1.1535040043 | 0.0061425685 | 2.2824377344 | 0.9994555494 |
| Left | 1.5093001832 | 0.0093001832 | 2.9813996336 | 0.9974805586 |

The directed overlap leaves forward signals in the surplus register and inserts zero for the sole opposite signal on the initial sender's side. The final receiver's isometry separates its forward signals into that same register, keeping its word and earlier records. The prepared forward signals do not depend on the newly received one. The overlap is $`\cos\theta`$ on each key. The second opposite fee is less than half the isolated signal fee because its receiver already has the first partial signal. Both overlaps nevertheless pass $`2^{-v}`$ using the actual conditional fees. The alternative guess of the forward signals gives a smaller overlap than that threshold.

The script also changes one shared Schmidt basis at the common turn by angle $`0.013`$, including separate fresh pairs in the two bundles. This pays one replacement error in each comparison. Opposite local tag perturbations attain the squared transfer factor $`4/3`$ before adding these errors. The full comparator distances on the independent input are $`0.03994465`$ and $`0.07446177`$. These are witness tests for the bounds, with no optimization of the decoders.

Two negative checks are decisive.

* With the prescribed split $D$ runs from five through $`2.7052771285`$ to zero, identically in either orientation. Interchanging just the two reference bits at the fifth coordinate at the turn gives two instead. Each side now has both bit values as orthogonal local labels on that coordinate, so its cross phase is local. All physical prices are unchanged.
* On a fixed word and pad let $G$ be the tagged swap multiplied by the record sign. It is identity on the actual support. Appending it on the input of a comparison leaves the true state unchanged, but the independent comparison has zero overlap since $`\mathrm{Tr}\,G=0`$. Its vector distance from identity on that input is $`\sqrt2`$. This checks the failure of extending a supported comparison by using the real map on the independent input. It does not price a nonlocal gate as free. The [long controlled test](a-fixed-number-of-deliveries-keeps-the-tagged-cut-prices-apart.md#why-the-cap-enters-this-proof) supplies the physical warning.

## A necessary condition independent of the number of turns

At a chosen time $t$ let $`q_t`$ be the half-information paid across the middle so far. Let $`D_t^F`$ denote the phase difference at that time for any **fixed** purification split of the true law that starts at four. For the reference choices below the word copies are retained on their own sides. The product of output signs gives the phase exactly on the true input, hence the final difference is zero.

At every middle send, orient $B$ to receive. The increment of $J$ is at most the full conditional mutual information by the chain rule. The increment of $`J^S`$ is nonnegative by data processing. The phase difference can therefore fall by at most twice the fee. At other times it is constant under local isometries on the two halves. It follows that

```math
 4\le D_t^F+2q_t\le2C_6\le4+2E
```

and this shifted quantity is nondecreasing. In particular, for any two fixed splits $`F,G`$ on the same physical trajectory,

```math
 |D_t^F-D_t^G|\le 2E,\qquad\space
 \sum_t|\Delta(D_t^F-D_t^G)|\le4E .
```

The second inequality follows by adding the two total increases, since the fee cancels before taking the absolute difference. [Lean](../lean/OneTrajectoryManyPhaseTests.lean) checks both statements given the one-step price and endpoint hypotheses, and the effect of estimating both potentials at one time. The variation assertion is about the genuine physical states at every time. It does not sum approximation errors of replacements.

### The reference choices at mask 641

Ignore row and column phases absorbed on the reference. The cross exponent is $`X^\top Y`$ on five bits each. Choose any $`a,b`$ with $`a^\top b=1`$ over $`\mathbb F_2`$, and define

```math
 M=ab^\top,\qquad F=I+M.
```

There are $`31\cdot16=496`$ choices. The first matrix has rank one and the second rank four. Choose the last new left coordinate $`a^\top X`$ and complete with four forms vanishing on $b$. Transform $Y$ contragrediently so the last right coordinate is $`b^\top Y`$. Now the first four pair products sum to $`X^\top F Y`$.

Apply the [split construction](what-it-costs-to-read-an-orthogonal-sign-across-a-cubic-cut.md#the-reference-that-charges-the-cheaper-choice) with those four cancellations. The identity orientation starts at phase zero and ends at the full cross phase. The exchange orientation starts at $M$ and ends at $F$. The orthogonal tags distinguish the two orientations on each side, giving equal weights. Thus the initial difference is $`(5+4-1)/2=4`$.

At a boundary use a common replacement $W$ as above. Write $`h_W(L)`$ for the entropy across the locally purified independent halves with phase $`(-1)^{X^\top L Y}`$ on the reference words, after applying $W$. Set $`d_W(L)=h_W(L+I)-h_W(L)`$. Then

```math
 D^F(W)=\tfrac12\big(d_W(0)+d_W(M)\big).
```

This identity requires both restored endpoint inputs in $W$. Undo the two local output coordinate changes. The tag Bell labels at both ends are again intact. Within each orientation the reference words control local changes of the restored payloads and their reference halves as in the split construction. This removes their word dependence up to the indicated phase. The remaining fixed entanglement contributes equally before and after the phase. No action on the interior isometry is needed. It may produce correlated work across the two ends, and the physical word registers need not themselves remain unchanged. The controls use their untouched reference copies. The independent purification used for $`h_W`$ has the corresponding local Bell pairs in place of the fixed orientation resource, also with no effect on entropy differences.

The two conditional entropy changes in $`D^F`$ use the smaller reference of nine bits, so

```math
 |D_t^F-D^F(W)|\le200\pi\sqrt E,\qquad\space
 \max_M d_W(M)-\min_M d_W(M)\le4E+800\pi\sqrt E .
```

The same $W$ works on all the purifications because it is close in the norm for their common physical density. The second estimate tests a single decoded boundary irrespective of how many times the middle direction changes.

### Unequal progress and a symmetric control

[The split calculation](../experiments/all_the_reference_splits_at_a_masked_cubic_turn.py) checks the permutation and phase of all sixteen terms of the payload purification for each of the $`256`$ pairs of four-bit inputs. It then computes the entropy differences at the turn using the full matrix with rows indexed by the left word and received signals and columns by the right word and received signals. Both sides can undo the signal signs due to the coherent pad using their retained pad copies. The remaining pad state contributes the same entanglement in both phases.

All $`496`$ true differences lie between $`1.7052771285`$ and $`2.7052771285`$ to the digits shown. The spread of one is exact. Choosing $M$ on an already transmitted perfect coordinate gives $`d_W(M)=d_W(0)`$ because that phase is local. On an untouched coordinate the one-bit character contributes one before removing it and minus one after reversing its role, so $`d_W(M)=d_W(0)-2`$. No larger spread occurs since applying a rank-one phase changes entropy by at most one bit. Indeed dephasing its binary control gives the same reduced density on the control side for both states and can increase its entropy by at most one.

Thus **any exact protocol passing through this actual boundary pays at least half a bit of excess**, irrespective of other messages. At the first observed fee $`q=1.1535040043`$ the upper end of the range even gives $`E\ge0.50614256`$. If this is only a decoded approximation, the weaker square-root inequality still applies.

A coherent lottery between remaining idle and transmitting all five coordinates gives zero spread. Both halves retain an orthogonal copy of an independent flag with active probability $p$. The two reduced entropies are direct sums, so every difference is $`4(1-p)`$. Keeping the two flags also makes the actual fee $`5p/2`$ because each conditional entropy has the same weights and its flag entropy cancels. Thus the absolute shifted quantity equals $`4+p`$, forcing $`E\ge p/2`$ at the corresponding true time. This is a comparison of prefixes, without a free completion on idle inputs. The test does not rule out other symmetric prefixes.

There is a further restriction on combining these tests. In a product of two copies, exchanging just memory $i$ introduces its own sign $`S_i`$. It does not introduce the product of both signs. If the rank-five cross matrix of that copy is $`L_i`$ and the four cancelled coordinates give a matrix $`F_i`$, then the residual rank is at least one. Equality forces the row and column spaces of $`F_i`$ inside those of $`L_i`$, by equality in the rank bound for $`L_i=(L_i+F_i)+F_i`$. Thus arbitrarily rotating the cancellation across copies need not preserve the initial optimum. No conclusion for further joint purifications is drawn.

These necessary conditions leave the infimum over unrestricted alternating schedules open. They do not give a complexity class implication.
