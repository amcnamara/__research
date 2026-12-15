# Recovering the tagged endpoints only where the input lives

[An extra reference bit](copying-the-omitted-parity-at-every-middle-prefix.md) forces the two cumulative directional prices to approach each other at every middle prefix if the total approaches the sum of individual minima.

[The sharp maximal correlation bound](the-sharp-cost-of-moving-a-register-between-correlated-memories.md) extends the interval calculation to a six-site triangle with no extra tag. The bound depends on the actual joint input, allowing different shared states in the two comparisons.

By comparison [removing all messages](when-small-receiver-information-lets-both-parties-stay-silent.md) approximates the entire protocol and returns an extra shared resource at small total cost. The directed test here allows large cost in the other direction and restores just one input side, with the surplus register reassigned in the purifications.

Take the [fixed twelve-site input and exact answer requirement](a-fixed-number-of-deliveries-keeps-the-tagged-cut-prices-apart.md#input-and-protocol) at mask $`641`$. Let $`C_j`$ count half the receiver information at edge $j$ in bits, with every environment retained and the full original reference. Keep finite fixed schedules and free input-independent prior entanglement. Allow **arbitrarily many messages** at the two ends. Write
```math
 E=\sum_{j=1}^{11}C_j-12,\qquad s=\sqrt E .
```
Cut the schedule into $`r\ge1`$ consecutive intervals and choose a direction for the middle edge on each interval. Denote by $v$ the sum of the actual middle charges in the opposite directions. Then
```math
 \boxed{E+1800r\sqrt E+66\sqrt{rv}\ \ge\ 1/2.}
 \qquad (1)
```
In particular if the middle traffic consists of $r$ runs, the total price exceeds the sum of cut minima by at least $`(7200r)^{-2}`$. Arbitrarily many additional middle transmissions of zero price do not affect this bound. Even with unlimited alternation, a sequence approaching $`12`$ would need $`\liminf v\ge1/132^2`$ **in each direction** on the middle edge. Apply (1) with $`r=1`$ both ways.

The earlier [cap bound](a-fixed-number-of-deliveries-keeps-the-tagged-cut-prices-apart.md) used global approximation through every outer delivery. Its [controlled support test](a-fixed-number-of-deliveries-keeps-the-tagged-cut-prices-apart.md#why-the-cap-enters-this-proof) prevents that approximation at arbitrary schedule lengths. Here the decoded maps are close to the real ones on the actual input alone. We compare **two replacements to one another** before passing to the independent law. This removes the restriction on the number of outer deliveries.

## Directed recovery for one interval

For any pure protocol segment let its initial and final states be $`\psi_0,\psi_1`$ on $`A_i B_i R`$ with the same untouched reference $R$. Write $u$ for the sum of half-information costs of transfers **from** $B$ **to** $A$. There are isometries
```math
 L:A_0\longrightarrow A_1 H,\qquad
 K:B_1\longrightarrow H B_0
```
such that
```math
 \|(L\otimes I)\psi_0-(I\otimes K)\psi_1\|
 \le\sqrt{2(1-2^{-u})}\le\sqrt{2u}.
 \qquad (2)
```
Identities on the reference are implicit. In particular, the decoding of the original $`B_0`$ uses only $`B_1`$. The surplus register $H$ can be placed at different sides of the comparison. It is never handed to a player as free communication.

### Derivation from state redistribution and fidelity of recovery

Grant [Touchette v1, proof of Lemma 2, equations (6.1) and (6.2)](https://arxiv.org/pdf/1404.3733v1#page=17) and [Berta and Tomamichel v2, Proposition 2, equation (26)](https://arxiv.org/pdf/1502.07973v2#page=4). The second result is for general pairs of states with a common untouched space. This permits different input and output registers of the decoder.

Reverse the segment on its true final purification, retaining any necessary blanks. The inverse of each local isometry can be extended with extra workspace. Every reversed send has the original conditional mutual information by purity, since swapping receiver and sender remainder interchanges the terms of the same entropy sum. Thus the reverse traffic **into** $B$ costs $u$. In a simulation on $n$ copies with vanishing error, the messagewise rates in Touchette's proof give $`q\le n(u+o(1))`$ qubits into $B$, with communication out of $B$ unrestricted. The segment is fixed as $n$ grows. Include the entire final input of the segment in the state being reversed, even its shared systems.

Replace those $q$ received qubits by teleportation with a fixed guess of the correction bits. Summing all measurement histories gives a channel at $B$ depending on $`B_1^{\otimes n}`$ alone. The all-correct branch has weight $`4^{-q}`$ and gives the original simulation, also with the reference present. Consequently the recovered state's squared fidelity with $`(\psi_0^{R B_0})^{\otimes n}`$ is at least $`4^{-q}(1-o(1))`$ by positivity. By multiplicativity the best one-copy squared fidelity is at least $`2^{-2u}`$. Dilate that local decoder as $K$. Uhlmann gives $L$ on the complementary purifying systems, enlarging $H$ as needed. This proves (2).

### A direct overlap check

One can also use the [two-direction comparison](approximating-an-interactive-protocol-by-rotating-the-two-directions.md#rotate-the-sending-and-receiving-marginals) with [supported powers](checking-two-directions-on-the-support-of-an-interactive-input.md#direct-treatment-of-singular-marginals). Rotate just the sends out of $B$ with the same variable $z$. Write $`f(z)`$ for the overlap of $`\psi_1`$ with the rotated evolution on $`\psi_0`$. On the real axis it has modulus at most one, with $`f(0)=1`$. Each differentiated send contributes its own full conditional mutual information in natural units to the normal loss. Thus
```math
 \left.\frac{d}{dy}\ln |f(iy)|\right|_{y=0}=-2u\ln2.
```
By the three-lines inequality on the strip of height $`1/2`$, the top modulus supremum is at least $`2^{-u}`$. Every top map has a decomposition $`\sum_m L_m\otimes K_m^\dagger`$ with $`\sum_m L_m^\dagger L_m\le I`$ and $`\sum_m K_m^\dagger K_m\le I`$. This uses the reversed orientation of the unshifted sends. Complete both columns to isometries in separate extra labels and adjust one global phase. The overlap survives. Compactness for the fixed wire dimensions gives (2) even when a supremum is only approached. This checks the direction and normalization of the first derivation. The two endpoint applications can have different decoders.

## Joint replacement at one time

Let $V$ denote the whole protocol up to this time as an isometry on physical inputs, with prior preparation included. Use $`\|X\|_\gamma^2=\mathrm{Tr}(\gamma X^\dagger X)`$. The actual input $`\rho`$ and independent input $`\tau=I/2^{19}`$ satisfy $`\rho\le2\tau`$ and agree on every proper prefix and suffix. The tagged record has a qubit and a four-dimensional payload at each end. The [rank profile and individual prices](the-two-free-ends-prevent-a-cheaper-cubic-exchange-in-the-middle.md#a-literal-mask) give $`C_1,C_{11},C_6-2\le E`$ and $`E\ge0`$.

At any one time we can choose an isometry $W$ within $`10s`$ of $V$ in the norm for $`\rho`$, with the following two properties.

* Up to separate local changes of output coordinates at the two ends, $W$ passes the two original endpoint inputs through by identity and applies a single isometry to all interior inputs. That isometry can output workspace at **every** site.
* For fixed classical labels the only unfixed inputs are the two endpoint memories. Then $W$ is local across the middle cut, with a shared vector that can depend on the labels. This follows from the first property by evaluating the interior isometry on its fixed ket.

To prove the first property, apply (2) on the entire prefix of the schedule with $B$ the first site. Apply it again with $B$ the last site. Their outbound costs are each at most $E$. Decode both endpoint outputs by their respective $K$ isometries. Write $`\widehat V`$ for this decoding of $V$. The first use of (2) gives a comparison map $P$ having identity on the first physical input and an isometry on all the others. The old pure prior is included in that remaining isometry, with the first site's initial prior share now an output. The last site's decoder can be included there as well. Similarly the other use gives $Q$ having identity on the last input. Thus
```math
 \|\widehat V-P\|_\rho,\ \|\widehat V-Q\|_\rho\le\sqrt2\,s .
```

The [travelling register estimate](a-fixed-number-of-deliveries-keeps-the-tagged-cut-prices-apart.md#a-comparison-in-the-presence-of-a-travelling-register) applies to $`P,Q`$. At fixed classical labels take **all** output coordinates other than the two restored endpoint inputs as the bundle. The remaining input at one end passes through unchanged and the other side prepares the bundle. The two maps assign it to opposite sides. Hence
```math
 \|P-Q\|_\tau\le\sqrt{4/3}\,\|P-Q\|_\rho\le4s.
```
This use of $`\tau`$ has avoided comparing $V$ on any unsupported input.

Project $P$ orthogonally in the norm for $`\tau`$ onto maps having identity on the last input, by block averaging there. The first identity stays intact and the error is at most $`4s`$ by comparison with $Q$. As in [the polar correction](a-fixed-number-of-deliveries-keeps-the-tagged-cut-prices-apart.md#measuring-every-middle-delivery-on-the-same-two-inputs), complete the residual contraction to an isometry, still with both identities. The error to $P$ is at most $`4\sqrt2\,s`$ by orthogonality, since $`(1-u)^2\le1-u^2`$ for singular values in $`[0,1]`$. Converting this error back to $`\rho`$ and adding the first decoder error gives at most $`(8+\sqrt2)s\le10s`$. Undo both decoders by separate unitary extensions. Pad all spaces by blank coordinates where necessary. This yields $W$. No independence assumption on the output work of the two ends has entered.

## Comparing successive replacements

Fix one such $`W_i`$ at every interval boundary. At the initial boundary use the exact map. Orient one interval from $A$ to $B$, and denote its two boundaries by $`i,f`$. Let $`v_i`$ be its middle charge from $B$ to $A$, and $`c_i`$ its total middle charge. Include any local padding needed for the replacements in the actual trajectory as unused blanks. Applying (2) to this interval, replacing the true maps at its two ends and paying both approximation errors gives
```math
 \|(L\otimes I)W_i-(I\otimes K)W_f\|_\rho
 \le20s+\sqrt{2v_i}.
```
At fixed labels each map on the left is local on the two memories, with the bundle $H$ of (2) at opposite sides and possibly different shared vectors. The same travelling register estimate therefore gives
```math
 \|(L\otimes I)W_i-(I\otimes K)W_f\|_\tau
 \le z_i:=24s+2\sqrt{v_i}.
 \qquad (3)
```
The choice of $`L,K`$ uses the true trajectory. Equation (3) is a relation between replacements. We never apply the true interval map to the earlier replacement.

Purify $`\tau`$ by local maximally entangled pairs with references $`R_A,R_B`$. Compare this state and the same state with the desired sign $S$ inserted on the word references. Denote the information quantities on each replacement by
```math
 T=I(R:B),\qquad J=I(R_A:B R_B),\qquad D=J^S-J .
```
The reference is untouched and $T$ agrees in both phase choices. The orientation of the middle edge can change from interval to interval **without changing** $D$ at a fixed boundary. Indeed only the entropy of $`B R_B`$ in the expression for $J$ changes, and by purity this entropy equals the entropy of $`A R_A`$ in each phase choice.

Use the [fully quantum conditional entropy bound](a-fixed-number-of-deliveries-keeps-the-tagged-cut-prices-apart.md#measuring-every-middle-delivery-on-the-same-two-inputs). A vector perturbation of size $d$ changes $`H(X\mid Y)`$ in bits by at most $`\pi(1+\log_2\dim X)d`$. The part of the reference on either side has at most ten qubits and the total is nineteen. Three estimates suffice.

1. For the true run on $`\rho`$, the increment of $`I(R:B)`$ across the interval is exactly $`2(c_i-2v_i)`$. Each send into $B$ contributes twice the fee, and a send out subtracts twice the fee by purity. Replace the true map by the boundary isometry on $`\rho`$ at each end of this comparison. Each change costs at most $`200\pi s`$, using $`H(R\mid B)`$. On a replacement, switching to $`\tau`$ changes only the constant $`H(R)`$ in $`I(R:B)=H(R)+H(B)-H(A)`$, since the two sides omit opposite intact endpoint inputs. Thus $`\Delta T\le2c_i+400\pi s`$.
2. In (3) tracing the extra register after $K$ recovers the earlier receiving space $`B_i`$ up to the indicated error. The map on the other side is isometric. By data processing and continuity, $`I(R_B:B)`$ decreases by at most $`\pi(1+\log_2\dim R_B)z_i`$ from the initial to the final boundary. Since $`J=T-I(R_B:B)+I(R_A:R_B)`$, this bounds the increase of $J$ by $`\Delta T`$ plus this error.
3. Apply (3) also after the reference phase. The norm error is unchanged. The same recovery, leaving $`R_B`$ intact, bounds the decrease of $`J^S`$ by $`\pi(1+\log_2\dim R_A)z_i`$.

It follows that
```math
 D_i-D_f\le2c_i+400\pi s+21\pi z_i
 \le2c_i+2845s+132\sqrt{v_i}.
 \qquad (4)
```

At the start $`D_0=5`$ by the [rank-five phase calculation](a-fixed-number-of-deliveries-keeps-the-tagged-cut-prices-apart.md#charge-on-the-independent-memory). At the end the local product of answer reflections $O$ satisfies $`OV=VS`$ on the true support. Consequently $`\|OW-WS\|_\rho\le20s`$, since $S$ commutes with $`\rho`$. Given the classical labels the sign is scalar, so the two isometries again admit the travelling register estimate with an empty bundle. Thus $`\|OW-WS\|_\tau\le24s`$. Orient the last potential with $`R_A`$ on the six-site half without the pad. That space has nine qubits. Local output phases preserve $J$, and acting with $S$ on independent input kets is equivalent to inserting it on the paired references. This gives $`D_r\le240\pi s\le755s`$.

Sum (4), use $`\sum_i c_i=C_6\le2+E`$, and apply $`\sum_i\sqrt{v_i}\le\sqrt{rv}`$. The result is (1). At $`v=0`$, either $`E\ge1/4`$ or $`1800rs\ge1/4`$, giving the stated inverse square gap.

## Checks and boundary

[The replay](../experiments/recovering_the_actual_endpoint_at_each_turn_of_a_tagged_exchange.py) uses three tests.

* On the [three-send singular input](../experiments/checking_the_two_strip_identity_with_a_singular_receiver.py) the outward fees are $`0.48132330,0.29328807`$ bits. Explicit supported top columns give overlaps $`0.80431602,0.86391454`$, above the thresholds $`0.71632028,0.81604009`$. Three free transfers with an entangled pair give unit overlaps to $`4\cdot10^{-16}`$. The finite grid tests the found witnesses only.
* On the true two-end memory, keep [the jointly masked interior bit](a-fixed-number-of-deliveries-keeps-the-tagged-cut-prices-apart.md#measuring-every-middle-delivery-on-the-same-two-inputs) as an independent residual factor and record a test of the complementary support. At zero added rotation the joint distance is zero on the true input and one on the independent input. Perturb both tags and their product. At angle $`0.14`$, the individual errors are $`0.14023,0.07067`$, and joint errors $`0.17144,0.14012`$ for the two signs. This is a test of joining two descriptions of the same isometry.
* All $`4096`$ words give the predicted five middle action coordinates. At the middle, coherently copy weak signals of the five left coordinates in $`50`$ sends, then the right ones in $`5`$ reverse sends, then finish the left copies exactly in $`5`$ more. This tests the middle inequality alone. The original word is retained, the signals are conditionally pure, and tracing either endpoint kills the signed exchange. Hence each directional cost telescopes to half the entropy of that direction's signals. On $`\tau`$ the phase entropy difference factors into five four-by-four calculations after local changes of basis. At reverse angle $`0.03`$ the reverse fee $`0.00762717`$ accompanies a drop from $`2.01685819`$ to $`2.00972304`$. The final charge in the other direction is $`2.5`$, and the final potential is zero. Concentrating the inputs within each side would cost additional traffic on the line.

[Lean](../lean/TaggedExchangeIntervals.lean) checks the real scalar summation, the square-root budget and the inverse square gap given (4) and the two boundary estimates. It does not formalize the quantum recovery argument.

The theorem leaves open the infimum over **all** schedules. In particular the numerical lower bound can become vacuous with many changes of direction, and the total charged in both directions can be bounded away from zero without any single large message. This is an information inequality with no complexity class conclusion.
