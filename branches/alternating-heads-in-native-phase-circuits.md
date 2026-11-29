# Alternating heads in native phase circuits with a common anchor

On an even cycle of \(k\) heads, the true probability of the two alternating words is \(1-O(k^{-498})\) in both five-row printers. A translation-equivariant circuit with the actual coherent anchor, \(p\) commuting native cost layers and at most \(k/8\) informed head edits needs depth greater than \(\sqrt{k}/2\) to achieve polynomial full importance cost from polynomially many candidates. Two uniform cost pulses nevertheless produce a source word passing the original loss test with probability \(1-e^{-\Omega(k)}\). With row controls shared across all translates, \(33k+3\) layers suffice for a head law that dominates the target head marginal by a constant. Exact completion then gives bounded full importance cost.

## Contracting the printed target

Let \(k\ge4\) be even, \(b=\lceil\log_2 k\rceil\), and index the heads \(x_i\) modulo \(k\). For each edge \(i\) and each \(1\le j\le b\), introduce a distinct source pad \(z_{ij}\). Print the four proper source clauses with ordered literals \((x_i,x_{i+1},\pm z_{ij})\) and \((\neg x_i,\neg x_{i+1},\pm z_{ij})\). Thus \(s=4bk\). The incidence graph is connected. An equal pair of heads fails exactly one clause per pad. Writing \(w(x)=|\{i:x_i=x_{i+1}\}|\), the source verifier \(V<3s/32\) accepts exactly when \(w<3k/8\).

Use the complete native target \(P(y)=t^{\ell(y)}/Z\) at \(t=2^{-256}\), with \(\ell\) the number of violated printed rows. A clause with \(j\) true source literals contributes \(2H_j\) at either fixed value of the one common anchor, including the two choices of its closing pad. The bare printer has \(19s\) rows and the decorated printer has \(25s\). Let \(A=(H_1H_2)^2\), \(\tau=H_0H_3/(H_1H_2)\) and \(\theta=\tau^b\). At either value of the source pad the product of the four \(H\)'s is \(A\) on an opposite pair and \(A\tau\) on an equal pair. The packet bounds \(H_0<8Lt,\ H_1,H_2\ge L,\ H_3<8L\) give \(\tau<64t\) for each printer. [Literal packet weights](sat-loss-at-five-row-private-junctions.md)

Every even wall set corresponds to two head words. All source pads are independent fair bits conditional on the heads. In particular,
\[
 D_k=(1+\theta)^k+(1-\theta)^k,\qquad
 P_X(x)=\theta^{w(x)}/D_k,\qquad
 Z=2^{s+1+bk} A^{bk}D_k .
\]
For the event \(E=\{w=0\}\), \(P(E)=2/D_k\). The positive even binomial tail gives \(1-P(E)\le (k\theta)^2e^{k\theta}/2\), with \(\theta<k^{-250}\). To sample exactly, generate independent wall bits of odds \(\theta\) until their sum is even. Acceptance is \([1+((1-\theta)/(1+\theta))^k]/2\ge1/2\). Draw the first orientation and source pads fairly, then use the literal conditional sampler for every private spin at a shared fair anchor. It uses a fixed eight-entry path table per clause. This gives the full normalized law, a rational atom score and expected polynomial bit time. [Native conditionals](../experiments/winding_at_signed_five_row_junctions.py) · [Cycle implementation](../experiments/alternating_heads_in_native_phases.py)

## An edited candidate with a coherent anchor

Each candidate has a product input over its anchor, source-site registers and private clause registers. Each cost layer phases the original failed rows with arbitrary angles. Allow arbitrary intervening anchor rotations and mixers internal to the separate registers. Preparation, angles, mixers and local readout respect translation by **one** head, including the wraparound edge. Choices may depend on the printer, the pad index, literal signs, row role and entire input. Shared randomness and adaptive candidate schedules are allowed when each new conditional circuit meets these hypotheses. At report time the policy may select from at most \(T\) candidates, change at most \(\epsilon k\) heads using arbitrary information, and fill all other spins freely.

For a fixed computational-basis anchor history \(h\), an original cost gate acts inside one private clause register or between that register and one source site. A commuting cost layer enlarges a backward observable support by at most one source-incidence edge. Gates disjoint from its initial support can be cancelled first. Mixers do not enlarge those supports. The shortest distance between heads is twice their cyclic distance, since a clause meets only two adjacent heads and its own source pad. The joint measurement on heads at mutual cyclic distances \(>p\) therefore has independent outcomes on each frozen history. This follows by conjugating their measurement effects separately and evaluating their disjoint supports on the product input. Each head has the same one probability \(q_h\) by translation. The genuine coherent evolution multiplies any nonanchor event probability by at most \(2^{p-1}\) over the dephased history mixture for \(p\ge1\). Indeed, at each final anchor value there are \(2^{p-1}\) histories. Apply Cauchy–Schwarz to the sum of their projected amplitudes. The dephased path weights sum to one. [Anchor expansion on the printed registers](the-coherent-retained-spin-in-native-junction-phase-circuits.md)

For \(0\le p<k\), put \(a=\lfloor k/(p+1)\rfloor\). The set of \(a\) positions \(0,p+1,\ldots,(a-1)(p+1)\) has disjoint backward supports, including across the seam. In its \(k\) translates every head occurs \(a\) times. Fix one alternating orientation and write \(S\) for the number of mismatches. Apply Hölder with \(k\) equal exponents to the product of the \(k\) translated exponential moments, counting each mismatch with weight \(1/a\). At \(z=e^{-uk/a}\), \(u>0\), independence inside each translate and the \(k/2\) ones in the named orientation give
\[
 {\mathbb E}_h e^{-uS}
 \le [(1-q_h+q_hz)(q_h+(1-q_h)z)]^{a/2}
 \le [(1+z)/2]^a .
\]
Minimizing \(z^{-\epsilon a}[(1+z)/2]^a\) gives \(2^{-a[1-H_2(\epsilon)]}\), with \(H_2\) the binary entropy and \(0\le\epsilon<1/2\). Before any informed edits a candidate eventually reported in \(E\) must be in the Hamming ball of one of the two orientations. Hence for \(1\le p<k\)
\[
 Q(E)\le T\,2^{p-a[1-H_2(\epsilon)]},\qquad
 C(P,Q)=\sum_y P(y)^2/Q(y)\ge
 \frac{(2/D_k)^2}{T}\,2^{a[1-H_2(\epsilon)]-p}.
\]
At depth zero use a factor two for the two orientations with \(a=k\). The moment estimate is event Cauchy–Schwarz and applies to arbitrary microscopic completion. For \(p\le c\sqrt{k}\) and \(c<\sqrt{1-H_2(\epsilon)}\), polynomial \(T\) leaves \(2^{\Omega(\sqrt{k})}\). At \(\epsilon=1/8,c=1/2\) the coefficient of \(\sqrt{k}\) in the base-two lower exponent exceeds \(0.412\). The printed length in rows is \(\Theta(k\log k)\).

## A two-pulse circuit passing the source verifier

Pin the common anchor and all private path vertices to zero, except for a movable first path vertex \(v_i\) of the first positive-positive clause on each edge. Set each right bit, helper and optional NAE decoration to one, and each closing pad to zero. Source pads may be fixed arbitrarily. Every closing block pays one loss. With these pins every optional triangle contains both colors. In the chosen clause only the first two source endpoints can add loss. On the prepared support the *entire* printed loss is
\[
 s+\sum_i v_i(2-x_i-x_{i+1}) .
\]
A uniform cost pulse of angle \(\pi\), conjugated by Hadamards on all \(v_i\), thus adds \(x_i\oplus x_{i+1}\) into the respective \(v_i\). Compute those bits into zeros, apply phase \(e^{-i\pi v_i/4}\) on each, and uncompute using a second uniform pulse. Start the heads in \(|+\rangle^{\otimes k}\) and finish with \(e^{-i\pi X/8}\) on each. The effective head cost is \(e^{-i\phi\sum Z_iZ_{i+1}}\) up to a scalar, with \(\phi=-\pi/8\).

For this state an individual edge has \(\langle Z_i Z_{i+1}\rangle=\sin(4\beta)\sin(2\phi)\cos(2\phi)=-1/2\) with \(\beta=\pi/8\). To see this, conjugate each endpoint \(Z\) through its mixer to \(\cos(2\beta)Z+\sin(2\beta)Y\). Each mixed \(ZY\) term contributes \(\sin(2\phi)\cos(2\phi)\) in the plus input. The \(YY\) term has distinct external neighbors for \(k\ge4\) and has zero expectation, as does \(ZZ\). Each equality indicator has mean \(1/4\) and backward support within its four consecutive head sites in the effective circuit. Applying the translate argument with spacing four to the upper tail gives
\[
 \Pr(w\ge3k/8)\le
 \exp[-\lfloor k/4\rfloor\,D_{\rm KL}(3/8\Vert1/4)]
\]
with Bernoulli relative entropy in nats. The reported source thus passes with exponentially high probability. Its microscopic importance cost still obeys the edited-candidate bound for \(E\).

## A linear-depth proposal with constant full cost

Four first path vertices from the first four clause blocks on every edge supply registers \(M_i,V_i,D_i,B_i\). Keep the anchor and all second path vertices at zero. In block \(i\), applying angle \(\pi\) to the first endpoint row \((a,-v_i,\ell_i)\) gives a two-bit phase on \(v_i=1,\ell_i=0\). The second port row \((-v_i,v_{i,2},\ell_{i+1})\) gives the right-end version. For a positive source literal, a local \(Z_{v_i}\) converts this to a controlled \(Z\) between \(v_i\) and the chosen head. For a negative source literal the row already implements controlled \(Z\). Each simultaneous edge-role pulse realizes a disjoint matching, using the same angles on all translates. One-site Hadamards give either CNOT direction. Three pulses give the simultaneous swaps with either incident head. All unused rows can receive angle zero.

Initialize the heads and \(B_i\) to zero, and the other bits independently in single-site states with computational-basis laws
\[
 \Pr(M_i=1)=1/k,\qquad \Pr(V_i=1)=1/2,\qquad
 \Pr(D_i=0)=\theta/(1+\theta).
\]
For \(k\) rounds apply reversible gates giving the following action on basis words.

1. Add \(M_i V_i\) into \(B_i\) modulo two.
2. Add \(D_i\) into \(V_i\) modulo two.
3. Shift the arrays \(M\) and \(V\) one site to the right.

All three updates have constant native cost depth. For the first, conjugate a three-bit phase \((-1)^{M_i V_i B_i}\) by Hadamards on \(B_i\). Use the identity \(4abc=a+b+c-(a\oplus b)-(a\oplus c)-(b\oplus c)+(a\oplus b\oplus c)\). Single-site phases of angle \(\pm\pi/4\) charge these parities, computing and uncomputing the three pairs and the triple on the zero head in \(18\) pulses. The second update uses three CNOT pulses through the same clean head. To shift any one leaf array, first swap each leaf with its right head, then swap each head with its own outgoing leaf. This restores the clean head and shifts the values in six pulses. Finally swap \(B_i\) into the designated head. This gives \(33k+3\) native cost layers and uses only one-site mixers. The circuit acts as a basis permutation, so measurement has the stated classical register law.

With exactly one mark at \(j\), the reported head at \(j\) receives its fair \(V_j\). Each ensuing head receives this orientation plus the intervening differences. If \(\sum_iD_i\) is even, this relation also holds at the closing edge. The independent conditioning events have joint probability
\[
 g_k=(1-1/k)^{k-1}\,[1+((1-\theta)/(1+\theta))^k]/2
 \ \ge 1/(2e).
\]
Conditional on them, the head law equals \(P_X\) on **every** word, including all even nonempty wall sets. The circuit head law \(Q_X\) therefore satisfies \(Q_X(x)\ge g_kP_X(x)\). Complete the source pads and microscopic spins from their exact target conditional, giving \(C(P,Q)\le 1/g_k\le2e\) without retries or head edits. Reading the returned mark and difference registers also permits exact head sampling by rejection with at most \(2e\) expected circuits. The independent wall sampler above gives an entirely classical exact implementation. A subsequent use of the coherent anchor gives bounded cost in $O(\sqrt{k}\log^{3/2} k)$ layers. The optimum depth within the remaining logarithmic factors is open. [Sublinear-depth marker circuit](broadcasting-marker-orientations-on-the-native-alternating-cycle.md) Both the circuit depth bounds and the sampling construction concern this printed connected family. [Executable checks](../experiments/check_alternating_heads_in_native_phases.py)

The gate generator emits the one-site rotations and addressed native pulses for every \(k\). On four heads the checker compresses only the pinned coordinates, reads each addressed clause from its original printed block, and evolves the remaining 20 quantum wires over \(\mathbb Z[e^{i\pi/4}]\) with the Hadamard normalization tracked separately. On ten complete basis inputs across both printers every amplitude after all 135 cost layers agrees exactly with the register permutation, including the scratch wires. An independent enumeration checks all 4,096 input combinations of marks, orientations and differences on four heads at wall odds \(2/5\). [Native gate generator](../experiments/alternating_heads_in_native_phases.py) · [Exact circuit replay](../experiments/check_alternating_heads_in_native_phases.py)
