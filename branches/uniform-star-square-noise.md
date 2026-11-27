# A hard posterior edge with syndrome one at every vertex

The square-truncation posterior-edge construction works when every physical star parity is prescribed to be **one**. Only the square-face syndromes carry the local program. At homogeneous error probability \(p=1/3\), additive error \(1/4\) for one edge on every input in this class would put SAT in BQP for a uniform quantum estimator, hence give P=NP under the external premise P=BQP. The input still supplies a compatible word of globally minimum Hamming weight. The graphs are simple cubic polyhedra with specified vertex-disjoint squares covering every site. [Base physical square model and decision circuit](decoding-conditioned-square-noise.md)

## What the exterior likelihood enforces

Put \(\rho=p/(1-p)\) and \(K=(1+\rho^4)/(2\rho^2)\). On each strand an odd square toggles the port bit and an even square preserves it. For a closed consistent strand the incoming bits at its odd events contain equally many zeros and ones. Consequently the exterior likelihood, up to a word-independent factor, is charged entirely to its even events. The odd rim also contributes a constant after summation or minimum-weight completion. At an even crossing with incoming physical bits \(x,y\), the rim choices have total weight \(1+\rho^4\) for \(x=y=1\), and \(2\rho^2\) otherwise. Its effective likelihood and its contribution to minimum weight, including its two incoming links, are respectively
\[
 V(x,y)=\rho^{x+y}K^{xy},\qquad E(x,y)=2+1[x\ne y].
\]
The second identity follows because the minimum rim has weight zero on \(11\) and two otherwise. In particular the microscopic minimum is invariant under complementing all bits on the strands and recomputing the lightest rims. This invariance need not hold for the posterior.

If exterior weights are made constant for **every** strand by balancing signed even incidences, the posterior inherits global complementation: \(\sum xy\) changes to \(\sum(1-x)(1-y)=\sum xy + \#\mathrm{even}-\sum(x+y)\), and the latter difference vanishes by balance. Thus full balancing alone would give probability \(1/2\) on every exterior link. We instead keep the data couplings balanced and program a separate field.

There is also an exact distinction between a supplied minimum and a supplied compatible perfect matching. An all-ones star word on a cubic graph has degree one or three at each vertex, and its weight is \\( |V|/2+\\#\\{v:\\deg(v)=3\\} \\). For a fixed strand word, the lightest odd rims have one edge; summing their incoming occupied links gives one more per odd square on average. The even minimum above gives two per even square plus one per mismatched physical pair. Hence the absolute floor \\( |V|/2 \\) is achievable exactly when the even-event XOR preferences are jointly consistent. Their consistency is a binary linear test. With a supplied perfect matching the aligned gauges make every even-event coupling ferromagnetic, though its effective site fields can have mixed signs. The decision construction permits a genuine positive excess above this floor.

## Programming both signs of an interaction

Use a closed braid of \(D\) strands in an annulus, with adjacent swaps for crossings and identity total permutation. Give each strand \(i\) a logical bit \(z_i\) equal to its physical bit at the start. At any slot, number slots from zero and define \(g_i\) as the XOR of slot parity and the offset from \(z_i\) to its current physical bit. Odd swaps preserve both \(g\)'s: the slot and physical bit both change. An even swap toggles both \(g\)'s: the slot changes and the actual bit stays fixed.

To hold one even event between any chosen \(i,j\), route them to the first two slots with odd swaps, perform the even swap, then return all strands to the initial slot order with odd swaps. At this event the pair of logical values that gives physical \(11\) has relative XOR
\[
 b=1\mathbin{\oplus}g_i\mathbin{\oplus}g_j.
\]
The ordering of \(i,j\) in the first slots chooses either of the two complementary pairs of this relative sign. The two \(g\)'s toggle after the event. Two consecutive events on \(i,j\) have the same available relative XOR. Choose their favored pairs to be complementary. For any logical values the pair of events has constant exterior weight and gives the likelihood factor \(K^{[z_i\oplus z_j=b]}\) up to a constant. Their minimum weight is \(4+2[z_i\oplus z_j\ne b]\). All \(g\)'s are restored.

To obtain the other sign for this interaction, bracket those two events by two events on \(i,a_i\), one before and one after, where \(a_i\) is a free spectator attached only to \(i\) by even events. The first bracket toggles \(g_i\); the required relative sign is now available. The two bracket events themselves have the same relative sign and can have complementary favored pairs. They implement one ordinary XOR reward between \(i\) and \(a_i\). After all four events the phases are restored. Reuse one spectator per \(i\). Each time a bracket starts its phases have their original values, so all its rewards on that spectator have the same sign. If \(L_i\) brackets use it, summing its bit gives \(1+K^{L_i}\), independent of \(z_i\). Its minimum is attained by choosing the required relative bit and satisfies every bracket at once. This supplies either sign of a pair reward with no other effective coupling.

## A posterior field with constant microscopic minimum

Take two fresh strands \(s,a\) and the reference strand \(r\). Use the following four even events in this order, interspersing the odd routes described above:
\[
 (r,s),\ (a,s),\ (r,s),\ (a,s).
\]
The two events on \(r,s\) have opposite relative signs, since the intervening event toggles just \(g_s\) of that pair. The same holds for the two events on \(a,s\). Choose both favored logical values on \(r\) to be 1, and both on \(a\) to be 1. The favored values on \(s\) in each pair are then complementary. Thus regardless of \(s\), both \(r,s\) events together charge \(1+2[z_r=1]\) occupied incoming links and give exactly one selected rim reward when \(z_r=1\). The \(a,s\) events do the same for \(a\). Their combined nonconstant weight is
\[
 \eta^{z_r+z_a},\qquad \eta=\rho^2K=(1+\rho^4)/2<1.
\]
In each pair one physical XOR is 0 and the other is 1, so the minimum sum \(E\) is constant on every setting. All \(g\)'s return to their starting values. Repeating this pattern \(T\) times reuses the same two fresh strands. Summing \(s,a\) leaves the field \(\eta^{Tz_r}\) times a constant.

## The printed graph, supplied minimum and decision gap

Use the base decision circuit's nonnegative Boolean quadratic penalty \(H(x)\). Its zero words are precisely the accepted computations with a known dummy at \(t=0\). Write the corresponding integer score as a sum of unit pair rewards plus a constant as in the base proof, expanding unaries with a spare bit if needed. Homogenize each logical bit by \(x_i=z_i\oplus z_r\). The identity
\[
 2[x_i=u,\ x_j=v]=[z_i\oplus z_r=u]+[z_j\oplus z_r=v]
                         +[z_i\oplus z_j=u\oplus v]-1
\]
turns twice the score into unit relative-XOR rewards plus a constant. Every required sign is available by the bracket construction. Repeat the reward list \(R\) times. Append \(T\) copies of the field gadget. After summing spectators and rims the joint law in the old coordinates and reference is exactly
\[
 \Pr(x,z_r)\ \propto\ K^{-2R H(x)}\,\eta^{Tz_r}.
\]
For a minimum microscopic word evaluate the old dummy, set \(z_r=0\), choose all bracket spectators to satisfy their single relative signs, then use a minimum compatible rim at every crossing. This attains the global minimum: for each logical setting the minimum over the spectators and physical rims is a fixed constant plus \(4RH(x)\) as shown by the pair minimum formula. The field loops and the two orientations of the reference never affect this optimum.

For \(p=1/3\), \(K=17/8\), \(\eta=17/32\). For \(d\) old data bits and \(q\ge3\) padding bits one can take \(R=T=2(d+q+4)\). The total contribution of positive penalties relative to a single zero word is at most \(2^dK^{-2R}<2^{-q-4}\), and \(\Pr(z_r=1)\le\eta^T<2^{-q-4}\). Read a physical input-slot link of the \(t\) strand, which has value \(z_t=x_t\oplus z_r\). Its posterior differs by at most \(2^{-q-3}\) from
\[
 \frac{2^q\,\#\mathrm{SAT}(\phi)}{1+2^q\,\#\mathrm{SAT}(\phi)}.
\]
This gives the claimed additive decision gap including the minimum word on NO. It gives no unconditional algorithm for computing that posterior.

Prepend an all-odd reversal pass and its reverse. The original ordering and all phases are restored and every pair of strands has crossed. The crossing list is an ordinary annular adjacent-swap drawing without self-crossings. Each pair of visits to the same event is on distinct strands. The complete pair contacts give a four-edge-connected loopless pre-truncation map: any cut of at most two edges divides at most one strand, all remaining strands meet each other, and every event on the possibly divided strand meets one of them. The square truncation is consequently simple and cubic three-connected, as in the base proof. All strands end with their starting phases; the all-ones star checks are simultaneously consistent, which also follows from the explicit lifted minimum.

The same construction works for \(\rho\) depending on the physical edge count as in the base noise schedule. One event uses \(O(D^2)\) odd swaps, a sufficient polynomial bound. The number of logical and spectator strands is \(O(d)\) and is independent of repetitions. Thus taking \(T=R\) gives \(N=O(R\,\mathrm{poly}(d+L))\) for source length \(L\). For \(p_N=1/2-\delta_N\), \(cN^{-\alpha}\le\delta_N\le1/4\) at fixed \(\alpha<1/2\), \(\log K=\Omega(\delta_N^2)\) and \(-\log\eta=\Omega(\delta_N)\). Doubling \(R\) reaches both desired error bounds in polynomial time under the same efficient rational schedule assumption. This does not cover the high-noise rejection-sampling window from the base proof.

The independent checker builds the actual odd/even swap schedules, enumerates the four physical rim bits and all 512 logical and spectator settings, and compares both the total likelihood and the minimum raw weight. A nonlinear AND penalty, both choices of coupling sign and two reference-field gadgets run on 456 squares. Each of the 16 logical sectors has the asserted exact conditional likelihood and minimum. [Executable control](../experiments/uniform_star_square_noise.py)
