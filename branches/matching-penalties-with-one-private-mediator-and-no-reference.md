# One private mediator per pair of intersecting parity errors

A public source reference is unnecessary for the finite matching penalty. On the original sign-balanced gates, each intersecting pair uses two direct ternary parity checks and **one private mediator**. All legal original words receive exactly the same additional thermal weight at fixed temperature, including after their private names are restored. At \(t=2^{-256}\) the known optimum, the unconditioned SAT readout, and the absolute count normalization survive. This implementation also explains when eliminating all auxiliary raw sites loses an exponential factor in reverse second moment. [Previous three-channel construction](finite-native-penalties-for-intersecting-matching-errors.md) · [New signed row stream](../experiments/reference_free_native_collision_penalties.py)

## The local identity

Let \(r=E/O=H_0H_2^3/(H_1^3H_3)<2^{-252}\) at the registered strength, on either printer. Four ordinary signed ternary clauses forbidding the four wrong-parity corners give thermal weights \(O\) and \(E\) on agreement and disagreement. Fix two base rows sharing exactly one site, with parity-error bits \(e,f\). Repeat each direct three-site parity orbit \(L\) times, favoring agreement with its received row.

Their XOR cancels the shared site. On the four remaining sites favor opposite error bits, \(e+f=1\). Implement this contrast with a mediator and two ternary orbits on the two pairs of remaining sites. Choose their favored parities so that their sum gives the desired contrast, and repeat the legs \(L\) and \(M\) times with \(M\ge L\). Write
\[
 a=r^L,\quad c=r^M,\quad b=(a+c)/(1+ac),\quad \tau=a/b .
\]
On a favored contrast the mediator sum is \(O^{L+M}(1+ac)\). On a disfavored contrast the two choices violate opposite legs and give \(O^{L+M}(a+c)\). Including the direct orbits and dividing by \(J=O^{3L+M}(1+ac)b\) yields weights \(1,\tau,\tau,a^2\) in order \(00,01,10,11\). Equivalently the pair contributes \(J\tau^{e+f} b^{2ef}\).

Let \(P\) be the number of intersecting base-row pairs, \(\delta_i\) the number of other rows meeting row \(i\), and \(D(x)\) the number of pairs that are both erroneous. After the common native anchor and all private spins are summed, the full partition is exactly
\[
 2^{s'+1} J^P \sum_x W(x)\tau^{\sum_i\delta_i e_i(x)} b^{2D(x)} .
\]
Here \(W\) is the product of the *base* \(H_j\) at \(x\), excluding pad and anchor factors. There are \(s'=s+(12L+4M)P\) ordinary clauses. All added raw names are individual mediators. Original private spins conditional on \(x\) and the anchor keep their original law.

## When the residual field is constant

On any linear four-row twin lift with the four even addresses above each base triple, a fiber with base degree \(d\) has raw degree \(2d\) at **both** twins. Consequently all four physical rows in the same group have conflict degree \(\delta=2(d_1+d_2+d_3)-3\). A legal matching has one error per odd group and zero per even group. Its total \(\sum_i\delta_i e_i\) is therefore the publicly computable sum of these values over odd groups. This holds for irregular lifts and arbitrary received corner signs. The original weights within the sector may vary; the added factors preserve their relative values exactly.

On the sign-balanced guarded source, the \(16G\) erroneous rows all belong to the crossing groups. Each of their three raw sites is in two rows for each of eight clean groups and one crossing group, so its degree is eighteen. Thus every error row has conflict degree 51 and the total field exponent is \(816G\), independent of the list, its high-bit representative and the circuit wiring. If \(K_0=2^{s'+1}J^P\tau^{816G} W_* 2^{3G+v+1}\), with \(W_*\) the common base matching weight, the exact contribution of all legal words is \(K_0(1+2^h\#\mathrm{SAT})\) on the guard with \(h\) padding bits.

Choose \(L=11G,\ M=L+1\). Then \(b\le 2r^L\) and \(\tau^{-816G}\le(1+r)^{816G}<2^G\). The base weight of all raw words divided by a single valid matching weight is below \(2^{5135G}\) on both printers. On any invalid word \(D\ge1\) and the residual field is at most one. The total invalid-to-valid odds are bounded by \(4\cdot2^{5136G}r^{22G}<2^{-400G}\). Every legal list keeps the same mass. Thus rounding the augmented partition divided by \(K_0\) recovers its exact hidden list count, and a verified bit of an unconditioned draw has mass above one half on the guarded YES and zero on NO for \(h=1\). [Base histogram and integer bounds](finite-native-penalties-for-intersecting-matching-errors.md)

For ordinary clause loss, each wrong direct row costs \(L\) and a disfavored contrast costs \(\min(L,M)=L\). The minimum added loss at fixed base word is \(LP+2LD(x)\). The stronger leg can always be satisfied, giving a unique minimizing mediator assignment when \(M>L\). Every legal word has ordinary base loss \(4G\), and \(2L>4G\) excludes any illegal minimizer. Extending the known legal baseline therefore attains the known optimum \(LP+4G\), including for the corresponding native print. Two ten-gate guard fixtures each have 446,592 pairs and retain optimum \(49,125,160\). They represent 787,806,208 ordinary clauses. Their complete private lifts have 14,968,317,952 bare or 19,695,155,200 decorated rows, evaluated by multiplicities. [Finite checks](../experiments/check_reference_free_native_collision_penalties.py)

For a general linear base, the field exponent can vary on legal states. It lies between zero and \(P\) there because each intersecting pair has at most one error. The tilted conditional weights are then within a factor \(\tau^{-P}\le(1+r^{M-L})^P\) pointwise of the original conditional weights after normalization. More precisely their reverse second moment is at most \((1+\tau^P)^2/(4\tau^P)\), since it equals \(\mathbb E[Y]\mathbb E[1/Y]\) for \(Y=\tau^{\sum\delta_i e_i}\in[\tau^P,1]\) under the original conditional. The inequality follows from \(Y+\tau^P/Y\le1+\tau^P\) and AM–GM. Thus a logarithmic extra leg length makes the residual bias arbitrarily small at fixed \(r<1\), regardless of how the unknown legal lists distribute their errors. This last estimate is conditional on legality; the separate odds calculation above establishes unconditioned success on the guards.

## An auxiliary incidence lower bound for complete physical proposals

Take \(m\) cells of five visible bits each. In a cell the two selected proper triples share one bit and have four private outer bits. Use both direct parity orbits and one mediated contrast as above with \(L=1,M=2\). Include all eight corner clauses on each of the two original scopes to make the background physical weight independent of the visible word. Join consecutive cells by complete eight-corner batches across their sites. Each such batch also has constant integrated weight; the ordinary print is connected. With either native printer the visible target is therefore a product of identical cell laws. The shared native anchor has a factor independent of the raw bits.

Within one cell the error-pair law \(p\) is proportional to \((1,\tau,\tau,r^2)\), and conditional on the two parities its visible word is uniform on the eight-element kernel coset. Let \(s\) be the visible law obtained by making the two error indicators independent at the same one-error marginals, again drawing uniformly in the corresponding coset. The only raw character on which \(p\)'s lifted law and \(s\) differ is the parity of the four outer bits. To see this, averaging a character on a coset kills it unless it lies in the span of the two row masks. The other three surviving characters are the constant and the two individual parities, with matching expectations. In particular the two laws have exactly the same marginal on every subset omitting even one of those four outer sites. Their entropy difference in bits is \(I(e;f)\), the mutual information of the true error pair.

At this native strength \(I(e;f)>1/4\) bit. For example the true pair is within \(4r\) in total variation of the law uniform on \(00,01,10\), since \(1-r\le\tau\le1\). The limiting mutual information is \(\log_2 3-4/3\). At total variation \(\delta\le4r\), conditioning an optimal coupling on disagreement bounds the change of each of the three entropies by \(h_2(\delta)+\delta\log_2 3\). The resulting total error is less than \(2^{-230}\). The rational comparison \(3^{3072}>2^{4867}\) gives \(\log_2 3-4/3>1/4+1/1024\).

Consider a single proposal whose visible marginal is obtained by summing additional binary spins in any product of positive factors on at most three sites. These factors may connect different cells and need not be native. Connect two additional spins whenever they share a factor. After eliminating a connected component of additional spins, its log contribution depends only on the visible sites adjacent to the component. All remaining visible-only log terms have scope at most three. Let \(u\) count the cells in which **no one additional-spin component is adjacent to all four outer sites**.

Form a comparison product law \(S\) from the true visible target \(P_0\) by replacing just these \(u\) cells with \(s\). On each scope in the log of the proposal marginal \(Q\), the \(S\) and \(P_0\) marginals agree, including when that scope meets many cells. Consequently their expected \(\log_2 Q\)'s agree, and
\[
 D_{\rm KL}^{(2)}(P_0\Vert Q)=D_{\rm KL}^{(2)}(S\Vert Q)+H_2(S)-H_2(P_0)
 \ \ge\ u I(e;f).
\]
Jensen and projection give full reverse moment \(C\ge 2^{uI(e;f)}>2^{u/4}\) for \(u>0\), regardless of subsequent conditional completion. In particular every visible-only positive ternary-factor model costs exponentially on this family, even if its triples cross arbitrary cells. If every additional spin has at most \(\Delta\) incident ternary factors, \(k\) such spins can expose at most \(2\Delta k\) distinct visible sites to their components. Hence polynomial cost requires \(k\ge 2(m-O(\log m))/\Delta\). One local mediator per cell suffices to realize the exact visible target, and the product cell law admits an exact complete draw by finite enumeration and native conditional restoration.

The lower bound extends to nonnegative factors with a positive total partition by replacing zero entries by positive numbers and taking their limit on the finite space. A missing visible target atom already gives infinite reverse cost. The argument covers one ternary-factor proposal and its stated latent-spin extension. It does not bound a mixture with unrestricted global component labels. [Cell marginals and literal certificates](../experiments/check_visible_parities_without_native_mediators.py)

## Exact reverse cost of a missing mediator

For the five-bit native cell just described, the best possible visible cubic-log law has a larger cost than the entropy lower bound. Write \(Z=1+2\tau+a^2\). Let \(v>0\) be the positive root of
\[
                  v^3+\tau^2v^2-\tau^2v-a^4=0 .
\]
There is exactly one positive root by the single sign change (or strict convexity below). Take as proposal the independent-error distribution proportional to \((1,v,v,v^2)\), with the uniform lift on each raw coset. Its exact reverse cost is
\[
                 c_*=\frac{(1+v)^2}{Z^2}
                           \left(1+\frac{2\tau^2}{v}+\frac{a^4}{v^2}\right).
\]
In both original cold cells \(1.23<c_*<1.24\). As \(r\) tends to zero at \(L=1,M=2\), the odds tend to \((\sqrt5-1)/2\) and \(c_*\) tends to \(((1+\sqrt5)/2)^5/9\).

For the proof set \(q_*\) equal to this lifted proposal and form the probability distribution \(t_*(x)=p(x)^2/(c_*q_*(x))\), using the normalized full cell probability \(p(x)\). This law is uniform on the same cosets. Its error marginals coincide with those of \(q_*\). In fact the difference \(q_*(e=1)-t_*(e=1)\), for general positive odds \(v\), is the displayed cubic divided by \((1+v)(v^2+2\tau^2v+a^4)\). By symmetry the calculation also holds for \(f\). The character argument above now gives equality of their marginals on every subset omitting an outer site.

Use \(q_*\) on the \(u\) missing cells and the true target on the remaining cells to form \(Q_*\). For an arbitrary log potential \(g\) on visible words,
\[
 \log C(P_0,Q_g)=\log\sum_x e^{g(x)}
                 +\log\sum_x P_0(x)^2e^{-g(x)},\qquad Q_g=e^g/\sum e^g .
\]
This is convex. Its derivative at \(g_*=\log Q_*\) in direction \(h\) is the difference of the \(Q_*\) and normalized \(P_0^2/Q_*\) expectations of \(h\). Both are product laws. On the scopes of every term of \(\log Q\) the difference vanishes by the marginal equalities just proved. It also vanishes on \(g_*\) itself: each missing cell's contribution there is a sum of two individual parity fields, and the two laws coincide completely on the other cells. The supporting-plane inequality in direction \(\log Q-g_*\) therefore yields the sharper universal bound
\[
                               C(P_0,Q)\ \ge\ c_*^u .
\]
The point \(g_*\) need not belong to a proposed architecture for this inequality to apply. With all cells missing, it is itself a visible cubic potential, attaining \(c_*^m\) even against arbitrary long-range cubic competitors. If mediators may be placed on any chosen cells, use the native gadget there and the two visible parity fields on the rest to attain the corresponding visible optimum within arbitrary positive ternary-factor models. Exact subsequent conditional restoration lifts this last generative upper bound to complete outputs. [Numerical enclosures and gradient checks](../experiments/check_sharp_visible_collision_moment.py)
