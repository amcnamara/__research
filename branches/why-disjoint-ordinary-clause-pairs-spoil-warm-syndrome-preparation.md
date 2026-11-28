# An XOR crossing three ordinary-clause pairs obstructs warm state preparation by local Fourier emission

On growing connected degree-24 XOR sheets, replace a small fixed positive density of four-clause packets by ordinary ternary clauses. The replacements occur in pairs sharing one variable, with disjoint five-variable unions between pairs. **For every choice of the ordinary literal signs, some satisfiable signing and some signing of minimum printed loss \(>m/16\) defeat both local Fourier preparations.** Here \(m\) is the number of clauses after replacement. The preparations either emit a Fourier symbol independently per clause or first sum all colliding amplitudes exactly within each pair. Even with an arbitrary syndrome-controlled decoder, both prepared complete records have trace distance \(1-e^{-\Omega(r)}\) from the true positive-amplitude record at \(\eta=7/8\). The same two input signings work for both preparations. The parameter \(r\) counts original core rows.

The distinguishing measurement clears the actual loss register, applies old-bit Hadamards and reads one bit at each of a linear number of known sites. Its outcome distribution gives exponential reverse second moment for either proposal. A heralding step that keeps the public syndrome fixed and achieves a constant-accurate output pays exponential mean repetition. The original XOR-only circuit still prepares every signing on the underlying selected sheets. The counterexample concerns factor-by-factor Fourier emission and syndrome-preserving erasure. A circuit acting across different syndromes or coherently grouping additional retained equations has a different input-state construction. [XOR-only preparation](preparing-warm-loss-records-by-coherent-syndrome-decoding.md) · [Earlier signed NAE label-decoding bound](native-fourier-decoding.md) · [Printed construction and local tables](../experiments/ordinary_pairs_in_warm_syndrome_preparation.py)

A subsequent circuit groups all six ordinary clauses with their crossing XOR and uses the remaining sites to erase exterior labels. It prepares the complete record for every signing on a polynomially certified positive-density subfamily, including the signings separated here. [Crossing-row fusion and exterior decoding](preparing-warm-loss-records-after-fusing-crossing-xors.md)

## What can be observed independently of the decoder

For printed loss \(V_s(x)\) write \(w_s(x)=\eta^{V_s(x)/2}\). The target has normalized amplitudes \(w_s(x)\) on \(|x,V_s(x)\rangle\). A local factor with positive amplitude function \(W\) on \(d\) bits emits its normalized real Walsh coefficients. A retained XOR row emits either the empty mask or its whole triple. An ordinary clause can emit any of eight masks. For a pair, the grouped rule uses the Walsh transform of the **product** of its two amplitude functions on their five sites, exactly summing all ways the two clauses can give the same mask. It costs a constant-size table per pair. Independent emission instead keeps separate labels for the two three-bit masks.

The circuit prepares the product of its normalized factor states and computes the public syndrome \(h\), the XOR of all emitted masks. At this point the diagonal measurement law \(P\) of \(h\) is the law of the sum of independent symbols drawn from squared local Fourier coefficients. Any decoder acting on the label and work registers controlled by \(h\) preserves this law, even if its choice depends on the whole signed formula. In particular, XORing an estimate into the label register and discarding that register cannot change \(P\). Undoing the final loss evaluation and the old-bit Hadamards recovers this measurement on a completed record.

The target law \(Q_s\) in that measurement is the squared normalized Fourier transform of \(w_s\). For a flip mask \(a\) on old bits its moment is
\[
     \mathbb E_{Q_s}(-1)^{a\cdot h}
       = \frac{\sum_x w_s(x)w_s(x+a)}{\sum_x w_s(x)^2}.                       \tag{1}
\]
A local emitted factor has this same identity on its own scope. Its contribution to a proposal moment is the corresponding normalized local autocorrelation. Multiplication of these local answers is exact for the proposal. It need not give (1) for the coupled target.

Both emission schemes can synthesize their local states accurately in polynomial cost. For example, prepare a uniform word on a single scope or pair. For each violated OR, multiply its amplitude by \(b/2^q\) approximating \(\sqrt\eta\). One uniform \(q\)-bit auxiliary register, a comparator flag and a final zero Hadamard outcome implement this filter by accepting every auxiliary word for a satisfied clause and just the first \(b\) for a failed clause. At most two filters act per local block, with joint success at least \((b/2^q)^4\). Repeat just the failed block, then apply its local Walsh transform. Precision \(q=\Theta((\log r)^2)\) and polynomially capped independent local retries cost polynomial gates and ancillas. The lower bound below already holds with ideal local coefficients.

## Disjoint pairs meeting an untouched equation

Start with a growing clean connected tripartite core from the XOR preparation theorem. The original row matrix, including any appended private rows, has minimum nonzero row-relation size \(>\lfloor r/8192\rfloor\) and
\[
      \sum_{0\ne A:\,\partial A=0}\lambda^{|A|}\le e^{-cr},
      \qquad \lambda=(1-\eta)/(1+\eta)=1/15,                                  \tag{2}
\]
where \(\partial A\) is the XOR of its row masks. Private variables exclude their rows from every relation. On the same typical sheets all but \(o(r)\) core rows have a tree neighborhood of any fixed radius. [Scope construction and small-neighborhood estimates](preparing-warm-loss-records-by-coherent-syndrome-decoding.md#removing-the-rows-near-short-cycles) · [Weighted relation estimate](warm-scalar-loss-samples-with-local-pins.md#sparse-ternary-rows-that-remain-independent-after-two-pins)

Select \(k=\lfloor\gamma r\rfloor\) retained center rows, with \(\gamma>0\) a sufficiently small absolute constant. If a center has variables \(u_1,u_2,u_3\), choose at each \(u_i\) a different core row \((u_i,v_i,w_i)\). Use a private row \((v_i,b_i,c_i)\) at \(v_i\). Replace these last two packets by one ordinary clause each. They form a pair whose shared site is \(v_i\), and \(u_i\) occurs in only the first clause of its pair. Around each center the three pairs have disjoint supports. Probe \(u_1\) of the center.

For existence, select candidate centers with tree balls through the three incidence levels needed for these choices. In the graph on core rows sharing an old variable, each row has at most 69 neighbors. Greedily discarding the ball of radius four around each center leaves a linear packing with all the required private hosts distinct and all five-site unions disjoint. Every retained core row meets at most one probe. Use \(3k\) of the original \(L=r/16\) private rows at the selected distinct hosts and place the others at distinct remaining core vertices. Each remaining private row can touch at most one probe. Taking a smaller fixed \(\gamma\) preserves the packing. The printed incidence stays connected, the supports and maximum degrees are preserved, and \(m=4(r+L)-18k\). Exactly \(6k\) original packets have been replaced.

For each pair let \(\mu\) be the mean of \((-1)^u\) at its unshared tip \(u\) under the local law proportional to \(W^2=\eta^{V_{\rm pair}}\) on the five uniform bits. For every literal sign frame,
\[
                         |\mu|\ge\eta(1-\eta)/8=7/512.                          \tag{3}
\]
Indeed, the sum over \(u\) in the numerator vanishes unless the other two literals of its clause are false. This happens on one quarter of the uniform settings of those two variables. At each such setting the signed difference after averaging \(u\) has the same sign and magnitude \((1-\eta)/2\), times the other clause's weight of at least \(\eta\). The normalizing average is at most one.

Write \(P_j\) for the grouped proposal's mean of \(Y_j=(-1)^{h_{u_1}}\) at center \(j\), and \(I_j\) for its independent-emission mean. If \(d_j\le25\) retained XOR rows touch the probe, including its center, then
\[
      P_j=\rho^{d_j}\frac{\sum_z W(z)W(z+e_{u_1})}{\sum_z W(z)^2},
      \qquad \rho=\frac{2\sqrt\eta}{1+\eta},\qquad P_j>1/2.                   \tag{4}
\]
Here \(W\) is the first five-bit pair at the center. Its normalized autocorrelation is at least \(\eta^2\), since \(W\ge\eta\). Also \(\rho^2=224/225\), and \(\rho^{25}\ge(224/225)^{25}\ge1-25/225\). For \(I_j\) replace \(W\) by the three-bit clause containing the probe. Both proposal means are independent of every retained XOR sign. The probe bits have an exact product distribution for each proposal, because no factor in it touches two probes.

## The weighted average of the genuine Fourier measurements

Represent a retained XOR sign by \(\sigma=\pm1\), with satisfaction when the product of its three old spins equals \(\sigma\). Let \(b_0=(1+\eta)/2\). The square of that row's amplitude is \(b_0(1+\lambda\sigma\chi)\) at old parity \(\chi\). If flipping a word toggles this row, the product of its old and flipped amplitudes is exactly \(\sqrt\eta=b_0\rho\), independent of \(\sigma,\chi\).

Fix all ordinary signs and center signs \(\sigma_j\). First take all remaining XOR signs independently fair. To average laws \(Q_s\), give each signing probability proportional to its original sign probability times \(Z_s=\sum_x w_s(x)^2\). Then (1) averages by taking the ratio of the two separately averaged unnormalized sums. For an arbitrary set \(K\) of probes, flip those bits in the numerator. Every unflipped random-sign row averages to \(b_0\), and a flipped row contributes \(b_0\rho\). A flipped center gives the same constant. An unflipped center retains its factor \(1+\lambda\sigma_j\chi\). All remaining local averages use disjoint five-variable pairs. The denominator has at each center the extra factor \(1+\lambda\sigma_j\mu_{j1}\mu_{j2}\mu_{j3}\), where the means are at the three center tips. In the numerator this factor cancels for \(j\notin K\). At \(j\in K\) only the local autocorrelation and touched row factors in (4) remain. Thus the average law has moments
\[
         \mathbb E\prod_{j\in K}Y_j=\prod_{j\in K}q_j,\qquad
         q_j=\frac{P_j}{1+\lambda\sigma_j\mu_{j1}\mu_{j2}\mu_{j3}}.             \tag{5}
\]
The binary moment transform is invertible, so the average probe law is an exact product with means \(q_j\).

The same formula is exponentially accurate under a distribution **supported only on satisfiable printed inputs**. Anchor the \(6k\) removed original XOR row signs opposite to the parities of the corresponding single forbidden corners. Also anchor the \(k\) retained center signs. The \(7k\) original masks are linearly independent by (2)'s minimum-size condition if \(7\gamma<1/8192\). Take a uniformly random old word \(z\) satisfying these parity anchors and generate all remaining XOR signs from \(z\). Every resulting printed formula is satisfied by \(z\), including every replaced clause.

To evaluate any moment under these signs, the touched background rows still contribute their constant amplitudes. Expand the other background factors \(1+\lambda\chi_i(x)\chi_i(z)\). A nonempty term \(A\) can survive averaging over \(z\) only when its boundary is in the span of the anchors. There is then a unique anchor subset \(B\) such that \(A\cup B\) has zero boundary, and different background sets give different unions. Therefore the absolute sum of nonconstant terms is bounded pointwise, for every \(x\) and every choice of flipped probes, by
\[
                            \epsilon=15^{7k}e^{-cr}.
\]
The same bound holds for the denominator. All the remaining factors being integrated are nonnegative. The normalized \(Z_s\)-weighted moment for the satisfying distribution differs from its value in (5) by at most \(2\epsilon/(1-\epsilon)\). Fourier inversion on the \(k\) probe bits bounds the total variation from the product law in (5) by \(2^k\epsilon/(1-\epsilon)\). Choose \(\gamma\) small enough that \(7\gamma\log15+\gamma\log2<c/2\). All these errors are exponential in \(r\).

For the freely signed comparison, the same \(Z_s\)-weighted distribution gives mass \(1-e^{-\Omega(r)}\) to genuine far NO inputs. There are \(r-4k\) freely signed retained core rows. For any fixed core word their failures are independent fair bits. A word passing \(m/16\le17r/64\) would pass that bound already on these rows. The union bound over \(2^{r/8}\) old core words gives an exponentially small probability since \(1/8+H_2(9/32)<1\) and \(17/64<9/32\), with slack for small \(\gamma\). To justify the \(Z_s\) reweighting, extend the removed row signs arbitrarily to a complete original XOR signing. The original partition divided by \(2^n b_0^{r+L}\) lies in \([1-e^{-cr},1+e^{-cr}]\), by expanding its squared local amplitudes and using (2). Replacing \(6k\) packets changes the loss at every word by at most \(6k\). The largest-to-smallest new partition ratio is at most \(\eta^{-12k}(1+e^{-cr})/(1-e^{-cr})\). A sufficiently small fixed \(\gamma\) retains an exponential bound on the weighted nonfar probability.

## A single event defeats both proposals on the same signings

Let \(b_j=1\) if \(I_j\ge P_j\) and \(b_j=-1\) otherwise. Choose \(\sigma_j=b_j\,\mathrm{sign}(\mu_{j1}\mu_{j2}\mu_{j3})\). Then \(b_j I_j\ge b_jP_j\) and
\[
       b_j(P_j-q_j)
         =\frac{P_j\lambda|\mu_{j1}\mu_{j2}\mu_{j3}|}
                    {1+b_j\lambda|\mu_{j1}\mu_{j2}\mu_{j3}|}
         \ \ge\ \Delta,\qquad
       \Delta=\frac{(7/512)^3}{32}>0.                                         \tag{6}
\]
Take the event \(E\) that \(\sum_j b_jY_j\) is below \(\sum_j b_jP_j-k\Delta/2\). Under either independent proposal law this event has probability at most \(\exp(-k\Delta^2/8)\) by Hoeffding's inequality for independent variables in \([-1,1]\). Under the product with means (5) its complement has at most the same probability. The satisfying mixture therefore gives \(E\) probability \(1-e^{-\Omega(r)}\) and has a satisfying input attaining that bound. The freely signed mixture has the same conclusion, with exponentially little weight on nonfar inputs, so there is also a far NO input attaining the bound. The event is shared by the two proposals and can be computed from the local sign frames and probed sites. The constants in this asymptotic estimate can be small.

Trace distance on the complete prepared record dominates the probability gap on \(E\), even when every discarded label is inaccessible to the measurement. For the observed laws the reverse second moment satisfies \(\sum_h Q_s(h)^2/P(h)\ge Q_s(E)^2/P(E)\). If the proposal retains only successfully heralded outcomes under operations preserving the syndrome, its success probability times its conditional probability of \(E\) is at most \(P(E)\). A conditional output within trace distance \(1/4\) of the target therefore has exponentially small success probability. Independent local block approximations that shift each probe mean by less than \(\Delta/4\) preserve an exponential bound with a reduced constant. An unrestricted signed-input preparation and the project's conditional complexity-class objective remain open.

The same event works for any input-dependent mixture of menus that select grouped or independent emission separately at each pair before drawing their symbols. Within each fixed menu the probes are independent, and every oriented mean is at least \(b_jP_j\). A subsequent repair may even move between syndromes. If it changes at most \(\Delta k/8\) of the measured bits, the preimage of \(E\) lies below \(\sum_j b_jP_j-k\Delta/4\) and still has exponentially small probability. This also holds for a coherent repair with arbitrary work registers whose matrix entries between probe strings at larger Hamming distance vanish. Its output projection onto \(E\) annihilates the input outside that same enlarged event, and contractivity bounds its success there.

## Complete finite states

The checker computes signed Walsh coefficients as integer polynomials in the local loss amplitude. For complete overlaps it uses the same exact ring \(\mathbb Z[t]/(t^2-30t+1)\) as the XOR circuit, \(t=15-4\sqrt{14}\). At every syndrome it clears the tuple of largest absolute amplitude, keeps all possible residual labels, and compares against the actual printed loss at every old word. If the unnormalized emitted amplitudes by syndrome and residual label are \(c_{gh}\) and \(v_h=\sum_g c_{gh}\), the squared fidelity **after discarding all garbage** is
\[
 \frac{\sum_g|\sum_h c_{gh}v_h|^2}
      {(\sum_{g,h}|c_{gh}|^2)(\sum_h|v_h|^2)}.
\]
Independent literal Hadamard sums verify the inner product for each residual register value. In a single isolated pair all 64 forbidden-corner choices have grouped fidelity exactly one and independent-emission fidelity between 0.999867 and 0.999868. The two orderings of the per-tip means in (6) each occur in 32 frames. The absolute tip biases are \(31/1985\) and \(1/62\).

One printed 15-variable star has 65,536 grouped and 524,288 independent labeled amplitudes. The grouped fidelity deficit is between \(2^{-26}\) and \(2^{-25}\), and the independent fidelity lies between 0.999602 and 0.999603. Two added background equations give two exact four-sign tests of (5), using 262,144 literal old-word evaluations and 512 satisfying assignments of the anchored system. A separate clean connected regular fixture has 18,432 core rows, 78,246 printed clauses, 15 recognized ordinary pairs and five separated probes. All 35 anchor directions are independent on this fixture. Its rows check the packing, connectivity and literal incidence at degree 24. The growing dual-tail estimate comes from the original random ensemble. [Exact local tables, complete states, planted comparisons and packing check](../experiments/check_ordinary_pairs_in_warm_syndrome_preparation.py)

    python3 -B experiments/check_ordinary_pairs_in_warm_syndrome_preparation.py
