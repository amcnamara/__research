# Reading an old folded correlation from a passing Pauli word

On the genuine folded SAT reduction with public Pauli labels, a passing Boolean word yields a deterministic scalar readout on the **original right questions**. Let \(S(f)=\mathbb E_{v,\sigma}|M_{v\sigma}(f,f)|\), using the original signed edge measures and the original weights of the pivot queries. On every complete twelve-qubit print a passing word yields \(S(f)>4.345\cdot10^{-6}\). At width 35 on the complete print it yields \(S(f)>0.000308\). On the growing signed-regular prints at the original degree it yields \(S(f)>2.5\cdot10^{-11}\) except on a set of exponentially small probability among successful regularizations. All three statements include YES inputs. The computation uses the addresses retained by the reduction, the supplied word and the old edge lists. The two microscopic printers inherit the conclusion by projecting the source bits of the supplied numbered word. [Public-label reduction, parameters and old-name maps](the-folded-sat-gap-with-a-public-fixed-width-pauli-realization.md) · [Implementation of scalar extraction](../experiments/scalar_readout_from_the_signed_pauli_copies.py)

The same estimates give a sharp order of circuit depth for a restricted witness preparation on the regularized YES family. Require the mean exterior readout to reverse sign when the supplied Pauli sign is reversed, after averaging copies. Starting from a product state, a bounded-fanin two-wire circuit needs depth \(\Omega(\log s)\) for even inverse-polynomial success on typical growing prints with \(s\) clauses. This holds even given an honest word as classical side information. With that side information a circuit of depth \(O(\log s)\) attains success one with all exterior means zero. Under unrestricted broadcast a shared fair classical bit implements the same correlated choice. The bounds concern the production of the named Boolean word in this readout model. Acquisition of an honest word from the SAT input remains open.

## The complete score pays for a symmetric part of the reported means

Use the signs of the raw bit, with values in \(\{-1,1\}\). For old right question \(x\), axis \(A\) and operator sign \(j\), let \(m_x(A,j)\) be the equally weighted mean over the original copy indices. For the regular print replace a fine type's bit by the empirical mean of its clones **before** averaging over indices. Write \(e_x(A)=(m_x(A,0)+m_x(A,1))/2\). In the product law on a bank \((v,\sigma)\), conditioned on a common direction \(Q\) and sign \(b\), its signed correlation equals \(E_{v\sigma Q}+(-1)^b t_{v\sigma Q}\), where
\[
 E_{v\sigma Q}=\mathbb E_{A\in Q^\perp}M_{v\sigma}(e_\cdot(A),e_\cdot(A+Q)),
 \qquad \mathbb E_Q t_{v\sigma Q}^2\le4/2^q .
\]
The second inequality holds on each bank for any SAT input. Put \(R=\mathbb E_{v,\sigma,Q}|E_{v\sigma Q}|\). By \(|xy|\le(x^2+y^2)/2\),
\[
 R\le U=\mathbb E_{x,A}e_x(A)^2 ,
\]
using the marginal of a uniformly selected endpoint in the old independent slot construction. Connector and calibration weights, the replacement of repeated indices by distinct ones and integer repetition are covered by total-variation allowance \(\xi\le2^{-53}\). Here \(\xi\) prices only those changes. The term \(E\) is charged explicitly and can be large on YES.

The conditional probability of a doubly false pair moves by \(E/4\) when this correlation is restored. Couple its critical indicator monotonically. Changing one critical bit changes the smaller of the two bank counts by at most one. At thirty rows per pivot the cost in normalized loss is at most \(R/4\). The certified two-bank inequality for the remaining terms therefore gives, on every input,
\[
 \mathrm{loss}/s\ \ge\ \mu-4C/2^q-R/4-\xi/2 .
\]
The factor \(1/2\) on the last allowance uses the maximum optimized loss of fifteen per star. Every pivot choice costs at least its optimized loss. With \(\mu=0.093904008898\ldots\) and \(C<0.15548\), passage below \(3s/32\) forces \(R>8.69\cdot10^{-6}\) at twelve qubits and \(R>0.000616\) at thirty-five. A samplewise sign-reversing valuation \(m_x(A,0)=-m_x(A,1)\) always has \(R=0\), even when its answers depend on the original names and all literal signs. On the complete print the honest word uses the same bit at the two operator signs, and the signed correlation on its false-pivot bank has absolute value one.

## The same quantity on the original fixed-degree lift

For a fixed clone word, set \(z,u\) to the rational cost and count tilts of the reduction. Hold all positions except one pair fixed. Let \(F\) be the optimized loss with this pair noncritical, \(k\) the false-bit count on the other 58 slots, and \(\delta\in\{0,1\}\) the loss increment when the pair is critical. The tilted score is affine in the pair correlation. Its slope is
\[
 z^F u^{k-30}\{(u-1)^2-u^2(1-z)\delta\}/4.
\]
Indeed the two equal-bit states each gain a quarter per unit correlation and the two mixed states each lose a quarter. Since \(k\le58\), every absolute slope is at most
\[
 L_u=u^{28}\max\{(u-1)^2,\ |(u-1)^2-u^2(1-z)|\}/4 < 0.001301 .
\]
Restore the ordinary correlation one position at a time. Averaging the tilted score over the independent star law thus costs at most \(30L_u R\). The whole-star exterior complement used for signed quotas preserves both pair biases and fair orientation in this averaged law. For any fixed word whose type means give \(R\le\eta=5\cdot10^{-11}\), the union bound over **all** clone words still has exponent at least
\[
 30(3/32+10^{-12})\log z
 -\log[H(0,0)+4C_H/2^{35}+u^{30}\xi+30L_u\eta]
 -60\log(2)/D > 2.8\cdot10^{-13}.
\]
The bound is per star before conditioning each signed socket group on its total. Increasing the common replication \(L\) polynomially makes the logarithm of the mode penalty at most half this fixed exponent times the number \(P\) of stars. The original spaced repairs change the score by less than the precharged \(10^{-12}s\). They keep the fine types and hence \(R\) for each clone word. On either SAT promise, the event of a successfully regularized instance with **some** passing word of \(R\le\eta\) has probability \(\exp[-\Omega(P)]\). The structural success probability is bounded below by a positive constant. The fixed honest fallback has its own law. [Mode conditioning, repair allowance and original signed degree](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md)

## A single scalar table on the actual old questions

By Jensen's inequality there are commuting axes \(A,B\) for which \(\mathbb E_{v,\sigma}|M_{v\sigma}(e_A,e_B)|\ge R\). The symmetric edge form satisfies
\[
 M(f,g)=M((f+g)/2,(f+g)/2)-M((f-g)/2,(f-g)/2).
\]
Consequently one of these two bounded probes \(p\) has \(S(p)\ge R/2\). Choose signs \(\theta_{v\sigma}\) of its individual correlations. Then \(\mathbb E_{v,\sigma}\theta_{v\sigma}M_{v\sigma}(p,p)=S(p)\). This is a multilinear quadratic in the values on the **old** right names because every retained edge has distinct endpoints. Set each coordinate in turn to the endpoint of \([-1,1]\) that maximizes this oriented form with the others held fixed. The final sign table \(f\) has \(S(f)\ge S(p)\). The algorithm enumerates all commuting axis pairs, chooses the best pair and one of its two probes, then rounds with the signed edge lists. At fixed \(q\) the number of pairs is a constant and the computation is polynomial in the received explicit input and the reduction maps. The original soundness theorem controls exactly \(S(f)\) on NO. The extracted quantity is one signed correlation averaged over the original left questions. [Original folded correlation and its NO bound](unequal-pivot-stars-from-the-folded-three-query-test.md)

## Sign-reversing means require correlations between copies

Fix a good successful width-35 regular print. Every passing word on it has \(U>\eta\). Let \(n_*\) be the smallest number of clones at a nonempty refined core type, so \(n_*\ge L/D\). Condition on any public random seed that selects a preparation. Assume that \(\mathbb E e_x(A)=0\) for each old question and axis under the resulting output law. The signed one-site means may vary between indices and clones. Denote by \(Z_t\) the centered empirical mean of reported raw signs on a fine type \(t\). Then \(e_x(A)\) is the average of the \(Z_t\)'s at the corresponding copy indices and the two Pauli signs.

If the signs inside each type are \(2h\)-wise independent, their centered moment equals the corresponding independent moment. For independent signs with arbitrary means the Hoeffding tail is at most \(2\exp(-n_* a^2/2)\) at deviation \(a\). Integration gives \(\mathbb E|Z_t|^{2h}\le2h!(2/n_*)^h\). Jensen on the copy means, followed by Jensen on the endpoint distribution in \(U\), gives
\[
 \Pr[\mathrm{pass}]\le \Pr[U>\eta]\le 2h!\,[2/(n_*\eta)]^h .
\]
No independence is required between different types. Fixed \(h\) gives the stated power of the replication, and \(h\) of order \(\log s\) suppresses any polynomial number of attempts when \(L\) grows as a positive power of \(s\).

More generally suppose the reports within each type have a dependency graph colorable with \(\chi\) colors, with mutually independent reports in each color class. Hölder's inequality across colors and the centered bounded-sign exponential moment within each color give
\[
 \mathbb E\exp(\lambda Z_t)\le \exp(\chi\lambda^2/(2n_t)).
\]
The two-sided tail implies \(\mathbb E\exp(n_* Z_t^2/(4\chi))\le3\) by integrating \(2y^{-2}\) from \(1\) to infinity. Jensen for the convex exponential of a square on the copy averages, then for the exponential on \(U\), yields
\[
                \Pr[\mathrm{pass}]\ \le\ 3\exp[-n_*\eta/(4\chi)].
\]
Arbitrary correlations between different colors and between different types are allowed.

For depth \(h\) layers of disjoint one- or two-wire quantum gates from a product state, each final reported bit has at most \(2^h\) input ancestors and each such ancestor affects at most \(2^h\) reported bits. Color the graph of intersecting backward cones with at most \(4^h\) colors. A color class has mutually disjoint cones, so its measurements are independent. The circuit may be selected using all received clauses. This model counts any communication used in producing its output and allows an arbitrary independent ancilla at each wire. A public mixing seed is covered when the mean condition holds given that seed. Take \(L\ge P_0\), with \(P=P_0L\) as in the reduction, so \(n_*\ge\sqrt P/D\) and \(s=30P\). Even a polynomial number of attempts has negligible success when \(4^h=o(n_*/\log s)\). For adaptive attempts the same per-draw hypotheses apply conditional on their prior history.

For the matching upper bound give the circuit the honest word. On the growing construction every active bank (false pivot literal) has opposite exterior truths in every row, including the connectors and calibration. Complementing every exterior bit preserves opposition and all other banks still pass on their pivot. Thus both global choices pass. A fair mixture has zero mean at every exterior, hence sign-reversing means. Compute the two named physical completions from the supplied honest word and the printing map. A balanced tree of controlled-NOT gates copies one fair bit to all sites where the two output words differ. Single-site gates prepare their fixed offsets. The depth is at most \(\lceil\log_2 N\rceil+O(1)\) for \(N=O(s)\) named physical bits. This gives a sharp depth order with a supplied witness and a product-state start. An unrestricted classical common coin also suffices given that witness.

The checker exercised 48 conditional roundings on weighted edges of the actual folded support, all 3,720 feasible conditional count cases, 72 bounded-independence moments and finite circuit cone and fanout identities. Two coherently complementary words each scored zero on 38,912 bare and 51,200 decorated hidden rows. The regularized existence and exponential estimates use the analytic bounds above. [Exact checks and hidden scores](../experiments/check_scalar_readout_from_the_signed_pauli_copies.py)
