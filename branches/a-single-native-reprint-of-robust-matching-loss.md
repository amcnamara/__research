# A single native parity reprint with a known passing word

There is a linear-size family of registered bare and decorated five-row printers on which sampling the full unconditioned Gibbs law at the original penalty \(t=2^{-256}\) decides the perfect-completeness ternary SAT gap. Every output has a public ordinary verifier-passing word on both promises. The decision reads the excess above a known extensive baseline. Each parity row is reprinted exactly once, using its four original proper OR clauses and the usual private junctions.

On an explicit connected satisfiable family, the full reverse second moment is at least \((1-2^{-5m})^2 2^{59m}/T\) for an algorithm selecting among the supplied passing word, raw zero and \(T\) fair raw proposals, even after up to \(\lfloor m/32\rfloor\) informed raw-site edits and arbitrary private completion. Here \(m\) is the old clause count. [Literal printer and sharper verifier](../experiments/native_reprint_of_robust_matching_losses.py)

## The exact positive law

Use side thirteen in the robust four-row construction on an old \(m\)-clause input. Write \(G\in[2m,5m]\) for its gate count, \(s\) for the number of its signed parity rows and \(O=4G\) for the number of odd quartets. For raw word \(w\) let \(H(w)\) be the number of wrong parity rows. We have \(s/4\le9980m\), \(s\ge496G\), and

\[
             2V({\rm dec}(w))\le H(w)-O,\qquad
             H({\rm enc}(x))-O=2V(x).
\]

Here \(V\) is the original clause loss. The side-thirteen site degree is at most 48. [Robust encoder, decoder and counts](exact-matching-repair-loss-on-synchronized-four-row-lifts.md)

For a parity row on three raw names print the four OR clauses excluding the four corners of wrong parity. Call the total number of reprinted OR clauses \(S=4s\). Every clause is proper. Each reprinted triple of names therefore occurs four times, and the underlying connected incidence structure is preserved. After summing the native private variables, let \(h_i\) be the single-OR factor when \(i\) literals are true, with its closing-pad factor of two removed. A correctly signed parity row supplies \(A=h_1^3h_3\) and a wrong row supplies \(B=h_0h_2^3\). The established exact tables on both original printers satisfy \(8t<B/A<16t\). Put \(\rho=B/A<2^{-252}\). With \(D\) the raw binary scope matrix, the full partition is

\[
 Z=2^{S+1}A^s \rho^O\,|\ker D|\ \widehat Z,\qquad
 \widehat Z=\sum_{e\text{ realizable}}\rho^{|e|-O}.
\]

Indeed each realizable discrepancy vector has exactly \(|\ker D|\) raw preimages. Its nullity is computable by binary elimination from the supplied scopes. The private pads and the shared anchor account for \(2^{S+1}\). Summing out the private spins here uses their positive thermal weights at the original strengths. [Exact native parity factors and absolute normalization](global-parity-checks-at-five-row-junctions.md)

The assignment \({\rm enc}(0)\) has ordinary reprinted loss \(H({\rm enc}(0))\le O+2m\le5G\). Its loss fraction is at most \(5/1984<3/32\), and the canonical extension realizes this same loss in either native printer. The ordinary optimum on every output is positive because \(O>0\).

## Pricing all rare discrepancy patterns

Let \(b=s/4\) be the number of quartets. In each clean quartet a discrepancy pattern has size \(0,2,4\) with respective multiplicities \(1,6,1\). In an odd quartet there are four patterns of size one and four of size three. Ignoring the remaining global linear constraints gives an upper bound on the weighted sum of realized lists. For \(u=2^{242}\), \(\eta=u\rho<2^{-10}\), and \(h=3m/16\), the contribution to \(\widehat Z\) at excess at least \(h\) is at most

\[
 u^{-h}(1+6\eta^2+\eta^4)^{b-O}\,[4(1+\eta^2)]^O
 < 2^{-5m}.
\]

For the last inequality the base-two logarithm is bounded by \(-242(3m/16)+2O+14b/2^{20}\), since \(\log_2(1+x)\le2x\) for \(x\ge0\). We have \(2O\le40m\) and \(14(9980)/2^{20}<3/8\). This bound counts the exceptional words explicitly and requires no repeated parity measurements.

On YES, a zero-loss old assignment supplies a realized list of excess zero, giving \(\widehat Z\ge1\). Thus the event

\[
                 {\cal A}=\{w:H(w)-O<3m/16\}
\]

has unconditioned full native probability at least \(1-2^{-5m}\). On NO with \(\min V\ge3m/32\), this event is empty and \(\widehat Z<2^{-5m}\). Evaluating \({\cal A}\) requires only the named raw bits. A proposal with polynomial reverse moment for the complete native target reports \({\cal A}\) with inverse-polynomial probability on YES by Cauchy–Schwarz. A uniform polynomial-time such generator puts SAT in RP classically or BQP quantumly. The latter, if established, would give \(P=NP\) under the external premise \(P=\mathrm{BQP}\). The generator is open. The partition comparison gives an additive log precision in units of the old \(m\). The registered coarse precision is indexed by the much larger reprinted source.

## Fair proposals and a supplied passing word

For \(m\ge3\) take the cyclic positive clauses \((a_i,b_i,a_{i+1})\) with fresh \(b_i\). All ones satisfies every clause and all zero fails all \(m\). The construction uses \(G=5m\). The public \({\rm enc}(0)\) has excess \(2m\). The entirely zero raw word has excess \(6m\): each of the three negation gates per old clause complements one of its four odd tables, turning one discrepancy there into three. An edit at one site can improve \(H\) by at most 48. Even \(\lfloor m/32\rfloor\) informed edits leave both public starts outside \({\cal A}\).

Within each of the \(6G\) side-five gate modules choose the clean group with coordinates \((0,1,2)\). These groups have pairwise disjoint raw sites because their fibers avoid coordinate 4, reserved for the hub attachment. On a fair raw word the four rows of one such group have an even discrepancy vector of rank three. For instance the row sum vanishes, while any three rows are independent by inspecting the private sites within those three. The uniform word therefore has a nonzero discrepancy vector with probability \(7/8\), independently across the \(6G\) groups. Each nonempty group contributes at least two to \(H-O\).

Changing one raw site can change at most one of these disjoint tests. To reach \({\cal A}\) in the allowed edit budget, initially at most \(m/8\) tests may be nonempty. The probability of this event is at most

\[
 \sum_{j\le m/8}\binom{6G}{j}7^j8^{-6G}
 \le 2^{6G}\,8^{-(6G-m/8)}<2^{-59m}.
\]

The bound applies to each candidate with fair raw marginal and allows the selection and edits to use the complete signing. For \(T\) such candidates a union bound gives \(Q({\cal A})\le T2^{-59m}\). Projection to \({\cal A}\) yields the stated full moment lower bound. A proposal using additional sources of raw assignments has a different hypothesis.

## Reproduction

~~~sh
python3 experiments/check_native_reprint_of_robust_matching_losses.py
~~~

The tests compare all 32 signed four-clause truth tables across both printers, sum 3,072 raw discrepancy words and verify six exact absolute partition identities. On the one-clause positive control and the eight-clause negative control, the actual reprints have 119,744 and 577,216 ordinary clauses. The computed nullities are 66 and 267. Their supplied broadly passing words lose 22 and 114 clauses respectively. The packetwise native scores cover 5,268,736 and 25,397,504 printed clauses across both variants. Five fair-proposal tail controls also use exact integer arithmetic. [Checker](../experiments/check_native_reprint_of_robust_matching_losses.py)
