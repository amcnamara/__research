# Full matching completion from one gate copy per old name

Fix the emitted common guard \(h\) in the positive native matching law. In addition, supply one old bit \(g_v\) at the variable-check gate of every named variable \(v\). Its other \(D_v\) clause-occurrence copies can fluctuate independently subject to the original weighted wires. At every fixed integer \(\beta\ge128\), if every clause guard is zero, there is an **exact expected-polynomial draw of the entire matching**, on arbitrary signed proper triples, at every occurrence degree and for every pair of supplied words. The variable entries of \(h\) may be arbitrary. The unnormalized mass \(Z(h,g)\) of this particular pair and its normalized positive complete-atom probabilities have deterministic relative approximations in time polynomial in the print size and inverse accuracy. The results include the high-degree inputs where acquiring the gate-copy word \(g\) in its unknown marginal would decide SAT. [Native implementation](../experiments/completing_matching_lanes_from_gate_copies.py) · [Entirely inactive hard reduction](the-occurrence-degree-scale-of-an-entirely-inactive-matching-guard.md)

## An actual conditional heat bath

Sum the eight private binary copies and thirteen native choices at each clause and the ternaries on the original wires. Denote the resulting three-occurrence table of clause \(j\), at its own \(h_j\) and signing, by \(T_j\). The fixed guard ring and the variable gates give constants on this conditional. Each \(v\) has a pinned gate bit and an otherwise free ring with \(D_v+1\) total sites. Write \(c_v\) for the constant ring at value \(g_v\), and \(V_v(a)\) for the product of its true directed wires. The reference weight \(W_0\) is the integrated weight at all \(c_v\), including all guard, gate and clause factors. It is an exactly computable positive integer in the native integer convention. Multiplication by the common \(2^{-\beta\,\mathrm{ceiling}}\) converts all such weights to the original Boltzmann convention. [Conditional tables and full matching recovery](perfect-matching-completion-with-mostly-inactive-clause-guards.md)

For each incidence \(v,j\) compute the four ratios comparing its flipped and constant value at the other two occurrence bits \(e\). Put
\[
 B_{vj}=\max\left(1,\max_e\frac{T_j(1-g_v,e)}{T_j(g_v,e)}\right),
 \qquad
 H_v(a)=V_v(a)\prod_{j:a_j\ne g_v} B_{vj},\qquad
 r_v=\frac{\sum_{a} H_v(a)}{V_v(c_v)}-1 .
\]
The sum is over rings with pinned gate \(g_v\). Changing the original literal positions only changes which table index is evaluated. The rational fields in \(H_v\) give a two-state transfer along the remaining path. The normalizer and independent samples of \(H_v/\sum H_v\) take polynomial bit time in the actual degree and fixed temperature, including for a ring with an extensive number of distinct neighbors.

With exterior fixed, draw from \(H_v\). For each changed occurrence accept independently with probability
\[
       \frac{T_j(1-g_v,e)}{B_{vj}T_j(g_v,e)} .
\]
All four possible thresholds are precomputed over an exact common denominator. Conditional on success the proposal realizes exactly the full ring heat bath. The baseline factors \(T_j(g_v,e)\) cancel between all its candidates at this exterior. An unchanged ring succeeds for every exterior. For one random update map, retain independent candidates and thresholds through the first unchanged ring. A preceding candidate reads at most \(2D_v\) neighboring values and the expected number of preceding candidates is exactly \(r_v\). The mean ancestor count is at most \(2D_vr_v\).

When \(\rho=\max_v 2D_vr_v\le1/2\), use deterministic cyclic updates, exposing each predecessor map only at its first request. Starting from the latest update of each ring, the expected number of maps is at most \(2n\). The same bound with the corresponding number of starting roots holds for a subset of requests; any previously pinned constant ring can terminate a request immediately. The finite history coalesces the current state from every sufficiently early starting word, and each individual heat bath preserves the target. Thus the returned word has exactly the clamped law. Even counting an entire ring proposal and all changed incidence checks per map gives polynomial expected work in the explicit print. Finally sample the actual clause-private conditionals, the ternaries on every packet, and invert the indexed split matching. The implementation also checks the designated old bits on a reconstructed complete matching. [Exact cyclic past and full completion](../experiments/sampling_mostly_inactive_binary_matching_guards.py)

## Bounds uniform in the degree and the signing

Use \(d=2^{-\beta}\) and \(s=\max(1,\lfloor D/2\rfloor)\). In units of the squared leading wire weight the two off-diagonal entries are \(1+2d^s\) and \(2d^s+d^{2s}\), the common diagonal is \(1+d^s+d^{2s}\). A nonconstant ring has a descending edge, costing a ratio at most \(3d^s\), and each other edge has ratio at most two. There are at most \(2^D\) possible assignments to the free occurrences.

An inactive factor always has \(B_{vj}\le2\). For active factors in the same units \(2^{28\beta}\), the eight constant coefficients in truth order are \(0,1,1,2,1,2,2,3\). The all-false entry begins at \(20d\), and the sum of all nonnegative coefficients in any entry is \(2^8 3^{13}<2^{29}\). Thus a supplied gate bit making this literal true has \(B_{vj}\le4\), even if the clause is active. At an active clause where this literal is false, \(B_{vj}\le d^{-1}\). No assumption on the other two occurrence bits enters these bounds. Let \(b_v\) count just the active incidences of this last kind. The wire and clause estimates give
\[
              r_v \le 3\,2^{4D_v} d^{s_v-b_v}\qquad(D_v>0).
\]
Consequently \(\beta(s_v-b_v)\ge16D_v+2\) implies \(r_v\le2^{-12D_v}\). For inactive clauses \(b_v=0\), and \(128\max(1,\lfloor D/2\rfloor)\ge16D+2\) for every \(D\ge1\). An unused name has no free occurrence or nonconstant alternative. The stronger estimate implies the required read bound. It also gives a deterministic counting certificate. The directed ratios can meet either test beyond this uniform sufficient condition. In particular all clause guards can be active when the supplied values make all their respective literals true. [Original-temperature literal coefficient controls](the-occurrence-degree-scale-of-an-entirely-inactive-matching-guard.md#removing-the-one-site-fields)

The active-fraction restriction has an actual local failure. Take three copies of \((x_1\lor x_2\lor x_3)\), all three gate bits zero, and all three clause guards active. From the constant occurrence word flip all three occurrences of the first name. The two off-diagonal wires give a ratio at least \(d\) in place of two diagonals, directly from the matrix at \(s=1\). Each changed clause has a ratio at least \(1/(21d)\), since the all-false entry is at most \(21d\) and the one-true entry is at least one. Thus the probability of the completely constant configuration is at most \(21^3 d^2\). On this finite instance all 512 occurrence words can instead be summed and sampled exactly with the private registers restored. This tests the price of the specific constant-ring proposal.

## Relative counting for a supplied word

Fix \(h,g\). For any set of changed rings \(S\), consider the configurations in which exactly those rings are nonconstant. Changing one whole ring at a time bounds each ratio to the constant reference by the product of its own wire ratios and the \(B_{vj}\) at the changed positions. This holds for arbitrary exterior values, including after earlier changes. After summing the assignments, the relative weight for \(S\) is at most \(\prod_{v\in S}r_v\). In particular
\[
                 W_0\le Z(h,g)\le W_0\prod_v(1+r_v).
\]
The product need not give a prescribed relative accuracy uniformly as the number of names grows.

For the weaker measured read test \(\rho\le1/2\), expose the rings in a fixed order. Let \(p_i\) be the probability that ring \(i\) is constant given all previous rings constant. The same single-ring comparison, uniform over all exteriors, gives \(p_i\ge1/(1+r_i)\ge4/5\) for used names. Exact sampling holds after these additional pins. Since \(\prod_i p_i=W_0/Z(h,g)\), independent samples from the successive conditionals give a randomized relative approximation. Estimating each \(p_i\) to additive \(\varepsilon/(8n)\) with failure probability at most \(\eta/n\) takes \(O(n^2\varepsilon^{-2}\log(n/\eta))\) trials per prefix by Hoeffding's inequality. Truncating each estimate below at \(1/2\) bounds the log error on the joint good event by \(\varepsilon/4\). Running time is expected polynomial. A fixed-success implementation can be capped at a constant multiple of its expected budget and amplified by independent medians.

For the stronger measured condition \(r_v\le2^{-12D_v}\), a deterministic algorithm gives relative bounds. Join two names sharing a clause. Every used name has at most \(2D_v\) neighbors, independently of repeated incidences. If \(S\) is a connected set of changed rings, let \(w(S)\) be its exact weight relative to the constant word with the other rings held constant. Two nonadjacent components share no changed clause factor. Their relative weights multiply. Mark a changed group by \(z^{D_v}\). For any allowed set \(A\), write \(Z_A(z)\) for the normalized sum with all changes confined to \(A\); a compatible family of connected components contributes \(\prod_S w(S)z^{D(S)}\), \(D(S)=\sum_{v\in S}D_v\).

For \(|z|\le2\), every \(Z_A\) is nonzero and its single-vertex insertion ratio differs from one by at most \(1/63\). Induct on the allowed set. Deleting \(v\), each extra term in the ratio is indexed by a connected \(S\subseteq A\) containing \(v\), with factor
\[
       w(S)z^{D(S)}\, Z_{A\setminus N[S]}(z)/Z_{A\setminus\{v\}}(z).
\]
Previously proved deletion ratios bound the last quotient by \(2^{3D(S)}\), since \(|N[S]|\le |S|+\sum_{i\in S}2D_i\le3D(S)\). For cost \(j\), at most \(2^{2j}\) such supports contain a given root. In deterministic breadth-first order, record one bit per neighbor of each discovered member to determine whether that neighbor belongs to the support. The full stream consumes at most \(2j\) bits. Padding to length \(2j\) is injective because the reader stops when its queue empties. Since \(w(S)\le2^{-12j}\), the total extra modulus is at most \(\sum_{j\ge1}2^{-6j}=1/63\), closing the induction.

The analytic logarithm starting at zero of the full normalized sum is therefore bounded in modulus by \(n\) on \(|z|\le2\), by summing the insertion logarithms. Cauchy's coefficient bound prices its tail after order \(L\) at \(z=1\) by \(n2^{-L}\). Take \(L=\lceil\log_2(16(n+1)/\varepsilon)\rceil\). Compute the coefficients using the contributions
\[
          \sum_{A\subseteq S} (-1)^{|S|-|A|}\log Z_A(z)
\]
for connected \(S\) of cost at most \(L\). Möbius inversion of the formal multivariate log selects exactly the monomials using every site of \(S\). A disconnected contribution vanishes by factorization, and any monomial using all of \(S\) has weighted degree at least \(D(S)\). For each \(A\subseteq S\) enumerate the at most \(2^L\) actual occurrence assignments; the fixed physical exterior supplies the literal factors. The rooted bound yields \(n 2^{O(L)}\) operations including subset enumeration. Coefficients of each normalized partition have denominator dividing \(W_0\); through order \(L\) the log denominators divide \(W_0^L\operatorname{lcm}(1,\dots,L)\). All integer arithmetic has polynomial bit cost. The code exponentiates the retained logarithm with outward rational bounds including the analytic tail, returns an interval of ratio at most \(1+\varepsilon\), and multiplies by the true \(W_0\). A complete compatible atom has its known integer weight divided by this interval; incompatible gate or guard words have zero mass. [Weighted enumeration and conditional atom scores](../experiments/completing_matching_lanes_from_gate_copies.py)

## Which marginal remains to be generated

For a fixed common guard \(h\), the old gate marginal is \(P(g\mid h)=Z(h,g)/\sum_{g'}Z(h,g')\). The counter above evaluates a requested term of this sum. Given any proposal \(q(g)\), complete it by the exact conditional. For the resulting full matching proposal \(Q\),
\[
              C(\pi_h,Q)=\sum_g P(g\mid h)^2/q(g).
\]
For any other completion the full second moment is at least this quantity by Cauchy–Schwarz on each fiber. A given relative score for \(q(g)\) also gives a relative score for every positive atom of the completed proposal using \(Z(h,g)\). In particular on the entirely inactive connected SAT reductions, supplying a uniform procedure for proposing the whole gate word with polynomial reverse moment would suffice for the original SAT decision. The missing input is acquisition of that marginal. The exact sampler and deterministic counter here apply even at the hard degrees for every specified word. [Original verifier and conditional reduction](the-occurrence-degree-scale-of-an-entirely-inactive-matching-guard.md#integrating-nonconstant-copies-and-verifying-the-output)

On the signed SAT compiler the conditioning can be reduced to its original variables. The exact conditional and the deterministic relative mass sum the clause AND gates and all filler gates using a product on constant lanes and a correction on the square of the clause graph. [Sampling after only the original SAT pins](full-inactive-matching-sampling-from-only-the-original-sat-pins.md)

## Native checks

At \(\beta=256\), 1,024 literal outer weights covered every combination of the four common guards, three gate bits and three free occurrences of a signed clause. All 128 clamped partitions passed a relative check at \(2^{-260}\). Nine complete draws were checked against the absolute microscopic atom, its conditional interval, and the zero score after changing a pin. All sixteen full projected reverse-moment identities were evaluated against a nonuniform gate proposal. A two-row signed print gave 64 conditional proposal ratios and three exact successive vacancy probabilities. A forced rare map changed the output as its neighbors varied, and another returned an actual nonconstant lane in a full matching of energy two.

Stars through degree 49 exposed up to 98 different old neighbors, all at the uniform cold bound. A fully active eight-row same-signing print with favorable gate values also passed. Eighty-two weighted connected supports and all coefficients through order six agreed with direct occurrence sums at \(\beta=256\). A measured \(\beta=16\) control exercised the analytic truncation on thirty names against the exact positive mass. At \(\beta=12\), the weaker vacancy estimator returned \(1.0015319\) times the exhaustive answer. The adverse three-row comparison enumerated all 512 native occurrence words. The earlier completely inactive and mostly inactive full samplers also replayed. [Checker and full reconstruction](../experiments/check_completing_matching_lanes_from_gate_copies.py)

Pinned Lean 4.19.0 checks the cold degree floor, the measured exponent margin, the neighbor-read bound and the cost accounting on the complex disk. The five declarations use only \(\mathtt{propext}\) and \(\mathtt{Quot.sound}\). The analytic deletion and conditional sampling arguments are given above. [Lean declarations](../lean/FixedMatchingGateCopies.lean)
