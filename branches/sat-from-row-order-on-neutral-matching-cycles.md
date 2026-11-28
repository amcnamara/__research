# SAT from physical row order on neutral matching cycles

There are fixed original-admissible compiler strengths, a constant \(c>0\), and a polynomial-time reduction from SAT to an ordinary conditional bit on the unsigned 24-copy path. **The only evidence needed is two perfect matchings requiring opposite parities.** Their union is a disjoint collection of even cycles. Every choice of cycle orientations is feasible, every word has weight \(K/2\), and both values of the first bit have exactly the same number of words. Nevertheless, on YES the physical first bit is one and on NO it is zero with correct odds at least \(\exp(cK)\).

One realization fixes both matchings, all named native rows, the demanded spacer and the body strengths at a given number of clause slots. Only the **permutation of the existing private rows** encodes the input. A second realization fixes the entire physical row order and the first matching, encoding the input only in the wiring of the second matching. Both single-round full physical laws have exact expected-polynomial samplers by the disjoint-pair result. The true decision uses their intersection. The exponent here can be very small. The deterministic two-round reference transfer at the larger \(2^{K/600}\) odds margin still applies.

Either version can use opposition in the first round and positive OR in the last. The first round fixes total weight \(K/2\), so each last-round OR has exactly one true endpoint. In the row-order version a redundant middle matching gives a **connected simple cubic** graph with \(u=\Theta(\sqrt K)\) unrestricted pairs and all remaining middle tests positive OR. This supplies SAT-dependent exponential physical odds below the previously proved sparse-pair ceiling. [Signed physical interaction](signed-pair-interactions-from-physical-row-order.md) · [Large-margin two-round transfer](two-rounds-of-observations-on-the-physical-xor-path.md#binary-tables-in-both-rounds) · [Sparse-pair upper bound](sparse-unrestricted-pairs-in-three-matchings.md) · [Single-round physical preparations](the-first-path-bit-from-three-binary-matchings.md#two-executable-full-physical-distributions)

## Turning the two promises into opposite signed cut optima

Use the established bounded-occurrence, perfect-completeness gap reduction to ternary clauses. Write \(m\) for the number of clauses. YES has a satisfying word and NO has loss at least \(\gamma m\) on every word, for fixed \(\gamma>0\) and fixed occurrence cap \(D\). Remove unused names, pad shorter clauses by repeated literals, and include their repetitions in \(D\). Choose a fixed rational \(0<\alpha\le\min(1/8,\gamma)\). A constant number of disjoint copies makes \(r=\alpha m\) integral without increasing degree. Pad the logical register to \(3m\) old bits by adding unused coordinates. [Dinur, *The PCP theorem by gap amplification*, JACM 2007](https://doi.org/10.1145/1236457.1236459) · [Bounded-occurrence Boolean conversion](pinned-gibbs-clauses.md#pg-pin-a-fixed-boundary-exposes-soft-sat)

Introduce a switch \(Y\), an anchor \(F\), and three private bits per old clause. All signs in this paragraph are relative to \(F\), so the logical switch is \(Y\oplus F\) and old bit \(i\) is \(x_i\oplus F\). First work at \(F=0\). Replace each old clause \((a,b,c)\) by the two clauses
\[
                     (\neg Y,a,d_j),\qquad(\neg d_j,b,c).
\]
The minimum number of false new clauses over \(d_j\) is zero with switch off and is exactly the old clause's failure bit with switch on. For each of the two ternary clauses \((i,j,k)\), using a fresh \(t\), make the two NAE triangles \((i,j,t)\) and \((\neg t,k,F)\). At \(F=0\), minimizing their number of violations over \(t\) gives the failure bit of \(i\lor j\lor k\). This follows by choosing \(t\) opposite \(i=j\) when the first two literals agree. When they differ the first triangle always passes and \(t\) can pass the second.

Give each triangle one signed cut edge for each of its three pairs of literals, rewarded when those literal values differ. Its score is two if NAE holds and zero otherwise. Keep multiplicities, including repeated old variables. Add \(r\) signed cut edges rewarding \(Y\ne F\). Flipping all absolute bits preserves every signed cut comparison, including ones using negative literals. For a specified relative old word \(x\), relative switch \(y=Y\oplus F\) and either absolute \(F\), the exact maximum over the three private bits per clause is
\[
                        S_{\max}(x,y)=8m-2yV(x)+r y .
\]
Here \(V(x)\) is old loss. There are \(12m+r\) pair terms and \(p=6m+2\) cycle bits including the unused old sites. On YES the correct relative switch \(y=1\) beats the off optimum by \(r\). On NO the off optimum beats every on word by at least \(2\gamma m-r\ge r\). There is a feasible word at either switch on every input. At fixed \(F=0\) on YES, any on word with old loss at least \(\alpha m/2\) also loses at least \(r\) pair rewards against a correct optimum.

## A matching graph fixed by size

Take \(R\) identical copies of every pair term and \(Rm\) unary rewards for \(F=0\). Allocate a cycle of length \(2s_v\) to each logical variable, with sizes as follows.

| Variable | Number of variables | Opposed pairs \(s_v\) on each cycle |
| --- | ---: | ---: |
| Switch \(Y\) | \(1\) | \((2m+r)R+3\) |
| Anchor \(F\) | \(1\) | \((5m+r)R+3\) |
| Old register | \(3m\) | \(2DR+3\) |
| Private guard and two triangle bits | \(3m\) | \(4R+3\) |

Around each cycle the first matching pairs consecutive sites \(2i,2i+1\) and the last pairs \(2i+1,2i+2\) modulo its length. Place the positive port of \(Y\) first on the physical path. These two matchings force each even port to equal the cycle bit and each odd port its complement. Every orientation vector has exactly one extension. Their sizes give
\[
              K=[(38+12D)m+4r]R+36m+12\le C Rm,\qquad C=100+12D .
\]
Each literal incidence in a triangle needs two slots per replica. The cap \(D\) supplies enough old slots. The private bits occur in two triangles apiece. \(F\) occurs in one triangle for each guarded clause, in all \(r\) calibrations, and in the unary terms. Every variable keeps its slot zero unused by these terms. Extra slots have a unique orientation at a fixed cycle bit. In particular padding contributes exactly the \(2^p\) orientation count already charged.

For an optional middle layer, use internal slots \((2i,2i+3)\) modulo the cycle length for \(i>0\), with positive OR. Each is a tautology on the two cycle values. Complete the middle matching by taking port 3 of each cycle to port 0 of the next cycle in a ring, with an unrestricted table. There are \(u=p\) such edges. All three layers are perfect and pairwise edge-disjoint, since every cycle has at least six sites. This middle layer connects all cycles and leaves exactly the same feasible words. At every first-bit value the homogeneous count is exactly \(2^{p-1}\) in all versions.

Assign each endpoint of each signed cut term its own pair of complementary sites. The only formula-dependent operation in the first version is the choice of which two native control inventories to cross in the private row order. Couple the two selected rails and then their two mates as in the signed interaction theorem. Group the unary controls on the \(F=0\) rails. The underlying path, names, multiset of rows, strengths and the final probe location depend only on \(m\). All source variables and individual outputs in the physical path are free. Every feasible syndrome has positive actual mass.

## The error and the physical switch

Use any sufficiently large original-admissible fixed work repetition \(a\ge504\). The physical interaction theorem gives the log weight in each canonical phase \(b\) of a complete cycle word \(x\) in the form
\[
     A_b+d\theta R\{\gamma_b^2 S(x)+\gamma_b m{\bf1}[F=0]\}+E_b(x),
       \qquad \gamma_b>1/2,\quad
       \operatorname{osc} E_b\le K e+4\,2^{-N}.
\]
Here \(d=2/21325\), \(k_s\) is the spacer length, \(\theta=3/(1024^{k_s+1}-1)\), and \(e/\theta\) can be made arbitrarily small by increasing the fixed \(J=k_s\) in multiples of five. Choose these constants first so that \(C e\le d\theta\alpha/32\). This pays for all layout and padding errors even for very large \(R\).

On either promise fix an optimal relative word with the correct switch and \(F=0\). A word with \(F=0\) and incorrect absolute switch loses at least \(\gamma_b^2 r\) inside braces. A word with \(F=1\) cannot exceed the same maximum pair score in its relative variables and loses \(\gamma_b m\) in the unary field. Thus every incorrect absolute bit loses at least \(gRm\) before the error, for \(g=d\theta\alpha/4\). On YES the same estimate holds for the union of \(F=1\), \(Y=0\), and old loss at least \(\alpha m/2\) with \(F=0,Y=1\).

For example use the all-size replication
\[
             R=m\left\lceil128/(d\theta\alpha)\right\rceil .
\]
Then \(gRm\ge32m^2\), \(K e\le gRm/8\), \(4\,2^{-N}\le1\), and \(p\log2\le8m\). Summing the at most \(2^p\) competing words against the one fixed correct word gives correct-to-incorrect odds at least \(\exp(gRm/2)\ge\exp(gK/(2C))\). This comparison holds within **each** canonical chart. Its positive mixture over unknown chart populations obeys the same inequality. Taking \(R=m\) alone gives the bound for all sufficiently large \(m\) at those fixed strengths. The all-size choice has polynomial printed length and \(u=\Theta(\sqrt K)\). Taking \(R\) proportional to a larger fixed power of \(m\) further reduces the density while retaining a polynomial reduction and the same positive odds rate per site.

## Keeping the entire physical order fixed

Reserve sites 0 and 1 for the first switch pair. In a new site numbering, use four consecutive positions for each pair-term replica. Send the two rails of its first endpoint to the first two positions and the signed rails of the second endpoint to the next two, in the order that makes the two required crosses always use positions \(0,2\) and \(1,3\) relative to that block. Place the unary pairs next with their marked ends first. Fill the remaining positions by complete unused opposed pairs. This is a bijection fixing the reported bit and mapping the first matching to the same consecutive opposition pairs. The crossed-control order on the newly numbered **fixed physical path** depends only on \(m\). Its parents can have different incidences to these observation cycles. The absolute loss means and error bound were uniform in every such placement, so the same proof applies. The only input now needed is the last matching permuted by this bijection. All its tables can require opposition, or all can be positive OR. The optional redundant middle can be omitted.

## Estimation, generation and a proposal that ignores order

An additive-\(1/4\) quantum polynomial-time estimate of this joint first-bit probability on the promised inputs would put SAT in BQP. A polynomial-reverse-moment generator on every YES would also suffice. The physical target has probability at least \(1-\exp(-gRm/2)\) of \(Y=1,F=0\) and \(V(x)<\alpha m/2\). A proposal of relative second moment \(C_2\) assigns this event probability at least its target probability squared divided by \(C_2\). The original clause verifier always rejects this threshold on NO. With the external premise \(P=\mathrm{BQP}\), either additional general algorithm would imply \(P=\mathrm{NP}\). This result supplies the reduction and both single-round preparations. A uniform algorithm for the joint probability remains open.

One can prove a superpolynomial lower bound for samplers whose reported old-word distribution ignores private row order. For each \(h\in\{0,1\}^m\), take the satisfiable source consisting of one threefold repeated literal per variable, true precisely at \(x_i=h_i\). It has \(D=3\) and \(V(x)=d_H(x,h)\). The first version keeps all matching tables, all scopes, and the complete physical row multiset fixed across signings. The physical target places at least \(1-\exp(-gRm/2)\) mass within distance \(\alpha m/2\) of \(h\) on the first rail of the old cycles. A single order-independent law on those \(m\) readings has average probability in this ball at most \(2^{-m[1-H_2(\alpha/2)]}\) for uniform \(h\). This follows by counting the possible centers of a ball containing each reported word. Even allowing order-dependent choice from \(2^s\) readout laws multiplies this upper bound by at most \(2^s\), by summing their probabilities. For some ordering the full reverse moment is at least
\[
   (1-e^{-gRm/2})^2\,2^{m[1-H_2(\alpha/2)]-s}.
\]
The microscopic completion may use the full order. The lower bound follows by marginalizing to the old readout. In particular a polynomial menu pays \(\exp(\Omega(\sqrt K))\) on some connected cubic instance at \(R=\Theta(m)\).

## Original row queries and finite checks

The printer returns matching scopes or any chosen original physical row by index. It can group \(R\) repeated interactions symbolically. The explicit all-size replication therefore permits concrete row queries even when the printed count has thousands of bits. Each of the four Margulis generators has a random-access index with loops omitted, so these queries recover actual signed selector implications as well as native work clauses and the probe. [Printer and both encodings](../experiments/sat_bit_from_ordered_neutral_cycles.py) · [Row formulas](../experiments/crossed_control_rows_on_the_xor_path.py)

For an eight-clause satisfiable source and the eight opposite forbidden corners on the identical old scopes, the residual signed cut maxima at \(F=0\), in switch order \(0,1\), are \((64,65)\) and \((64,63)\). On their 8,908-site realizations at \(R=8\), each first-bit value has exactly \(562,949,953,421,312\) feasible words. Both promises have the same three matchings in the order-only construction, and the same physical permutation in the fixed-body construction. The small replication verifies the scores and counts. At the proved all-size scale, the numerical example has a 1,935-bit replication, a 1,980-bit private-row count and certified log odds at least 1,024 on both promises. The checker queries both very large originals, compares 4,010 indexed outputs to the explicit permutation at smaller size, verifies 4,096 signed-rail scores and enumerates 2,048 private helper settings. The direct free-parent transfer for the microscopic interaction is in the companion proof. [Reduction checks](../experiments/check_sat_bit_from_ordered_neutral_cycles.py) · [Direct physical transfer](signed-pair-interactions-from-physical-row-order.md#row-permutation-and-microscopic-checks)

    python3 -Bu experiments/check_crossed_control_rows.py
    python3 -Bu experiments/check_sat_bit_from_ordered_neutral_cycles.py
