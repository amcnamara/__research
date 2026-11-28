# Physical XOR tables with all parents supplied

On the positive physical ring for a path of \(k\) edges with 24 repeated XOR outputs per edge, supply the \(k+1\) parent values \(h\). At **every original fixed choice of \(a,J,K\)**, any further pins on the outputs give a deterministic fully polynomial relative approximation scheme for their unnormalized mass. There is also an exact expected-polynomial-bit-time draw of the entire physical configuration conditional on those pins and \(h\). Both conclusions hold for every ordering of the individual private edges, including the layout with long runs of observed donor pins between separate repetitions. The running-time bounds are uniform in the actual pinned values. The distinct parent marginal needed by the shared-label construction is now executable from the printed path, with arbitrary prior parent pins and initially free outputs. [Physical parent stage](obtaining-the-physical-parents-on-the-printed-xor-path.md) [Source and physical law](product-weights-on-repeated-terminal-witnesses.md) · [Layout with known parents](partitioning-writes-in-a-physical-xor-block.md) · [Shared information construction](shared-information-for-partitioned-xor-writes.md)

## Opening individual bridges

There are \(N=q^2\) selectors with \(q=\lceil\sqrt{121k+1}\rceil\). Write \(M\) for the number of private pairs including the probe. Between pair \(j\) and its successor the spacer transfer is a known constant times \(\mathbf1\mathbf1^\top+\kappa P_{d_j}\), where \(\kappa=3/(1024^K-1)\) and \(P_{d_j}(v,u)=\mathbf1[v=u+d_j\bmod3]\). This includes the exceptional demand. Expand the product by the subset \(T\) of spacers using the permutation term. Constants removed in this expansion are known and can be restored in an unnormalized mass. [Literal transfer and compiler parameters](interior-selector-marginal.md)

At the closed boundaries each output \(x\) owns its pin and the four five-row gates on its two known parents and itself. This is a group of \(21a\) individual private pairs, five selectors and at most five free Boolean bits (the output and the four gate auxiliaries). The \(a\) reward repetitions sharing a reward bit are another group at each selector. Each individual repetition of a known parent's pin and each individual equality letter may form a one-pair group. The neutral probe is a one-pair group. This assignment is a way to sum the expanded coefficients in the actual printed order. A pinned parent equal to one still has a selector-dependent pin at every one of its repetitions.

At selector word \(\tau\), let \(Z_j(\tau)>0\) be the isolated sum of group \(j\), including all its private endpoint pairs. Let \(\mu_{j,\tau}\) be their joint law with the group's free bits. Enumerating at most 32 bit words and summing each of their individual pair tables evaluates \(Z_j\) or samples \(\mu_{j,\tau}\) in polynomial bit time. Any further pins on outputs, gates or rewards merely restrict this enumeration. For homogeneous chart \(b\in\{0,1\}\) use the reference \(E_b=\prod_j Z_j(b)\). Flip selector set \(S\) to obtain \(b^S\). The expanded weight relative to \(E_b\) is
\[
 \kappa^{|T|}\prod_j\frac{Z_j(b^S)}{Z_j(b)}
 \Pr_{\otimes_j\mu_{j,b^S}}\{v_e=u_{e+1}+d_e\bmod3\ \text{for all }e\in T\}.       \tag{1}
\]

The host has one vertex per selector and one per spacer, \(m=N+M\) in total. For each group make a clique of all its selectors and the spacers incident to its letters. Every factor or endpoint law changed by a support \(S\cup T\) belongs to a single connected component. Thus (1) factors over its connected components, evaluated separately at the homogeneous background. Denote the single-component weight by \(w_b(C)\), setting it to zero if its selector count exceeds \(N/2\). Disjoint nonadjacent components constitute a gas, with partition \(Z_b^{\rm gas}\) relative to \(E_b\).

Write \(\lambda=(1-1/2560)^a\le2^{-96}\). Holding each compatible assignment of the free Boolean bits fixed in the isolated products, flipping \(S\) from either homogeneous state costs \(J|\partial S|\) equality violations and recovers at most \(5|S|\) work violations. The isolated probe sum is independent of its control. Summing preserves this pointwise bound even at rare pins. The original selector expansion satisfies \(Jh_0-5\ge1\). Consequently the scalar ratio in (1) is at most \(\lambda^{|S|}\) for \(|S|\le N/2\). Set \(r_v=\lambda\) on selector vertices and \(r_v=\kappa\) on spacer vertices. For each allowed \(C\),
\[
               0\le w_b(C)\le \prod_{v\in C}r_v .                                  \tag{2}
\]
For exact deterministic evaluation fix the right color of each open spacer and its shift-determined next left color. Sum every remaining endpoint within its own pair, multiply within each group and sum the possible group bit words. Sum the \(3^{|T|}\) resulting products. These integers with known rational scales have polynomial bit length, and the running time is \(3^{|T|}\operatorname{poly}(L)\) for printed length \(L\). [Open-color contraction on whole packets](open-boundary-colors-on-dispersed-raw-blocks.md)

## Weighted incidence at the original strengths

The square selector multigraph has \(4q^2-4q\) nonloop edge occurrences. For the horizontal generators, among the two shifts \(2y,2y+1\bmod q\) there are exactly two zero residues counted over rows and both generators. Each such row contributes \(q\) loops. The vertical shifts give another \(2q\). These counts retain the multiplicities of the four forward generator lists. Each nonloop occurrence uses \(2aJ\) equality letters. Hence \(D_0\ge M/N\ge7aJ\) already for \(q\ge8\), which includes the whole path family. Since the compiler requires \((1+\kappa)^{D_0}\le1.01\), Bernoulli's inequality gives
\[
                            aJ\kappa\le 1/700 .                                      \tag{3}
\]

A spacer meets at most two groups. Together these touch at most \(84a\) spacers (including the given one) and ten selectors. A selector's output group touches at most \(42a\) spacers, its reward \(2a\), its at most eight incident equality edges \(32Ja\), and the probe two more. A known-parent pin also satisfies the \(42a\) bound even if all its repetitions are separated. There are at most thirteen selectors in its closed neighborhood, counting itself, four other work sites and eight selector neighbors. Thus for every induced host
\[
 \zeta=\max_v\sum_{u\in N[v]}r_u
 \le\max\{84a\kappa+10\lambda,\,[(32J+44)a+2]\kappa+13\lambda\}<1/8 .               \tag{4}
\]
Here \(J\ge1,\ a>96\) and (3) suffice. The ordinary maximum degree \(D=O(aJ)\) is a fixed compiler constant. In particular (4) applies to the original \(J=15\) example where the scalar pinned-strip test fails, and it allows every donor-run length. [Earlier parameter test](evaluating-chunks-on-the-xor-path.md)

Fix a deterministic ordered spanning tree for a rooted connected set. A plane rooted tree with \(s\) sites has \({\rm Cat}_{s-1}\) possible shapes. Summing over the locations of the children, allowing repeats for an upper bound, contributes at most \(\zeta^{s-1}\). In particular the sum of the products in (2) over all rooted size-\(s\) sets containing \(v\) is at most
\[
 r_v{\rm Cat}_{s-1}\zeta^{s-1}\le r_v(4\zeta)^{s-1}/s.                            \tag{5}
\]

## Deterministic relative evaluation

For an induced host \(G\), use the same chart activities and the same absolute selector cap. Let \(g(G,v)=Z_G/Z_{G-v}\). Conditioning on which component contains \(v\) gives
\[
 g(G,v)=1+\sum_{C\ni v} w_b(C)\!
       \prod_{u\in N_G[C]\setminus\{v\}}g(G_u,u)^{-1}.
\]
Here \(G_u\) is \(G\) with \(v\) and the preceding sites in the product deleted, so the product telescopes. At budget \(\ell=0\) return one. Otherwise keep connected \(C\) of size \(s\le\ell\), use budget \(\ell-s\) for every child ratio, and round the whole nonnegative sum above one down to a multiple of \(\min_v r_v\,2^{-\ell}\).

With \(\gamma=7/8\) the resulting \(\widehat g\) satisfies
\[
                   |\widehat g_\ell(G,v)-g(G,v)|\le16r_v\gamma^\ell .               \tag{6}
\]
Indeed \(g-1\le2r_v\) by (5). The omitted tail costs at most \(2r_v2^{-\ell}\) and rounding at most \(r_v2^{-\ell}\). Inverse factors with arguments at least one have product error bounded by the sum of the argument errors. The closed neighborhood of a size-\(s\) set has total site weight at most \(s\zeta\). After division by the right side of (6), the propagated error is at most
\[
                 \frac{\zeta/\gamma}{(1-4\zeta/\gamma)^2}\le7/9 .
\]
Adding \(3/16\) proves the induction. Enumerating actual rooted sets by frontier growth gives at most \((4D)^{s-1}\) sets at size \(s\), each with at most \((D+1)s\) ratio calls. At work scale \(t^\ell\), \(t=16(D+1)^2\), the child coefficient \((D+1)t^{-1}(1-4D/t)^{-2}<1/2\). There is also room for the \(3^s\) exact activity work. At a budget \(O(\log(L/\epsilon))\), the number of summands is polynomial in \(L,1/\epsilon\). Each summand uses one exact physical weight and \(O(D\ell)\) previously rounded rationals. The bit length of their accumulated sum is bounded by the sum of the summand bit lengths before the final rounding. Thus for fixed strengths the bit cost is polynomial in \(L,1/\epsilon\), including exact arithmetic.

Multiply the bounds from (6), truncating the lower endpoint at one, along successive vertex deletions. This brackets \(Z_b^{\rm gas}\) to any requested relative accuracy with \(\ell=O(\log(m/\epsilon))\). For example the upper-to-lower ratio is at most \(\exp(32m\max_v r_v\,\gamma^\ell)\). Assign each selector word to its majority chart, with a fixed rule at ties. Every expanded support in its assigned chart is allowed. In either chart, the total gas weight discarded by this majority rule, relative to the empty term, is at most
\[
          2^N\lambda^{N/2}(1+\kappa)^M\le (2\sqrt\lambda\,1.01)^N<2^{-N}.           \tag{7}
\]
For this sum multiply (2) on disjoint allowed components even when their *total* selector count exceeds \(N/2\). Combining the two prefactors and the chart enclosures now gives relative error \(\epsilon\) if \(\epsilon\ge4\,2^{-N}\), using chart errors at most \(\epsilon/8\) for \(0<\epsilon\le1\). At finer precision enumerate \(2^{O(N)}\) compatible Boolean words and contract the original three-state ring at each word. This is polynomial in \(1/\epsilon\) in this case.

## Exact draws within one chart

The following construction also handles induced hosts, which will supply vacancy coins. Use the reversible birth/deletion gas map: choose a uniform root \(v\); with probability \(1/2\) erase its component if present, and otherwise propose each rooted connected \(C\ni v\) with probability \(w_b(C)\). On the birth branch add the proposal when it is compatible. The forward and reverse rates are \(|C|w_b(C)/(2|G|)\) and \(|C|/(2|G|)\). [Gas maps, bounding lists and coupling from the past](perfect-passive-sampling-on-the-signed-expander.md#an-exact-draw-without-a-partition-estimate)

Here is a polynomial expected-cost birth proposal despite the high ordinary degree. First attempt with probability \(2r_v\). Choose \(s\ge1\) with probability \(2^{-s}\), with \(s>|G|\) giving a null outcome. Read \(2(s-1)\) fair parentheses and require a Dyck word. At each forward step from \(x\), choose a neighbor \(y\in G\) with probability \(8r_y\) and use the remaining probability for a null outcome. Reject repeated vertices and any tree other than the designated ordered spanning tree of the resulting set rooted at \(v\). Thus each actual rooted \(C\) of size \(s\) is proposed with probability
\[
          2r_v\,2^{-s}4^{-(s-1)}8^{s-1}\prod_{y\in C-\{v\}}r_y
                   =\prod_{y\in C}r_y .
\]
Reject a disallowed selector count. Thin the rest with the rational coin \(\prod_j[Z_j(b^S)/Z_j(b)]/\lambda^{|S|}\le1\). Then generate the independent isolated groups at \(b^S\) and test their opened endpoint equalities. Equation (1) gives precisely \(w_b(C)\) for the final birth proposal. This method tests a large proposed component in polynomial bit time in expectation, including its rational coins.

For completeness, start the bounding map with all sites marked as possible initial sites, a list of possible later components and a sublist of certain components. Delete a selected site from the initial marks and erase every listed component containing it. A birth conflicting with a certain component makes no change. Otherwise add it to the possible list and mark it certain if it conflicts with neither the initial marks nor any previous possible component. These bounds enclose the image of every starting configuration under the common maps. Charge one unit per initial mark and \(|C|\) per uncertain listed component. With \(V\) units the expected deletion is at least \(V/(2|G|)\). A new uncertain component touches a closed neighbor \(x\) of some charged vertex. In the expected added weight, each such \(C\ni x\) contributes at most \(|C|^2 w_b(C)/(2|G|)\), accounting for its root choices and its size. From (5) the birth coefficient per unit, in the same normalization, is at most
\[
                        \beta=\zeta/(1-4\zeta)^2\le1/2 .
\]
After \(t\) maps the probability of remaining uncertainty is at most \(|G|\exp[-t/(4|G|)]\). Prepend independent maps in doubling windows, retaining the previous maps, and replay their bounding lists until all starts agree. The standard stationary-start comparison gives the exact finite gas law. The tail bounds every fixed moment of the final window by a polynomial in \(m\). Fresh map costs have a uniform polynomial conditional expectation, and replay uses only the stored decisions and polynomial list operations. This gives expected polynomial bit time.

## Choosing the chart exactly at inverse-polynomial precision

Successively delete the \(m\) vertices of the host in a fixed order. In chart \(b\) the probability \(p_{bi}\) that site \(i\) is vacant in its remaining induced gas is \(1/g(G_i,i)\). Independent runs of the preceding sampler give independent exact \(p_{bi}\)-coins. In particular \(p_{bi}\ge1/(1+2r_i)\ge4/5\) and \(\prod_i p_{bi}=1/Z_b^{\rm gas}\). Compute a rational upper bound \(p^+_{bi}\) from (6) satisfying \(p_{bi}\le p^+_{bi}\le(1+1/(16m))p_{bi}\), and put \(u_{bi}=(1+1/(8m))p^+_{bi}\). Then
\[
 [(1+1/(8m))(1+1/(16m))]^{-1}\le p_{bi}/u_{bi}
       \le(1+1/(8m))^{-1}\le1-1/(9m).
\]

An elementary linear Bernoulli factory implements this scaling. For \(c=1/u\le1\), AND the input with an independent \(c\)-coin. Otherwise suppose \(1<c\le5/4\), the input has unknown success probability \(p\), and \(cp\le1-\eta\), where here \(\eta=1/(9m)\). Start a walk at \(i=1\) with upper boundary \(B=\lceil64/\eta\rceil\). Write \(z=cp\). Take down and up steps with probabilities \(z/(1+z)\) and \(1/(1+z)\): in a round, choose the down candidate with probability \(c/(1+c)\), keeping it on a successful \(p\)-coin and repeating the round otherwise; the up candidate always succeeds. Stop true at zero. On reaching \(B\), continue with probability \((1+\eta/2)^{-B}\), stopping false otherwise. On continuation keep \(i=B\), multiply \(c\) by \(1+\eta/2\), halve \(\eta\), double \(B\), and resume. This is a bounded-walk variant of the linear factory; the faster general construction is due to Huber. [Huber, published in *Combinatorics, Probability and Computing*](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/nearly-optimal-bernoulli-factories-for-linear-functions/0F64C4F2A654F3E899794ABE0A06A270)

The value \(z^i\) is harmonic in the interior, and the continuation probability times the new value at the boundary is exactly the old value. The updated \(z\) remains at most \(1-\eta/2\). At stage \(j\), starting with \(j=0\), the expected time to a boundary is at most \(2(2^j B)/(\eta/2^j)\) from the initial parameters: the up drift is at least \((\eta/2^j)/2\) and the stopped position is bounded by \(2^j B\). The conditional continuation probability at its top is at most \(\exp(-B\eta/4)\le e^{-16}\). Thus termination is almost sure, the returned probability is \(cp\), and the number of input flips has expectation \(O(\eta^{-2})\). Indeed \(c_j\le c e^\eta\) uniformly, the rounds per walk step have bounded mean, and \(\sum_j4^je^{-16j}<\infty\). The top coin can use at most \(2^jB\) rational trials, each of probability \(1/(1+\eta/(2^{j+1}))\). The scale at stage \(j\) has bit length \(O(\operatorname{bits}(c)+(j+1)^2+(j+1)\operatorname{bits}(\eta))\). This also proves expected polynomial bit cost with independent polynomial-mean-time inputs. Only the coarse deterministic precision above is required.

Write \(U_b=\prod_i u_{bi}\). The independent AND of the \(m\) scaled coins has probability
\[
              A_b=\frac{1}{Z_b^{\rm gas}U_b}\ge e^{-3/16}.
\]
It takes at most \(O(m^3)\) expected exact gas draws. Propose chart \(b\) with rational weight \(E_b/U_b\) and accept using the coin for \(A_{1-b}\), repeating on failure. Its unnormalized accepted weight is
\[
             \frac{E_b}{U_b}A_{1-b}
                 =\frac{E_b Z_b^{\rm gas}}{U_0U_1 Z_0^{\rm gas}Z_1^{\rm gas}}.
\]
The chart distribution is exact. Sample its gas independently and apply the majority rule in (7), restarting **chart choice and gas** upon rejection. Expected attempts are bounded by a constant. Neither chart's possibly exponentially small physical probability affects these cost bounds.

Finally decode the selected support. Inside each occupied component \(C\), sample all its touched groups at their flipped selector values conditional on satisfaction of its open bridge tests. Use rejection from their independent isolated law, with success probability \(p_C\) from (1). Different components have disjoint touched groups. Before the majority filter, the probability that this component occurs is at most \(w_b(C)\le p_C\prod_{v\in C}r_v\), by removing it from the gas. The expected aggregate number of group-sampling trials is bounded by \(\sum_C\prod_{v\in C}r_v\le2\sum_vr_v\) using (5). Conditioning on majority acceptance costs at most a constant in this expectation. Draw untouched groups directly and fill each spacer from the original three-state chain given its endpoints. The marks were introduced after summing spacer interiors, so this last conditional is exactly the physical one. This completes an expected-polynomial full draw.

## Cost of writing the outputs

For a whole block, or a selected write followed by its other 23 outputs, normalized pinned counts give the conditional table. One may normalize at most \(2^{24}\) child masses at once or use single-bit writes. If every child has relative weight error at most \(\delta\), either direction of the local likelihood ratio is bounded by \((1+\delta)/(1-\delta)\). Over at most \(24k\) writes, \(\delta=\epsilon/(192k)\) therefore gives a pointwise factor at most \(e^\epsilon\) for \(0<\epsilon\le1\), for any predictable order. This bound includes the least likely child. An exact bit or block kernel is also available by projecting a fresh draw given the current pins, and the full completion is available given all output pins. Thus the shared-label policy can reveal its singleton and draw the remainder with their exact conditional kernels, including the \(M_{\rm target}=1\) moment endpoint of its exact branch. A numerical relative score and an exact randomized draw are separate guarantees. [Moment and information accounting](shared-information-for-partitioned-xor-writes.md)

For the rare-branch policy a fixed singleton already gives the entropy upper bound \(h_2(1/M_{\rm target})+k/M_{\rm target}\) with exact conditional draws. If using approximate write kernels and exact completion, choose \(s=e^\epsilon/M_{\rm target}\) for \(M_{\rm target}\ge e^\epsilon\) to retain \(D\le M_{\rm target}\). Any positive slack at \(M_{\rm target}>1\) permits such a precision. Computing an exact entropy-minimizing singleton is unnecessary for the stated rate.

The reference implementation accepts the actual selector allocation and a permutation of the individual private edges, together with the probe site, exceptional spacer and position of its shift. `path_ring(..., output_pins=pins).count_interval(epsilon)` scores a pin event. `conditional_probability_interval(make_ring, pins, extra, epsilon)` scores a specified child word given a factory that builds the same layout under the supplied pins. `prepare_sampler()` returns a reusable exact conditional draw. The polynomial degrees depend on the fixed compiler constants. [Implementation](../experiments/known_parent_xor_gas.py)

Run `python3 -B experiments/physical_xor_tables_with_known_parents.py`. The checker compares 120 dispersed XOR coefficients at 1,176 color words and 240 pinned masses with literal transfers. It expands ordinary and shifted spacers on 24 full rings. It also checks 52,534 host neighborhoods, 1,920 truncated ratios, 2,068 rooted proposal probabilities, the exact two-chart race on highly imbalanced prefactors, and both continuations of the factory at its upper boundary. Small microscopic draws exercise the decoding procedure. [Exact controls](../experiments/physical_xor_tables_with_known_parents.py)
