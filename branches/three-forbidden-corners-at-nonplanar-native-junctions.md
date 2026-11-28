# Three forbidden corners at nonplanar native junctions

Three signed source clauses on one triple can put its actual cold marginal a fixed distance outside every normalized ternary winding table. On a connected cubic source with linearly many such triples this gives exponential **full native reverse importance moment**, including for polynomial mixtures and arbitrary conditional sampling of private bits. Both original source promises occur. The result applies to one windable factor on each original scope, and to arbitrary hidden winding circuits reporting the named source bits as dangling terminals. The circuit can use the complete signed input. [Actual \(H\) tables and positive winding sampler](winding-sampling-for-signed-five-row-source-triples.md)

## A signed inequality on the normalized three-bit law

Forbid the corners \(001,010,100\). At \(t=2^{-256}\) the unnormalized weight of a particular source word of Hamming weight \(0,1,2,3\), respectively, is
\[
                     H_1^3,\quad H_0H_2^2,\quad H_1^2 H_3,\quad H_2^3.
\]
Normalize these eight weights to \(p\). For any probability vector \(z\) on the eight corners put
\[
           G(z)=z_{000}z_{111}-\sum_{|x|=1}z_x z_{\bar x}.
\]
Every windable ternary probability vector \(q\) satisfies \(G(q)\le0\). Exact rational substitution gives \(\lfloor10^7G(p)\rfloor=136324\) in the bare printer and 111194 in the decorated printer. In both cases \(G(p)>1/90\). The oscillation of the gradient of \(G\) at a probability vector is at most one. Its maximum and the negative of its minimum are probabilities of two distinct atoms. Integrating the gradient against a zero-sum difference along the probability simplex gives
\[
                     |G(p)-G(q)|\le \|p-q\|_{\rm TV}.
\]
The project lead independently verified this Lipschitz bound and the two rational floors. Thus each winding \(q\) has affinity \(\sum_x\sqrt{p_xq_x}\le\sqrt{1-1/8100}\), by Cauchy–Schwarz on \((\sqrt p-\sqrt q)(\sqrt p+\sqrt q)\). [Ternary criterion, McQuillan, Theorem 6](https://arxiv.org/pdf/1301.2880)

## Connected sources of equal size on opposite promises

Take the cubic Möbius ladder on \(v=2j\ge10\) vertices with cycle and antipodal matching edges, one source bit per edge. Select \(k=\lfloor v/10\rfloor\) vertices at pairwise graph distance at least three. Each greedy choice discards at most ten vertices within distance two. Mark their \(k\) disjoint triples with the three forbidden corners above.

Every unmarked vertex gets four clauses forbidding all corners with the wrong value on one designated incident edge. If its matching partner is unmarked, designate their matching edge. If its matching partner is marked, designate a cycle edge. In the latter case both cycle neighbors are unmarked, since two distinct marked vertices cannot share a neighbor. No designated edge touches a marked vertex. On YES every designated value is zero. On NO choose opposite values at the two ends of each intact matching pair and zero at the vertices with marked partners. The exact minima are zero and \(v/2-k\). Each opposed intact pair forces one source failure and all-zero source bits attain the bound. Both sources have \(s=4v-k\) distinct clauses and \(v/2-k>3s/32\). The printed native clause graph is connected through the anchor, and the cubic scope graph and its source primal graph are nonplanar. [Nonplanarity and the printed loss identity](winding-sampling-for-signed-five-row-source-triples.md)

The four clauses at an unmarked vertex contribute a positive unary on the designated edge. Its values at the preferred and unpreferred bit are \(H_1H_2^2H_3\) and \(H_0H_1^2H_2\). Consequently the true source law samples the marked triples independently from \(p\), and every remaining bit independently from the product of its incident unary fields. This gives a polynomial exact count and sampler on these particular inputs. The conditional path and pad draw gives the exact full word. [Generator and exact comparator](../experiments/three_forbidden_corners_at_native_junctions.py)

Consider either of the following proposal classes on the named source variables.

- Use one arbitrary nonnegative windable ternary factor on each original scope. Edge unaries, their redistribution across factors and a separate windable circuit implementing a local table are allowed.
- Expose every reported source bit as a distinct dangling terminal of a circuit of windable factors. Its internal size and wiring are arbitrary. Pinning named terminals, or summing other terminals by adjoining weight-one unaries, preserves windability of the remaining terminal function. [McQuillan, Lemma 16](https://arxiv.org/pdf/1301.2880)

Write \(U\) for all bits outside the marked triples. On every positive proposal prefix that fixes \(U\) and some preceding triples, the next triple marginal is windable. For the original-scope class every outside factor touches at most one marked vertex and contributes at most a unary there. The other marked triples therefore sum independently. For the terminal class this follows by closure under pins and sums, even if the conditionally generated triples are correlated. In both cases coordinate flips preserve the class. The named values can subsequently be lifted by arbitrary conditional helper laws.

Write \(\mathcal A(P,Q)=\sum\sqrt{PQ}\). At fixed exterior, successive summation over the conditional triple laws gives \(\mathcal A\le (1-1/8100)^{k/2}\). Summing over the exteriors costs at most one. For an \(M\)-component mixture with weights \(\alpha_i\), subadditivity of the square root gives \(\mathcal A(P,Q)\le(1-1/8100)^{k/2}\sum_i\sqrt{\alpha_i}\). Hölder's inequality gives \(1\le(\sum P^2/Q)^{1/3}\mathcal A(P,Q)^{2/3}\). Projection from complete words onto source bits only decreases the reverse moment. Consequently
\[
                 C_{\rm full}\ \ge\
           \frac{(1-1/8100)^{-k}}{(\sum_i\sqrt{\alpha_i})^2}
           \ \ge\ \frac{(1-1/8100)^{-k}}{M}.                      \tag{1}
\]
Missing a positive target atom gives infinite cost.

The terminal convention matters. Put the first two forbidden-corner clauses in one ternary table and the last clause in another. Both are windable. Joining them by **three parallel internal edges** makes the law on those three internal edges exactly \(p\), as the checker verifies. The terminal theorem concerns outputs exposed at the specified terminals. The original-scope theorem separately controls internally sampled variables when the proposal respects the named cubic layout.

## Informed edits

Suppose the sampler can read its entire candidate and change at most \(h\) of its \(n=3v/2\) named source bits before arbitrary completion. The resulting source probability at \(x\) is at most \(\sum_{|S|\le h}Q(x\oplus{\bf1}_S)\). Each fixed flip of \(Q\) remains a mixture of the charts above. Hence (1) holds after an additional division by \((\sum_{i\le h}\binom ni)^2\). For \(h\le v/2^{22}\), the natural-log loss in the exponent is at most \(34v/2^{22}\), since \(2h\log(en/h)\) increases up to this cap and \(\log(3e\,2^{21})<17\). Using \(k\ge v/10-1\) gives
\[
                           C_{\rm full}\ge e^{v/250000-1/8100}/M .
\]
The edits may depend on the signed source, the chosen component and the candidate. No restriction is placed on the subsequent native lift.

## Every scope can retain a three-bit interaction

Use the same layout with \(v\ge32\) and now mark \(k=\lfloor v/32\rfloor\) vertices. At **every** unmarked vertex append one source clause forbidding \(111\) to its four unary-generating clauses. This multiplies its table by \(H_{3-|x|}\), whose cubic log coefficient is nonzero. At vertices where this corner was already forbidden there is a second source copy, with a separately printed private path. Both sources have \(s=5v-2k\) clauses. All zero bits still attain minima zero and \(v/2-k\). The latter is greater than \(3s/32\) because \(v>26k\).

Conditional on \(U\), the marked triples are still independent. The unary factors generated by four clauses avoid all marked edges, and each single-clause neighbor now contributes an exterior-dependent unary \(u_i\) on its one marked bit. The tilted local probability is \(p_u(x)=p(x)\prod_i u_i(x_i)/z\). Complementation gives \(G(p_u)=G(p)\prod_i u_i(0)u_i(1)/z^2\). Rescaling each unary to maximum one shows \(G(p_u)>t^3/90\) for every exterior, by the single-bit native weight bound. A stronger constant follows by averaging over the **actual** exterior law.

At every outside bit the generated matching fields either cancel on the opposed pair or favor zero. All other generated fields also favor zero. Each of the two incident single-clause tables has odds for zero at least two, since \(H_{i+1}\ge2H_i\) for \(i=0,1,2\) at the printed activity in both versions. Thus every outside bit has conditional zero probability at least \(4/5\) after fixing every other bit, and after any coarser feasible conditioning that does not fix it.

There are \(3k\) distinct vertices neighboring the marks. Give each such neighbor one of its two exterior edges as a guard, with all guards distinct. Hall's condition holds because each neighbor has two choices and an exterior edge can occur in at most two lists. The three guards of one mark are all zero with conditional probability at least \((4/5)^3=64/125\), including after conditioning on the guards of preceding marks. If all three are zero, each marked-bit unary has odds for one equal to \(H_1/H_2\) or \(H_2/H_3\). Substituting these two ratios at each of the three positions gives \(G(p_u)>1/26\) for all eight patterns, in both printers.

For a single chart let \(a(U)\) be its exterior-conditional affinity. If \(b(U)\) marks have their three guards zero, then \(a(U)^2\le(1-1/26^2)^{b(U)}\). This bound also holds with value zero on missing exterior support. Cauchy–Schwarz in the outer sum yields \(\mathcal A(P,Q)^2\le\mathbb E_{P_U}a(U)^2\). Successively conditioning on the disjoint guard triples bounds this expectation by \((1-16/21125)^k\). Thus the fully interacting paired family has
\[
                           C_{\rm full}\ge (1-16/21125)^{-k}/M .
\]
The estimate includes all native words on both original promises. Its constant comes from exact cold tables and the unconditional exterior marginal, without charging a power of \(t\) per mark.

## Complete finite controls

An actual windable replacement at one marked vertex adds \(G(p)/\sum_{|x|=1}p_{\bar x}\) to each of the three singleton probabilities before normalization. This equalizes the largest complementary product with the sum of the other three. Use the same unmarked unaries and exact conditional native completion. Its full moment on the field-only examples is exactly \((\sum_x p_x^2/q_x)^k\). The one-site bases are in \([1.0879993,1.0879994)\) bare and \([1.0645739,1.0645740)\) decorated, from rational comparisons. The true grouped comparator has moment one.

The checker evaluates 8,192 source losses, 24 complete native draws and twelve full weighted strip transfers. It checks 432 signed exterior-field triples and 300 hidden-terminal contractions. On the fully interacting 64-vertex pair it verifies all 360 exterior conditional odds bounds across both printers and promises, twelve distinct guard matches, 32 good-star table bounds and 512 conditioned joint atoms. [Reproducible checker](../experiments/check_three_forbidden_corners_at_native_junctions.py)

    python3 -B experiments/check_three_forbidden_corners_at_native_junctions.py
