# Named quadratic collision rows in projected SAT measurements

In the forward two-phase circuit, write \(p,\gamma,d_u,f_b\) as in the parent proof. This extension gives a heavy projected label even when *every* first-row address belongs to a large fiber. The distinction is how the second phase acts on the named large frequencies. The earlier radial oracle puts an unstructured hidden shift in one such frequency and blocks classical listing at its exact mass. [Forward theorem, measurement convention and oracle boundary](listing-projected-sat-witnesses-from-forward-phase-tables.md)

**Theorem.** Let \(J\) be a given list of \(q\) first-register frequencies. All fibers outside \(J\) have size at most \(L\). At each \(u\in J\), the full sign \(D(u,\cdot)\) is a nondegenerate binary quadratic phase, including arbitrary linear and constant terms. A classical reader lists, with confidence \(1-\epsilon\), all labels \((b,L_ba+c_b)\) of probability at least \(\rho\) using time polynomial in input length, \(m,L,q,1/\rho,\log(1/\epsilon)\). It requires only forward evaluations of the signs, the exceptional addresses and the stated promises. No limit applies to the total mass of their fibers. On the explicit SAT families below the formula determines the exceptional addresses, degree and phase evaluators. On a general black box, unit and pair probes alone cannot certify quadratic degree.

For even \(m\) put \(N=2^m\). At a specified \(u\in J\), write \(C_u(t)=\sqrt N\,d_u(t)\), a quadratic sign. Reading \(D(u,v)\) at zero, units and pairs recovers its polynomial under the degree promise. Binary elimination checks that its polar matrix \(M\) is nonsingular. Its normalized dual sign at zero is found by the ordinary signed quadratic Gauss sum. At \(t\) the dual is \(C_u(0)D(u,0)D(u,M^{-1}t)\), by translating the Walsh sum. The dual polar matrix is \(M^{-1}\). This recovers the absolute phase relative to *every other* exceptional row. Write \(B_u=M^{-1}\). Then
\[
 e_u(b):=f_b(u)/\sqrt N
 = C_u(0) C_u(b)\,\widehat{\phi_u}(B_u b),
 \qquad \phi_u(y)=\mathbf1[p(y)=u]\gamma(y)C_u(y).
\]
The indicator uses only the forward map, even when the fiber encodes all satisfying assignments of an embedded circuit. Ordinary heavy-Walsh listing on each \(\phi_u\) at threshold \(\sqrt{\rho/(4q)}\), or a smaller comparable rational, gives candidate \(b\)'s by multiplying a returned frequency by \(B_u^{-1}\).

For a projected atom of norm at least \(\sqrt\rho\), its regular part or its exceptional part has norm at least \(\sqrt\rho/2\) after projection. In the latter case \(\sum_{u\in J}|e_u(b)|^2\ge\rho/4\), so the preceding lists include \(b\). In the former case truncate only ordinary rows at \(\beta\) with \(\sqrt L\,\beta\le\sqrt\rho/8\). The regular part loses at most \(\sqrt L\,\beta\) in norm. The parent forward-offset sampling on the ordinary rows therefore finds \(b\) with inverse-polynomial probability. If the named \(J\) supports the whole first phase, the exceptional search suffices.

**True conditional masses given \(b\).** The following calculation also works on a larger class: given \(b\), it needs only computable \(\sqrt N\, d_u(t)\) bounded by a polynomial \(C\) on \(J\). The quadratic hypothesis supplied the missing search for \(b\). For an ordinary frequency \(u\), estimate the clipped \(f_b(u)\) as in the parent proof, bounded by \(U=1/\beta\). Put \(U=0\) when the regular part is identically zero. At an exceptional \(u\), draw a new uniform \(y\) and return
\[
 S(u)=\sqrt N\,\mathbf1[p(y)=u]\gamma(y) C_u(y+b).
\]
Its expectation is the exact \(f_b(u)\), and its magnitude is at most \(\sqrt N C\). A common positive density that can be sampled without the fibers is
\[
 w(u)=U^2+N C^2\mathbf1[u\in J],\qquad W=\mathbb E_u w(u)=U^2+q C^2.
\]
Sample \(z\) proportional to \(w\) by mixing a uniform address and a uniform exceptional address with the displayed masses. For any requested Fourier displacement \(h\), use a fair coin to replace \(z\) by \(z+h\), then return
\[
     {2S(z)S(z+h)\over w(z)+w(z+h)}.
\]
The internal randomness at the two keys is independent even for \(h=0\). The reply has magnitude at most one by arithmetic–geometric mean. Its expectation is \(W^{-1}\mathbb E_z\mathbb E[S(z)]\mathbb E[S(z+h)]\); a zero denominator is never sampled. Average with signed random displacements in the span of the requested rows. This estimates the normalized true prefix mass up to the clipped regular error. At a desired additive probability tolerance \(\xi\), make both the regular truncation norm and the mean estimation error at most \(\xi/8\). Orthogonal projection and \(|x^2-y^2|\le|x-y|(x+y)\) charge less than \(3\xi/4\) for \(0<\xi\le1\). Ordinary bounded sampling pays polynomially in \(W/\xi\). This is access to the physical conditional joint masses \(\Pr[b,\, L_{b,\le j}a=z]\) for chosen \(b\), with their original normalization. Apply the prefix-list procedure at inverse-polynomial tolerance to every \(b\) found above, correct the affine offsets, and verify the resulting words. All queries have \(m\)-bit arguments. [General quadratic reader and signed estimator](../experiments/reading_projected_phase_words_with_quadratic_collision_rows.py)

## A formula at collision mass one

In a received counted-fiber SAT file of even width \(m\ge6\), include signed original units for all first primary bits of \(A\) except bit zero. Let \(w=3=e_0+e_1\), \(\ell=A\cdot w\), and use the received pin on \(A_2\) as a phase sign \(s\). The shifted pristine slope supplies \(\pi(y+B)\). The reference inverse gives \(y+B\) at that address, and one pristine row of slope \(w\) gives \((-1)^\ell\). This operation uses the same public structure as the direct incumbent. The embedded circuit \(K\), evaluated on the low \(m-2\) bits of \(y\), selects \(c\in\{0,1\}\). Define
\[
 p(y)=cw,\quad \gamma(y)=(-1)^{Q(y+B)+c\ell},\qquad
 D(cw,v)=(-1)^{Q(v)+cs},
 \quad Q(v)=v_0v_1+\cdots+v_{m-2}v_{m-1}.
\]
All other second rows can use the ordinary reference. The measured answer is \((a\cdot w+s,b)\). The receiver uses the known second bit of \(A\) to restore its missing first bit from the reported parity, then fills every circuit gate. The map has just two explicitly named image addresses, and determining whether the second fiber is empty decides satisfiability of arbitrary embedded \(K\). Balanced or three-quarter partitions give \(\lambda=1\) for every polynomial cap \(L\) at growing width. The span of the measured row contains both named frequencies in one coset, so the previous occupancy bound can be one.

Let \(t=\Pr[c=1]\). At \(b=B\) the normalized exceptional entries are \(1-t\) and \((-1)^{\ell+s}t\). Exactly \(N/2\) first outcomes have \(a\cdot w=\ell+s\); each has probability \(1/N\). The correct projected event has probability **exactly \(1/2\)** on every such YES input. At any \(b\) the sum of the absolute normalized entries is at most one by the disjoint preimages. Every complete atom consequently has probability at most \(1/N\). At \(t=1/2\) losing one relative quadratic sign moves the entire half-probability to the wrong parity. The complete ordinary structural decoder continues to solve these signed formulas. [Formula construction and physical decoder](../experiments/received_projected_sat_words_on_hidden_and_large_fibers.py)

The quadratic reader passed the 6,040- and 17,129-clause inputs. Their exact largest complete probabilities were \(1/64\) and \(1/256\), while enumerated-fiber rejection took 32 and 160 proposals in expectation. The maximum empirical error among six chosen physical prefix estimates on either input was below 0.0094 with 32,768 draws per estimate. On the balanced signed input, forgetting the relative sign reduced the true target from \(1/2\) to zero; its wrong completion failed 352 original clauses. The redundant-pin NO file had least returned cost one. At \(m=12\) the reader produced all 20,779 variable values and passed all 76,789 original clauses. A distinct polynomial-time structural return also passed. The signed quadratic acquisition check recovered 6,532 exact dual coefficients on 91 nondegenerate rows. A cubic perturbation agrees at every origin, unit and pair probe but changes the transform. [Complete words, phase and prefix controls](../experiments/check_named_quadratic_collision_rows_and_projected_sat_words.py)

On the first 17,122-clause half-XOR file the regular rows and the two quadratic exceptions contribute to the same physical prefixes. Three estimates using both parts differed from the original full-gate values by 0.00053, 0.00510 and 0.01280 or less. The only returned word passed all clauses.
