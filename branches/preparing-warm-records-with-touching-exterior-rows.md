# Preparing a warm loss record when two exterior rows share a site

At \(\eta=7/8\), a uniform polynomial-size quantum circuit prepares
\[
  Z^{-1/2}\sum_x\eta^{V(x)/2}|x,V(x)\rangle,\qquad
  Z=\sum_x\eta^{V(x)},
\]
to trace distance \(\exp[-\Omega((\log r)^2)]\) on connected mixed OR/XOR sheets with a positive density of touching exterior row pairs. Here \(r\) is the number of original degree-24 core rows and \(V\) counts false **printed** clauses. The error bound holds for every signing of the certified scopes. The same construction gives a deterministic relative estimate of \(Z\) with that accuracy. Both satisfiable and far signings occur. The previous circuit required every projected two-site row to be at distance greater than 16 from every other such row. [Isolated-row theorem](preparing-warm-loss-records-after-fusing-crossing-xors.md)

## Testing the incidence graph

Recognize each XOR by the four forbidden corners of one parity on its original ternary scope. The ordinary clauses form disjoint overlapping pairs. Three pairs and the unique crossing XOR through one unshared site of each form a fifteen-site star. Require disjoint star supports \(U_j\) covering all pairs, retain their union \(U\), and remove every other XOR having at least two outside sites of exterior degree one. Each removed row is directly observable. Delete \(U\) from the remaining XOR scopes. Require projected row sizes two or three, with each outside site incident to at most 24 rows. All graph distances below count steps between rows sharing an outside site, except where a bipartite radius is specified.

* Join two binary rows if their projected supports intersect. Each component must be a singleton or a pair sharing exactly one outside site. Distinct components must have distance greater than 16 through the full projected graph, including its ternary rows.
* Set \(N=\max(1,R_e+7s)\) for \(R_e\) exterior XORs and \(s\) stars, \(\ell=\lceil\log_2(2N)\rceil\), \(j=2\lceil\log_2(1+\ell)\rceil+4\), and \(L=14+3j\). Mark rows whose incidence balls of bipartite radius \(2(L+1)+1\) contain a cycle. Require the projected incidence vectors of the marked rows to be linearly independent over \(\mathbb F_2\).

Multi-source breadth-first search and binary elimination check these conditions in polynomial time. The stated accuracy on any accepted input is \(\exp[-\Omega((\log N)^2)]\). The condition on degree applies to the projected graph. In particular the common site of two binary rows can have 22 other neighbors. [Recognizer, histories and exterior decoder](../experiments/fusing_crossing_xors_in_warm_loss_records.py)

## Four histories of a touching pair

Let the full scopes be \((a,u,w)\) and \((b,w,v)\), with \(a,b\in U\) and \(u,w,v\) distinct outside. Write \(\sigma_1,\sigma_2\) for the signs of the two Fourier coefficients. Set
\[
 t=(1-\sqrt\eta)/(1+\sqrt\eta)=15-4\sqrt{14},\quad
 p=t^2/(1+t^2)<1/896,\quad \lambda=2t/(1+t^2)=1/15.
\]
The last column gives the amplitude multiplied by \(1+t^2\). The exterior bits are ordered \(u,w,v\).

| Row bits | Exterior syndrome | Protected displacement | Scaled amplitude |
|---|---|---|---|
| \(00\) | \(000\) | \(0\) | \(1\) |
| \(10\) | \(110\) | \(e_a\) | \(\sigma_1t\) |
| \(01\) | \(011\) | \(e_b\) | \(\sigma_2t\) |
| \(11\) | \(101\) | \(e_a+e_b\) | \(\sigma_1\sigma_2t^2\) |

The other four boundary syndromes have zero amplitude. Contributions from other rows translate the syndrome column. More generally, given incoming check tables \(D_u,D_w,D_v\) and a specified boundary \(h\), the term of history \((i,k)\) carries the multiplier
\[
    D_u(h_u+i)\,D_w(h_w+i+k)\,D_v(h_v+k)
\]
with bit arguments modulo two. Summing all four terms contracts the pair for arbitrary incoming tables. For the decoder, replace the signed amplitudes by the two row priors and use the check likelihoods. Summing first over \(k\) is exactly the reversible parity-check update used below. In particular both rows use the **same** middle check. Two signed one-bit rotations and XORs into the full masks prepare these four histories. Their label probabilities are independent Bernoulli \(p\) before the syndrome is computed.

Each star emits the normalized Walsh transform \(\alpha_j(m)\) of \(\eta^{V_j(x)/2}\), including all six ordinary clauses and its center XOR. Compute the entire syndrome, read and subtract the observable rows, decode the projected row errors, and subtract their **full** masks. The coordinates in \(U_j\) now give each \(m\) when the exterior decoder succeeds. Clear the label estimates, reverse the temporary computation, apply old-site Hadamards, and compute \(V\) on the original clauses. This is the decoded Fourier preparation with local grouping. [Complete-register construction](preparing-warm-loss-records-after-fusing-crossing-xors.md#what-the-grouped-label-must-retain) · [Decoded quantum interferometry](https://arxiv.org/abs/2408.08292)

## Uniform bound on signed collisions

For projected row sets \(A\), let \(\partial_o A\) be the outside boundary. Two distinct full histories that collide differ by a nonempty exterior set \(A\) with \(\partial_o A=0\). An observable row cannot belong to \(A\), and the star-mask shifts are fixed by the native boundary of \(A\). Summing the absolute row-amplitude products gives \(\lambda^{|A|}\). Each star contributes \(\sum_m|\alpha_j(m)\alpha_j(m+d_j)|\le1\) by Cauchy–Schwarz. The total absolute off-diagonal mass, and hence the magnitude of the signed mass, are at most
\[
   C=\sum_{\varnothing\ne A:\partial_o A=0}\lambda^{|A|}.
\]
For any set \(I\) of projected rows write \(H(I)=\mathbb E_\tau\prod_{i\in I}(1+\lambda\chi_i(\tau))\), with \(\tau\) fair independent outside spins and \(\chi_i\) their product on the row. Expanding gives the zero-boundary enumerator. Insert marked rows first, giving \(H=1\) by independence. Each subsequent insertion of \(i\) multiplies \(H\) by \(1+\lambda\langle\chi_i\rangle_I\). Remove \(i\) and pin the frontier of its tree ball. Its root sites lie in independent branches conditional on that frontier. The bound must hold for every frontier value and every subset of factors already inserted.

An inward site has at most 23 child rows, at most two binary. Given child magnetizations of magnitude at most \(u\), their contributions to the parent have magnitude at most \(u/15\) for a binary row and \(u^2/15\) for a ternary row. The site combines them by adding inverse hyperbolic tangents and taking the hyperbolic tangent. Thus a uniform next bound is
\[
 G(u)=\tanh[2\operatorname{atanh}(u/15)+21\operatorname{atanh}(u^2/15)].
\]
Starting at one and rounding up to \(10^{-8}\) after each level gives \(u_{14}\le0.01184698\). All arithmetic in this check is rational, using \((a+b)/(1+ab)\) to combine positive incoming values.

For the next three levels, upper-bound each site's magnitude by the sum of its incoming magnitudes. Expansion gives a polynomial with nonnegative coefficients in a common leaf bound \(u\). Each monomial follows one child factor at each site, branching in two at a ternary factor. A term linear in \(u\) would require three successive binary factors on a nonbacktracking path. Such a path would put at least three distinct rows in a binary component. Every nonzero term therefore has degree at least two. The coefficient sum is at most \((23/15)^7\), by evaluating the three-level upper polynomial at one. Each selected branching tree has at most \(1+2+4=7\) internal sites, and at each site the sum of the local coefficients is at most \(23/15>1\). This argument also applies with some child factors missing. Consequently \(u_{h+3}\le K u_h^2\) for \(0\le u_h\le1\), where \(K=(23/15)^7\). Since \(2Ku_{14}<1\), \(u_L\le2^{-2^j}/K\). The root product obeys the same bound after averaging over any exterior. Telescoping gives
\[
                    C=H(\mathrm{all})-1\le \exp(Nu_L/15)-1.
\]

## Reconstructing the exterior row bits

The eight hard rounds at an unmarked row use the two forward check suggestions and a zero vote for a ternary row. A binary row predicts zero. At a check the suggestion XORs the syndrome with the other incident predictions. The oriented errors depend only on independent forward subtrees, and the suggestion error is independent of the parent bit. With \(p_*=1/896\), every directed row error stays below \(p_*\) since \((23p_*)^2+46p_*^2<p_*\). On a branch containing only ternary rows the error bound updates as \(q'=(23q)^2+46p_*q\), starting at \(p_*\). After seven updates \(q<1/65536\).

At least one forward check branch of a ternary row contains no binary row in those seven levels. Binary rows in both branches would be within 16 steps via their common root. If they are mates, their extra adjacency closes a cycle inside the marked radius. If they are in different components, they violate the spacing test. Hence the hard error at any ternary boundary after eight updates is at most
\[
   (23p_*)(23/65536)+p_*(23p_*+23/65536)<1/16384.
\]

Use integer weights \((16383,1)\) in favor of the ternary prediction and prior weights \((895,1)\) at a binary boundary. In the subsequent soft updates every row multiplies the same prior by its forward parity likelihoods. If \(W\) is the weight of the wrong bit divided by that of the true bit, a check's \(\sqrt W\) is bounded by the sum of its children's square roots. For two children this follows from \(W=(W_1+W_2)/(1+W_1W_2)\), and iterating includes all 23. The expected square root of the prior ratio is below \(1/14\), and the ternary hard boundary has expectation below \(1/64\). The prior and the check-error ratios at a row depend on disjoint true error bits, so the row bound multiplies the corresponding means. [Oriented likelihood argument](preparing-warm-loss-records-by-coherent-syndrome-decoding.md#sparse-error-decoding-at-the-actual-row-weight)

Scale the means by \(529/14\). Use \(a\) for ternary rows, \(b\) for all directed binary rows, and \(c\) for binary rows whose forward check has no binary child. A ternary update has at most two binary children across both forward checks, and if it has two they must lie at the same check by the tree and spacing conditions. A binary row can have at most one binary child. Its child then faces the outer endpoint of the pair, with only ternary children there. With \(d_+=\max(d,0)\),
\[
\begin{split}
 a'&\le a\bigl(a+2(b-a)_+/23\bigr),\\
 b'&\le(23/14)\bigl(a+(c-a)_+/23\bigr),\\
 c'&\le(23/14)a.
\end{split}
\]
From \((3/5,529/196,529/196)\), six updates rounded up to \(10^{-8}\) give \((0.00000030,0.00114913,0.00025013)\). A scaled ternary update is the product of two child sums divided by \(23^2\); a binary update is one child sum divided by 14. Thus the local coefficient sums are at most one and \(23/14\), respectively. Across three levels every surviving monomial again contains at least two leaves. For the common bound \(m\le1\) this gives \(m_{h+3}\le K' m_h^2\), \(K'=(23/14)^7\). Since \(2K'm_6<1\), after \(6+3j\) soft layers, each unmarked bit's error is at most \(\exp[-\Omega(2^j)]\) by Markov's inequality on \(\sqrt W\). The hard and soft layers fit inside the marked radius. Subtract all unmarked estimates and solve for the marked rows by binary elimination. The probability \(\delta\) of any exterior reconstruction error is at most \(N\exp[-\Omega(2^j)]\).

For the ideal unnormalized Fourier syndrome vector \(v\), \(|\|v\|^2-1|\le C\). In the actual joint circuit the mass of incorrectly erased labels is at most \(\delta\). The ideal sum of those terms has squared norm at most \(\delta+C\). Subtracting the common correctly erased part and normalizing bounds trace distance by \(\sqrt\delta+\sqrt{\delta+C}+C\), including after discarding all garbage. Because \(2^j\ge16\ell^2\), this proves the stated accuracy. The exact integer decoder uses polynomially many bits, since each local message unfolds at most \(46^{O(\log\log N)}\) nodes. For every signed local rotation and every fifteen-site star use the finite-gate comparator preparation with \(q=\Theta(\log^2(2N))\) precision and \(O(q)\) capped attempts. Each block has constant success probability. Rounding and exhausting the caps contribute \(\exp[-\Omega((\log N)^2)]\) after summing over blocks. For \(n\) original bits the rational estimate \(2^n[(1+\eta)/2]^{R_e}\prod_j(2^{-15}\sum_z\eta^{V_j(z)})\) has relative error at most \(C/(1-C)\) for \(C<1\) by Parseval. [Finite-gate filters and warm count](preparing-warm-loss-records-after-fusing-crossing-xors.md)

## Realization in the original scopes

Use the clean, connected tripartite core of \(r\) labeled rows given by three independent partitions into bins of size 24. Each bin is an old site. The known positive limiting probability of cleanliness and connectivity allows imposing the following high-probability properties at the same time. All but \(o(r)\) roots have a tree ball of fixed bipartite radius 80. Choose such roots at mutual row distance greater than 30. Greedy exclusion removes only a constant number per chosen root, so we may use \(g=\lfloor\gamma r\rfloor\) roots for sufficiently small fixed \(\gamma>0\). [Clean degree-24 ensemble](core-sign-parity-from-a-balanced-leaf-fourier-outcome.md#a-regular-core-inside-the-private-leaf-construction)

At each root \(A\) take a nonbacktracking native row path \(A,e_1,e_2,B\) via three distinct sites \(a,w,b\). Use \(A,B\) as two star centers. Choose one arm at each of their three sites, avoiding the displayed \(e_1,e_2\). For each of the six arms attach its ordinary private row at an arm site different from the center tip. There are \(r/16\) private hosts available in the original layout; use distinct hosts for these six per motif and put the remaining private rows on distinct other core hosts. The two erased native subtrees (one center plus its three arms each) are disjoint. Their only connecting path within the ball goes through \(e_1,w,e_2\). Thus each surviving core row loses at most one site and \(e_1,e_2\) become a pair sharing \(w\). Each also has a second outside check, of original degree 24. [Native arms and private-row attachment](why-disjoint-ordinary-clause-pairs-spoil-warm-syndrome-preparation.md#disjoint-pairs-meeting-an-untouched-equation)

Each other binary row is attached to a unique erased subtree. A projected path of length at most 16 between two binary rows attached to the same subtree would close a native cycle within the radius-80 ball. Between the two subtrees it would provide a different native path unless its endpoints are \(e_1,e_2\) and it uses their common site. Between different motifs, the endpoints are within five row steps of their roots, so the two roots would be at distance at most 26. This proves the required spacing and yields exactly \(g\) touching pairs. Every OR replacement uses its original variables, keeping the printed incidence connected.

The marked ball contains only \((\log r)^{O(1)}\) incidences. In the original random partitions a breadth-first exposure of \(M\) incidences has collision probability \(O(M^2/r)\). Thus with high probability fewer than \(\sqrt r\) original rows have a cyclic ball of this radius, and deletion cannot create any more. Also, with high probability, every nonempty set of \(h\le\sqrt r\) native core rows occupies more than \(7h/4\) sites. For \(v=\lfloor7h/4\rfloor\), the expected number of row and site sets exhibiting a violation is at most
\[
   {r\choose h}{r/8\choose v}(8v/r)^{3h}
       \le [K_0(h/r)^{2-v/h}]^h
       \le [K_0 r^{-1/8}]^h .
\]
The probability bound samples without replacement within each color and uses the arithmetic-geometric mean for the three color counts. The bounds sum to \(o(1)\). The \(3h\) incidences then force more than \(h/2\) odd-occupancy native sites.

Suppose such a set of surviving \(h\) rows had zero projected boundary. A selected binary row whose mate is absent, or which has no mate, needs another selected ternary row at each outer check. Those witnesses are distinct by cleanliness. When both mates are selected, their two distinct outer checks also require ternary witnesses, distinct because a common witness would close a cycle in the native tree ball. Different binary components cannot share any of these witnesses by their spacing. Thus at least as many ternary as binary rows were selected. The set lost at most \(h/2\) native incidences at protected sites, although it had more than \(h/2\) odd sites. Its projected boundary cannot vanish. This proves the marked-row rank property on growing original sheets.

Any ordinary signing admits a word satisfying all ordinary clauses, since each has a site unused by the other ordinary clauses. Choosing retained XOR signs from that word gives a YES signing. For NO signings choose independent fair signs on the \(r-8g\) core rows outside centers and arms. On any fixed core word these give independent fair failures. The printed size is \(m=4(r+r/16)-36g\). For sufficiently small \(\gamma\), a binomial lower-tail bound and a union bound over \(2^{r/8}\) core words give \(V_{\min}>m/16\) with probability \(1-e^{-\Omega(r)}\), since \(1/8+H_2(17/64)<1\). All estimates for the circuit hold on both sets of signs.

## Literal controls

Two signed eighteen-site inputs with a full fifteen-site star and exterior scopes \((1,16,17),(6,17,18)\) each have fidelity one after the actual label registers are discarded. The checker compares 524,288 literal old words and 262,144 labeled amplitudes across the two frames. It checks 256 translated syndrome tables, 128 signed five-site Walsh sums, 1,024 check contractions, and 2,048 fixed-boundary spin sums. A connected native tree patch has 1,432 core rows and 6,048 printed clauses. All 21 old sites of the central neighborhood have native degree 24, the finite patch has a truncated boundary, and exactly two of its 408 projected binary rows are mates. All 48 full labeling tests on that patch decoded correctly.

There is strictly nonzero signed collision on a second printed input. Add four ternary exterior rows to close one six-row relation around the same pair. The only nonzero relation shifts star sites 1 and 6. Its signed contribution to the normalized squared norm is exactly \(\pm(160/194321)15^{-6}\) as the exterior signs vary. The marked-rank test rejects the input. The check independently sums all outside spins at the four pinned port assignments for all 64 signings, giving 65,536 literal terms. The separation, rank and signed tests together distinguish a certified touching pair from an exterior cycle. [Reproduction and exact signed controls](../experiments/check_touching_rows_in_warm_records.py)

    python3 -B experiments/check_touching_rows_in_warm_records.py
    python3 -B experiments/check_fusing_crossing_xors_in_warm_loss_records.py

Longer connected components of projected binary rows, general ordinary-clause intersections and a cold SAT decision on arbitrary inputs remain open.
