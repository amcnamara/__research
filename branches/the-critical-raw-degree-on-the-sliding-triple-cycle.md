# The critical raw degree on the sliding triple cycle

On the \(n\)-site cycle take all \(n\) clauses \(x_i\lor x_{i+1}\lor x_{i+2}\). A source proposal has probability proportional to the square of a real polynomial of total raw degree at most \(d\), under independent fair truth bits. Write \(V\) for the number of failed cyclic clauses and \(\gamma=3/32\). There is a computable threshold \(\delta_{\rm cyc}\) with
\[
              0.00152043 < \delta_{\rm cyc} < 0.00152536 .
\]
If \(d/n\) is below the threshold by a fixed amount, every such proposal has exponentially small probability of \(V<\gamma n\). Above it by a fixed amount a rational proposal has an exact source sampler of expected polynomial bit cost and passes with probability \(1-\exp(-\Omega(n))\). These statements include all sufficiently large lengths. On either connected native printing, the lower regime also has exponential full order-two cost under polynomial retries and source-preserving completions. The cycle is satisfiable by its all-one word. [Disjoint-clause threshold and original verifier](raw-source-bit-degree-for-passing-independent-or-clauses.md) · [Four-site and one-step Markov certificates](a-markov-block-bound-on-the-sliding-triple-cycle.md)

## Computing the threshold from open ground energies

Use the Euclidean raw-word basis. Let \(D_i=(I-X_i)/2\) for the bit flip \(X_i\), \(K_n=\sum_i D_i\), and \(F_i\) the diagonal projector onto \(000\) at the \(i\)-th triple. The eigenbasis of \(K_n\) is the Walsh basis with eigenvalues equal to degree. For \(u\ge0\), let \(E_L(u)\) be the least eigenvalue of the open-chain operator
\[
   H_L(u)=\sum_{i=1}^L D_i+u\sum_{i=1}^{L-2} F_i .
\]
Joining two open chains adds nonnegative projectors, so \(E_L\) is superadditive in length. Pinning every third bit to one and leaving all others in the uniform amplitude gives \(E_L/L\le1/6\). Consequently \(e(u)=\lim_{L\to\infty}E_L(u)/L=\sup_L E_L(u)/L\) exists. A product of \(L\)-site ground states on \(t\) blocks omits at most \(2t\) cyclic terms when evaluating open internal losses. Each costs at most \(u\). A remainder of \(r<L\) sites adds at most \(r\) more omitted clauses and can have zero Fourier cost. Therefore the periodic ground energy per site also tends to \(e(u)\), and
\[
 0\le e(u)-E_L(u)/L\le 2u/L.
\]
The translated local lower bounds below use the same finite-subsystem principle with positive weights. [Anderson, bounds on spin ground energy](https://journals.aps.org/pr/abstract/10.1103/PhysRev.83.1260)

The sharp degree is
\[
               \delta_{\rm cyc}=\max_{0\le u\le 1/(6\gamma)}\{e(u)-u\gamma\}.
\]
The bound \(e(u)\le1/6\) and the value zero at \(u=0\) justify the finite search interval. Both \(e(u)\) and \(E_L(u)/L\) are 1-Lipschitz. For \(U=1/(6\gamma)\), a uniform rational mesh of spacing \(s\), and an energy enclosure of width \(\eta L\) at every mesh point, the implemented bounds on this maximum have width at most \(\eta+2U/L+(1+\gamma)s/2\). To enclose a finite ground energy use a positive vector \(v\) and the minimum and maximum of \((H_Lv)_x/v_x\). Shifting \(H_L\) from a sufficiently large scalar identity makes an irreducible nonnegative matrix with positive diagonal. Positive integer power iteration converges to its Perron vector and gives a terminating rational interval at every requested precision. This algorithm is exponential or worse in the requested precision parameter through the block length. The fixed numerical enclosure above uses smaller local certificates. [Ground and variational enclosures](../experiments/variational_raw_degree_on_the_sliding_triple_cycle.py)

For the lower side, choose \(u>0\) with \(e(u)-u\gamma>d/n\) by a fixed margin. The periodic ground bound then implies a mean loss exceeding \((\gamma+c)n\) on all spaces of degree at most \(d+3h\), for some fixed \(c>0\) and \(h\) proportional to \(n\) with sufficiently small coefficient. Multiplication by \(n-V\) raises degree by at most three. Its positive compression at each of these degrees has norm at most \((1-\gamma-c)n\). Taking \(h\) powers bounds passage by \([(1-\gamma-c)/(1-\gamma)]^{2h}\), uniformly over coefficients. A union bound covers reporting one of polynomially many trials when each conditional trial has the prescribed degree. The native target gives passing words mass at least \(1-2^{-18n}\), and Cauchy–Schwarz on that event gives the full importance lower bound. [Power estimate and target concentration](raw-source-bit-degree-for-passing-independent-or-clauses.md)

For the upper side fix \(\delta>\delta_{\rm cyc}\) and take \(L\) large. Put \(\gamma'=\gamma-3/L>0\). On \(L\) sites the minimum mean degree density subject to open mean loss at most \(\gamma'L\) is
\[
        h_L=\sup_{u\ge0}\{E_L(u)/L-u\gamma'\}.
\]
For a direct justification, the positive ground vector is simple at every finite \(u\) by the connected bit-flip graph. The derivative of \(E_L\) is its expected open loss, continuous in \(u\). At zero it equals \((L-2)/8\). As \(u\to\infty\) it decreases to zero by concavity and the uniform energy cap. For all sufficiently large \(L\) it attains \(\gamma'L\), and its ground vector realizes equality in the dual formula. The supremum can be restricted to \(u\le1/(6\gamma')\). It follows that \(h_L\le\delta_{\rm cyc}+3/(6\gamma'L)\). Choose \(L\) so that this is strictly below \(\delta\), then approximate the positive vector by a rational one, retaining strict degree slack and open loss below \(\gamma L-5/2\).

Use independent copies on the \(t=\lfloor n/L\rfloor\) full blocks and a uniform amplitude on the remainder \(r\). The open losses are independent random variables in \([0,L]\), and the cyclic word has at most \(2t+r\) additional failed clauses. Hoeffding gives exponentially small failure at the true cutoff for fixed \(L\). Under Fourier measurement the block degrees are likewise independent and bounded by \(L\), with total mean a fixed fraction below \(\delta n\). Removing degrees above \(d\ge\delta n\) discards exponentially small squared norm. After normalization, Cauchy–Schwarz bounds the total variation between the two squared laws by their Euclidean amplitude distance, also exponentially small. The block and vector can be found uniformly for a supplied \(\delta>\delta_{\rm cyc}\) by dovetailing rational candidates and checking both strict scalar inequalities. Sampling the hard projection and scoring the word use prefix norms on repeated blocks. The exponential constants and the fixed preprocessing depend on the margin to the threshold. [Executable block rates and arbitrary-remainder draws](../experiments/variational_raw_degree_on_the_sliding_triple_cycle.py)

## A sixteen-site lower certificate

Take \(L=16\), \(m=L-2\), and weight open clause \(j=0,\ldots,m-1\) by \(a_j=[(j+1)(m-j)]^2\). Give each site kinetic weight \(w_i=\tfrac13\sum_{j:\,i\in[j,j+2]}a_j\), so \(A=\sum_j a_j=\sum_i w_i\). Define \(B=\sum w_iD_i+u\sum a_j F_j\), with \(u=21/200\). On every cycle of length at least 16, summing all translates of \(B\) gives exactly \(A(K_n+uV)\). Hence \(\delta_{\rm cyc}\ge\lambda_{\min}(B)/A-u\gamma\).

The checker proposes a positive 65,536-coordinate vector by a Krylov computation and rounds it to integers. It verifies every coordinate ratio of \(Bv/v\) in exact rational arithmetic. The verified lower endpoint divided by \(A\) and reduced by \(u\gamma\) exceeds \(0.00152043\). A separate four-site certificate uses positive rational pivots and gives \(0.00134\). These bounds both exceed the disjoint constant divided by the maximum occurrence three. [Integer ratio and signed native controls](../experiments/check_variational_raw_degree_on_the_sliding_triple_cycle.py) · [Four-site certificate](a-markov-block-bound-on-the-sliding-triple-cycle.md)

## A rational order-two Markov upper certificate

For each preceding pair \(ab\) choose \(r_{ab}\) from the following list in binary order,
\[
       4483661/10^7,\quad2143187/(5\cdot10^6),\quad4356959/10^7,\quad852791/(2\cdot10^6).
\]
Use the two positive transition amplitudes \(A_{ab0}=(1-r_{ab}^2)/(1+r_{ab}^2)\), \(A_{ab1}=2r_{ab}/(1+r_{ab}^2)\). Their squares give a stochastic order-two chain with stationary pair law \(\pi\). Its cyclic raw amplitude is \(h_n(x)=\prod_i A_{x_i x_{i+1}x_{i+2}}\). The four-state pair transfer for \(h_n^2\) is primitive, as every pair can reach every pair in two steps. The limiting loss density is \(q=\pi_{00}A_{000}^2\). Flipping the middle site of a five-bit word changes three transitions. Thus the limiting degree density is
\[
 k=\frac12\left(1-\sum_{a,b,c,d,e}\pi_{ab}
 A_{abc}A_{bcd}A_{cde}A_{ab\bar c}A_{b\bar c d}A_{\bar c d e}\right).
\]
This uses \(\langle D_i\rangle=(1-\langle X_i\rangle)/2\) and the stationary local law. For \(a,b,c,d\) the four probabilities of a zero following \(00,01,10,11\), respectively, write \(v=[2+c/(1-a)+(1-b)/d]^{-1}\). Then \(\pi=(vc/(1-a),v,v,v(1-b)/d)\). All calculations are rational and give \(q=0.09374898339287\ldots<\gamma\) and \(k=0.00152535239613\ldots\). A stationary path of length \(L\) uses this exact five-site law on all interior sites. Its four boundary degrees and two crossing losses cost \(O(1/L)\) per site. The independent-block argument already shows \(\delta_{\rm cyc}\le k\). In particular the threshold lies below both the disjoint raw degree \(0.00363336\ldots\) and the independent proposal based on biased single bits.

The same upper certificate can be used directly on the periodic word. Tilting counted losses by \(s\) multiplies the transition for \(000\) by \(e^s\) in the four-state probability transfer. To tilt measured Fourier degree, put \(M_s=e^{sD}\) on one bit, with diagonal \((1+e^s)/2\) and off-diagonal \((1-e^s)/2\). The moment generator for degree under the normalized amplitude is \(\mathrm{tr}(T_s^n)/\mathrm{tr}(T_0^n)\), where
\[
 T_s[(ab,a'b'),(bc,b'c')]=A_{abc}A_{a'b'c'}M_s(c,c').
\]
Unmatched suffix/prefix pairs have zero entries. At \(s=0\) only transitions with \(c=c'\) survive. After two steps both pair states coincide, so the transient block is nilpotent and the remaining block is the primitive stochastic pair transfer. Its eigenvalue 1 is simple and all others have smaller modulus. For sufficiently small real \(s\), a simple positive real eigenvalue remains strictly dominant by analytic perturbation, including when the other entries have signs. Its log derivative at zero is the limiting mean degree \(k\). Indeed the normalized traces and their first derivatives converge after dividing the log by \(n\), by the isolated simple eigenvalue and the uniform smaller spectral radii in a complex neighborhood of zero. The four-state loss transfer gives the analogous derivative \(q\). Chernoff's bound therefore gives exponential tails above either mean by a fixed amount. Hard Fourier projection of this rational cyclic amplitude to any degree \(d/n>k\) by a fixed amount preserves exponentially high passage.

For exact prefix sampling insert a marker \(z\) in the one-site matrix \(I-D+zD\), whose \(x,y\) entry is \([1+z(-1)^{x+y}]/2\). Coefficients through total degree \(d\) give the hard projection. For the squared amplitude take two cyclic copies with markers \(z,w\). At a fixed output bit \(x\) insert
\((1+z(-1)^{x+y})(1+w(-1)^{x+y'})\).
Summing a free output bit gives \(2(1+zw(-1)^{y+y'})\). Trace the resulting sixteen-state transfer, discard either degree above \(d\) and sum the retained coefficients. This gives the exact prefix mass times a common integer scale after clearing the eight transition denominators. Two prefix masses suffice for a conditional bit, and the single-copy trace scores a complete word. Intermediates have polynomial bit length and the number of retained degree pairs is at most \((d+1)^2\). This supplies an exact cyclic source draw in expected polynomial bit time and an exact score in deterministic polynomial bit time. It also applies at finite sizes where the unprojected failure event can be appreciable. [Periodic prefix sampler and scores](../experiments/projected_markov_words_on_the_sliding_cycle.py)

The signed-archive checker scores 272 complete projected amplitudes, 15 prefix sums, 42,304 cyclic seam comparisons and 660 printed rows. Among its finite controls the degree-two draw on eleven sites passes with probability \(0.7221544340\ldots\), using the strict cutoff that allows one failed triple. The preceding disjoint-source, overlapping-operator and independent four-site/Markov tests also pass. The behavior at a vanishing degree margin and the unrestricted conditional research objective remain open. [Reproducible comparisons](../experiments/check_variational_raw_degree_on_the_sliding_triple_cycle.py)
