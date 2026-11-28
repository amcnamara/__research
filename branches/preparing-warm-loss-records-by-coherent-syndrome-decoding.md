# Preparing the complete warm XOR loss record from signed clauses

At \(\eta=7/8\) a uniform polynomial-size quantum circuit prepares the state
\[
       |\Psi_s\rangle=Z_s^{-1/2}\sum_x \eta^{V_s(x)/2}|x,V_s(x)\rangle
\]
to trace distance \(\exp[-\Omega((\log r)^2)]\) on growing connected private-leaf XOR sheets. The input is the printed signed formula. The bound holds for **every signing** of the selected scopes, including consistent, even far and odd far inputs. Here \(r\) is the number of core rows, \(V_s\) is the number of false printed clauses, and all registers needed for preparation have polynomial size. The additional scope condition concerns cycles in small neighborhoods and can be checked before running the circuit. It holds with probability tending to one in the existing degree-24 ensemble. [Original connected even-degree construction](core-sign-parity-from-a-balanced-leaf-fourier-outcome.md#a-regular-core-inside-the-private-leaf-construction) · [Executable decoder](../experiments/preparing_the_warm_xor_loss_record.py)

The balanced-leaf Fourier measurement on this circuit's outputs recovers the core signing parity with **zero error in at most \(16L/3\) expected preparations**, where \(L=r/16\). This conclusion uses an exact property of the private-leaf amplitudes that survives all approximations and discarded registers. The trace error also permits any fixed polynomial number of records for the one-color decoder. These are preparation results on signed inputs. XOR consistency on these same printed packets also has a direct classical linear-system test. The project's conditional complexity-class objective remains open. [Balanced measurement](core-sign-parity-from-a-balanced-leaf-fourier-outcome.md#exact-parity-when-half-the-leaf-bits-are-one) · [One-color decoder](decoding-warm-xor-records-in-one-variable-color.md)

## A coherent sum over row subsets

Read each proper three-variable scope and its four distinct forbidden assignments. Their common parity determines the signed XOR equation. Let \(D\) be the resulting \(R\)-by-\(n\) matrix, \(s\) its syndrome signs, and \(V_s(x)=|Dx+s|\). Each failed equation costs one printed clause. The earlier construction uses \(R=r+L\) with \(r\) a growing multiple of 96. Its core consists of three independent partitions of the \(r\) row labels into bins of size 24. Each core row meets one bin of each color. Each additional row touches a core host and two private old bits.

Write \(t=(1-\sqrt\eta)/(1+\sqrt\eta)=15-4\sqrt{14}\), \(p=t^2/(1+t^2)\), and
\[
 c_e=\frac{(-1)^{s\cdot e}t^{|e|}}{(1+t^2)^{R/2}},
 \qquad h_e=D^\top e,\qquad v=\sum_e c_e|h_e\rangle.
\]
The coefficients \(c_e\) form a normalized signed product state on the row bits. Applying \(H^{\otimes n}\) to \(v\) gives at \(x\) a constant times \(\prod_i(1+t(-1)^{s_i+(Dx)_i})\), hence a constant times \(\eta^{V_s(x)/2}\). This use of syndrome decoding to remove the row register before the Fourier transform is the decoded quantum interferometry construction. Below, the decoder, its noise level, and the error from interfering row subsets are specific to these sheets. [Jordan et al., *Optimization by decoded quantum interferometry*](https://www.nature.com/articles/s41586-025-09527-5)

The absolute off-diagonal mass in the squared norm of \(v\) is
\[
 C=\sum_{\substack{e\ne f\\ h_e=h_f}}|c_ec_f|
   =\sum_{0\ne d:\,D^\top d=0}\left(\frac{2t}{1+t^2}\right)^{|d|}
   =\sum_{0\ne d:\,D^\top d=0}15^{-|d|}\le e^{-cr}.                         \tag{1}
\]
For fixed \(d=e+f\), each changed coordinate gives \(2t/(1+t^2)\); all others give one. Private leaves exclude every private row from the zero-boundary sum. On the overlap-free core, each nonempty relation has size \(>\lfloor r/8192\rfloor\), and the earlier zero-boundary estimate holds at the larger weight \(67/1000>1/15\). In particular \(|\|v\|^2-1|\le C\), uniformly in the signs. [Weighted sum and small relations](warm-scalar-loss-samples-with-local-pins.md#sparse-ternary-rows-that-remain-independent-after-two-pins)

Let \(d(h)\) be any deterministic decoder for individual row subsets, and \(\delta=\Pr[d(h_e)\ne e]\) for independent Bernoulli \(p\) row bits. From the product state compute \(h_e\), XOR \(d(h_e)\) into the row register and uncompute the decoder's workspace. The resulting state has amplitudes \(c_e\) on \(|e+d(h_e),h_e\rangle\). These labels are distinct, so the part with nonzero first register has norm \(\sqrt\delta\). In the ideal syndrome sum, the terms from decoding failures can interfere. Their squared norm is at most \(\delta+C\) by (1), even in a coset containing many different failing subsets. Comparing the zero-register part with \(v\), then normalizing \(v\), gives joint vector error at most
\[
                     \sqrt\delta+\sqrt{\delta+C}+C.                            \tag{2}
\]
For normalization use \(|1-\|v\||\le C\). Discarding the row register, applying the Hadamards and reversibly counting the false clauses preserve this upper bound on trace distance. There is no test that conditions the whole state on decoder success.

## Sparse-error decoding at the actual row weight

One private syndrome bit per added row gives its error bit exactly. Subtract all such rows. In the remaining incidence graph the variable nodes of the decoder are the unknown **row errors**, each of degree three. The check nodes are the old core variables, each of degree 24. For each root row choose its first adjacent check as parent, reserving the other two to predict the root. The following computation uses a tree neighborhood, with every directed child message excluding its parent check. The underlying message rules are parity-check decoding on a sparse graph. [Gallager, *Low-density parity-check codes*](https://dspace.mit.edu/entities/publication/6efcd810-4862-40aa-b4e7-88dc677a413c)

Initialize all directed predictions to zero. To suggest the bit at its parent row, a check XORs its known syndrome with the estimates of the other incident rows. At a row, take a majority of its two suggestions and the default zero. The two suggestion **errors** depend on disjoint child errors and are independent of the true parent row bit. Write \(p_i\) for an upper bound on directed prediction error after \(i\) rounds and \(q_i\le23p_i\) for a check suggestion's error. By conditioning on the true row bit and using the two independent suggestions,
\[
      p_{i+1}\le(23p_i)^2+46p\,p_i .
\]
In fact \(4p(1-p)=1/225\) and \(p<1/896\). Starting at \(p_0=p\), the coefficient of \(p_i\) in the bound is at most \(575/896<2/3\) as long as \(p_i\le1/896\), which the recursion preserves. Consequently \(p_8\le(2/3)^8/896<1/16384\).

At that boundary give the predicted value weight 16383 and the opposite value weight 1. At each further row use prior weights \((895,1)\) for \((0,1)\). A check sums products of its child weights subject to its syndrome and the candidate parent bit. A row multiplies its prior and its two check messages, coordinate by coordinate. Use integer pairs throughout. For any message define \(U\) as its weight on the wrong bit divided by its weight on the true bit. The boundary and prior satisfy, respectively,
\[
  \mathbb E\sqrt{U_{\rm bdry}}\le 2\sqrt{16383}/16384<1/64,\qquad
  \mathbb E\sqrt{U_{\rm prior}}\le 2\sqrt{895}/896<1/14 .
\]
These follow by maximizing the two-point expectations at \(p_8=1/16384\) and \(p=1/896\).

For the parity of two child bits, the wrong-to-true ratio is \((U_1+U_2)/(1+U_1U_2)\). Its square root is at most \(\sqrt{U_1}+\sqrt{U_2}\). Iterating gives at most the sum of these quantities over 23 child rows. The known syndrome translates the true child parity to the true parent value, so each oriented check ratio depends only on its child errors. On a tree, the two check ratios at a row and its oriented prior are independent. No symmetry of the hard predictions conditional on their true bit is required. If \(B_i\) bounds the mean square root of a directed ratio after \(i\) soft rounds, then
\[
      B_0<1/64,\qquad B_{i+1}\le(529/14) B_i^2,\qquad
      B_i\le(14/529)(3/5)^{2^i}.
\]
The last inequality uses \(529/(14\cdot64)<3/5\). The larger-weight estimate errs only when \(U\ge1\), including any ties resolved incorrectly. Its error probability is at most \(B_i\). Choose \(\ell=\lceil\log_2(2r)\rceil\) and \(j=2\lceil\log_2(1+\ell)\rceil+4\). Then \(2^j\ge16\ell^2\).

## Removing the rows near short cycles

Mark each core row whose undirected ball of radius \(2(8+j)+1\) in the bipartite incidence graph contains a cycle. Compute the estimates above at the unmarked roots. The union bound on any wrong estimate there is \(rB_j\). Overlaps between different root neighborhoods do not affect this bound. Subtract all unmarked estimates from the syndrome. If the marked row directions are linearly independent, binary elimination recovers every marked error whenever the unmarked estimates were right. Use an arbitrary fixed output on unsolvable residual syndromes so the decoder is a total Boolean function. Thus \(\delta\le rB_j\). Independence of the marked directions is the additional polynomial-time test on a printed sheet.

This test succeeds with probability tending to one in the original ensemble. Exploring a single ball exposes at most \(M=O(46^{8+j+2})=(\log r)^{O(1)}\) incidences. After any collision-free prefix of the exposure, an unmatched row or bin slot is uniform among the unused slots of its color. A collision requires a slot among at most \(O(M)\) incident to already seen nodes, out of \(r-O(M)\) available. This bounds the probability of encountering any collision by \(O(M^2/r)\). The expected number of marked roots is \(O(M^2)\), and the chance of at least \(\sqrt r\) marked roots is \(o(1)\). Once \(\sqrt r<\lfloor r/8192\rfloor\), the inherited minimum relation size gives independence. All earlier high-probability requirements and this one hold jointly. The positive limiting probability of a clean connected core from the previous construction then gives growing sheets satisfying all the requirements. The conclusion concerns this subfamily and, deterministically, any earlier sheet passing the extra rank test. [Clean-core existence and both far parity classes](core-sign-parity-from-a-balanced-leaf-fourier-outcome.md#a-regular-core-inside-the-private-leaf-construction)

## Uniform gates and local retries

All graph preparation, including row recognition, choice of roots, the list of needed messages and binary elimination, is polynomial in the printed formula. The integers in a soft message count weighted assignments on an unfolded tree with \(O(46^{j+1})\) row nodes and weights at most 16383 per node. Their bit lengths are \(O(46^{j+1}\log 16384)\). The synchronous hard stages, the soft integer additions and multiplications, the root comparisons and residual solve therefore have polynomial Boolean circuits. They can be made reversible by storing intermediate bits, copying the output, and running the computation backward. The ancillary space and gate count stay polynomial. Computing \(D^\top e\) uses three controlled XORs per row. After the final Hadamards a reversible counter computes \(V_s(x)\) from the printed clauses.

For a finite gate set, use \(q=(1+\ell)^2\) and \(m=\lfloor2^qt\rfloor\). Compare \(8(2^q-m)^2\) and \(7(2^q+m)^2\) to find \(m\) by integer binary search. For each row start with a uniform bit and a uniform \(q\)-bit integer \(y\). Compute and measure the flag for “row is zero or \(y<m\)”. Upon a positive flag apply Hadamards to \(y\) and measure it. At result \(0^q\) the row has relative amplitudes \((1,m/2^q)\). The joint success probability is \((1+(m/2^q)^2)/2\ge1/2\). Apply a sign phase for \(s_i=1\). Restart just this row on a failed attempt, up to \(q\) times. On retry exhaustion discard the partial preparation, prepare \(|+\rangle^{\otimes n}\) on the old word, and append its true loss coherently. The total probability of this event is at most \(R2^{-q}\). The expected number of attempts per row is at most two and the worst case is \(q\). Comparators, Hadamards, phases and reversible Boolean gates suffice. Fresh attempts and their measured flags can equivalently be retained in a polynomial-size dilation.

The normalized real vector \((1,u)/\sqrt{1+u^2}\) is 1-Lipschitz in \(u\ge0\). On success the signed product row state differs in norm by at most \(R2^{-q}\) from the exact one. This error propagates through the same circuit by contractivity, without conditioning on any global syndrome. Adding the failure probability and (2) proves the claimed trace distance. The repeated-record measurement now has its preparation, discarded registers, and stopping budget included.

## Exact parity and translation symmetry of the implemented circuit

Put \(u=m/2^q\). Even when the core decoder errs, every private row bit is recovered exactly and the remaining row register depends only on the core row subset. Thus after the old Hadamards the amplitude at each garbage value \(g\) and complete old word \(x\) factors as
\[
       K_g(x_{\rm core})\prod_{i\ \mathrm{private}}
                   \bigl(1+u(-1)^{s_i+(Dx)_i}\bigr).
\]
Indeed the sum over private row subsets has no restriction after fixing \(g\); the matrix character factors by row. The exhausted-retry branch has the same product with \(u=0\) and constant \(K\).

Measure the actual loss \(v\). To find the marginal on one Hadamard bit per private pair, trace over all core bits, garbage and the other private partners. Equivalently, fix those variables in the computational basis before applying the monitored Hadamards. Conditional on this exterior, the monitored old bits are a translate of a uniform shell of weight \(l=v-V_{\rm core}\). Before measuring \(v\), the \(L\) private failures there are independent with probability \(p'=(1-u)^2/[(1-u)^2+(1+u)^2]\). At monitored weight \(L/2\) the relevant Fourier coefficient is \([z^l](1-z^2)^{L/2}\), exactly zero for odd \(l\). Hence every balanced outcome gives \(v\bmod2=V_{\rm core}\bmod2=|s_{\rm core}|\bmod2\) by the even core degrees. The central-binomial and collision estimate holds for *every* \(p'\), including the retry fallback, and gives balanced probability at least \(3/(16L)\). Independent calls stopped at the first balanced outcome have the claimed zero-error expected cost. This measurement property needs only exact private-row subtraction and a common leaf weight. The rank and decoding bounds above are needed to approximate the whole state. [Shell probability and its lower bound](core-sign-parity-from-a-balanced-leaf-fourier-outcome.md#exact-parity-when-half-the-leaf-bits-are-one)

For any old translation \(a\), changing \(s\) to \(s+Da\) phases each row term by \((-1)^{a\cdot h_e}\), independent of its garbage label. After the old Hadamards this translates \(x\) by \(a\), with \(V_{s+Da}(x+a)=V_s(x)\). The uniform retry fallback is invariant before the loss is appended, and retry probabilities are sign-independent. The circuit's complete output law is therefore exactly covariant under these translations. Measuring loss and every old Fourier bit erases the translation even for its approximate mixed output. Reducing to one measured color and the loss is invariant under shifts invisible on that color. Consequently the previously proved exponential retained-witness obstruction for these restricted outputs retains its original exponent on the implemented records.

## Exact microscopic checks

Six complete signed examples compare the joint output, including a zero row register in the ideal state, to a direct sum over printed old words. All computations use integers in \(\mathbb Z[t]/(t^2-30t+1)\) and order them at \(t=15-4\sqrt{14}\). If \(a_e=(-1)^{s\cdot e}t^{|e|}\), put \(A_h=\sum_{e:h_e=h}a_e\) and \(g_h=a_{d(h)}\) when \(h_{d(h)}=h\), zero otherwise. The squared inner product is
\[
       \frac{\left(\sum_h g_h A_h\right)^2}
       {\big(\sum_e a_e^2\big)\big(\sum_h A_h^2\big)} .
\]
The checker independently computes the Hadamard transform of the accepted zero-register amplitudes, sums against the target amplitude obtained from the actual clauses at every \(x\), and compares these expressions exactly. It also repeats the inner product with 12-bit dyadic row preparation against the original algebraic target. All six examples have a genuine row relation. The cube-incidence examples, with one message round and with or without a private leaf row, have joint fidelities between 0.999958 and 0.999959 for both row preparations. A four-row dependent cyclic core illustrates failure of the extra rank test. On this small case the deterministic elimination convention gives a fidelity between 0.997776 and 0.997777 with ideal rows, and between 0.997787 and 0.997788 with dyadic rows. These finite checks use reduced degrees and do not supply the growing-family estimate.

The checks cover 25,344 literal old words, 1,120 distinct garbage/syndrome labels, 726 parity messages and 200 dyadic precisions. A separate graph with six tree roots and three marked independent directions decodes all 512 row-error words exactly. Four signings of a core with two private pairs give 12 exact balanced probabilities at two dyadic values and the retry fallback. All 12,288 forbidden-parity entries vanish in their respective garbage sectors, and all 24,576 translated register amplitudes agree. [Exact checker](../experiments/check_preparing_the_warm_xor_loss_record.py)

    python3 -B experiments/check_preparing_the_warm_xor_loss_record.py
