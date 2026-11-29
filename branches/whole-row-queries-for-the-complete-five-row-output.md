# Whole-row queries for a complete microscopic draw

Take \(n\) disjoint ordered proper OR triples with public names and independent unknown sign switches \(w_i\in\{0,1\}^3\). Both native printers connect the triples through one shared anchor. A coherent indexed call adds the three signs of the addressed source clause to an answer register by XOR. The placement, printer and reference signs are free. Charge all queries used to report the actual raw, path, gate, helper, pad, decoration and anchor names. The Gibbs weight is \(t^{V}\), where \(V\) counts failed printed rows and \(t=2^{-256}\). This source is satisfiable at every switch. [Literal printing and its private sum](sat-loss-at-five-row-private-junctions.md) · [Whole-row oracle on the original names](quantum-row-queries-for-switched-source-words.md)

The following numbers are lower endpoints rounded down to twelve decimal places. Each upper endpoint is one unit in the last place higher. Rates are queries per source clause for vanishing worst-switch total variation. The intermediate columns report the raw triple and respectively one or two of the private fields defined below.

| Native printer | Raw only | First field | First two fields | All physical names |
| --- | ---: | ---: | ---: | ---: |
| Bare | .209182947906 | .393748810163 | .537610329179 | .576986754966 |
| Decorated | .229527678276 | .412152042105 | .557210047510 | .598926380368 |

Above the corresponding fraction by any fixed margin, a polynomial-size quantum circuit has exponentially small total variation on every switch. Below it by any fixed margin, every circuit with that hard query cap has total variation \(1-e^{-\Omega(n)}\) and exponential reverse second moment on all but an exponentially small fraction of switches. A cap exceeding the critical mean by \(\omega(\sqrt n)\) also suffices for vanishing total variation. These statements identify the infimal asymptotic fraction. The conclusions at a fixed margin concern \(n\to\infty\) with the penalty fixed.

## The private fields of one printed block

Use the all-positive reference, so \(y_i=x_i\oplus w_i\) is the triple of literal truth values. A public nonzero reference corner is removed by a known translation. Fix the anchor at zero, and let \(z\) record all ten bare or thirteen decorated private bits of one clause. In the \(j\)-th packet write \(b_j\) for the difference between its two successive path bits, \(r_j\) for its gate and \(h_j\) for its helper. The five literal rows contribute
\[
 b_j(1-y_j)+b_j(1-r_j)+{\bf1}_{y_j=r_j=h_j=0}.
\]
The decoration pays one precisely when its bit and both path bits coincide. The closing pad costs one precisely when the final path bit equals the anchor, for either value of the pad. Simultaneously complementing all path and decoration bits takes the zero-anchor table to the one-anchor table. It preserves every displayed loss. Thus the root is fair and, conditional on the root and after this change of names, the true physical law is the product of \(p(x_i\oplus w_i,z_i)\), with \(p(y,z)=t^{V(y,z)}/Z\) on one block. The sign change acts only on the raw bits. The change of names at the end of a draw uses the reported anchor.

Define
\[
 d_j(z)=b_j+{\bf1}_{r_j=h_j=0},\qquad D(z)=(d_1,d_2,d_3).
\]
At a fixed private filling the three raw bits are independent with false-to-true odds \(t^{d_j}\). All 27 field vectors occur. In fact one can choose the three path differences independently and use the gates and helpers to set each additional indicator. Fillings with the same \(D\) have proportional eight-entry tables. Given \(D\), restore \(z\) with probabilities proportional to \(p(111,z)\) among the fillings in that class. This single known kernel works for every \(x,w\). Projection to \((x,D)\) and this exact reverse kernel preserve the optimum worst-switch total variation and reverse second moment for every query cap. The fair root and all named private bits can be produced with ordinary randomness using fixed-size tables.

## A sharp query threshold for finite private labels

Let \(p(y,z)>0\) be any fixed joint table with eight raw values and a finite private alphabet. The argument also applies after combining entries by a deterministic summary of \(z\). Under the usual normalization on counting measure, the occupied-row Fourier weight of \(\sqrt p\) is
\[
 \kappa(p)=1-\frac18\sum_z\left(\sum_y\sqrt{p(y,z)}\right)^2 .
\]
Write \(J_i=I-|+\rangle\langle+|\) on the \(i\)-th raw triple, with \(|+\rangle\) the uniform unit vector of length eight. On \(n\) rows, \(J=\sum_iJ_i\) counts nonzero row masks in the Walsh basis.

For necessity, purify any algorithm, retaining each classical output and a basis index of its unused registers. In the answer-character basis each call multiplies a summand by a character of one addressed row. Linear combinations, measurements implemented coherently and conditional further calls leave each final amplitude of row degree at most the total cap \(T\). At fixed reported \(x,z,\text{root}\) and unused index, regard that amplitude as a function of \(w=x\oplus y\). Translation and the root-dependent change of private names preserve its row degree as a function of \(y\). Averaging over the independent uniform switches and retaining the private label gives a mixture of these squared amplitudes, with total mass one. The mixing measure and its private marginal may be arbitrary. Conversely any normalized coefficient array on private labels and raw masks with at most \(T\) nonzero rows can be prepared in the unrestricted query model. Apply the phase of the switch at each nonzero row, then apply the raw Walsh transform. This realizes the same residual law on every switch. [Purification and query characterization](quantum-row-queries-for-switched-source-words.md)

For a fixed output slice put \(v_z(y)=\sqrt{p(y,z)}\) and
\[
 f_z(y)=1-\frac{\sum_{y'}v_z(y')}{8v_z(y)},\qquad F=\sum_i f_{z_i}(y_i).
\]
On one fiber the identity
\[
 \langle a,(J_i-f_z)a\rangle
 =\frac1{16}\sum_{y,y'}v_z(y)v_z(y')
          \left|\frac{a(y)}{v_z(y)}-\frac{a(y')}{v_z(y')}\right|^2
\]
holds for complex amplitudes. Sum over the remaining coordinates and over \(i\). For one fixed \(R>0\) large enough on the finite alphabet, \(G=F+Rn\) is a nonnegative diagonal. Its compression to row degree through \(j\) has norm at most \(Rn+j\). Multiplication by \(G\) raises row degree by at most one. Insert the projection through \(T+h\) at every multiplication on a degree-\(T\) input, since all intermediate vectors through \(h\) factors have that degree bound. With \(T\le(\kappa-\epsilon)n\) and \(h=\lfloor\epsilon n/4\rfloor\), any normalized slice gives
\[
 Q\{F\ge(\kappa-\epsilon/2)n\}
 \le\left(\frac{Rn+T+h}{(R+\kappa-\epsilon/2)n}\right)^{2h}
 \le e^{-c n}.
\]
All slices obey the same estimate. In the target joint product, \({\mathbb E}f_z(y)=\kappa\) and the \(n\) terms are independent and bounded. Hoeffding's inequality gives the event probability \(1-e^{-\Omega(n)}\). Markov's inequality on the switch-averaged proposal bound gives exponentially small proposal probability on all but an exponentially small proportion of switches. For the reverse second moment \(C(P,Q)=\sum P^2/Q\), Cauchy–Schwarz on the event gives \(C\ge P(B)^2/Q(B)\). A polynomial list selection preserves this obstruction when each candidate has the stated total cap, including any signed information inherited from prior calls. [Raw-degree ground-state estimate](total-variation-and-full-cost-at-raw-gibbs-degree.md)

For sufficiency take the Walsh transform in the raw registers of \(\sqrt p^{\otimes n}\), retaining the private registers, and normalize its orthogonal projection onto degrees at most \(T\). Its retained squared norm is \(\Pr\{\operatorname{Bin}(n,\kappa)\le T\}\). After the indexed phases and inverse Walsh transform, this is also the squared overlap with the desired amplitude on every switch. Measuring and restoring the fair anchor give total variation at most the square root of the binomial upper tail.

For explicit polynomial gate work use local integer heights \(a_{zy}=2^{128(V_{\max}-V(y,z))}\). Write \(c_{zm}=\sum_y(-1)^{m\cdot y}a_{zy}\), \(u=\sum_z c_{z0}^2\) and \(v=\sum_{z,m\ne0}c_{zm}^2\). The suffix weight \(L_{j,b}\) for \(j\) remaining rows and at most \(b\) more nonzero masks satisfies
\[
 L_{0,b}=1,\qquad L_{j,b}=uL_{j-1,b}+vL_{j-1,b-1},\qquad L_{j,-1}=0 .
\]
At each row rotate between zero and nonzero masks with squared weights equal to the two terms. Within the chosen part use the binary tree of \(c_{zm}^2\) to prepare the private name and a mask, and apply the sign of \(c_{zm}\). Irrelevant zero-weight branches can use any unitary extension. Erase the temporary choices and counters reversibly from the masks. Reversibly list the occupied row addresses, padded to exactly \(T\) slots with mask zero. One query in a character answer state contributes its signed phase in each slot. Uncompute the list from the masks and apply one Walsh transform per raw triple. All counters and conditional rotations can be controlled by their polynomially many possible values. The \(O(n(T+1))\) integer suffix weights have polynomial bit length. Local tables have constant size. Polynomial-bit rotation compilation with exponentially small gate error adds exponentially small total variation. [Rotation synthesis](https://arxiv.org/abs/quant-ph/0505030) · [Integer preparation tables, query schedule and joint scores](../experiments/microscopic_output_from_signed_row_queries.py)

For a coarser private label, sum the integer squared heights for each entry and take integer square roots after scaling by \(2^{8n}\). Rounding a positive square root at this scale gives relative error at most \(2^{-4n}\). The normalized product vector changes by \(O(n2^{-4n})\) in norm. Projection contracts this error, and its retained norm tends to one in the claimed upper regime. The same construction and query count therefore apply to every summary in the table.

Coarsening \(z\) can only decrease \(\kappa\). In each merged group, apply Cauchy–Schwarz to every pair of columns \(y,y'\) of the square-root table. Equality holds precisely when the rows in each group have the same conditional distribution of \(y\). For the present printers this says exactly that the summary determines \(D\). Hence the 27 classes also give the coarsest deterministic summary attaining the full query threshold.

## Computing the constants and two exact-sampling controls

Let \(e_b=1\) on the bare printer and \(e_0=1+t,\ e_1=2\) on the decorated printer. For the two possible differences \(b\) put
\[
 A_b=e_b\sum_{r,h}t^{b(1-r)}(1+t^d),\qquad
 G_b=e_b\sum_{r,h}t^{b(1-r)}(1+t^{d/2})^2,\qquad d=b+{\bf1}_{r=h=0}.
\]
The path changes have odd parity when the closing pair passes. Thus \(B(x,y)=t(x^3+3xy^2)+3x^2y+y^3\) sums the two parity cases. The closing pad multiplicity cancels from the ratio, giving
\[
 \kappa_{\rm full}=1-\frac{B(G_0,G_1)}{8B(A_0,A_1)}.
\]
At \(t=0\) these fractions are \(697/1208\) and \(781/1304\). At \(t=2^{-256}\) each is smaller by a strictly positive amount below \(2^{-127}\). The checker evaluates the registered full fractions by both integer Walsh coefficients and this path sum. It encloses all partial-summary radicals by integer square root. At \(n=256,T=102\), the unnormalized projected raw product loses less than \(2^{-30}\) of its squared norm, while the projected full product retains less than \(2^{-24}\), for either printer. These finite figures describe that particular projection.

For an *exact* worst-switch quantum draw, condition the switch-averaged law on the positive event that all fields are \((2,2,2)\). The resulting true conditional raw distribution has false-to-true odds \(t^2\) on every bit. On this fixed label every degree-\(T\) squared amplitude has \(\mathbb E F\le T\) by the same square identity. Consequently an exact protocol requires
\[
 T\ \ge\ n\left[1-\tfrac18\left(\frac{(1+t)^2}{1+t^2}\right)^3\right].
\]
The rare conditioning matters for exact sampling. The vanishing-variation upper bound uses the unconditional binomial tail.

Classical whole-row queries have the *same* optimal expected cost for the raw and full exact tasks. Write \(p_0=\sum_zp(000,z)\). For every private \(z\), \(p(000,z)\) is the smallest entry of the row. With probability \(8p_0\) generate an independent fair raw triple without reading the signs and sample \(z\) with probability \(p(000,z)/p_0\). Otherwise read the signs and generate the translated residual with weights \(p(y,z)-p(000,z)\). The two branches sum to the exact joint law, with mean cost \(n(1-8p_0)\). Under a uniform switch, conditional on any classical transcript and output randomness, all unread corners remain independent and uniform. Thus the expected number of zero residual triples is at least one eighth of the expected number of unread rows. Its target mean is \(np_0\), proving worst-switch optimality. With a hard cap a fixed fraction below \(n(1-8p_0)\), the unread zero count stochastically dominates \(\operatorname{Bin}(n-T,1/8)\) under a uniform switch. Its lower tail and the true target's binomial upper tail give total variation \(1-e^{-\Omega(n)}\) on most switches. Capping the independent exact branches a fixed fraction above their mean gives exponentially good accuracy on every switch.

All rates here count coherent or classical access to a switched source with publicly known reference geometry. The existence of a polynomial passing generator for arbitrary inputs to the original verifier remains open. [Literal switched words, signed rotations and finite controls](../experiments/check_microscopic_output_from_signed_row_queries.py)
