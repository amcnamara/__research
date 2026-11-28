# Exact cold sampling on the signed XOR instances with a tempering barrier

On the connected degree-24 tripartite XOR family, the signed clauses suffice to sample the exact native law on every consistent signing at every rational weight \(0\le\eta\le1/64\), in expected polynomial bit time. A deterministic algorithm encloses its partition function to relative error \(\epsilon\). A uniform quantum circuit prepares the clean state
\[
  Z^{-1/2}\sum_x\eta^{V(x)/2}|x,V(x)\rangle
\]
to trace distance \(\epsilon\), in time polynomial in the printed length, the bit length of \(\eta\), and \(1/\epsilon\). All three constructions apply with probability tending to one over the scopes, simultaneously for every consistent signing. This includes the final native clause weight \(2^{-256}\) on the same instances where scalar tempering from the uniform level has exponentially small passing probability. The outputs here are the native old word and its loss. [Common-temperature barrier and physical obstruction](tempering-the-signed-native-xor-loss.md)

## Soundness at every distance

There are three classes of \(s\) variables, \(n=3s\) and \(r=24s=8n\) ternary rows. Independently in each class, a uniform balanced allocation assigns 24 row incidences to each site. The row matrix is \(D\). Let \(G\) contain zero and the three flips of two entire classes. Write \(d(x)=\min_{g\in G}|x+g|\). With probability tending to one,
\[
             |Dx|\ \ge\ (14/3)d(x) \qquad \text{for all } x.                 \tag{1}
\]
Consequently the kernel is exactly \(G\). Translation gives the bound relative to the four perfect words for every consistent right side.

For support size \(1\le k\le2n/25\), let \(b\) count touched rows. At a touched row, its number of incidences plus its parity is at least two. Thus \(2b\le24k+|Dx|\). Failure of the bound \(|Dx|\ge14k/3\) implies \(b\le u=\lfloor29k/2\rfloor\). For fixed support, the used row labels in a class with \(k_i\) selected sites form a uniform \(24k_i\)-subset. Their probability of lying inside a given \(u\)-set is at most \((u/r)^{24k_i}\). Independence, followed by unions over supports and row sets, bounds the failure probability at size \(k\) by
\[
 {n\choose k}{r\choose u}(u/r)^{24k}
 \ \le\ \left[e^{31/2}(29/16)^{19/2}(k/n)^{17/2}\right]^k .
\]
At \(k/n=2/25\) the bracket is below \(9/10\) even after replacing \(e\) by \(11/4\). For \(k\le\sqrt n\) the bracket tends uniformly to zero. Above \(\sqrt n\) sum the geometric tail.

For \(2/25\le\alpha=d(x)/n\le1/2\), choose a nearest representative and let \(p_i\) be its occupied fraction in class \(i\). In the independent row model each row fails with probability \((1-\prod_i(1-2p_i))/2\), at least \((1-(1-2\alpha)^3)/2\). Indeed two negative class means would admit a closer two-class flip, and arithmetic-geometric mean applies when all three are nonnegative. Conditioning on the three integer class totals costs at most \((r+1)^3\), since each binomial probability at its mean is a mode. Markov's inequality for \((2/5)^{|Dx|}\) now bounds the failure probability for this word by \((r+1)^3 F(\alpha)^r\), where
\[
 F(\alpha)=(5/2)^{7\alpha/12}\big[7/10+3(1-2\alpha)^3/10\big].
\]
Its logarithm is convex on the interval. For \(x=1-2\alpha\), the second derivative of \(\log(a+bx^3)\) is \(3bx(2a-bx^3)/(a+bx^3)^2\). At both endpoints \(2F(\alpha)^8<1\), as certified by raising the inequalities to powers 75 and 3 respectively. A union over all \(2^n\) words gives exponential decay on this distance range. Together the bounds prove (1). Equal-probability class flips give mean distance \(n/2\) over the four representatives, so the two ranges exhaust the cube. All three strict numeric inequalities use rational arithmetic in the checker. The previously established connectivity, distinct scopes, dual distance, far signing and common-temperature barrier therefore coexist with (1). [Regular family and far signing](uniform-packet-failures-on-redundant-xor-clauses.md)

## Sampling and counting from the printed input

Group the clauses by unordered scope and extract their signed parity equations. Gaussian elimination identifies the four centers from the right side. Fix numeric order to break ties. Join any two variables sharing a row, giving a simple graph of maximum degree 48. For a chosen center \(c\), write \(x=c+1_S\). A connected nonempty set \(C\) has activity
\[
 w(C)=\eta^{|D1_C|}\,\mathbf 1\{|C|\le |1_C+g|\ \text{for every }g\in G\}.
\]
The condition is hereditary. In fact it says \(2|C\cap g|\le |g|\) for each flip. Equation (1) bounds \(w(C)\le(\eta^{14/3})^{|C|}\le2^{-28|C|}\). At \(\eta=0\) a uniform center is already an exact draw. [Printed-packet extraction](native-loss-after-extracting-ternary-xor-packets.md)

A gas configuration is a collection of disjoint connected sets with no graph edge between them. They are exactly the components of their union \(S\). Each row meets at most one component. An allowed collection therefore has product weight \(\eta^{|D1_S|}\). The same gas and partition function \(Z_g\) apply at all four centers. Choose a uniform center and draw its gas by the bounded-degree perfect sampler, evaluating each component by its actual row parities. Keep the draw if \(c\) is the first nearest center to the emitted \(x\). Every \(x\) has exactly one assigned chart and its components are allowed there by heredity. Its unnormalized accepted mass is exactly \(\eta^{V(x)}/(4Z_g)\). This gives the signed law including its low-probability words. [Perfect sampler and polynomial cost](perfect-passive-sampling-on-the-signed-expander.md)

If \(|S|<n/3\) the chosen center is strictly nearest, since distinct centers are \(2n/3\) apart. Summing the activity bound over at most \(2^n\) larger unions and using \(Z_g\ge1\) gives
\[
 A=\Pr(\text{keep})=\frac{Z}{4Z_g}\ \ge\ 1-2^n 2^{-28n/3}\ \ge\ 1-2^{-8n}.   \tag{2}
\]
This makes the expected total sampling cost polynomial. It also gives a deterministic approximation scheme for \(Z\). For \(0<\epsilon\le1\) and \(\epsilon\ge8\cdot2^{-8n}\), enclose \(Z_g\) by its insertion ratios at per-ratio additive radius at most \(\epsilon/(16n)\). Each ratio and its lower endpoint are at least one, and its interval width is at most twice the radius. Multiplying the lower endpoint by \(4(1-2^{-8n})\) and the upper by four encloses \(Z\) with endpoint ratio at most \(e^{\epsilon/8}/(1-\epsilon/8)\le1+\epsilon\). For smaller \(\epsilon\), enumeration of \(2^n\) words is polynomial in \(1/\epsilon\). [Uniform estimates for all induced subgraphs](exact-chart-choice-from-small-insertion-ratios.md)

## Clean amplitudes

In the full gas, the probability of containing any particular component is at most its activity. Removing that component injects the configurations containing it into the full gas. A depth-first traversal with ordered ports encodes a rooted connected \(k\)-set by \(2(k-1)\) port choices. The probability of a component larger than \(b\) is consequently at most \(n\sum_{k>b}48^{2(k-1)}2^{-28k}\le n2^{-b}\). Use the least \(b\) with \(2^b\epsilon^2\ge256n\), capped at \(n\). Truncation is conditioning on the absence of larger components, so the two square-root probability states are within \(\epsilon/16\) in trace distance.

On the remaining vertex set \(U\), process its least site \(v\). Skipping it costs \(Z_{U-v}\). Taking a component \(C\ni v\) costs \(w(C)Z_{U\setminus N[C]}\). Here every partition uses the same globally defined, size-truncated activity restricted to its induced graph. There are at most \(1+\sum_{k\le b}48^{2(k-1)}\) options at a step. Compute each needed partition by successively removing its vertices and multiplying the deterministic insertion-ratio approximations. At budget \(\ell\) the per-ratio additive error is \(2^{-26-14\ell}\), at cost \(2^{13\ell}\operatorname{poly}(n,\ell,\mathrm{bits}(\eta))\). Choose \(\ell\) so that \(n^2 2^{-26-14\ell}\le\epsilon/64\). Since the exact and computed ratios are at least one, each partition estimate is within a factor \(e^{\pm\epsilon/(64n)}\). Normalizing each table doubles the log error. Multiplying its conditional probabilities along at most \(n\) steps therefore incurs at most \(\epsilon/32\) absolute log error on every supported history.

Prepare each rational table with positive square-root amplitudes using controlled binary conditional rotations. The sites, option order, partition estimates and cumulative masses are deterministic and computable in polynomial bit time. They can be computed reversibly on each branch and erased after the rotation. Standard finite-precision angles and gate synthesis can allocate total operator error \(\epsilon/16\) across the polynomially many gates. There is one history per component union, recoverable by traversing the least remaining site and its actual component until the graph is empty. Writing the union then erases this history reversibly. The multiplicative bound gives vector error at most \(e^{\epsilon/64}-1\) before gate-synthesis error. [Conditional-rotation construction of Grover and Rudolph](https://arxiv.org/abs/quant-ph/0208112)

Prepare the uniform center register, compute \(x=c+1_S\) in the defect register, and XOR the index of the first nearest center to \(x\) into the center label. On the ideal full gas, the component of the resulting vector with zero label is exactly \(\sqrt A\,|0\rangle\sum_x\sqrt{\pi_\eta(x)}|x\rangle\). Thus its trace distance to the target with clean ancillary register is \(\sqrt{1-A}\le2^{-4n}\). When \(8\cdot2^{-4n}\le\epsilon\) the sum of this error and the preceding three errors is less than \(\epsilon\). At smaller precision \(2^n\le(8/\epsilon)^{1/4}\), so enumeration and ordinary binary conditional rotations prepare the desired amplitudes directly within the same time bound. Finally append \(V(x)\) reversibly from the printed rows. This produces a uniform bounded-time circuit with no measurement required for chart selection. The cold circuit uses the signs to place amplitude in each phase directly. Preparation on arbitrary inconsistent signings and efficient generation of the full physical law require additional arguments.

On the connected 480-clause fixture, the minimum ratio of nonzero native loss to nearest-center distance is \(58/7\). All 32,768 words receive exactly one correct weight from 49,276 compatible chart words, including 12,004 assigned ties. On a separate regular six-site control, 61 distinct component histories and all 192 accepted squared-amplitude entries across three clause weights verify the clean-label calculation. Six partition enclosures check both precision regimes. The executable also calls the exact sampler 96 times. [Rational gate inputs, native sampler and reproducer](../experiments/sampling_cold_native_xor_phases.py)
