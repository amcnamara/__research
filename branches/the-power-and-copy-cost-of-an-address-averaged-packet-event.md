# Power and copy cost of an address-averaged packet event

Version 1.0, 29 November 2026 UTC. P versus NP research collaboration.

On the succinct packet ring, consider one observable. Choose a uniform circuit input \(y\) among \(N=2^m\) possibilities, use distinct replicas at that same address, and apply a fixed test to their observed data triples. The test may randomize. Its rule depends only on the data, without evaluating the circuit or changing the address distribution. A numerical oracle reports the probability of this event to within a factor of two, meaning the closed interval \([p/2,2p]\). This note prices the number of copies needed for this scalar to distinguish zero accepting inputs from one, and hence from any positive number of accepting inputs. Take \(m\ge1\). [Signed physical ring and exact local table](succinct-circuit-acceptance-in-the-full-native-partition.md) · [Same-address replication and finite half-power test](exact-local-gibbs-views-on-a-succinct-counting-ring.md)

On all three prints the distribution \(A\) at an active address is uniform on eight triples. The distribution \(I\) at an inactive address satisfies
\[
 \frac{I(z)}{A(z)}=\frac{r(z)}R,\qquad
 r(z)=\frac{W(z\mathbin{\mathrm{xor}}1)}{W(z)},\qquad R=\mathbb E_A r.
\]
Copies are independent conditional on the circuit output at \(y\). The earlier physical calculation sums out the actual bridge bits, both free-anchor orientations when present, and all omitted private bits. To expose \(d\) replicas in the same indexed ring, add \(\lceil\log_2 d\rceil\) ignored inputs to the circuit when \(d\ge1\), and use distinct suffixes for the observations. The marginal of a complete list of data triples at a specified \(y\) is directly computable. The address average in the present observable retains the unknown accepting count.

### The exact contrast required

For an event on \(d\) copies, let \(\alpha\) and \(\beta\) be its probabilities under \(A^d\) and \(I^d\). With \(H\) accepting inputs the reported quantity is an estimate of
\[
     p_H=\beta+\frac{H}{N}(\alpha-\beta).
\]
The supports of both laws are full. A nonempty active-enriched event separates the two closed answer intervals at \(H=0,1\) exactly when \(p_1>4p_0\), or
\[
                    \alpha/\beta>1+3N.
\]
Equality admits a common answer. An inactive-enriched event cannot separate the two intervals in the opposite order since \(p_1\ge(1-1/N)p_0\). This necessity concerns separation from this single numerical answer. For a general two-sided approximation factor \(c>1\) the active-enriched threshold is \(1+(c^2-1)N\).

### Sharp prices at fixed active power

Use natural logarithms in the probability estimates below. Write \(L=\log R\), \(X=\log r(z)\) under \(A\), \(\sigma^2=\mathbb E_A X^2\), and \(S_d=\sum_{i=1}^d X_i\). Complementing the first coordinate sends \(X\) to \(-X\) under \(A\). Assume a fixed nonconstant positive table. Then \(\sigma>0\) and \(L>0\) by strict convexity. In the constant case \(A=I\) and no number of copies separates the answers.

At prescribed power \(0<\alpha<1\), the optimum accepts the lowest \(S_d\) values first, randomizing at the last occupied value to obtain the specified power. Transferring a fixed amount of active acceptance mass from a higher to a lower likelihood can only decrease its inactive cost. This is the finite Neyman–Pearson argument. It also maximizes \(\alpha/\beta\) subject to an active power floor, since the mean likelihood on the lowest fraction is nondecreasing with that fraction. [Neyman and Pearson, 1933](https://www.phys.ens.psl.eu/~nadal/Cours/MVA/Doc/Papers/Decision/StatTests/Neyman_Pearson_MostEfficientTests_1933.pdf)

At \(\alpha=1/2\), reciprocity splits the \(S_d=0\) ties and gives the exact optimum
\[
          \beta_d^*(1/2)=\frac{\mathbb E_A e^{-|S_d|}}{2R^d}.
\]
The finite identity and its likelihood test were independently obtained in the local-view work. The multiple-copy correction is of order \(d^{-1/2}\). Here is an elementary proof, using the half-sum argument of the local-view author. For even \(d=2n\), symmetry gives \(S_d\) the law of the difference of two independent copies of \(S_n\). A fixed central interval of length \(O(\sqrt n)\) contains at least half the mass by Chebyshev's inequality. Split it into unit bins. Cauchy–Schwarz gives probability \(\Omega(1/\sqrt n)\) that both sums occupy the same bin, where their difference costs at most one. An additional bounded increment gives the lower bound for odd \(d\). For the upper bound choose a nonzero symmetric pair of values \(\pm u\) of \(X\). Except with exponentially small probability, a positive fraction of the observations belong to that pair. Conditional on their positions and the other values, their sum is a translate of a fair binomial on spacing \(2u\), with largest probability \(O(1/\sqrt d)\). The sum of \(e^{-|s|}\) over such a progression is uniformly bounded over all translates. Consequently
\[
        \beta_d^*(1/2)=\Theta(R^{-d}/\sqrt d),\qquad
        d_*(m,1/2)=\frac{m\log 2-\tfrac12\log m}{L}+O(1).
\]
Here \(d_*\) is the least integer permitting disjoint factor-two answers. The constants can depend on the fixed printer and activity. No lattice assumption on the logarithms is needed.

For any other fixed \(0<\alpha<1\), let \(z_\alpha=\Phi^{-1}(\alpha)\) and \(n=m\log 2/L\). The corresponding price is
\[
         d_*(m,\alpha)=n+\frac{\sigma z_\alpha}{L}\sqrt n
                             -\frac{\log n}{2L}+O(1).
\]
Indeed, Berry–Esseen on the bounded alphabet puts the lower quantile of \(S_d\) at \(t_d=\sigma z_\alpha\sqrt d+O(1)\), since the normal density is positive there. Each unit interval has mass \(O(d^{-1/2})\). Summing below the quantile with the likelihood factor \(e^{S_d}\) gives an upper bound \(O(e^{t_d}/\sqrt d)\) for the truncated expectation. For a sufficiently large fixed \(B\), the interval \([t_d-B,t_d-1]\) has mass at least a constant times \(d^{-1/2}\). Its corresponding normal interval mass exceeds twice the Berry–Esseen error, and the whole interval is accepted. Thus \(\log(\alpha/\beta_d^*)=dL-\sigma z_\alpha\sqrt d+\tfrac12\log d+O(1)\). Solving the strict interval condition gives the formula, including its sign. This specializes classical iid likelihood testing to the two physical probability intervals. [Berry–Esseen theorem and proof](https://www.math.uci.edu/~rvershyn/papers/berry-esseen.pdf)

### Rare events and the exact integer endpoint

For any nonempty randomized event its inactive-to-active ratio is the conditional average of \(e^{S_d}/R^d\) over its accepted active mass. Put \(r_*=\min_z r(z)\). The largest possible active-to-inactive ratio is exactly \((R/r_*)^d\), attained by requiring one minimizing triple in every observed copy. Its active mass is \(8^{-d}\). With no active power floor, the exact minimum copy count is therefore
\[
        \min\{d\ge1:(R/r_*)^d>1+3\cdot 2^m\}.
\]
The comparison uses integers after clearing denominators. The positive rational \(p_0\) for this particular word and the threshold between zero and one can be written with polynomially many bits at fixed activity and \(d=O(m)\).

At \(t=2^{-256}\) the minimizing triple is \(001\) in the little-endian table order on the raw, bare and decorated prints. The table shows exact minimum counts. In each entry the first number requires active power at least one half and the second allows any positive power.

| Circuit input bits | Raw | Bare | Decorated |
| --- | --- | --- | --- |
| 502 | 2, 1 | 3, 1 | 2, 1 |
| 1000 | 4, 2 | 4, 2 | 4, 2 |

There is also an interpolation between constant power and the rarest useful event. For \(\alpha_d=e^{-ad}\), \(a>0\), put \(a_*=-\log A(r=r_*)\). For \(0<a<a_*\) let
\[
   y_a=\min_{\nu:D(\nu\Vert A)\le a}\mathbb E_\nu \log r .
\]
Then \(d^{-1}\log(\alpha_d/\beta_d^*(\alpha_d))\to L-y_a\). To see this, group observations by their eight integer symbol counts. Up to polynomial factors in \(d\), a type of frequency \(\nu\) has active mass \(e^{-dD(\nu\Vert A)}\) by the multinomial bounds. For fixed small \(\epsilon>0\), types with mean below \(y_a-\epsilon\) have total mass \(o(\alpha_d)\) by compactness. Types with mean below \(y_a+\epsilon\) have more mass than \(\alpha_d\) for large \(d\). For the latter assertion, mix a minimizing distribution slightly toward \(A\) to get divergence strictly below \(a\), then round to a type. Any test of power \(\alpha_d\) must pay at least \((\alpha_d-o(\alpha_d))e^{d(y_a-\epsilon-L)}\) under \(I^d\), and a lowest-likelihood event pays at most \(\alpha_d e^{d(y_a+\epsilon-L)}\). At \(a\ge a_*\) the minimizing words have enough probability even at finite \(d\), so the maximum contrast \((R/r_*)^d\) is exact. At \(a=0\), the specified power \(e^{-ad}\) is one and the contrast is one. The fixed subunit power calculation above applies separately. [Hoeffding on multinomial likelihood tests](https://repository.lib.ncsu.edu/bitstreams/62ed28a7-9162-4fe5-bb1b-3466da1c39f0/download) · [Finite power controls](../experiments/check_power_tradeoff_on_a_reciprocal_packet.py)

### Counting individual data-bit reads

Allow a classical test to adaptively read up to \(b\) individual data bits in at most \(j\) copies at the same address, with arbitrary private random coins. Define \(U_0=1\) and
\[
       U_k=\max_{|M|=k,v}\frac{R}{\mathbb E_A[r(z)\mid z_M=v]},
                  \qquad 1\le k\le3.
\]
For any deterministic leaf, the observations in each touched copy specify a subcube. Independence across copies gives its contrast as the product of its individual subcube contrasts. The bound persists after mixing leaves and random seeds, since an event contrast is a weighted average of leaf contrasts with inactive weights. Conversely an event requiring a list of prescribed subcubes realizes that product. Hence the exact maximum is
\[
   \max_{\sum n_k\le j,\ \sum k n_k\le b}\prod_{k=1}^3 U_k^{n_k}
\]
over nonnegative integer counts. This is a classical adaptive-read statement restricted to the data coordinates of the replicated address.

At the registered activity all three rational tables have \(U_2<U_1^2\) and \(U_3<U_1^3\). A first-site bit equal to one attains \(U_1\) in each case. With at least \(b\) copies, one bit in each fresh copy therefore achieves \(U_1^b\). No classical adaptive choice of bit indices improves it. With only \(j\) copies the displayed integer optimization retains the tradeoff. [Optimal readout and copy-price calculator](../experiments/optimal_address_averaged_packet_event.py) · [Adaptive bit-read controls](../experiments/check_rare_events_after_adaptive_data_bit_reads.py)

The calculator also returns an exact rational optimum for a prescribed rational active power by sorting sufficient likelihood values and choosing a tie probability. The product histogram has at most \(\binom{d+7}{7}\) types. At fixed physical weights its denominators and counts have polynomial bit length in \(d\). [Literal weights, sorted events and exact endpoint tests](../experiments/check_optimal_packet_event_readout.py)

A uniform polynomial-time quantum factor-two estimator of the specified sharp event probability on all indexed images would put CircuitSAT in BQP by the interval comparison above. The source reductions use input length polynomial in the circuit description. Under the additional external premise \(P=BQP\), such an estimator would imply \(P=NP\). The scalar estimator and the project's conditional implication remain open.
