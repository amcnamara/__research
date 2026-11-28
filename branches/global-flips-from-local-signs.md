# Global flips assembled from local edge signs

Use the degree-nine bipartite expander with \(n=2s^2\) raw sites, \(4\mid s\). Its edges join the two layers of the square Margulis graph by the matrix \(A+I\). A hidden balanced word \(h\) gives each edge the sign \(h_u\oplus h_v\). Print the two padded implications for that sign, so \(m=9n\) and the failed-clause count \(f_h(x)\) is the edge boundary of the support of \(x\oplus h\). The passing event \(G\) is \(f_h(x)<\xi m/2\), with the original NO gap \(\xi\le1/2\). [Graph, encoding and fixed-strength estimates](passive-escape-on-a-signed-expander.md)

Consider \(R\) candidate flip masks. For each mask its coordinate at \(v\) is an arbitrary function of the unsigned input, its position and the signs on edges with at least one endpoint within graph distance \(d\) of \(v\). These local functions are specified before choosing \(h\). After the signs have been printed, the resulting masks are fixed. At each step an invariant raw kernel may use the current word, all signs and the full physical law in choosing among the moves \(x\mapsto x\oplus a\). Allow nonreversible and time-inhomogeneous kernels. Any fixed legal physical layout independent of the hidden signs is permitted as public data.

Write \(V_t=1+9(8^t-1)/7\) and \(L=\min(n,2V_{d+1})\). If
\[
                  2R e^{-n/(32L)}+e^{-n/9216}<1,                         \tag{1}
\]
then for all sufficiently large \(n\) there is a balanced \(h\) for which, starting from zero at the original strengths,
\[
      \Pr_0(\text{visit }G\text{ by time }T)\le T2^{-n},\qquad
      C(\pi,Q_T)\ge 2^{n-2}/T.                                           \tag{2}
\]
Here \(Q_T\) may report any visited word through time \(T\) and use any conditional physical completion. For fixed \(d\) the result permits exponentially many candidate masks. For polynomial \(R\) it holds throughout \(8^d\log n=o(n)\). For a fixed radius, a listed polynomial menu of efficiently evaluable local rules admits a deterministic polynomial-time construction of the signing. An additional \(b\) sign-dependent advice bits selecting a library can be included by replacing \(R\) by \(2^bR\). The sign-derived spanning-tree update recovers a passing word when a common root orientation can be propagated through the graph. [Unsigned libraries and tree control](unsigned-move-menus-on-a-hidden-gauge.md)

## Pairing the gauge bits

Assign independent fair bits \(z_i\) to the \(n/2\) base sites. Set \(h_{i,0}=z_i\) and \(h_{i,1}=1-z_i\). Every draw is balanced. The \(n/2\) identity-matching edges always have sign one. Every other edge either has this same form or joins independent matching pairs and has a fair sign. Thus \(\mathbb E f_h(0)\ge5n/2\). For any specified signed-local mask \(a\), put \(I_v={\bf1}\{h_v\ne a_v\}\). Complementing every \(z_i\) keeps all signs and the whole mask fixed and complements every \(h_v\). Consequently \(\mathbb E I_v=1/2\) at every position. A seed \(z_i\) can occur in the computation of \(I_v\) only when one of the two matching endpoints is within distance \(d+1\) of \(v\). The number of such \(v\) is at most \(L\).

For independent seeds and nonnegative functions \(g_v\) of them, if each seed occurs in at most \(L\) functions, repeated Hölder gives
\[
            \mathbb E\prod_v g_v\le\prod_v(\mathbb E g_v^L)^{1/L}.
\]
Integrate one seed at a time. Use exponent \(L\) for each incident factor and supply constant factors of one for the missing incidences. The conditional \(L\)-norms can then be integrated in the same way for the next seed. This is the established concentration estimate for read-\(L\) families. [Gavinsky, Lovett, Saks and Srinivasan](https://arxiv.org/abs/1205.1478)

Apply the inequality to \(g_v=\theta^{I_v/L}\). With \(\theta=5/3\), the upper tail at \(5n/8\) has probability at most \(\exp[-nD(5/8\Vert1/2)/L]\le e^{-n/(32L)}\), by \(D(q\Vert1/2)\ge2(q-1/2)^2\) in nats. The same holds for \(1-I_v\). For \(f_h(0)\) each seed touches at most 18 edge indicators. Use \(\theta=31/33<1\) with exponent \(1/18\). The product of the edge means of \(\theta^{h_u\oplus h_v}\) is at most \(\theta^{n/2}((1+\theta)/2)^{4n}\). The probability of falling below \(39n/16\) is at most \(\exp[-4nD(31/64\Vert1/2)/18]\le e^{-n/9216}\). The guaranteed identity matching provides room for a whole inner ball even at \(\xi=1/2\). By (1) a single balanced gauge therefore satisfies
\[
       f_h(0)\ge39n/16,\qquad
       3n/8\le |a\oplus h|\le5n/8\quad\text{for all its masks}.          \tag{3}
\]

## Physical probability of a first exit

Use the inner ball \(|x|<n/48\). Flipping a raw bit can change at most nine edge violations, so (3) gives \(f_h(x)>39n/16-9n/48=9n/4\) throughout the ball. For any first exit \(y=x\oplus a\), regardless of the preceding flips, \(|y|\ge n/48\) and \(|y\oplus h|\in[n/3,2n/3]\). If \(q=|y\oplus h|/n\), the centered-indicator spectral bound gives
\[
          f_h(y)\ge (8-5\sqrt2)\,nq(1-q)\ge n/5 .
\]
Here the doubled graph's second largest adjacency eigenvalue is at most \(1+5\sqrt2\). The identity edges and edge multiplicities enter the degree-nine Laplacian. [Doubled graph spectrum](passive-escape-on-a-signed-expander.md#a-regular-bipartite-source-with-an-exact-loss-profile)

Let \(S=\{y: |y|\ge n/48,\ f_h(y)\ge n/5\}\). At original fixed strengths the physical two-chart bound gives
\[
      W(y)/W(0)\le B^N[\lambda^{|y|}+2^N(2\lambda)^{f_h(y)}],
      \qquad N\le11n,\quad B<2^{1/16},\quad \lambda\le2^{-96}.
\]
For the passive contribution, use
\[
   \sum_{|y|\ge n/48}\lambda^{|y|}
      \le 2^{-88n/48}(1+2^{88}\lambda)^n
      \le 2^{-88n/48+n/64}.
\]
For the active contribution sum over at most \(2^n\) words. Hence \(\pi_X(S)/\pi_X(0)\le 2^{-217n/192}+2^{-101n/16}\le2^{-n}\) for large \(n\). The domination \(\delta_0\le\pi_X/\pi_X(0)\) persists under every actual step kernel preserving \(\pi_X\). Every trajectory visiting \(G\) crosses \(S\) first. A union bound proves the hit estimate in (2). The physical YES bound \(\pi_X(G)\ge1-0.55^N>1/2\) and Cauchy–Schwarz on \(G\) give the full moment claim. [Clamped physical inequality and passing mass](unsigned-move-menus-on-a-hidden-gauge.md#first-exit-from-the-passive-ball)

The same shell bounds the first gap of a polynomial-norm Hamiltonian with these signed-local flip supports and a ground-state raw law between \(\pi_X/B_0\) and \(B_0\pi_X\) pointwise. The cut-vector calculation gives \(\|H\|B_0\,2^{-n/2}/(1-B_0\,0.55^N)\) when the denominator is positive, with arbitrary ancillary registers. [Variational calculation](unsigned-move-menus-on-a-hidden-gauge.md#ground-state-gaps-for-a-signing-independent-transition-graph)

## Choosing the signing deterministically

For one upper-tail test denote its indicators by \(J_v\), its threshold by \(t\), its positive tilt by \(\theta\), and its read bound by \(l\). This also covers the low-loss test using \(\theta<1\). After fixing a prefix \(\rho\) of the fair matching seeds, let \(m_v(\rho)=\mathbb E[\theta^{J_v}\mid\rho]\). The positive quantity
\[
      H(\rho)=\left[\theta^{-t}\prod_v m_v(\rho)\right]^{1/l}
\]
is at least one at a bad leaf. At the root it has the exponential bounds above. For a next bit value \(b\), define the rational multiplier
\[
      A_b=1+\frac1l\sum_v\left(\frac{m_v(\rho b)}{m_v(\rho)}-1\right).
\]
At most \(l\) ratios change. Arithmetic-geometric mean on those ratios padded by ones gives \(H(\rho b)\le H(\rho)A_b\), and \((A_0+A_1)/2=1\). Initialize each test with a rational upper bound on \(H(\varnothing)\), then multiply it by its \(A_b\) on each chosen bit. Choose the child minimizing the sum of these rational bounds. Their sum never increases.

For fixed \(d\) and polynomial \(R\), initial bounds \(2^{-\lfloor n/(32L)\rfloor}\) for each mask direction and \(2^{-\lfloor n/9216\rfloor}\) for the zero-word loss sum to less than one for all sufficiently large \(n\). At the leaf every test passes. Each conditional mean can be obtained by enumerating the still-free matching bits in a single local neighborhood, of bounded size at fixed radius. The edge means for \(f_h(0)\) use at most two bits. All multipliers have polynomial bit complexity, as do their products over \(n/2\) steps. This constructs the promised signing without enumerating all masks' joint output laws.

The checker verifies 132 coordinate marginals, 558 conditional Hölder inequalities by exact enumeration, and 270 rational updates of the deterministic estimator. It tests two radii and a common-root control that recovers a full gauge when the radius covers the graph. On the 128-site fixture it checks every one of 22 reachable inner words and 152 distinct first exits for a 12-mask signed library against the literal clauses. [Checker](../experiments/local_sign_flip_masks.py)

    python3 -B experiments/local_sign_flip_masks.py
