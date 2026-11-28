# A short, computable seed for frustrated-triangle cluster sweeps

On the connected chain of \(k\) frustrated equality triangles at \(t=1/3\), an explicit generator for the initial defect positions recovers the polynomial active importance moment of independent starts. Both generating the starting word and evaluating the final spin-word probability take deterministic polynomial time given their inputs. The generator uses \(O(k(5/9)^{2s})\) fair seed bits at the first sweep count \(s\) satisfying \(k(1/3)^{2s}\le\ln k\). This matches the proved order of the minimum seed budget. The ordinary cluster sweeps use their usual additional randomness. [Active transition](cluster-recoloring-on-a-frustrated-cactus.md) · [Optimal count for unrestricted stored menus](seeded-defects-on-frustrated-triangles.md)

Put \(v=27/28,\ \beta=5/9,\ \gamma=2/9,\ v_s=v+(1-v)\gamma^s,\ \delta=\beta^s/v_s\) and \(w=k\beta^{2s}\). Let \(\bar Q\) start from independent uniform positions, and let \(Q\) use the generator below. At the specified time
\[
          1\le C(P,Q)/C(P,\bar Q)\le1+O(1/k).
\]
This comparison holds conditional on every mask of final singleton triangles, in the normalized \(P^2/\bar Q\) expectation for the moment ratio. It includes the all-singleton mask. With \(s\) supplied to the same uniform algorithm, the asymptotic seed budget is at most \((10\ln3/v+o(1))w/(v\ln2)\) bits. Its ratio to the sharp nonuniform lower bound is less than 12 asymptotically. A version initialized using \(k\) alone is given below.

## A small-bias ternary word in each block

Let \(L=\max(1,\lfloor\log_3(k+1)\rfloor)\) and \(m=\min(k,\max(1,\lfloor L/\delta^2\rfloor))\). Split the triangles into consecutive groups of at most \(m\). Use the least power \(q=3^r\ge m(k+1)^3\). Represent \(\mathbb F_q\) in a polynomial basis and let \(\ell:\mathbb F_q\to\mathbb F_3\) read the constant coefficient. Within one group of length \(a\), first consider uniform independent \(Y,Z\in\mathbb F_q\) and \(c\in\mathbb F_3\). Generate the defect positions by
\[
                         X_i=c+\ell(YZ^{i-1}),\quad 1\le i\le a.
\]
Use \(Z^0=1\), including \(Z=0\). Every position is exactly uniform because of \(c\). With \(\omega=\exp(2\pi i/3)\), every nonzero \(h\in\mathbb F_3^a\) satisfies
\[
            |\mathbb E\omega^{h\cdot X}|\le(a-1)/q\le\epsilon,\qquad
            \epsilon=(k+1)^{-3}.
\]
The character vanishes on averaging \(c\) if \(\sum_i h_i\ne0\). Otherwise average over \(Y\) at fixed \(Z\). The result is one when \(\sum_i h_i Z^{i-1}=0\) and zero otherwise, since multiplication by a nonzero field element permutes the field. The nonzero polynomial has at most \(a-1\) roots. This is the polynomial-evaluation construction for small bias over a finite alphabet. [Alon, Goldreich, Håstad and Peralta](https://doi.org/10.1002/rsa.3240030308)

## An inverse likelihood estimate on every mask

Condition on the set \(J\) of singleton triangles in this group and write \(b=|J|\). Given the initial position \(x_i\), the likelihood ratio for a visible position \(y_i\), relative to a uniform ternary symbol, is \(1+\delta(3{\bf1}_{x_i=y_i}-1)\). A final triple defect gives likelihood one. Let \(G(y)\) be the seed average of the product over \(i\in J\). Under uniform independent \(y_i\), \(\mathbb E G=1\). The Fourier expansion of each factor has constant coefficient one and its two nonconstant coefficients have modulus \(\delta\). Character orthogonality and the small-bias bound give
\[
 \mathbb E(G-1)^2
 \le\epsilon^2\sum_{h\in\mathbb F_3^J\setminus\{0\}}\delta^{2|h|}
 =\epsilon^2[(1+2\delta^2)^b-1].
\]
Here \(|h|\) counts nonzero coordinates. Exact uniformity of *each* seed position also gives a lower bound at each individual \(y\). Jensen's inequality for \(\ln G\) gives
\[
 G(y)\ge [(1+2\delta)(1-\delta)^2]^{b/3}
       =[1-3\delta^2+2\delta^3]^{b/3}\ge e^{-2b\delta^2}
\]
when \(\delta\le1/4\), as holds eventually at the specified time. Now \(1/G=1-(G-1)+(G-1)^2/G\). Hence on every mask
\[
              1\le\mathbb E(1/G)\le1+\epsilon^2 e^{4m\delta^2}
                                     \le1+(k+1)^{-2}
\]
for all sufficiently large \(k\), using \(m\delta^2\le L\le\ln(k+1)\). This controls the inverse likelihood even for masks whose probability under the target is exponentially small.

## Fair bits, sampling and exact density evaluation

The uniform field construction has \(S=3q^2\) seed triples per group. When \(3^a\le S\), one may use all \(3^a\) ternary words directly with zero character bias and set \(S=3^a\). Use \(b_0=\lceil\log_2(S(k+1)^2)\rceil\) independent fair bits per group and reduce their binary integer modulo \(S\). Every index has probability at least \((1-(k+1)^{-2})/S\). These rational weights sum to one, so the rounded density still has mean one over uniform visible symbols on every mask. The reciprocal expectation per group is at most \((1+(k+1)^{-2})/(1-(k+1)^{-2})\). Conditional on an entire mask the groups are independent and the squared-target tilt \(P^2/\bar Q\) gives uniform independent visible locations. The root and bridge factors cancel. Multiplying the bounds over at most \(k\) groups proves the moment ratio.

At the stated \(s\), \(w/\ln k\to\infty\), \(\delta\to0\), and \(v_s\to v\). The group count is \((1+o(1))k\delta^2/L\) and \(b_0\le(10+o(1))\log_2 k\), since \(q<3m(k+1)^3\le3k(k+1)^3\). This gives the stated seed factor. For a start chosen from \(k\) alone, take the first integer \(s_0\ge1\) such that \(k9^{-s_0}\le2L\), and use \(\beta^{s_0}/v\) in place of \(\delta\) when choosing \(m\). Eventually \(s_0\le s\le s_0+1\). This upper bound on the actual channel strength costs at most \(\beta^{-2}+o(1)\) times as many bits and the same moment comparison applies at time \(s\). All initialization thresholds in this version are rational or integer comparisons.

Represent a field element by \(r=O(\log k)\) trits. An irreducible modulus can be found uniformly by enumerating monic degree-\(r\) candidates and testing for factors of degrees at most \(r/2\). Even exhaustive monic trial division takes polynomial time in \(k\) since \(q\) is polynomial in \(k\). Successive field multiplications give all positions in a group. Set one failed edge at each named position, set every bridge satisfied and propagate a fixed root bit along a spanning tree. This constructs a legal minimum-error start from the seed.

For an endpoint spin word, read its triangle walls, bridge walls and root. For each group enumerate its \(S=O(k^8)\) triples and sum the product likelihoods using the exact binary-remainder multiplicities. Multiply these group densities by \(\bar Q\)'s evaluable spin probability. All factors are rational with polynomial bit length at the stated sweep count, and the separate group enumerations give polynomial time. Thus an exponentially long stored menu is unnecessary for either operation. The bound concerns the homogeneous active law of the frustrated triangle chain.

The checker verifies 160 field character bounds, 512 outcomes on 32 visible masks, and 576 complete spin probabilities against direct cluster updates, including binary seed rounding. At one million triangles the initializer using \(k\) alone generates the positions in 252 groups with 47,376 seed bits. The large example checks initialization. The exact density comparisons use two triangles. [Reproducer and generator](../experiments/explicit_frustrated_triangle_seeds.py)

    python3 -B experiments/explicit_frustrated_triangle_seeds.py
