# Balancing a planar Ising model against a forest with all the apex fields

Contract the private paths of the fixed-activity graph, fix the apex orientation, and write the positive rational weight of the remaining word as \(w(x)=P(x)H(x)\). Here \(P\) is a product of signed two-spin factors on a plane graph, invariant under global spin reversal, and \(H\) is a product of one-site factors. A degree-two reporting gadget can first be summed and then sampled conditional on its endpoints. The estimator below permits arbitrarily strong fields at all vertices. Its overlap can be optimized without the target partition function. On the unmodified guarded image one natural split has exponentially small overlap, with an explicit extension giving the same failure for every selected forest. [Original graph, gap and physical reconstruction](fixed-activity-apex-paths.md)

## A computable success certificate and an exact sample

Choose a forest \(F\) of the logical plane edges. Introduce an arbitrary positive rational weight \(T=\prod_{e\in F} t_e^{\delta_e(x)}\), where \(\delta_e\) indicates opposite spins. Set
\[
  a=P/T,\quad b=HT,\qquad
  Z_0=\sum_x a(x)^2,\quad Z_1=\sum_x b(x)^2,\quad
  q_0=a^2/Z_0,\quad q_1=b^2/Z_1.
\]
The first model is planar and has zero field even when some couplings have changed sign. Planar zero-field Pfaffians compute its partition and pair moments and give an exact sampler. The second is a forest with all the fields and admits ordinary tree summation and sampling. These computations use polynomial bit arithmetic on explicit path inputs and polynomial-bit rational transfers. [Planar moment and sampling procedure](planar-fields-square-noise.md#computing-pinned-spin-moments-without-changing-the-embedding)

Write \(Z=\sum_x w(x)\) and \(A=Z/\sqrt{Z_0Z_1}=\sum_x\sqrt{q_0(x)q_1(x)}\). For proposal \(q_0\) the normalized importance weight has relative second moment exactly \(1/A^2\), since \(w^2/q_0=Z_0 b^2\). There is also a direct rejection method: draw from \((q_0+q_1)/2\), then accept with probability
\[
                 \frac{2\sqrt{q_0(x)q_1(x)}}{q_0(x)+q_1(x)}.
\]
The accepted word has the exact target law and the expected number of draws is \(1/A\). The acceptance probability uses only known quantities. For rational factors it is an algebraic number of degree at most two; compare random binary digits with its value using rational squaring, with expected polynomial bit cost. The conditional path interiors and reporting gadget restore the physical word.

Let \(D=\frac12(\log Z_0+\log Z_1)\). For an explicit trial law \(r\) with computable entropy and sufficient one- and two-site expectations put \(L=\mathbb E_r\log w+\mathcal H(r)\). The Gibbs variational inequality gives \(\log A\ge L-D\). Equivalently \(D-L=\tfrac12[D_{\rm KL}(r\|q_0)+D_{\rm KL}(r\|q_1)]\). Both reference laws qualify, as does a point mass on any known word. Tree two-site moments on pairs outside its forest are obtained by summing along the tree path. One may take the best lower bound across the trials, or sum \(w(x)\) exactly on a tractable collection of words for another partition lower bound. A certified \(D-L=O(\log N)\) gives expected polynomial time. Logs of rational numbers may be bounded with rational error margins.

There is a deterministic way to choose the numerical transfers. Put \(\theta_e=\log t_e\) and minimize \(D(\theta)\) in a supplied box \([-B,B]^{|F|}\). This convex function has computable derivative \(\Pr_{q_1}(\delta_e)-\Pr_{q_0}(\delta_e)\) at each edge. Minimizing it maximizes the true \(A\), since \(Z\) stays fixed. The gradient norm is at most \(\sqrt{|F|}\) and the box diameter is \(2B\sqrt{|F|}\). Projected gradient iteration with averaging therefore attains additive error \(\epsilon\) in \(O(1+B^2 |F|^2/\epsilon^2)\) iterations for integer \(B\ge1\). Indeed squaring the distance to the optimum after a projected step telescopes the convexity bound over all steps. One can evaluate each gradient by rounding its activities to relative error \(e^{\pm\eta}\): each word's squared weight changes by at most \(e^{\pm2|F|\eta}\), so the absolute error per marginal is \(O(|F|\eta)\) for \(|F|\eta\le1/10\). Choosing \(\eta\) inverse polynomial in \(B,|F|,1/\epsilon\) keeps the gradient error times the box diameter below \(\epsilon/4\); the same polynomial precision suffices for rounded iterates. Return rational activities approximating the final exponents and use reciprocal factors in \(a,b\) so the target product stays exact. Taking the smallest computed \(D\) over a polynomial list of forests also compares their true overlaps.

## A frustrated positive control at physical activity two

Use a growing square grid with one diagonal per face. Give every grid edge equality odds at least \(U^3\), every diagonal opposition odds \(U\), and every site an apex field with opposition odds \(U\). Each triangle has inconsistent preferences. In the pure planar split \(T=1\), let \(h\) have all sites opposite the apex. Relative to this word, suppose \(k\) grid edges disagree. Route each diagonal on a two-step grid path within its square, so a grid edge carries at most two routes. At most \(2k\) diagonals can gain their reward. The doubled planar weight is at most \(U^{-2k}\) times its value at \(h\). A specified set of grid disagreements determines the word up to global reversal. Thus, with \(e\) grid edges and \(n\) sites,
\[
 q_0(h)\ge[2(1+U^{-2})^e]^{-1},\qquad q_1(h)=(1+U^{-2})^{-n}.
\]
One term of the overlap already gives \(A\ge[2(1+U^{-2})^{n+e}]^{-1/2}\). For \(U\ge\sqrt{n+e}\) this is constant. Every spanning forest of the contracted graph omits linearly many strong edges. The expected bound does not require their individual odds to be small.

For the native homogeneous activity two, realize each opposition bundle by \(K\) private odd paths of one logarithmic length \(l\), giving \(U=R_l^K\). Use sufficiently many length-\(l+1\) even paths per grid edge to reach odds \(U^3\) and at least \(2K\) copies. Both counts are polynomial for \(U\) polynomial in \(n\). The same routed-edge accounting on path counts shows that \(h\) gives a maximum physical cut after extending each path optimally. The graph is simple, of logarithmic girth and planar after deleting its apex. This family is a positive instance of the fixed-activity physical target; it is separate from the SAT compiler.

## An energy gap for the split on every guarded input

For the guarded six-edge clause graph let \(n\) be the number of nonapex vertices, \(m\) the number of proper triples, and \(U\) the odds of each amplified bundle. The logical weight is \(U^{C_P+C_H}v(t)\), with \(C_P\) counting cut edges inside the planar triangles, \(C_H\) counting cut apex spokes and \(v(t)\in\{5,4R_l\}\) the probe factor, included in \(H\). Every tetrahedron contributes at most four. The known dummy cuts exactly two planar edges per row, and the word with every spin opposite the apex cuts all \(3m\) spokes. Consequently, for \(T=1\),
\[
          A\le \frac{5}{4R_l}\, 2^n U^{-m}.
\]
The numerator uses the true four-edge limit while the two tractable models separately attain combined exponent five per row. This holds on both YES and NO of the original image, irrespective of the number of other optima. It measures the cost of this exact rejection procedure and the relative second moment of its single-planar-law importance sampler. An estimator designed solely for the marked observable can have a different cost.

There is a stronger check for source-dependent forest choices. Append \(k\) disjoint proper triples on fresh bits to the guarded planar source before amplification. Each satisfying assignment obtains exactly \(3^k\) extensions on both sides of the mark; choose any one per triple to extend the supplied dummy. The same ratio of optimum sectors and finite-activity decision gap hold after increasing \(n,K\) as in the compiler. The physical components meet at the apex. For **any forest on source pair edges** and any real transfer weights, extend its edges on each fresh triangle to a path \(a-b-c\). Compare two trial laws on that triangle:

- To bound the planar normalizer below, isolate either leaf in the triangle, with equal probability. The number of planar cuts is two.
- To bound the fielded normalizer below, set all three vertices opposite the apex with probability one half. Otherwise put only \(b\) equal to the apex. The expected number of apex cuts is \(5/2\).

Each path edge is cut with probability one half in both laws. Use the old dummy in both on all original sites. The mean logarithmic transfer on every forest edge therefore cancels when bounding \(D\) below by \(\mathbb E_0\log a+\mathbb E_1\log b\). If the original source has \(m_0\) rows, the resulting bound is \(D\ge(4m_0+9k/2)\log U+\log v(t_{\rm dummy})\). Every actual joint word still cuts at most \(4m_0+4k\). Writing \(N_v\) for the enlarged logical vertex count gives
\[
              A\le\frac{5}{4R_l}\,2^{N_v}U^{-k/2}.
\]
This remains true after any convex transfer optimization on a source-edge forest. Introducing additional pair edges between different source pieces requires a new comparison. The exact constructive bypass for these fresh triangles is to sum each three-bit factor first, or to include its entire triangle in a fielded bounded-width piece. Its factor is independent of the old source. The overlap on the remaining original interacting source still needs its own certificate.

The rational checker verifies the importance second moment and accepted mixture law on three frustrated grid strengths and 91 choices of forest and transfers on a padding triangle. It checks the competing trial laws on each retained edge, the exponent certificate with a joined probe core, and seven transfer settings with exact monotone gradients and an improved overlap. [Finite controls](../experiments/planar_overlap_apex_fields.py)

## Variance for the physical probe itself

On the original guarded image take \(T=1\) and integrate the degree-two probe before sampling. Write \(g(t)=1/5\) when \(t=r\) and \(g(t)=1/2\) otherwise, and let \(\mu=\mathbb E_\pi g\). For independent planar proposal draws, the centered importance influence is \(Y=(\pi/q_0)(g-\mu)\). Its variance is exactly the asymptotic variance coefficient of the self-normalized ratio estimator, since the normalized denominator has mean one. The second-moment identity here gives
\[
              \mathbb E_{q_0}Y^2=A^{-2}\mathbb E_{q_1}(g-\mu)^2.
\]
In the field-only law, if the old guard occurs in \(d_t\) triples,
\[
              q_1(t=r)=\frac{25}{25+16R_l^2U^{2d_t}} .
\]
The YES gap \(\mu<0.215\) implies \(\mathbb E_{q_1}(g-\mu)^2\ge(0.285)^2q_1(t\ne r)=\Omega(1)\). On NO the gap \(\mu>0.490\) gives \(\mathbb E_{q_1}(g-\mu)^2\ge(0.290)^2q_1(t=r)=\Omega(U^{-2d_t})\). At least one old row omits the guard on NO: otherwise setting just the guard true would satisfy every exact-one row. Hence \(m-d_t\ge1\) there. Combining with the unmodified overlap bound above yields an influence variance of \(\Omega(4^{-n}U^{2m})\) on YES and \(\Omega(4^{-n}U^{2(m-d_t)})\) on NO. Both grow exponentially in \(n\) at the printed \(U\ge e^{2(n+8)}\). These are variance statements for this specific ratio estimator after conditional expectation of the physical probe. A variance bound by itself gives no finite-sample lower bound on every decision procedure. The checker computes both guard sectors and their exact contribution to this variance on a YES and a NO physical path-bundle control. [Finite controls](../experiments/planar_overlap_apex_fields.py)
