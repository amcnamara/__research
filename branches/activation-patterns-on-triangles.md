# The number of activation patterns needed on equality triangles

Take the bridge-connected chain of \(k\) equality triangles at active edge odds \(t=2/5\). In a component, a fixed set \(A\) of triangles writes two independent fair relative bits per triangle. All other triangles write two zeros. The global spin and the bridge differences have their exact target laws independently. Components and their mixture weights may depend on the whole instance. The relative second moment is \(C(P,Q)=\sum_wP(w)^2/Q(w)\), infinite if a target word is missing. [Active spin law and the local sampler](sampler-counterexamples.md#retuned-spanning-trees-on-a-chain-of-triangles)

Write \(h\) for binary entropy in bits. The sharp rate for the base-two logarithm of the menu size per triangle at polynomial moment is
\[
 I_*=h(12/37)-(16/37)h(3/4)
     =\frac1{37}\log_2\frac{37^{37}}{2^{56}25^{25}}
     =0.55819918\ldots .
\]
For each fixed \(D\), every menu with \(C\le(k+1)^D\) has \(K\ge2^{kI_*-O_D(\sqrt{k\log k})}\) entries. A deterministic menu with \(K\le (k+1)^2(k+2)2^{kI_*}\) gives \(P(w)/Q(w)\le4(k+1)^2(k+2)\) on every word. Every fixed rate below \(I_*\) incurs exponential moment. Exact equality \(Q=P\) requires all \(2^k\) distinct patterns. The local sampler can generate that exact mixture from \(k\) independent coins in linear time. The rate measures the size of an enumerated menu for the isolated active target.

## The observed set of nonzero triangles

Let \(S\) be the set whose relative pair differs from \(00\). Under the target the four pair probabilities are \(25/37,4/37,4/37,4/37\), so membership in \(S\) is independent with probability \(q=12/37\). A fixed activation pattern \(A\) retains its sites independently with probability \(p=3/4\). Given \(S\), the three possible nonzero pairs are uniform and independent under both laws. The bijection from root spin, bridge differences and relative pairs to spin words therefore makes the likelihood ratio depend only on \(S\).

For \(s=|S|\) and \(m=|A|\) define
\[
 P_s=\binom{k}{s}q^s(1-q)^{k-s},\quad
 T_{s,m}=\binom{m}{s}p^s(1-p)^{m-s},\quad
 r_{s,m}=\binom{k}{s}/\binom{m}{s}\quad(m\ge s).
\]
An \(m\)-pattern covers the fraction \(1/r_{s,m}\) of all \(s\)-sets and puts mass \(T_{s,m}\) on that layer. All covered \(s\)-sets get equal mass.

## A necessary number of patterns

Fix \(s\le m<k\). The \(K\) patterns of sizes at most \(m\), counting only those present, cover at most \(K/r_{s,m}\) of the layer. Let \(G\) be the remaining \(s\)-sets. Since \(P\) is uniform within the layer, \(P(G)\ge P_s(1-K/r_{s,m})_+\). Only larger masks can contribute proposal mass on \(G\), so \(Q(G)\le\max_{\ell>m}T_{s,\ell}\) for arbitrary mixture weights. Thus
\[
 C(P,Q)\ge
 \frac{P_s^2(1-K/r_{s,m})_+^2}{\max_{\ell>m}T_{s,\ell}}.                  \tag{1}
\]

Use a binomial mode \(s=\lfloor(k+1)q\rfloor\), so \(P_s\ge1/(k+1)\). For \(C\le(k+1)^D\) take
\[
 m=\left\lceil\frac{s+\sqrt{(D+4)k\ln(k+1)/2}}p\right\rceil .
\]
For large \(k\) this lies between \(s\) and \(k-1\). For \(\ell>m\), \(T_{s,\ell}\le\exp[-2(p\ell-s)^2/\ell]\le(k+1)^{-(D+4)}\). Indeed the mass of the type \(s/\ell\) is at most \(2^{-\ell D_2(s/\ell\Vert p)}\), and the natural-log binary divergence has second derivative \(1/[x(1-x)]\ge4\) and minimum zero at \(p\). Equation (1) forces \(K\ge r_{s,m}/2\) for sufficiently large \(k\).

For \(x=s/k,\ y=m/k\), put \(I(x,y)=h(x)-yh(x/y)\). The bounds
\[
 \frac{2^{nh(j/n)}}{n+1}\le\binom{n}{j}\le2^{nh(j/n)}
\]
follow by bounding the modal mass of a \(\operatorname{Bin}(n,j/n)\) law between \(1/(n+1)\) and one, including the endpoints. Consequently \(\log_2 r_{s,m}=k I(x,y)+O(\log k)\). Here \(x=q+O(1/k)\) and \(y=q/p+O_D(\sqrt{\log k/k})\). Smoothness at \((q,q/p)\) gives the lower bound at rate \(I_*=I(q,q/p)\). If \(K\le2^{(I_*-\epsilon)k}\) for fixed \(\epsilon>0\), choose \(m/k\) a fixed sufficiently small distance above \(q/p\). Then \(K/r_{s,m}\to0\) exponentially and the denominator of (1) is exponentially small. This proves exponential cost below the rate.

At \(k=4096\), \(C\le4097^2\) already needs more than \(2^{1964}\) patterns. With \(s=1328\) and \(m=1947\), the successive type-mass ratio \(T_{s,\ell+1}/T_{s,\ell}=(\ell+1)/[4(\ell+1-s)]\) is below one for \(\ell\ge m\). Direct integer arithmetic gives \(r_{s,m}>2^{1965}\) and \(P_s^2>4\cdot4097^2T_{s,m+1}\), so (1) proves the claim.

## A covering menu that handles every size of \(S\)

Let \(D_2(x\Vert q)\) be binary divergence in bits and \(E(x,y)=yD_2(x/y\Vert p)\). The exponent \(I\) pays for covering all \(s\)-sets and \(E\) pays for the mass assigned to that layer by a single \(m\)-pattern. Put \(\delta=q/p-q=4/37\) and choose
\[
 y(x)=
 \begin{cases}
 x+\delta & 0\le x\le q,\\
 x/p      & q\le x\le p,\\
 1        & p\le x\le1 .
 \end{cases}
\]
For every \(x\), \(I(x,y(x))\le I_*\) and \(E(x,y(x))\le D_2(x\Vert q)\).

* For \(x\le q\), the derivative of \(I(x,x+\delta)\) is \(\log_2((1-x)/(x+\delta))\ge0\). The functions \(E(x,x+\delta)\) and \(D_2(x\Vert q)\) and their first derivatives agree at \(q\), where both attain zero. The ratio of their second derivatives is \(\delta(1-x)/(x+\delta)\le1\). Integrating twice and taking limits at zero proves the bound on \(E\).
* For \(q\le x\le p\), \(E=0\) and \(I=h(x)-(x/p)h(p)\) is concave. Its derivative at \(q\) is \(\log_2(25/4)-8/3<0\), since \(25^3<2^{14}\). Thus its maximum on this interval is \(I_*\).
* For \(x\ge p\), \(I=0\) and \(D_2(x\Vert p)\le D_2(x\Vert q)\), since moving the Bernoulli parameter from \(q\) toward \(x\) decreases divergence.

Use \(m=\lceil k y(x)\rceil\) for \(x=s/k\). Increasing \(y\) decreases \(I\) and raises \(E\) by at most \(2/k\) on rounding, because \(\partial_y E=\log_2((1-x/y)/(1-p))\le2\). The binomial coefficient bounds now give
\[
 r_{s,m}\le(k+1)2^{kI_*},\qquad
 T_{s,m}\ge \frac{2^{-kD_2(x\Vert q)}}{4(k+1)}\ge\frac{P_s}{4(k+1)}.
\]

Greedily cover the \(s\)-sets by \(m\)-sets, choosing one that covers as many currently uncovered sets as possible and breaking ties lexicographically. A uniform \(m\)-set covers any fixed \(s\)-set with probability \(1/r_{s,m}\). Hence each step removes at least that fraction of the remaining sets. Starting with \(\binom{k}{s}\) sets, at most \(\lceil r_{s,m}(1+\ln\binom{k}{s})\rceil\le (k+2)r_{s,m}\) choices suffice. This also covers the layers \(s=0,k\). [Classical greedy covering bound](https://doi.org/10.1016/0012-365X(75)90058-8)

Choose the layer menu uniformly from the \(k+1\) menus and choose a pattern uniformly inside that menu. A specified \(s\)-set is contained in at least one pattern from its own layer's menu. Its mass from that term is at least
\[
 \frac{1}{(k+1)(k+2)r_{s,m}}\,\frac{T_{s,m}}{\binom m s}
 \ \ge\ \frac{P(S)}{4(k+1)^2(k+2)} .
\]
Summing the menu sizes gives the stated bound on \(K\). This treats the rare high-disagreement layers at their actual likelihoods, including the all-nonzero word.

## Exact sampling identifies the entire mixture

If \(w_A\) is the total weight on pattern \(A\), its contribution to a particular \(S\subseteq A\) is \(w_A3^{|S|}4^{-|A|}\). Exact sampling thus determines \(\sum_{A\supseteq S}w_A4^{-|A|}=P(S)/3^{|S|}\) for every \(S\). This triangular system has a unique solution by descending subset size. Independent activations of probability \(q/p=16/37\) give the target by independent thinning, so the unique weights are \((16/37)^{|A|}(21/37)^{k-|A|}>0\). Every pattern is necessary.

The checker constructs the greedy menus, evaluates their actual reverse moments, tests (1) on every finite-cost menu through three triangles, and verifies 2,627 layer inequalities. At ten triangles it finds 93 distinct patterns with \(C=3.75088228\) to eight decimal places. Exact sampling there takes 1,024 patterns. [Reproducer](../experiments/triangle_activation_menus.py)

    python3 -B experiments/triangle_activation_menus.py
