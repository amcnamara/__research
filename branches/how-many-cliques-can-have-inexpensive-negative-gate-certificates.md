# How many cliques can have inexpensive negative-gate certificates?

**Theorem 1 (version 1, November 29, 2026).** Use the minimal \(k\)-cliques \(U\), maximal \((k-1)\)-colorable graphs \(V\), and truthful cut-gate certificates of the preceding theorem. Fix a sufficient false certificate \(T_v\) for every \(v\in V\). Suppose that on a nonempty set \(G\subseteq U\) of relative mass \(p\), each \(u\) has a sufficient true certificate \(S_u\) expressible as the union of at most \(d\ge1\) dictionary entries. Suppose only that the **conditional average** satisfies
\[
       \gamma=\Pr_{u\sim G,\ v\sim V}[S_u\cap T_v\ne\varnothing]\le 1/16.
\]
All probabilities here are uniform on the indicated finite sets and independent across the two sides. Write \(L\ge1\) for the size of the monotone remainder plus the cut sources and the dictionary incidence budget. Then for \(5\le k\le n^{1/4}\),
\[
       p \ \le\ O\!\left(L\,\log(2|U|^2 |V|)\right)
                            n^{-\Omega(\sqrt{k}/d)}.
\]
The hypotheses impose no requirements on the positive certificates outside \(G\). No pointwise upper bound on the conflict of a member of \(G\) is needed, and equality \(\gamma=1/16\) is included. In particular a polynomial-size separator cannot meet these joint conditions on an inverse-polynomial fraction of the cliques with \(d=o(\sqrt k)\) and a polynomial-size dictionary. [Cut and dictionary theorem](what-negative-gate-certificates-cost-on-cliques-and-colorings.md) · [Krajíček and Oliveira, Theorem 2 in arXiv v3](https://arxiv.org/html/1704.06241#S1.SS1)

## Extending coverage without increasing mean locality

Let \(u_0=|U|,\ v_0=|V|,\ g=|G|\). Vertex permutations act transitively on \(U\) and preserve the law on \(V\). The latter action need not be transitive. For a permutation \(\pi\), use a copy of the remainder on \(\pi x\), with its own oracle markers. Join all copy outputs by OR. Assign each positive to just one copy for which \(\pi u\in G\). Use its declared bundles on that copy alone. On each negative \(v\), demand all the negative clamps from \(T_{\pi v}\) on their respective copies. These choices suffice because the accepting copy suffices for an OR, while every copy rejects at its negative clamp. Positive overlap stays at most \(d\).

First fix a backup list of \(\lceil(1+\ln u_0)/p\rceil\) permutations that covers \(U\) by translates of \(G\). Independent uniform permutations leave expected fewer than one uncovered point, proving existence. Prepend a fresh list of
\[
                 t=\left\lceil {\ln(2u_0 g v_0)\over p}\right\rceil
\]
independent permutations. For each \(u\), use the first hit in the prefix, or the first hit in the backup if the prefix misses. The copy choice depends on \(u\) alone.

For a fixed \(u\), conditional on a prefix hit, its first-hit destination is uniform on \(G\). Given a particular chosen permutation, \(\pi v\) is still uniform on \(V\) for an independently chosen \(v\). Thus the expected collision contribution, averaged over all \(u,v\) and the prefix, is at most \(\gamma+(1-p)^t\). Some fixed prefix attains this upper bound. Its actual full locality is an integer over \(u_0 v_0\); the partial mean \(\gamma\) is an integer over \(g v_0\). If the full cost exceeds \(\gamma\), the excess is at least \(1/(u_0g v_0)\). The miss probability is at most \(1/(2u_0g v_0)\). Consequently that fixed prefix and backup attain full locality **at most \(\gamma\)**. The rational step ensures the external theorem applies even at its endpoint.

The OR costs \(O(L\log(2u_0^2v_0)/p)\) gates, including the markers and copied dictionary wiring. Apply the clique local-oracle lower bound to obtain the result. The permutations are nonuniform witnesses for the lower-bound argument. Their efficient construction is unnecessary here. Since \(u_0\le2^n\) and \(v_0\le(k-1)^n\), the logarithmic overhead is polynomial.

For example, if truthful policies on all \(U,V\) have mean conflict at most \(1/32\), at least half the positives use at most \(\lceil 2a\rceil\) bundles, where \(a\) is the mean number of bundles used. The conditional collision on these positives is at most \(1/16\). Applying the theorem with \(d=\max(1,\lceil 2a\rceil)\) shows \(a=\Omega(\sqrt{k})\) for polynomial \(L\) and growing \(k\). This consequence allows unbounded worst-input bundle counts and arbitrary sharing inside the named computations.

## A polynomial circuit on the rare-positive scale

The fraction in the theorem matters even for two negative signals. Put \(r=k-1\), \(b=\binom k2\). For sufficiently large \(k\) fix a set \(A\) of \(\ell=1+\lceil\sqrt{8r}\rceil\le r\) vertices. Let \(H_A\) be the monotone conjunction of all edges within \(A\). Expose
\[
       z_1=[|E|\le b],\qquad z_2=[|E|\le b+1]\land\neg H_A .
\]
Each is one NOT of a monotone predicate, using ordinary weight thresholds. Use the remainder \((H_A\land z_1)\lor z_2\). On the whole clique/coloring promise this is correct. Positive graphs have \(b\) edges and maximal coloring graphs have more than \(b+1\) in the stated range. This is a polynomial-size separator on the canonical promise.

For positives containing \(A\) choose \(\{z_1\}\). For every negative choose \(\{z_2\}\), adding \(z_1\) exactly when \(H_A\) is true. Thus the conflict probability for each such positive equals the probability \(q\) that the fixed vertices receive distinct colors, conditional on the coloring using all \(r\) colors. Unconditionally the rainbow probability is \((r)_\ell/r^\ell\le\exp(-\ell(\ell-1)/(2r))\le e^{-4}\), where \((r)_\ell\) is a falling factorial. The probability of using all colors is at least \(1-r e^{-n/r}\ge1/2\) for the stated large parameters. Hence \(q\le2e^{-4}<1/16\). Directly,
\[
 q=\frac{(r)_\ell\sum_{j=0}^{r-\ell}(-1)^j\binom{r-\ell}{j}(r-j)^{n-\ell}}
              {\sum_{j=0}^{r}(-1)^j\binom{r}{j}(r-j)^n}.
\]
The positive mass is \(\binom{k}{\ell}/\binom{n}{\ell}=n^{-\Theta(\sqrt k)}\) for \(k\le n^{1/4}\) and growing \(k\). Indeed it lies between \(((k-\ell+1)/n)^\ell\) and \((k/n)^\ell\). On each other positive only \(z_2\) can certify acceptance and every negative requires \(z_2\). Thus these policies achieve an exponentially small good fraction of the order in the theorem for \(d=1\).

A polynomial-overhead version for any *given* total clique circuit uses the previous \(U\cup V\) recognizer as a selector. Route the two-threshold answer on that set and the actual circuit elsewhere. Cut the selector \(B\) and its complement as well. The good positive bundle \(\{B,z_1\}\) is still a single marker, because no negative certificate needs \(B\) at the true value one. The negative clamps may include \(\neg B\), whose positive value is zero on the promise. This construction preserves total correctness and prices the wrapper relative to the given circuit. A polynomial-size total clique circuit is not supplied by the rare-positive example.

## Controls and scope

On six vertices a lexicographic cover of twenty triangles sends nineteen first hits to the expensive member of a two-triangle good set. Against the 31 complete bipartite negative graphs its cost is \(57/620>1/16\), although the original conditional mean is \(3/62<1/16\). A ten-permutation backup and a fixed 79-permutation prefix give \(27/620\). The checker verified the law of every one of the 720 vertex permutations, 17,082 rational lattice separations and 16,837 comparisons to direct coloring enumeration. At \(n=k^4\) the reciprocal good fractions have binary logarithms with floors 152, 214 and 262 for \(k=16,24,32\). It also checked 32,768 small graph decisions, 2,295 permuted permission signs and 1,175,328 original physical rows. [Reproducer](../experiments/check_partial_clique_coverage_by_gate_certificates.py)

The unrestricted circuit question now requires a way to obtain low-conflict truthful certificates and low dictionary overlap on enough of the positive inputs of an alternative representation. The density selector can force locality one everywhere in a supplied representation. Permuting the input cannot repair that case. [Total selector obstruction](what-negative-gate-certificates-cost-on-cliques-and-colorings.md)
