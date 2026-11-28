# How much hidden rank does a repeated XOR proposal need?

On the connected path with \(k\) independent XOR differences and 24 physical outputs per difference, suppose every component of a polynomial mixture has binary matrix rank at most \(23.99k\) between the outputs and its hidden sites. For the full fixed-strength ring law \(\pi\), its normalized importance second moment satisfies
\[
             C(\pi,Q)=\sum_\omega \pi(\omega)^2/Q(\omega)
                 \ \ge\ 2^{k/4096}/128
\]
for all sufficiently large \(k\). The components can use the whole signed formula, have arbitrarily many hidden sites and assign them an arbitrary joint nonnegative weight. For the uniform clean target, every fixed fractional deficit from the maximum rank \(24k\) gives exponential growth. The proof uses ordinary positive marginals and applies to nonstable supports.

## The two hidden completions may differ

Let \(V,H\) partition the sites of a binary symmetric matrix \(A\). A feasible full word differs from a fixed reference word on an index set \(S\) with \(\det_{\mathbb F_2} A[S]=1\). The empty minor is one. Give the full word \((w,h)\) weight
\[
    {\bf1}_{\rm feasible}(w,h)\,\psi(h)\prod_{i\in V} a_i(w_i),
\]
with nonnegative factors and a positive total. Product activities on the hidden sites are one possible \(\psi\). Write \(p_h\) for the visible law conditional on a positive-mass hidden word \(h\), and \(q\) for the ordinary visible marginal. Set \(r=\operatorname{rank}_{\mathbb F_2} A[V,H]\).

**Endpoint inequality.** For visible words \(w,y\) at Hamming distance \(d\), and any positive-mass \(h,g\),
\[
  \sqrt{p_h(w)p_g(y)}\ \le\
       2^{-\lceil (d-r)_+/2\rceil},\qquad (t)_+=\max(t,0).
  \tag{1}
\]
The same bound holds for \(\sqrt{q(w)q(y)}\) by averaging the squared inequality over independent draws of \(h,g\).

To change reference to any feasible full word, use the column pairs of \([I\mid A]\). Choosing the second column at sites \(S\) gives determinant \(\det A[S]\). The chosen columns at the new reference form a basis matrix \(B\). Write \(U\) for the alternate columns in the same site order. The new chart \(A'=B^{-1}U\) is symmetric because \(BU^\top+UB^\top=0\). The identity holds before any column exchanges by symmetry of \(A\), and interchanging the columns of a pair preserves its contribution. The dimension of the span of *both* columns at every site of \(V\) equals \(|V|+r\) in either chart. Thus the visible/hidden cut rank is independent of reference. Principal pivot transforms give the classical change of chart for these binary supports. [Brijder and Hoogeboom](https://arxiv.org/abs/0912.0878)

Assume both endpoint probabilities are positive. Take \((w,h)\) as reference and restrict \(A'\) to the visible differences \(D\) and hidden differences \(K\) between \((w,h)\) and \((y,g)\). Write \(M=A'[D\cup K]\) and \(b=\operatorname{rank}M[D,K]\le\min(d,r)\). Feasibility of the second endpoint gives \(\det M=1\). For \(T\subseteq D\), exchanging the visible bits of \(T\) between the two words keeps both feasible exactly when
\[
            f({\bf1}_T)=\det M[T]\,\det M[(D\cup K)\setminus T]=1 .
\]
All hidden bits stay at their respective endpoints.

Over \(\mathbb F_2\), reversing a permutation cycle of length at least three cancels its determinant term with its reverse. The surviving terms are partitions into loops and matched pairs. In the product of the two minors each pair must stay on one side of the cut. A pair of visible sites \(i,j\) contributes the factor \(1+x_i+x_j\) expressing agreement of the two cut bits. A visible site \(i\) matched to a hidden site contributes \(1+x_i\), since all hidden sites lie outside \(T\).

Group the matchings by the sets \(I\subseteq D,J\subseteq K\) of their endpoints across the visible/hidden cut. For \(|I|=|J|=s\), summing all bijections between them gives \(\det M[I,J]\) times \(\prod_{i\in I}(1+x_i)\). Indeed the edge weights are binary, their squares are themselves, and determinant signs disappear in characteristic two. The remaining hidden matchings have constant total weight. The visible internal pairs contribute degree at most \(\lfloor(d-s)/2\rfloor\). Terms with \(s>b\) vanish. Thus
\[
               \deg f\le \lfloor(d+b)/2\rfloor .
\]
Since \(f(0)=1\), its support has at least \(2^{\lceil(d-b)/2\rceil}\) masks. For a nonzero multilinear Boolean polynomial of degree \(t\), fix the variables outside a degree-\(t\) monomial arbitrarily. The parity of its values over the remaining variables is one, giving the support bound \(2^{d-t}\).

For each passing mask, the exchanged endpoints have the same product of conditional probabilities as the original pair. Each visible activity occurs with the same multiplicity and each fiber retains its own normalizer. The first words are distinct across masks, as are the second words. Cauchy–Schwarz bounds the sum of their paired geometric means by one. This proves (1), with the sharper \(b\) in place of \(r\). In the same hidden fiber \(K\) is empty and \(b=0\).

The degree and the number of passing masks are sharp at fixed completions. Pair \(b\) visible sites each to a different hidden site using the symmetric block with off-diagonal ones and zero diagonal. Pair the remaining \(d-b\) visible sites among themselves, with a diagonal one for a leftover singleton. Use the all-zero and all-one full endpoints. An exchange can flip each internal visible pair or singleton independently. Every visible site paired to a hidden site must stay fixed. There are exactly \(2^{\lceil(d-b)/2\rceil}\) exchanges. With unit activities both conditional endpoint probabilities attain (1) with \(r=b\).

## How much probability can light repeated words carry?

Write \(c(x)\) for the 24 copies of each bit of \(x\in\{0,1\}^k\). In every positive-mass hidden fiber,
\[
   \sum_{x,y} 2^{11 d_H(x,y)} p_h(c(x))p_h(c(y))\ \le\ 1 . \tag{2}
\]
For an ordered feasible pair at logical distance \(j\), the same-fiber counting proof gives at least \(2^{12j}\) visible exchanges of equal product weight. Given the resulting ordered pair, its bitwise difference identifies the \(j\) differing blocks. In each agreeing block the original values are known. In each differing block just the orientation of the original endpoints is unknown. Once these orientations are specified the exchange mask is determined. Thus each resulting pair has at most \(2^j\) preimages, and its \(j\) is unique. Count each exchange with weight \(2^{-j}\) times the paired probability. The total is at least the left side of (2) and at most the total probability of two independent fiber samples.

Fix \(t>0\) and \(0\le\ell<k\). Let \(m_h\) be the total probability in this fiber of repeated words whose individual conditional probabilities are less than \(t\). Put \(B_k(\ell)=\sum_{i=0}^{\ell}\binom ki\). Two independent samples both fall in this set with probability \(m_h^2\). At logical distance at most \(\ell\) that probability is at most \(m_h B_k(\ell)t\), by fixing the first word. The remaining probability is at most \(2^{-11(\ell+1)}\) by (2). Solving the quadratic inequality gives
\[
           m_h \ \le\ B_k(\ell)t+2^{-11(\ell+1)/2}.                 \tag{3}
\]
The right side holds uniformly over every hidden fiber, including fibers of very small probability.

## Transfer to the connected SAT instance

Take \(k+1\) path vertices. On each adjacent pair impose 24 distinct output-first XOR packets of four proper 3-clauses each. Each logical difference vector has two vertex preimages. The clean output law \(\mu\) is uniform on the \(2^k\) repeated words. The full ring target dominates \(\alpha\mu\) on these outputs with \(\alpha=[4(1+u)^{1656k}]^{-1}\) and fixed \(u\le2^{-95}\). There are \(96k\) source clauses and \(O(k\log k)\) indexed bits in the fixed-strength construction. The proposals' conditional laws on all remaining physical variables are unrestricted. [Source and physical mass comparison](product-weights-on-repeated-terminal-witnesses.md#transfer-to-the-full-positive-spin-law)

Take \(0<\rho<1/2\), \(\ell=\lfloor\rho k\rfloor\), and \(t=2^{-\nu k}\) with \(\nu>H_2(\rho)\), where \(H_2\) is binary entropy. For each component mark every logical word with \(p_h(c(x))\ge t\) in **at least one** hidden fiber. Equation (1) compares even marks from different fibers. In a component of cut rank at most \(r\), two marks have logical distance at most \((r+2\nu k)/24\).

Suppose \(\delta=1-(r/k+2\nu)/24>0\). A set of logical diameter at most \((1-\delta)k\) occupies at most \(e^{-\delta^2 k/2}\) of the uniform cube. This follows by bounded differences for the distance to the set and separation from its antipodal translate. Kleitman's diameter theorem also gives the sharp counting bound for each integer diameter. [Project proof by concentration](complementary-minors-after-summing-private-sites.md#which-endpoint-exponent-suffices-on-the-full-ring) · [Huang, Klurman and Pohoata, Theorem 1.1](https://arxiv.org/pdf/1812.05989)

Delete all marks from all \(R\) components and let \(G\) be the remaining repeated words. Then \(\mu(G)\ge(1-R e^{-\delta^2k/2})_+\). In every component \(G\) is light in every fiber, so ordinary marginalization and mixing preserve (3). With
\[
          \beta=\min\{\nu-H_2(\rho),\,11\rho/2\},\qquad
          \lambda=3312\log_2(1+u),
\]
the binomial bound \(B_k(\ell)\le 2^{H_2(\rho)k}\) gives \(Q(G)\le 2\cdot 2^{-\beta k}\). Cauchy–Schwarz on this physical event gives the finite bound
\[
       C(\pi,Q)\ \ge\
       \frac{2^{(\beta-\lambda)k}}{32}
                     (1-R e^{-\delta^2k/2})_+^2 .                  \tag{4}
\]
A positive target atom of zero proposal mass gives infinite second moment.

For \(r\le(24-1/100)k\), choose \(\nu=1/400\) and \(\rho=1/8192\). Then \(\delta\ge1/4800\). The inequality \(H_2(\rho)\le\rho\log_2(e/\rho)<15/8192\) gives \(\beta>1/2048\), while \(\lambda\le6624\cdot2^{-95}<1/4096\). For polynomial \(R\) the squared factor in (4) eventually exceeds \(1/4\). This proves the stated full-law bound. On the clean target the event comparison uses \(\alpha=1\). For any fixed \(0<\epsilon\le24\) and \(r\le(24-\epsilon)k\), choose \(0<2\nu<\epsilon\), then \(\rho>0\) small enough that \(H_2(\rho)<\nu\). This proves exponential growth on the clean law throughout that range. Equation (4) gives the full-law range for any parameters with \(\beta>\lambda\).

## Controls and the surviving high-rank question

In the enlarged model with an arbitrary hidden weight, full cut rank can realize the exact clean target. Pair every output to its own hidden copy and take \(\psi\) to be the indicator that the hidden word is repeated. Each allowed hidden word has exactly one visible completion, equal to itself. With uniform product hidden activities on the same matrix the visible law is instead uniform on the entire cube and has clean second moment \(2^{23k}\). The former construction uses a joint hidden constraint. For product activities on every site, the separate three-output theorem gives exponential physical second moment at every cut rank. [Three-output inequality](sampler-counterexamples.md#three-copies-obstruct-every-positive-projected-terminal-law)

There is a quantitative control below full rank in this enlarged model. Mirror only \(k-s\) logical blocks and use twelve independent fair visible equality pairs in each remaining block. The cut rank is \(24(k-s)\). Every repeated word has probability \(2^{-(k-s)-12s}\), so its uniform clean target has \(C=2^{11s}\). In particular a single component with an \(O(\log k)\) rank deficit achieves polynomial clean second moment. Generating the clean repeated target directly takes \(k\) fair bits and 24 writes per bit.

Run the following command from the repository root. It enumerates all 1,098 symmetric matrices on one through four sites, the earlier seven-site nonstable law and 16 seeded ten-site matrices. Exact integer and rational checks cover 695,973 visible endpoint pairs, 2,136 conditional repeated-word moments and 44 sharp exchange counts. A four-copy mirror tests the two hidden weighting rules by enumerating the actual marginal. On eight 24-copy differences with two unmirrored blocks, the checker sums all 256 terms of the clean second moment and obtains cut rank 144 and \(C=4{,}194{,}304\). [Reproducer](../experiments/cut_rank_of_projected_terminal_laws.py)

    python3 -B experiments/cut_rank_of_projected_terminal_laws.py
