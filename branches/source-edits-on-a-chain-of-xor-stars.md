# How many printed bits must change on a chain of XOR stars?

Use \(k\ge2\) stars, each with one center and \(d\ge2\) private leaves, and join consecutive centers by one bridge. For every edge add a distinct XOR output and print its four output-first clauses. The source has \((d+1)k\) vertex bits, \((d+1)k-1\) output bits, bounded occurrence for fixed \(d\), and connected clause incidence. The clean target \(\mu\) chooses all vertices independently fairly and sets every edge output correctly.

Split the stars into consecutive halves of sizes \(\lfloor k/2\rfloor,\lceil k/2\rceil\). In the first half put the centers on the left, and the leaves and their XOR outputs on the right. Reverse left and right in the second half. Put each within-half bridge output on that half's **leaf side**. Put the single between-half bridge output on the leaf side of the first half. This public cut balances the vertex counts up to \(d-1\) and the total site counts up to a constant depending on \(d\).

Each proposal component draws the two sides independently, allowing arbitrary within-side dependence. After seeing the whole draw, an editor may change at most \(r\) actual source bits using any randomized rule. For a mixture \(Q\) of \(R\) such proposals put \(\delta=(k/2-r)_+\). Then
\[
          C(\mu,Q)\ \ge\ R^{-1}\exp(\delta^2/k).
          \tag{1}
\]
With polynomially many components polynomial cost is possible exactly when \(\delta=O(\sqrt{k\log k})\). At \(r=\lfloor k/2\rfloor\) a mixture of at most eight products samples the clean law exactly. For \(d=3\) this uses at most one sixteenth of the \(8k-1\) source sites asymptotically. If only outputs may change, the limiting threshold on this layout rises to \((d+1)k/2\) up to sublinear terms. [Disjoint matched-label threshold](sparse-repair-xor-expander.md)

## Recovering one center on several leaves

In one star let \(A\) be its initial center and \(B_j\) its initial leaf \(j\) XOR its initial private output. A repaired clean word with center \(Z\) costs at least
\[
       {\bf1}_{A\ne Z}+\sum_{j=1}^d{\bf1}_{B_j\ne Z}.
\]
Each wrong \(B_j\) needs a change to its own distinct leaf or output. This statement allows arbitrary edits to bridge outputs as well. For independent \(A\) and \((B_j)_j\) and a fair coupled \(Z\) the minimum expected cost is \(1/2\). Indeed take \(B\) at a fresh uniformly random leaf and write \(b=\Pr(B=1)\). By the triangle inequality the mean cost is at least \(\Pr(A\ne B)+(d-1)\Pr(B\ne Z)\), which is at least \(1/2+(d-2)|b-1/2|\). Equality holds with all \(B_j=Z\) fair and independent of \(A\). On one disjoint pair the corresponding cost is \(\sqrt2-1\). [One-bit calculation for a matched pair](sparse-repair-xor-expander.md#the-independent-label-problem)

For a full-word converse write \(U,V\) for the entire initial left and right sides of one component with edited law \(Q_1\). Let \(h=\sum_x\sqrt{\mu(x)Q_1(x)}\). For \(h>0\) tilt the final word to the law proportional to this square root and retain the conditional distribution of the whole original experiment given the output. Denote its desired center vector by \(Z\). The divergence of the tilted output from \(\mu\) plus the divergence of the tilted experiment from the proposal experiment equals \(d_0=-2\ln h\), by adding the two log likelihood ratios. Projecting onto the centers and onto the initial pair gives
\[
        D(P_Z\Vert {\rm Unif})+I(U;V)\ \le\ d_0 .
\]
The second projection costs at least \(I(U;V)\) since the initial law was a product. All entropies here use natural logarithms. [Affinity tilt and its cost](sparse-repair-xor-expander.md#the-independent-label-problem) · [Rényi divergences](https://arxiv.org/abs/1206.2459)

In a half with \(m\) stars denote the initial center vector by \(A\) and the whole opposing side by \(V_{\rm leaf}\). Conditionally on \(V_{\rm leaf}\), draw \(Z^*\) afresh from the tilted target-center law of that half, independently of the old experiment. For any leaf position \(j\) the vector \(B_j\) is fixed by \(V_{\rm leaf}\), so \(\mathbb E d_H(B_j,Z^*)=\mathbb E d_H(B_j,Z)\) on this half. Twice using the triangle inequality and averaging over \(j\) gives
\[
 \mathbb E d_H(A,Z^*)\le
 \mathbb E d_H(A,Z)+\frac{2}{d}\sum_{j=1}^d\mathbb E d_H(B_j,Z).
\]
Since \(d\ge2\), the right side is bounded by the expected number of edits in the half's private star sites. Also \(I(A;Z^*)\le I(U;V)\) by conditional independence and data processing.

Write \(D_h=D(P_{Z_{\rm half}}\Vert{\rm Unif})+I(A;Z^*)\) for this half. Its expected \(d_H(A,Z^*)\) is at least \(m/2-\sqrt{mD_h/2}\). To see this, \(D_h=m\ln2-H(Z^*\mid A)\) pays the sum of the one-bit entropy deficits given \(A\). A bit with probability \(b\) has deficit at least \(2(b-1/2)^2\), by integrating the second derivative \(1/[b(1-b)]\ge4\). Cauchy–Schwarz gives the stated Hamming bound. Across the two halves the sum of their marginal divergences is at most the full divergence of \(Z\). Thus \(\sum_h D_h\le2d_0\) and \(r\ge k/2-\sqrt{k d_0}\). If \(h=0\) the affinity bound is immediate. For a mixture the affinity is at most \(\sqrt R\max h\) by subadditivity of the square root and Cauchy–Schwarz. Hölder gives \(C(\mu,Q)\ge H(\mu,Q)^{-2}\), proving (1).

## Actual center edits and both ends of every bridge

On each half's leaf side draw independent fair desired centers \(Z\) and all the leaves, and compute the leaf XOR outputs and the within-half bridges from those desired centers. Put the first desired center of the second half in a shared two-valued component label. The first half's leaf side can now compute its between-half bridge correctly as well. On each center side independently draw fair tentative centers \(A\). Conditional on the component all operations on opposite sides are independent. When \(d_H(A,Z)\le r\) change the differing centers, otherwise return the unedited word. Given every desired center and leaf, the difference count is \({\rm Bin}(k,1/2)\). A failed edit leaves an incorrect private leaf output. The exact second moment is therefore
\[
           \left[2^{-k}\sum_{j=0}^{\min(r,k)}\binom{k}{j}\right]^{-1}.
\]
For \(\delta=O(\sqrt{k\log k})\) a central or boundary binomial atom is inverse polynomial. For example Stirling's formula gives its logarithm at \(j=\lfloor k/2-\delta\rfloor\) as \(-O(\log k+\delta^2/k)\) in that range.

For exact sampling, take as shared label the majority value of the desired centers in each half (ties go to zero) and the same boundary bit. Choose the label according to its probability under fair desired centers. Given it, the two halves are independent, and each leaf side can draw its center vector uniformly in the specified cell using binomial counts. Set all tentative centers in each half to its recorded majority. Editing them to their desired values always costs at most \(\sum_h\lfloor m_h/2\rfloor\le\lfloor k/2\rfloor\). Every output already has its target value. This gives the full uniform clean law, including all leaves.

## Output-only edits and the choice of side for bridge outputs

When only outputs may change, the tilted target centers of each half belong to their original center side. Given its opposing side, let \(D'_h=m_h\ln2-H(Z_{\rm half}\mid V_{\rm leaf})\). As before \(\sum_h D'_h\le2d_0\). For each private leaf position the initial recovered word on the other side must predict the desired centers. The same conditional entropy bound forces \(m_h/2-\sqrt{m_hD'_h/2}\) wrong guesses on average. The \(m_h-1\) true within-half bridge parities also form a uniform word under fair centers. The difference map has full row rank, so data processing bounds the conditional divergence of these parities from uniform by \(D'_h\). Each wrong initial bridge prediction therefore costs another distinct output change. Ignoring the one between-half bridge gives
\[
       r\ \ge\ \frac{(d+1)k-2}{2}-(d+1)\sqrt{k d_0}.
\]
This yields the same square-root-logarithmic polynomial window around \(((d+1)k-2)/2\) for polynomial mixtures. For sufficiency, draw all vertices and all output guesses independently fairly. The number of wrong guesses given the vertices is exactly \({\rm Bin}((d+1)k-1,1/2)\). Correct all when they fit the budget. For \(d=3\) the output-only threshold is asymptotic to \(2k\), compared with \(k/2\) when the centers can change.

There is also a layout on which the output-only benchmark is half the number of crossing **vertex edges**. Move each within-half bridge output to the side of its two real centers and keep the between-half assignment as above. There are \(dk+1\) crossing vertex edges. A product can compute all internal outputs and guess those \(dk+1\) independently, giving their exact fair-binomial cost. The converse from the private leaf outputs alone gives the same limiting threshold \(dk/2\). For center-changing repair, use the two-component tentative-center construction, initially writing the internal bridges from \(A\) on their required side. Their wrong predictions must now be changed too. Conditional on every desired word, \(E=A\oplus Z\) has independent fair entries. The edits are the ones in \(E\) and the nonzero \(E_i\oplus E_{i+1}\) on internal bridges. These are \(2k-2\) distinct nonzero linear forms in the fair bits, hence pairwise independent. The mean is \(k-1\) and the variance \((k-1)/2\). At \(r=\lceil k+\sqrt{k}\rceil\) Chebyshev gives success at least \(1/2\) on every desired word. This bounds the clean moment by two, below the output-only threshold \(3k/2\) for three leaves.

For the original fixed-strength physical compiler a direct lower bound also follows. Each of the \(b=(d+1)k-1\) private XOR packets has the same gate sum at every pair of parents. The clean source law has pointwise domination factor \(\alpha\ge[4(1+u)^{69b}]^{-1}\) from the usual bridge and selector count \(N\le64b\), \(u\le2^{-95}\). Projection and (1) give \(C_{\rm physical}\ge\alpha^2 e^{\delta^2/k}/R\), for either placement. For example three leaves and \(r\le k/3\) force exponential full cost. The center-changing upper constructions here sample the clean target. [Physical transfer for private XOR outputs](product-weights-on-repeated-terminal-witnesses.md#transfer-to-the-full-positive-spin-law)

The checker optimized 1,875 rational one-bit transports, confirmed the exact majority construction on all 65,536 clean source words of four three-leaf stars, and checked 131,040 printed edit distances in both layouts. All 2,048 output guesses on the three-star control reproduce the binomial count. [Checker](../experiments/source_edits_on_xor_stars.py)

    python3 -B experiments/source_edits_on_xor_stars.py
