# The logarithmic rank threshold for sampling clean repeated XOR words

Let \(\mu\) choose \(k\) fair path differences independently and write each of them on 24 visible sites. Write \(c(x)\) for the resulting word and \(n=24k\). The connected SAT instance has \(k+1\) vertex bits and four output-first XOR clauses per copy. Both choices of the first vertex give the same differences. [Source construction](product-weights-on-repeated-terminal-witnesses.md#transfer-to-the-full-positive-spin-law)

Consider a mixture \(Q\) of \(R\) component laws. In each component a symmetric binary matrix \(A\) on visible and hidden sites, together with a fixed bitwise translation, specifies the feasible words by its nonsingular principal minors. A feasible word \((w,h)\) has weight \(\psi(h)\prod_{i\in V} a_i(w_i)\), with nonnegative weights and positive normalizer. The matrix, activities, joint hidden weight and mixture may depend on every clause. If each matrix has visible/hidden binary cut rank at most \(n-\Delta\), then
\[
 C(\mu,Q)=\sum_x\frac{4^{-k}}{Q(c(x))}
 \ \ge\ 2^{\Delta/2048}\bigl(1-R e^{-\Delta/192}\bigr)_+^2 .
 \tag{1}
\]
A missing target atom gives infinite second moment. For polynomial \(R\), every deficit \(\Delta=\omega(\log k)\) forces superpolynomial cost. Conversely, the partial mirror with \(s=\lceil\Delta/24\rceil\) unmirrored blocks has rank \(24(k-s)\le n-\Delta\) and \(C=2^{11s}\). A logarithmic deficit therefore permits polynomial cost. For exact sampling, the minimum component count under the same rank cap is \(2^{\lceil\Delta/24\rceil}\). [Partial mirror and fixed-strength physical comparison](cut-rank-of-projected-terminal-laws.md)

## Every hidden fiber has a mode agreeing on the same sites

Use the column pairs of \([I\mid A]\) over \(\mathbb F_2\). A feasible word chooses a basis with one column per pair. A translation interchanges the two labels at the corresponding sites. Denote by \(W\) the column ambient space of dimension \(n+m\), where \(m\) is the number of hidden sites. The span \(W_H\) of both columns of all hidden pairs has dimension \(m+r\) for cut rank \(r\), by reducing modulo the \(m\) hidden identity columns.

For a hidden word \(h\) admitting a positive completion, contract its \(m\) selected columns and omit the other hidden columns. The resulting visible column matroid has rank \(n\). Its row space \(L_h\) consists of the values on the visible columns of linear forms annihilating the selected hidden columns. All \(L_h\) contain the common subspace \(L_0\) obtained from forms annihilating all of \(W_H\). Those forms inject into the visible coordinates since the full column set spans \(W\). Thus \(\dim L_0=n-r\).

For positive activities give a visible column labelled \((i,b)\) the score \(\frac12\log(a_i(b)/a_i(1-b))\). The two scores in each pair are opposites. Break ties by arbitrarily small, fixed, pairwise opposite perturbations that make all scores distinct and preserve the original order of unequal scores. Read columns in decreasing score order. The ordinary greedy basis of the contracted visible matroid is the unique maximum for the perturbed scores and still maximizes the original scores. To see this, greedy takes the full available rank of every ordered prefix. Writing a basis score as a sum of these prefix counts times consecutive score gaps proves maximality and uniqueness at distinct scores.

This greedily chosen basis is a transversal. The dual representation of the full paired matrix is \([A^\top\mid I]\), so complementing a basis and interchanging mates gives another basis. The hidden selection is fixed by this operation, so it also acts on the bases of the visible contraction. It preserves the perturbed score since the total of all column scores is zero and mate scores are opposites. Uniqueness forces the greedy basis to be fixed, hence to choose exactly one member of each visible pair. Its visible word \(u_h\) maximizes the original product of activities in this fiber. The classical greedy theorem for Lagrangian matroids gives related background. [Borovik, Gelfand and White, Section 7](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/JACO/Volume8_3/k027t5316u8pt251.fulltext.pdf)

A column belongs to the ordinary greedy basis exactly when it is the leading position of some row-space vector in this order. The \(n-r\) pivot positions of \(L_0\) therefore belong to every one of the chosen bases. They specify distinct sites and a common value at each. This conclusion persists for zero activities. Replace them by positive numbers tending to zero and take a subsequence on which the finite column order and the chosen bases stabilize. In each fiber of positive original mass a limiting maximum still maximizes the original weights.

Let \(p_h\) be the normalized visible law at such a hidden word. The fixed-fiber two-endpoint inequality gives \(2^{\lceil d/2\rceil}\sqrt{p_h(w)p_h(u_h)}\le1\) for visible distance \(d=d_H(w,u_h)\). Since \(u_h\) is a mode, this implies \(p_h(w)\le2^{-d/2}\). Thus the common pivot bits constrain probabilities even in fibers having many feasible completions. [Endpoint exchanges](cut-rank-of-projected-terminal-laws.md#the-two-hidden-completions-may-differ)

## A power sum for repeated words in one fiber

Put \(s=255/256\). After fixing \(h\) and any previously exposed blocks, let \(a,b\) be the opposite endpoint probabilities on three new sites after summing the other visible sites. This is a product-activity terminal law with pins because the joint hidden weight is now constant. Relabel the two endpoints so \(a\ge b\). With \(L=1-a-b\), the three-site cubic inequality gives \(3a^{2/3}b^{1/3}\le3L+2\sqrt{3L}\le7\sqrt L\). [Three-site proof](sampler-counterexamples.md#a-three-site-probability-inequality)

We claim \(a^s+b^s\le1\). If \(a<1/4\), both terms are at most \(1/2\). Otherwise the cubic bound implies \(L\ge(9/49)a^{4/3}b^{2/3}\ge b^{2/3}/64\). With \(\theta=3/256\), weighted arithmetic and geometric means give
\[
 b^s\le(1-\theta)b+\theta b^{2/3}\le s(b+L),
\]
since \(1-\theta\le s\) and \(\theta\le s/64\). Concavity gives \(a^s\le1-s(1-a)\), proving the claim including zero probabilities.

The probabilities of all 24 zeros and all 24 ones are bounded by their respective three-site probabilities. For every positive repeated prefix, the sum of the two conditional probabilities raised to \(s\) is consequently at most one. Summing one block at a time gives
\[
             \sum_x p_h(c(x))^s\le1,\qquad
             \sum_{x:\ p_h(c(x))\le t}p_h(c(x))\le t^{1/256}.
 \tag{2}
\]
This charges the *total* mass of light codewords uniformly in \(k\).

## The clean second moment and exact sampling

In each component choose \(\Delta\) of its common pivot sites. Let \(M(x)\) be the number at which \(c(x)\) differs from the designated value. Under the fair logical word, \(\mathbb E M=\Delta/2\). Changing one logical bit changes \(M\) by at most its number \(m_j\le24\) of chosen sites. Since \(\sum_j m_j^2\le24\Delta\), the bounded-differences inequality gives \(\mu(M<\Delta/4)\le e^{-\Delta/192}\) for \(\Delta>0\). At \(\Delta=0\) (1) is immediate. [Bounded-differences argument on the same cube](complementary-minors-after-summing-private-sites.md#which-endpoint-exponent-suffices-on-the-full-ring)

Remove the exceptional words of every component and call the remaining clean event \(G\). Its target probability is at least \((1-R e^{-\Delta/192})_+\). In every component and every positive hidden fiber, each word of \(G\) differs from the chosen mode at at least \(\Delta/4\) sites and has probability at most \(2^{-\Delta/8}\). By (2) the entire event has fiber probability at most \(2^{-\Delta/2048}\). Averaging over the hidden words and the components preserves that bound. Cauchy–Schwarz on \(G\) proves (1).

If the mixture is exactly \(\mu\), every positive fiber is supported on clean words. Its probabilities then sum to one, so (2) with \(s<1\) forces a point mass. Its output is its mode. Within each component at least \(\lceil\Delta/24\rceil\) logical bits are therefore fixed. Covering all \(2^k\) words takes at least \(2^{\lceil\Delta/24\rceil}\) components. To attain equality, assign a component to each setting of that many entire blocks, using isolated pinned sites there. Pair every remaining visible site with its own hidden mirror by a two-site equality support. Give the hidden sites uniform joint weight on the repeated words and mix the components equally. This produces the exact uniform law at the required rank.

For the full physical law the known clean domination multiplies (1) by at least \(1/[16(1+u)^{3312k}]\). At fixed positive \(u\) this transfer alone leaves the sublinear-deficit physical question open. The theorem concerns the clean target on the specified connected SAT family.

A subsequent positive-temperature construction attains full $C,D=1+o(1)$ at cut-rank deficit $\lceil\sqrt{k}\rceil$ for the same joint-hidden proposal class, by using the defects in independent conditional outputs. [Thermal forest construction](forests-for-thermal-xor-outputs.md)

The checker independently contracts the paired columns, compares each predicted mode to exhaustive tilted weights, and bounds the probability powers above by exact dyadic rationals. It covers 1,122 matrices, 13,388 positive hidden fibers, 3,456 power checks and the optimal exact mixtures at all nine block ranks on eight logical bits. [Reproducer](../experiments/common_mode_pivots_on_repeated_outputs.py)

    python3 -B experiments/common_mode_pivots_on_repeated_outputs.py
