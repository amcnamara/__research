# A biased shared bit at the compact SAT verifier

On the nontrivial compact balanced reduction, let \(S\) count ordinary clauses and let \(N\) be the compiler's clone alphabet. Then \(N=\Theta(\sqrt{\log(S+3)})\). Suppose each large exterior component prints an exactly uniform word on all its named sites. Conditional on a shared classical label, the components use independent private randomness. Every component may see the same label. All smaller components, all pivots and all microscopic variables may be chosen optimally after the large words arrive.

With one shared **fair** bit, the probability of a strict pass is at most \(\exp[-\Omega(S)]\). With one arbitrarily **biased** bit, the largest possible fresh passing probability on each perfect input is \(\exp[-\Theta(N)]\). A supplied passing exterior achieves the lower bound with bounded polynomial work and exactly uniform complete-word marginals. With independent fair bits as the shared resource, the minimum number permitting inverse-polynomial success on these inputs is \(\Theta(N)\). Constants can depend on the fixed compiler settings. These statements hold for the compact printer and for its square-free whole-component cover. The upper bounds apply to every wiring that preserves the stated components.

## Large components in the actual printed source

Consider a bipartite probability table whose mass on each rectangle differs from the product of the two uniform shore proportions by at most \(\delta<2/9\). Include all named vertices, even unused ones. Write
\[
                  \beta=(1-\sqrt{1-4\delta})/2 .
\]
The support graph has a component containing at least \(1-\beta\) of each shore and of the observed edge mass. To see this, let \(x,y\) be the shore proportions of a union of components. Its two crossing rectangles are empty, so \(x(1-y),(1-x)y\le\delta\). The larger is at least \(x(1-x)\), by considering \(y\le x\) and \(y\ge x\). Thus every union has \(x\le\beta\) or \(x\ge1-\beta\). If every component had \(x\le\beta\), adding components until their sum first exceeds \(\beta\) would give \(x\le2\beta<1-\beta\). Hence one component has \(x\ge1-\beta\). The first empty rectangle now gives \(y\ge1-\delta/(1-\beta)=1-\beta\). Its complement has all its edges in a rectangle of product mass at most \(\beta^2\), hence has mass at most \(\beta^2+\delta=\beta\).

Both the fraction and the endpoint are sharp. Choose one common block index on each shore with masses \(\beta,1-\beta\), and use independent uniform positions within the two chosen copies of that block. The discrepancy is \(\beta(1-\beta)\) times the product of the two differences of within-block event probabilities, in absolute value. Three disjoint blocks of equal size and mass have discrepancy exactly \(2/9\) and largest component fraction \(1/3\). In the latter calculation the maximum occurs at whole-block subsets, by separate affinity in each within-block probability. Rational block sizes suffice and irrational proportions follow by approximation.

Apply this lemma at each ordinary row position of **each retained smoothed star**, before the final joins. The simultaneous sixty-slot tuple table at its color approximates every box with error at most \(\delta=3\eta/2^{62}\). Leave the other 58 coordinates unrestricted. The chosen slots correspond to two distinct underlying exterior sites, so the observed pairs give a bipartite graph on their two sets of \(N\) clones. The giant's edges are actual clauses in an exterior component containing at least \((1-\beta)N\) sites on each side. Identifying the prescribed exterior sites across separate formula copies preserves this lower bound within each copy. Joining stars and divisibility padding contribute at most an \(\eta\) fraction of rows. The pendants disclosing degree-thirty pivots contribute at most \(18\eta\) times the old count. On the distinct-contact variant the collision deletion precedes tuple construction. Its retained stars enjoy the same box guarantee. [Tuple table and joins](growing-incidence-girth-at-the-hard-repair-shore.md) · [Degree disclosure and local replication](enumerating-every-exterior-component-in-the-balanced-sat-reduction.md) · [Distinct contacts](choosing-compatible-local-words-on-the-complete-balanced-printer.md)

The subsequent whole-component cover makes intact copies of exterior components. Each permutation or square switch changes the pivot attached to an exterior pair. Every signed pair in each copy survives. The final charge attachment adds \(o(S)\) rows, merges one old component with a cycle of size \(O(\log\log S)\) and increases the maximum site degree by at most a constant. The spread has polynomial size in its base. In the original construction the smoothed star count is polynomially related to the final row count, including the \(O(N)\) tuples and fixed replication, so the displayed logarithmic scale holds for both. [Whole-component switches, connectivity and charge attachment](whole-component-pivot-laws-on-a-linear-cover-of-the-compact-verifier.md)

Call a component large if it contains at least \(N/2\) named exterior sites. Write \(R\) for the count of rows outside the large components, \(k\) for the number of large components and \(M\) for the maximum word length over **all** components. The preceding argument and the compact printer's upper size bound give
\[
         R\le(21\eta+o(1))S,\qquad k\le 2n_E/N=O(S/N),
                       \qquad M=\Theta(N).
\]
Here \(\beta\le2\delta\), \(n_E\) is the number of exterior sites, and both the site cap \(\Delta\) and the compiler accuracy are fixed. The counts and degrees can also be measured on a received formula. The constant easy output of the reduction has a directly available perfect word.

## A test on whole exterior words

For large words \(x\) let \(F(x)\) be the sum over pivots of the smaller number of critical rows in their two sign groups, counting only large-component rows. A pair is critical when both its exterior literals are false. Every completion costs at least \(F\). For the fully independent fair-bit law \(U\) on the large sites,
\[
 \mathbb E_U F\ \ge\ h S-R/4,\qquad
 h=\frac{\mathbb E\min\{\operatorname{Bin}(15,1/4),\operatorname{Bin}'(15,1/4)\}}{30}
 =\frac{27065987806868645}{288230376151711744}.
\]
To obtain the full fair law, fill the other sites with independent fair bits. The sixty exterior sites within each pivot are distinct, so its two counts are independent binomials before discarding rows. Discarding a row reduces the minimum by at most its critical indicator, of mean \(1/4\). No independence between different pivots is used. Flipping a large site \(v\) changes \(F\) by at most its degree \(d_v\), and \(\sum_v d_v^2\le 2\Delta S\). With \(a=3/32\) and \(g=h-a-R/(4S)>0\), bounded differences gives
\[
                     U\{F\le aS\}\le u=\exp[-g^2 S/\Delta].
\]
At fixed \(\eta\le2^{-25}\) the limiting lower bound on \(g\) exceeds \(0.00015\). A strict pass is contained in this event. Adaptive edits incident to at most \(eS\) rows replace \(g\) by \(g-e\) whenever positive. The argument applies to a subset of components with its measured discarded-row count. Both native verifiers admit a pointwise minimizing completion and lower-bound every completion by the ordinary loss, at either anchor. [Bounded differences, McDiarmid (1989)](https://www.cambridge.org/core/books/abs/surveys-in-combinatorics-1989/on-the-method-of-bounded-differences/AABA597B562BDA7D89C6077E302694FB) · [Pointwise native loss](lean-pointwise-loss-for-both-five-row-printers.md)

## What one common label buys

Let \(A\) be any event on the \(k\) large words of product probability at most \(u\), and let label \(j\) have mass \(\pi_j>0\). Each conditional word probability is at most its uniform marginal divided by \(\pi_j\). Multiplication using conditional independence and the trivial bound one give
\[
                   \Pr(A)\le\sum_j \min\{\pi_j,u\pi_j^{\,1-k}\}.
\]
For \(d\) labels this is at most \(d\,u^{1/k}\), since each summand is at most \(u^{1/k}\). For \(b\) independent shared fair bits one also gets \(2^{bk}u\). With \(b=o(N)\), or \(b\le cN\) for small enough positive \(c\), the latter is exponentially small in \(S\). A fixed alphabet with arbitrarily skewed weights has upper bound \(\exp[-\Omega(N)]\). With entropy \(H\) in nats another upper bound is \(\sqrt u+2kH/\log(1/u)\). Split the labels at \(-\log\pi_j=\log(1/u)/(2k)\), charge conditional probability at most \(\sqrt u\) on the less surprising side and apply Markov on the other.

Conversely let \(x^*\) be a supplied exterior passing after optimal completion. Give every component the same uniform \(M\)-bit word, truncate to its length and XOR with its reference. This is exactly uniform locally. The all-zero seed reproduces the reference with probability \(2^{-M}\).

For a binary shared label put \(D=2^M,\ \pi=1/D\). On the rare outcome use the reference. On the ordinary outcome each component independently uses \((U_C-\pi\delta_{x_C^*})/(1-\pi)\). These are probability measures, and mixing gives exactly \(U_C\). A component of maximum length has zero reference mass on the ordinary branch, so the full reference atom equals \(\pi\).

There is also an all-input bounded-time implementation using only fair random bits. For \(c\) components put \(L=2^{2M+\lceil\log_2(2c)\rceil}\). At one component with alphabet size \(Q\), perform integer division
\[
                     LD/Q=(D-1)b+r,\qquad 0\le r<D-1.
\]
Give each nonreference word \(b\) private tickets on the ordinary outcome and \(r\) tickets on the rare outcome, out of \(L\) on either outcome. Give all remaining tickets to the reference. Nonnegativity on the ordinary branch follows from \(Q\le D\), which gives \((Q-1)b\le L\). On the rare branch \((Q-1)r/L\le 1/(2c)\). The division identity gives exact uniformity after mixing. The union bound gives conditional reference probability at least \(1/2\) on the rare branch. One machine can generate the label by testing \(M\) fair bits for zero and distribute its one-bit result. Each component uses \(O(M+\log S)\) private fair bits, with arithmetic and actual word construction polynomial on every input. Verifying and repeating \(O(2^M)\) times gives constant success here. A binary label's alphabet size and the number of fair bits generating its bias measure different resources. [Bounded-time implementation](../experiments/rare_shared_bits_on_complete_component_words.py)

This matches the fixed-alphabet exponent for every fixed \(d\ge2\) and the fair-bit threshold on every nontrivial perfect image, given the reference. The upper bound holds on either promise even for unbounded computation inside each component. A uniform efficient generator realizing inverse-polynomial passage on every reduced YES without a supplied word would give a randomized or quantum SAT algorithm by amplification and literal verification, according to the generator. The rare-label construction leaves that acquisition step open.

## Finite checks

The checker evaluated 32,944 rectangle tests, verified giant bounds on 11,555 simple supports, and checked four sharp disconnected weighted tables plus the three-block endpoint. It verified 1,310,530 exact local probabilities, 8,736 private tickets and all 512 event cardinalities of a three-component source. The marked atom there has mass \(1/16\), compared with \(1/512\) under the independent marginals.

For a literal control, use the 366 tuples \((t+sj)_{0\le j<60}\) modulo 61 for \(s\in\{1,2,4,8,16,32\}\). Every paired-slot graph has both marginals uniform. For its normalized matrix \(B\), the nonconstant trace \(\operatorname{tr}((B^\top B)^6)-1=28751303/1088391168<(3/4)^{12}\). Thus its nonconstant singular norm is below \(3/4\), giving all rectangles error below \(3/16\) by centering their indicators. All thirty exterior components have 122 sites. A three-layer cover retained every signed pair on 32,940 ordinary rows after pivot switches. From the renamed native prints, binary implication solving found a reference satisfying every exterior pair in this fixture. The conditional rare draw reproduced zero failures on 208,620 bare and 274,500 decorated clauses. The ordinary-branch controls lost 1,063 and 1,093 rows. These finite inputs test the sampler, the edits and the literal output score. The asymptotic bounds use the original trimmed-table parameters above. [Checker](../experiments/check_shared_bits_and_large_compact_components.py)
