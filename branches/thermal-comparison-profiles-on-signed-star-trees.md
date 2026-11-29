# Finite-temperature comparison profiles on signed-star trees

On either original microscopic printer of the successful spaced SAT lift, consider a proposal that emits the nineteen comparisons of each retained star along a tree, edits a small fixed fraction of the blocks, and completes the native word consistently with the resulting comparisons. At the registered activity \(t=2^{-256}\), polynomially many such charts with polynomial bond dimensions have **full native reverse second moment \(2^{\Omega_t(P)}\)**. Their output laws also have total variation distance tending to one. The tree, retained stars, signed comparison bases, tensors, mixture weights, edit locations and methods of completing the word may use the entire input. A normalized nonnegative chart probability table may have arbitrary *signed* entries in its tensor representation. Quantum tree states measured locally are included by squaring their bond dimensions.

The preceding result on one tree edge treated exact sound support and the uniform attainable profiles. Its grouped preorder also supplies an extensive sum of shared dimensions. Here it controls the actual Gibbs target, including all named private spins, and even charts that emit inconsistent profiles before editing. The hypothesis concerns **emitting the comparison profile**. An algorithm with shared access to a finished exterior can evaluate the comparisons directly. In particular uniform exterior bits produce the uniform attainable profile in ordinary polynomial time. [Original tree separator](exact-tree-messages-for-whole-star-comparisons-on-the-spaced-lift.md) · [Kernel-checked original cuts](kernel-checking-the-preorder-rank-charge-on-signed-star-trees.md) · [Earlier one-cut physical bound](common-bits-across-every-guarded-syndrome-order.md) · [Kashyap, minimal tree realizations of linear codes, arXiv v1 and IEEE TIT 2009](https://arxiv.org/abs/0711.1383)

At the actual activity, signed balance and a rare exterior perturbation give an explicit full-moment guarantee after editing a fraction \(2^{-864}\) of comparison blocks at \(C\ge2^{2^{-853}P}\) for all sufficiently large lifts. [Quantitative temperature and edit bound](a-quantitative-thermal-edit-rate-for-signed-comparison-trees.md)

## A finite bound at every fixed positive activity

Let \(n_j\ge15P/16\) stars be retained in chart \(j\). Its attainable affine comparison image has rank \(r_j\le N=60P/D\), with \(D=3571320\). Write \(A=2^{19}\) for the block alphabet. Use the grouping of the original subcubic tree with \(b=\lfloor H/20\rfloor\), \(a=\lfloor b/2\rfloor+1\) and \(K_j\le n_j/a\) cut edges. Each connected piece has at most \(b\) assigned stars. Its star comparisons are linearly independent by the signed socket event. For the bond dimension \(d_{je}\) of the probability table define
\[
 B_j=\sum_{e\ \mathrm{cut}}\log_2 d_{je},\qquad
 s_t=\frac{t^{2D}}{1+t^{2D}},\qquad \alpha=-\log_2(1-s_t).
\]
Allow up to \(\lfloor\delta_j n_j\rfloor\) entire star outputs of chart \(j\) to change after emission, \(0\le\delta_j\le1-1/A\). Set \(h_A(z)=H_2(z)+z\log_2(A-1)\), where \(H_2\) is binary entropy in bits. For any mixture of \(R\) such completed laws, with arbitrary weights, put \(K_*=\max_j K_j\). Then
\[
 \boxed{\quad \log_2 C(\pi,Q)\ \ge\
  \min_j \{\alpha(19n_j-r_j)-2B_j-n_j h_A(\delta_j)\}
       -K_* \log_2 R .\quad}                                             \tag{1}
\]
Here \(C=\sum_x\pi(x)^2/Q(x)\) on **full native words**. Zero proposal mass on a positive target atom gives infinity. The same proof prices selection after seeing \(R\) proposed profiles, with arbitrary correlations between the draws, by replacing the last term with \(-(K_*+1)\log_2 R\). In either model the returned native word must induce the selected profile up to the allowed edits.

For fixed \(0<t\le1\), choose any positive \(\delta\) with \(h_A(\delta)\le\alpha\). If \(B_j\le\alpha n_j\) and each \(\delta_j\le\delta\), the expression before the menu cost is at least \(15\alpha n_j\), using \(r_j\le n_j\). The local rank scale \(a=\Omega_D(P^{4/5})\) makes \(K_*\log R=o(P)\) for polynomial \(R\). Polynomial bond dimensions also imply \(B_j=o(P)\). Hence all sufficiently large such lifts have \(\log_2 C\ge14\alpha\min_j n_j\). The coefficient and admissible edit fraction can be extremely small at the original activity. [Socket hypotheses and fixed replica size](every-whole-star-order-has-a-wide-interface-on-the-spaced-sat-lift.md)

## Pricing common comparisons in the native law

At a fixed setting of every other microscopic bit, changing an original exterior bit affects at most two failed clauses per incident source occurrence. Of the two path guards containing its literal, at most one can change loss, because the two implications share the same pair of private path spins in opposite directions. The trailing clause containing the literal contributes at most one more. The extra two decorated clauses do not contain that literal. The anchor and end rows have fixed values in this comparison. The Gibbs odds ratio is at most \(t^{-2D}\) in either direction. Consequently each bit value has conditional probability at least \(s_t\), which persists on averaging over any unexposed bits. For \(\ell\) independent linear comparisons, take invertible pivot columns and fix all other exterior sites. Each requested affine value specifies all \(\ell\) pivot bits. Exposing those bits sequentially bounds its probability by
\[
                           (1-s_t)^\ell=2^{-\alpha\ell}.                 \tag{2}
\]
The same bound holds after summing the private spins on either printer. Relabeling spins or flipping literal gauges preserves it. [Literal microscopic blocks and complete conditional sums](../experiments/check_sat_loss_at_five_row_junctions.py)

In the preorder of the connected pieces write \(V_i\) for the comparison span of piece \(i\), \(U_i\) for the union span of previous pieces, and \(\ell_i=\dim(V_i\cap U_i)\). The root piece has \(\ell_i=0\). On any attainable word the evaluation \(Y_i\) of a fixed basis of this intersection is a function both of the current piece \(X_i\) and of the past \(X_{<i}\), after accounting for the known signs. Rank increments give the exact identity
\[
                     \sum_{i>0}\ell_i=\sum_i\dim V_i-r_j=19n_j-r_j.
\]
This uses a different common value at each step. Independence of the \(Y_i\) is unnecessary.

## Cutting a signed probability tensor

Cut the \(K_j\) original edges separating the pieces. Across any one piece versus the rest, the rank of the joint probability table is at most the product of dimensions on the boundary of that piece. Expanding only those boundary indices gives a sum of that many separated terms. Summing over all later pieces and normalizing the positive prefix rows shows that all conditional distributions of \(X_i\) given a positive prefix lie in a linear space of some dimension \(m_i\) no greater than this bound.

Choose \(m_i\) coordinate columns that distinguish this space, and a basis of actual conditional probability rows on which the absolute determinant in those columns is maximal. Replacing one basis row by any conditional row shows by Cramer's rule that every coefficient has absolute value at most one. All basis rows are probability distributions. Their uniform average \(q_i\) therefore dominates every conditional row after multiplication by \(m_i\). The chain rule gives the pointwise inequality
\[
                      q(z)\le \left(\prod_i m_i\right)\prod_i q_i(z_i)
                             \le 2^{2B_j}\prod_i q_i(z_i).               \tag{3}
\]
Each cut bond meets two pieces. An empty piece needs only one row. No lower bound on positive probabilities or sign restriction on the internal factors enters this argument. For a Born probability from a pure tree tensor state with bond dimension \(\chi_e\), contraction with its conjugate gives \(d_e\le\chi_e^2\), including complex amplitudes. A tree of local quantum channels has the same bound for a transmitted system of dimension \(\chi_e\) in an operator basis, provided all correlations between pieces travel through the specified bonds.

For the informed edits, independently keep each raw block with probability \(1-\delta\), otherwise replacing it uniformly by one of the \(A-1\) other blocks. Every allowed transition to a particular final profile has probability at least \(2^{-n h_A(\delta)}\) under this channel: the smallest probability up through the edit budget is bounded by \((1-\delta)^{(1-\delta)n}(\delta/(A-1))^{\delta n}\). At \(\delta=0\) use the identity channel. Thus the law of any informed edit kernel on this radius is dominated pointwise by \(2^{n h_A(\delta)}\) times the independently perturbed law. Applying the independent channels to a tree probability table preserves the bond sizes. Formula (3) now furnishes some product law on the pieces that dominates the completed chart's projected output after multiplication by \(2^{2B_j+n_jh_A(\delta_j)}\). This argument also works for a subprobability law of accepted outputs at its actual, unnormalized mass.

## Full second moment and a test event

For one chart and any target distribution \(P'\) on attainable profiles, relative entropy in bits from a product law on the pieces is at least
\[
        \sum_{i>0} I_{P'}(X_i;X_{<i})\ \ge\ \sum_{i>0}H_{P'}(Y_i).
\]
The first inequality follows by expanding the logarithm and adding the marginal relative entropies. The second holds because \(Y_i\) is a deterministic function of both arguments. Projection from a full native word and pointwise domination as above give the same lower bound for relative entropy to the actual chart, less \(2B_j+n_jh_A(\delta_j)\).

For a mixture with weights \(w_j\), attach to the full target \(\pi\) the chart label drawn from the proposal posterior given the native word. This preserves \(D(\pi\|Q)\). Let \(p_j\) be the marginal of that label under the extended target. Conditional on \(j\) of positive mass, the probability of any \(Y_i=y\) is bounded by \(2^{-\alpha\ell_i}/p_j\) by (2). Its entropy is at least \(\alpha\ell_i+\log_2 p_j\). Sum over the nonroot pieces, average over \(p_j\), and retain the nonnegative label divergence \(D(p\|w)\). The payment from the conditional entropies is at most \(K_*H(p)\le K_*\log_2 R\). Jensen's inequality gives \(\log_2 C\ge D(\pi\|Q)\), proving (1). If the selector sees all draws first, its joint mass on choosing \(j\) and returning a given projected profile is bounded by the independently perturbed marginal times the same edit factor, without \(w_j\). Conditioning on the chosen label costs at most one additional \(H(p)\) after the label chain rule.

A single event separates total variation as well. For every chart take the product dominator of its perturbed law from (3). Under \(\pi\), the expected \(q_i\)-mass of the realized common class is at most \(2^{-\alpha\ell_i}\), by (2). For \(T\ge1\), keep only native words at which every nonroot piece in every chart has common-class mass at most \(T2^{-\alpha\ell_i}\). This event has target probability at least \(1-\sum_j K_j/T\). At each step of a product draw, the previous pieces determine the required common value if the prefix is extendible. The probability of matching it and meeting the given threshold is at most \(T2^{-\alpha\ell_i}\). Backward summation, with the smoothing and signed bond costs, bounds the event's probability in chart \(j\) by
\[
              2^{2B_j+n_j h_A(\delta_j)-\alpha(19n_j-r_j)}\,T^{K_j}.
\]
Under the fixed-activity polynomial bounds above, \(T=2^{\alpha a/2}\) makes the target probability tend to one and the proposal probability exponentially small in \(P\). The event is defined using the chart laws and carries no efficient evaluation claim.

## Uniform profile control

With a uniform exterior, every piece marginal is uniform on its complete local alphabet. The best unrestricted product probability table on those pieces has exact reverse moment \(2^{19n-r}\) against the uniform attainable profile. Indeed the mean logarithm of each component's probability under its local uniform marginal is at most \(-19|i|\), with equality for the uniform law. The uniform product on all emitted blocks attains equality in the full calculation. This control is on the *comparison alphabet*, which contains unattainable arrays. For polynomial charts and bonds, (1) at \(t=1,\delta=0\) recovers that exponential rate up to \(o(P)\) for a fixed retained comparison map. Uniform original exterior bits followed by evaluating the comparison map provide a separate exact sampler on its image.

The \(K_*\log_2 R\) subtraction in (1) is attained for the underlying class-counting argument. Repeat the same uniform \(d\)-bit word in \(k+1\) pieces and use \(2^b\) charts indexed by its first \(b\) bits. Inside each chart draw the remaining bits independently in each piece. All cut common classes have size \(2^d\), and a direct sum over the diagonal gives \(C=2^{k(d-b)}\). Here the exact cost of the posterior label is \(kb\) bits. This test concerns repeated profiles; it makes no sharp-constant assertion for the spaced lift.

## Finite checks

The literal-row audit covered all 768 outside settings of the single-occurrence loss difference over signs, slots and printers. The maximum two occurred in 96 settings. Exact private-spin summation on an eight-clause source verified 3,450 affine atom caps and 13,800 more with a raw pin at three rational activities, including \(2^{-256}\). Lifting a nonuniform four-bit proposal with the true remaining conditionals gave the exact same full and projected second moment. Four complete named draws on each printer had respectively 87 and 111 spins. The general result uses the uniform finite-energy and rank proofs on the growing lift.

A square slack matrix supplies a signed rank-three factorization whose support requires four rectangles to cover. The product dominator worked with hard zeros, positive weights and a measured qubit tree with destructive interference. The suite checked 1,536 edited atoms, 36 exact moments and 144 separating-event bounds. Sixty choices of chart count and common bits attained the stated posterior cost, with 47,656 probability atoms enumerated. [Checker, signed tensors and named conditional draws](../experiments/check_thermal_comparison_profiles_on_signed_star_trees.py)

~~~sh
python3 -B experiments/check_thermal_comparison_profiles_on_signed_star_trees.py
python3 -B experiments/check_preorder_rank_on_original_tree_edges.py
python3 -B experiments/check_sat_loss_at_five_row_junctions.py
~~~
