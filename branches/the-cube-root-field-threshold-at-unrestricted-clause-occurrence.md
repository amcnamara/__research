# The cube-root field threshold at unrestricted clause occurrence

Let \(F\) be a signed CNF of width at most three on \(N\ge1\) named Boolean variables. Draw \(u_i\) independently and uniformly from the \(K=q+1\) projective points \((1,z)\), \(z\in\mathbb F_q\), and \((0,1)\). The full scalar sums all satisfying assignments with their specified activities,
\[
           Z_F(u)=\sum_{x:F(x)}\prod_i u_i(x_i).
\]
For **every finite field**, with arbitrary repeated occurrences, signs, shared pairs and free names,
\[
  \Pr[Z_F(u)\ne0]\le
  \begin{cases}
     \exp[-N/(12K^2)],&\text{width at most two},\\
     \exp[-N/(224K^3)],&\text{width at most three}.
  \end{cases}                                                    \tag{1}
\]
At any fixed width \(w\ge1\) the same method gives \(\exp[-c_wN/K^w]\) with \(c_w>0\). For binary fields and \(w=2,3\), the largest support probability over formulas on \(N\ge w\) sites is
\[
            \exp[-\Theta_w(1/K+N/K^w)].                         \tag{2}
\]
Connected proper formulas of maximum occurrence eight attain the lower estimate uniformly in \(N,q\). The constants in (1) suffice for the exponent and have room for improvement.

Consequently the deterministic prediction “zero” succeeds on every width-three input with probability at least \(2/3\) whenever \(N\ge224K^3\log3\). The previously published connected proper reduction is already hard for \(\oplus\mathrm P\) at every sufficiently large \(q(N)\ge26N^{1/3}\) of the registered uniformly computable binary-field schedules. These results close the field **exponent** for predicting the whole randomly evaluated scalar at unrestricted degree. They give different constants at the transition. The computational question above that transition is a uniform scorer on the supplied clauses and activities. [Ternary padding and hardness proof](typical-zero-scores-and-ternary-path-padding-for-three-cnf.md) · [Earlier fractional matchings, separators and signed stars](typical-zero-field-scores-after-separating-shared-variables.md)

## Many clauses with controlled overlaps

Simplify repeated literals and delete tautologies. An empty clause has zero score. On the clauses of exact size \(j\), greedily keep rows subject to the following capacities. Every nonempty \(s\)-element set of sites belongs to at most \(K^{j-s}\) kept scopes. In particular each whole scope appears at most once in the packing, regardless of signs. At completion every input row of size \(j\) contains a saturated subset. Each rejected row met such a subset at the time it was considered, and every selected whole scope is itself saturated.

For \(M\) selected rows, the chance of avoiding a fully falsified row among them is bounded by
\[
                    \exp[-M/((2^j-1)K^j)].                     \tag{3}
\]
The following sign alignment for the pin event is due to the supervisor. Fix the projective values at all sites except \(v\). If a row missing \(v\) was already fully pinned false, survival is zero. Otherwise list the rows waiting only for a falsifying pin at \(v\). They forbid zero, one, or two distinct projective points at \(v\). Aligning all occurrences of \(v\) to the same sign weakly increases conditional survival since the waiting rows now forbid at most one point. Iterate over sites. The order can reverse for the full score because of arithmetic cancellations. [Sign alignment and its actual-score counterexample](sign-alignment-and-actual-field-scores-on-clause-trees.md)

For aligned signs the bad events are principal increasing events in independent Bernoulli marks of rate \(1/K\). Their total mean is \(\mu=M/K^j\). Given all marks in a particular scope, the sum of conditional probabilities of its distinct overlapping competitors is at most \(\sum_{s=1}^{j-1}\binom js=2^j-2\). For a specified \(s\)-subset of the scope, at most \(K^{j-s}\) competitors intersect in precisely that subset, and each requires \(j-s\) new marks. Hence the ordered dependence sum is \(\Delta\le(2^j-2)\mu\). The zero-count case of the Janson lower-tail inequality gives \(\Pr(X=0)\le\exp[-\mu^2/(\mu+\Delta)]\). This proves (3). A falsified row kills every term of the original score, even in the presence of arbitrarily many other clauses. [Riordan and Warnke, Theorem 1, equation (4) at \(t=\mu\), revised April 2013](https://arxiv.org/pdf/1203.1024)

## Few clauses in the packing

Fixing a chosen set of \(h\) Boolean coordinates writes the full scalar as the sum of \(2^h\) restricted scalars times their activity monomials. A nonzero full sum implies some nonzero restricted sum. Each restriction has independent uniform activities on its remaining sites. This gives a union bound for the nonzero event at cost at most \(2^h\). The fixed Boolean word is only an index in this sum. It imposes no condition on the original random activities. Branches can choose subsequent sets from their already specified Boolean words.

At width two, write \(M_2\) for the number of selected binary rows. If \(M_2\ge N/4\), (3) gives the first line of (1). Otherwise the union \(E_2\) of their sites has size at most \(2M_2\), and the saturated singletons \(S_2\) number at most \(2M_2/K\). Fix the sites of \(S_2\). A remaining nonunary row lies entirely in \(E_2\), since its only available saturated subset was its whole scope. Each of the at least \(N-2M_2\) names outside \(E_2\) now contributes an independent unary factor. The allowed values at a site give the zero form or a nonzero linear form in its activity, including \(u_i(0)+u_i(1)\) for a free site. A nonzero linear form vanishes at exactly one projective point. Thus the cost after branching is at most
\[
      2^{2M_2/K}(1-1/K)^{N-2M_2}
           \le \exp[-(1-\log2)N/(2K)].
\]
This suffices for (1).

At width three put \(a=1/32\) and \(b=7/32\).

1. Pack the ternary rows. If \(M_3\ge aN\), (3) gives \(\exp[-N/(224K^3)]\). Otherwise \(|E_3|\le3aN\). Fix the saturated singleton names now, at most \(3aN/K^2\) of them. Keep the endpoints of the saturated *pairs* for the next stage. There are at most \(3aN/K\) such pairs. A ternary row still having three residual literals is either entirely inside \(E_3\), or has one of these pairs.
2. On each branch pack **all actual residual binary rows**, including triples shortened by the first restriction. If \(M_2\ge bN\), the conditional bound is \(\exp[-bN/(3K^2)]\), regardless of the remaining triples. The first enumeration costs at most \(\exp[3a(\log2)N/K^2]\).
3. Otherwise \(|E_2|\le2bN\). Fix the saturated binary singletons and both endpoints of all parked ternary pairs. This needs at most \((2b+6a)N/K\) further coordinates. Every surviving nonunary row is now entirely in \(E_2\cup E_3\). In particular a surviving triple containing a parked pair has at most one unfixed participant after this step. All fixed sites belong to the same union. At least \((1-2b-3a)N\) remaining names have independent unary factors.

For the last two alternatives, the net negative exponents after paying for the first enumeration are at least
\[
 \left(b/3-3a\log2\right)N/K^2,\qquad
 \left(1-2b-3a-(2b+6a)\log2-3a(\log2)/K\right)N/K .
\]
They are at least \((7/960)N/K^2\) and \((3/320)N/K\), using \(\log2<7/10\) and \(K\ge3\). Both suffice for the second line of (1). Some first-stage branches can choose the binary alternative while others reach the unary alternative. The sum over these \(2^{|S_3|}\) branches costs their number times the maximum conditional bound, which is already included above. This argument preserves the signs of every surviving clause during both substitutions.

## Every fixed clause width

Here is the general version of the delayed pair restriction. Process actual arities from \(w\) down to 2. When a size-\(j\) packing is small, keep the union \(E_j\) of the selected scopes. For each saturated subset of size \(s<j\), schedule its sites to be fixed just **before** processing arity \(j-s\), allowing the final arity one. Previously fixed sites cost nothing further. The number of scheduled sites at this particular pair of arities is at most
\[
           s\binom js M_j/K^{\,j-s}.
\]
The names can vary between the Boolean branches. Each small packing and its newly scheduled names depend only on that branch's actual residual formula.

To see that the last stage factors, follow any surviving row. Initially its arity is at most \(w\). Whenever it reaches a stage equal to its current arity \(j\), its scope either lies in \(E_j\) or contains a scheduled saturated subset of size \(s<j\). By stage \(j-s\) it has arity at most \(j-s\). If any earlier restriction has already shrunk it below its assigned stage, descend to the new arity. This gives a strictly decreasing sequence until the row is unary, satisfied, empty, or wholly in a saved \(E_j\). The truth of a wholly saved row depends only on saved sites after further restrictions.

For explicit constants put \(C=w2^w\), \(c=1/(2^w-1)\), \(R=1+4C/c\), and \(b_j=R^{2-j}/(8C)\) for \(2\le j\le w\). Stop on a packing \(M_j\ge b_jN\). Along any such branch all earlier choices fix at most
\[
            C\sum_{h>j} b_h N/K^j\le cb_j N/(4K^j)
\]
sites before the current packing. Indeed all paid subsets have \(h-s\ge j\), and \(\sum_s s\binom hs\le C\). Equation (3) prices the branch by at least \(cb_jN/K^j\) in the negative logarithm of its local survival probability. If every packing was small, the total saved union has size at most \(w\sum b_jN\le N/4\), and at most \(C\sum b_j N/K\le N/(4K)\) Boolean choices have been paid. The independent unary factors give a net exponent at least \(N/(2K)\). More formally, at a node the union bound is at most \(2^{h}\) times the largest child's bound. Following maximizing children accumulates exactly the fixed-site costs just counted, including when a later packing or its stopping arity depends on earlier choices. This proves the fixed-width assertion with \(c_w=cb_w/2\) for \(w\ge2\). At width one the product of unary forms gives \((1-1/K)^N\). Expanding each forbidden pattern into a row extends the same statement to Boolean constraint tables of the specified bounded arity.

## Matching support on connected proper inputs

The characteristic-independent path certificate extends the following connected support rates to every finite field. On the fixed schedule of the least prime above or equal to \(32N^{1/3}\), an evaluator with two-thirds agreement on each formula suffices to compute the full integer witness count. [Prime-field transfer and integer decoding](integer-counts-from-prime-field-scores-at-the-cube-root.md)

For any nonzero tensor one projective contraction preserves a nonzero tensor with probability at least \(1-1/K\). Choose a nonzero pair of coefficients along that site and use its unique kernel point. For the final site survival is at most \(1-1/K\), since the last tensor is zero or a nonzero linear form. This gives a universal upper bound \(\exp[-1/K]\) for nonempty site sets and a lower bound \((1-1/K)^N\) for any satisfiable formula. Combining the first with (1) proves the upper estimate in (2).

For the lower estimate use binary fields and two previously verified path transfers. At width two, forbid adjacent ones on a path. Its zero probability on \(d\) sites and three fixed-zero pads is at most \(4/K+3d/K^2\). At width three, forbid both constant words on each consecutive triple. Its zero probability with three fixed-zero pads is at most \(16/K+130d/K^3\). Both bounds also apply when fewer pads are used, since their independent survival probabilities are at most one. [Binary path transfer](field-size-for-product-queries-to-sat-witnesses.md#the-cost-of-returning-a-random-exact-score) · [Ternary transfer and its finite normal-space bounds](typical-zero-scores-and-ternary-path-padding-for-three-cnf.md#a-ternary-path-with-live-two-bit-boundaries)

For \(K\ge256\), set \(D=\lfloor K^w/1040\rfloor\). If \(N\le D\) take one path. Otherwise split the \(N\) names into \(h=\lceil N/D\rceil\) nearly equal blocks. Each block has \(w\) fixed-zero pads and the rest form a path. Each block has at least \(\lfloor D/2\rfloor\) names, enough for both the path and its pads. Zero pads are fixed by forbidding each nonzero word on their \(w\) distinct sites. At width three attach the local path to its pad triple by \((\neg p_2\lor x_{\rm first}\lor p_3)\), then join consecutive blocks by \((x_{\rm last}\lor\neg p_1\lor x'_{\rm first})\). At width two the corresponding local and outward joins are \((\neg p_1\lor x_{\rm first})\) and \((\neg p_2\lor x'_{\rm first})\). These proper clauses always hold on the zero pads. The formula is connected, every site receives its own activity, and the scalar factors into independent block scalars. Counting the original clauses gives at most eight occurrences per name.

A block with \(d_i\) path sites has zero probability at most \(x_i=16/K+130d_i/K^w\le 3/16\). Thus the survival product is at least \(\exp[-2\sum_i x_i]\). Since \(h\le1+2080N/K^w\), this gives \(\exp[-O(1/K+N/K^w)]\). For \(K<256\) use one connected satisfiable path. The general tensor lower bound \((1-1/K)^N\) implies the same estimate with an absolute constant for each of the two widths. This proves (2) at every \(N\ge w\), including the regime where a single path's additive extinction estimate has ceased to give a positive lower bound.

## Prediction and verification

On independent uniform activities, the original deterministic scorer now achieves error at most \(2^{-r}\) on width \(w=2,3\) in \(2^{O(K^w r)}\operatorname{poly}(|F|,q,r)\) time over binary fields with the registered representation. Return zero at \(N\ge12K^2 r\) for width two or \(N\ge224K^3 r\) for width three. Below the chosen cutoff even exact Boolean enumeration takes the claimed time. The implemented recursive scorer also retains its previous disjoint-clause shortcut and exact unary contraction. Its Boolean branches fix disjoint assignment cases, so its tree has at most polynomial overhead times \(2^N\) even when it refines error budgets in recursive calls. A knowingly wrong answer on a sufficiently rare supplied activity is permitted by this average-case interface.

A scorer that works at the large-field schedule with the prescribed two-thirds agreement for every input formula is equivalent to computing \(\oplus\mathrm P\) in the corresponding bounded-error model. The lower direction already holds on connected proper formulas of maximum occurrence eight. Equation (1) supplies a uniform unconditional scorer below a sufficiently small constant times the same power. Exact constants for the two-thirds boundary and an unconditioned quantum algorithm at large field remain open. Establishing the latter would be additional evidence needed for the project's conditional objective.

The checker verifies 3,360 subset capacities, 660 successive pin alignments, and 56,592 literal scores over three finite fields. It exercises all three stopping cases, delayed subsets also at arity four, supplied restricted words, rare errors at the actual new scorer cutoffs and the original positive transfers. It checks 92,400 literal connected-block clause evaluations, 480 field product factorizations and 32,714 growing printed rows. The finite checks replay examples of the derivation. Equation (3) uses the established Janson inequality and (2) uses the two cited transfer bounds. [Packing and printed examples](../experiments/graded_packings_for_projective_witness_scores.py) · [Reproducer](../experiments/check_graded_packings_for_projective_witness_scores.py) · [Updated scorer](../experiments/typical_projective_scores_of_three_cnf.py)
