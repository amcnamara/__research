# A short interval of single-port queries on the full SAT image

A deterministic scan of the printed proper three-literal clauses selects \(K=O(d+N/\kappa)\) consecutive port flips on the complete doubled physical image. Here \(d\) is the original occurrence bound, \(N\) the selector count and \(\kappa=\log_2(1/\lambda)\). At each query all the other first-copy ports are fixed. Both sets of centers, all second-copy ports and all physical auxiliaries remain free. The construction applies at every original admissible strength and on every legal physical ordering.

For all sufficiently large inputs at fixed strengths, every queried port on NO has odds of one at most \(4\lambda\). On YES at least one in 54 of the selected indices has odds at least \(\lambda^{15/16}\). There is also a decision reduction requiring only independent samples of the **single unlabelled bit** obtained at a uniformly random index. Its mean on YES is at least \(\lambda^{113/128}/2\), and on NO it is at most \(4\lambda\). Obtaining that bit law efficiently remains open. [Full-path marginal reduction](reading-sat-through-one-port-log-odds.md) · [Cold conditional and fixed-parameter algorithms](exact-completion-at-a-cold-port-anchor.md)

## Choosing the masks from clauses

Let \(m\) be the number of old clauses. In the compiler gauge the zero word fails \(v_0\ge m/8\) of them. Work on a frontend of three distinct sites per clause. Such a frontend can also be made before compilation from nonempty proper rows of width at most three. Complete a short row with all sign patterns on fresh padding sites. A false old row contributes exactly one new failure for every padding assignment, and a true row contributes zero. At most four rows replace any old row, so the NO fraction loses at most a factor of four and the occurrence bound stays constant. Apply the compiler's ordinary gauge after this conversion. For an already compiled proper source the procedure below uses its supplied gauge.

At a grouped mask all first-copy occurrences of a variable \(i\) have the same bit. Starting at all zeros, flip one unflipped variable group at a time. Write \(w\) for the number of one ports and \(v\) for the number of currently false old clauses. The minimum first-copy active loss over its centers is exactly \(v\) at these masks. Put \(e=w-v\). For group \(i\) of size \(d_i\), flipping it increases \(e\) by \(d_i+\mathrm{repaired}_i-\mathrm{broken}_i\), between zero and \(2d_i\). Select a group maximizing this gain divided by \(d_i\), breaking ties by its printed label.

While \(e<0\), some group has gain per port at least \(36/47\). Let \(r=(v_0-v)_+\). At least \(r\) originally false rows are now true. Each uses a flipped occurrence and stays true under every remaining single group flip, since all its literals were positive in the zero gauge. Of the \(3v\) occurrences in currently false rows at least \(3v-w+r\) are unflipped, each repairing its row when selected. Distinct-site properness lets us count the repairs within each group. Each remaining true row could be broken by at most one group, since its unique true literal would have to be flipped. Summing the gains and dividing by the remaining total degree gives the weighted average lower bound
\[
             \frac{2m+4v-2w+2r}{3m-w}.
\]
For fixed \(v\) this bound decreases weakly in \(w\). Since \(w<v\) and \(v_0-v\le w\), it is at least
\[
  \frac{2m+2\max(v,v_0)}{3m-v}
       \ \ge\ \frac{2m+2v_0}{3m-v_0/2}\ \ge\ \frac{36}{47}.
\]
The scan reaches \(e\ge0\). All gains and tie comparisons use integers from the input.

For repetition \(a\), the compiler has \(\lambda=(2559/2560)^a\). Put \(h=a/1775\) and \(b=\lceil 6N/h\rceil\). The integer comparisons \(2560^{1774}<2\cdot2559^{1774}\) and \(2560^{1775}>2\cdot2559^{1775}\) give \(h<\kappa<(1775/1774)h\). The original \(N\le224m,\ \kappa\ge21504\) imply \(b\le\lceil m/8\rceil\). Choose \(p_-\) as the last grouped mask with \(e\le-b\) before the first grouped \(p_+\) with \(e\ge0\). Write \(K=w_+-w_-\), and expand the intervening groups into their individual ports in any order. The first and last groups cost at most \(2d\) together. Strictly between them the grouped excess grows within \((-b,0)\), and every move earns at least \(36/47\) per port. This includes the case in which one group crosses both levels, whose cost is at most \(d\). The grouped gain bound also gives
\[
 \frac{3N}{\kappa}\le\frac b2\le K\le 2d+\frac{47}{36}b,\qquad
       0\le e_+<2d,\qquad 2K\ge b+e_+.                                        \tag{1}
\]
At an intermediate partially flipped group, use the exact \(v(p)\) including the sum of minority counts of the ports at each center. One port changes one old test and one minority count by at most one each. Its increase in \(w-v(p)\) is at most three. Every intermediate mask therefore has \(e(p)\le3d\). [Exact minimum with divided groups](anchoring-one-port-array-on-the-complete-reduction.md#the-two-costs-of-an-anchor)

## An extensive contrast between the two endpoints

Write \(Z(p)\) for the full physical weight of the clamped array, and \(P(p),A(p)\) for its passive- and active-majority contributions. Use \(B\) for the common physical normalization. The pointwise compiler comparisons give
\[
 B\lambda^w\le P(p)\le B C_P^N\lambda^w,\qquad
 A(p)\le B C_A^N\lambda^{v(p)+u},\qquad
 Z(p)\ge B2^N\lambda^{v(p)}\quad\text{on YES}.
\]
Here \(C_P=1.01(1+\zeta)(1+\lambda)^2<2^{1/32}\), \(C_A=4\cdot1.01(1+\zeta)<4.1\), and \(u=0\) on either promise can be strengthened to \(u=gs\) on NO. The per-copy clause count \(s=7m\), \(N\le32s\) and \(\kappa g\ge96\) imply \(\kappa gs\ge3N\). The lower passive bound is realized by the homogeneous passive sector with the unpinned Boolean bits zero. These inequalities sum the physical degrees of freedom on the original connected image. [Compiler likelihood comparisons](anchoring-one-port-array-on-the-complete-reduction.md#exact-likelihood-comparisons)

Set \(T(p)=\log_2[Z(p)/(B\lambda^w)]\). At the cold end \(0\le T(p_-)\le N/16\) for all large \(N\), since its active contribution relative to \(B\lambda^{w_-}\) is at most \(4.1^N2^{-\kappa b}\le2^{-3N}\). This is also the certified cold weight test for the exact rare-sector sampler wherever the passive sampler is available.

At the other end let \(H_+=B2^N\lambda^{v_+}\). On YES, \(Z(p_+)/H_+\ge1\). On NO the ratio is at most \((C_P/2)^N+(C_A/16)^N\le2^{-N/2}\) for all large \(N\), since \(e_+\ge0\). Let \(\ell_j\) be the base-two log odds at the \(j\)-th free port, using the common values of the adjacent masks for all other ports. The exact telescope gives \(\sum_j\ell_j=\log_2[Z(p_+)/Z(p_-)]\). Thus, for \(J\) uniform on the \(K\) indices, the statistic
\[
       (K/N)\mathbb E\ell_J -1+(v_+-w_-)\kappa/N
\]
is at least \(-1/16\) on YES and at most \(-1/2\) on NO. This version uses the actual integer endpoint data and the original fixed-parameter gap inequalities.

For the remaining quantitative statements take \(N\ge16\kappa(d+1)\) and \(N\ge32\). Smaller inputs form a finite direct-decision regime at fixed compiler strengths. By (1),
\[
                    3\le K\kappa/N<8 .
\]
Indeed the upper bound is at most \((47/6)(1775/1774)+1/8<8\). On NO every clamped mask in the interval has \(A(p)/P(p)\le 4.1^N 2^{\kappa e(p)-3N}\le 2^{-3N/4}\), since \(\log_2 4.1<33/16\). Consequently \(0\le T(p_+)\le N/16\) on NO. On YES, \(T(p_+)\ge N+\kappa e_+\ge N\). The simpler statistic
\[
       U=\frac K N(\mathbb E\ell_J+\kappa)=\frac{T(p_+)-T(p_-)}{N}              \tag{2}
\]
is at least \(15/16\) on YES and at most \(1/16\) on NO. Scaled additive error \(1/8\) suffices.

## One-port likelihood at original strengths on every layout

With the other first-copy ports clamped, let \(O_P,O_A\) be the odds of one in the passive- and active-majority sectors. Uniformly in the clamped pattern,
\[
                 \lambda/3\le O_P\le3\lambda,\qquad
                 \lambda^2\le O_A\le\lambda^{-2}.                               \tag{3}
\]
To see this, expose the selector of the changed raw pin and the selectors of its three work gates (one old clause and two implications). Conditional on either raw bit value and either majority, each of these at most four selectors disagrees with the majority with probability less than \(1/32\). This follows by flipping its connected minority component at any fixed nonselector Boolean assignment and summing the resulting geometric bound. It is uniform over the values of all raw pins. Hence the subevent where all four agree has at least \(7/8\) of the sector mass at each value of the bit. [Uniform component estimate and physical bridge comparison](interior-selector-marginal.md)

On that subevent, cut the bridges incident to the raw pin's \(a\) private pairs and the three gates' \(5a\) pairs each. Each deleted bridge has a normalized positive factor between \(b_-\) and \(b_+\), and at most \(32a\) are removed. Restoring the bridges can change the odds ratio by at most \(\rho^{32a}\le2\), using \(2D_1=2[a(5+16J_{\rm sel})+1]\ge42a\) for the original selector coupling \(J_{\rm sel}\ge1\). This argument allows interspersed packets. All other Boolean sites except the three private gate bits can be held fixed; no remaining factor reads those private bits or changes with the port. Summing the local gate bits therefore uses their isolated tables. After integration, summing over the common exterior preserves the ratio bounds. Restoring the omitted selector configurations contributes at most a further factor \(8/7\) in either direction.

At passive selectors the isolated raw pin has odds \(\lambda\), and each summed gate has weight \(1+\lambda^2\) or \(1+\lambda\). Thus the odds differ from \(\lambda\) by a factor at most \((16/7)(1+\lambda)^3<3\). At active selectors the raw pin is neutral. A false input clause has gate weight \(2\lambda\); a true one has weight \(1+\lambda^2\) or \(1+\lambda\). At most two of the three affected clauses are false because the two implications between a port and its center cannot both fail. At either bit value the product is between \(4\lambda^2\) and \((1+\lambda)^3\). Since \((16/7)(1+\lambda)^3<4\), this proves the two active bounds. The full odds are a weighted mean of the sector odds and therefore satisfy \(|\ell|\le2\kappa\). [Printed five-row gate tables](passive-sampling-on-the-packet-ordered-complete-image.md#the-raw-cost-after-summing-the-gate)

There is an extensive change in the *unnormalized* endpoint masses on both promises. From (1) and the sector upper bounds,
\[
 \log_2[Z(p_+)/Z(p_-)]
 \le 1+N\log_2 4.1-\kappa(K-e_+)
 \le 1-(3-\log_2 4.1)N+\kappa e_+/2
 \le -N/2.
\]
The same fixed normalization cancels at both endpoints. By (3), **any** path of one-port flips between masks with this raw log-partition swing has length at least \(N/(4\kappa)\). On YES the normalized swing of at least \(15N/16\) in (2) also gives \(5N/(16\kappa)\) steps, since any one-port change in \(T\) has magnitude at most \(3\kappa\). Shortening the list of alternative masks and drawing a few random query indices are distinct operations.

## A test on a single uniformly selected bit

On NO each queried full odds ratio is at most \(3\lambda(1+2^{-3N/4})\le4\lambda\) by (3) at the two adjacent masks. On YES put \(G_j=1+\ell_j/\kappa\). Equations (1)–(3) imply \(\mathbb E G_J\ge15/128\) and \(G_j\le3\). If a fraction \(f\) has \(G_j\ge1/16\), then \(15/128\le 3f+(1-f)/16\), so \(f\ge7/376>1/54\). Each such index has odds at least \(\lambda^{15/16}\). A pointwise test distinguishing these odds from \(4\lambda\) on the promised low and high cases, with arbitrary answers in between, suffices using a constant number of uniform indices. Fifty-nine independent indices hit a high case with probability greater than \(2/3\) on YES, before accounting for errors of the test.

One can instead discard the index and retain only its conditional Bernoulli bit. Write \(q\) for the resulting mean. On NO, \(q\le4\lambda\). On YES, \(\mathbb E\ell_J\ge-r\kappa\) for \(r=113/128\). For \(\ell\le0\) the Bernoulli probability \(2^\ell/(1+2^\ell)\) is at least \(2^\ell/2\), hence at least the tangent line to \(2^\ell/2\) at \(-r\kappa\). For \(0\le\ell\le2\kappa\) that line is at most \([1+(2+r)\kappa\ln2]2^{-r\kappa}/2<1/2\) at the stated strengths, so it remains a lower bound there as well. Averaging the line gives \(q\ge\lambda^r/2\). Take \(\lceil4\lambda^{-r}\rceil\) independent bits and report YES at the first one. On YES the miss probability is at most \(e^{-2}\); on NO the false-hit probability is at most \(16\lambda^{1-r}+4\lambda<1/3\). This trial count is constant in input length at fixed strengths. It can be very large as a function of strength.

The unsolved primitive can now be stated as generating that averaged bit, or estimating its mean sufficiently to distinguish these two intervals on both promises. A uniform polynomial-time quantum implementation at the stated fixed parameters would put SAT in BQP. Under the external premise \(P=\mathrm{BQP}\) this would give \(P=NP\). The mask constructor itself supplies only the queries.

The program accepts the printed old clauses, physical selector count and repetition count, and returns the two port words and the intervening flips. A selected one-based step returns the clamped array with just its measured port free. Exact controls checked 27,120 coherent assignments and 6,792 available group moves, 3,456 local gate comparisons, and connected YES and NO families. In two 1,024-block examples the intervals used 42 and 48 individual ports. On a small proper triple, two independent transfer directions summed 1,024 raw configurations with both copies' centers and the whole second copy released. This weak-parameter ring checks the physical telescope. The original-strength inequalities are proved above. [Mask constructor and checks](../experiments/short_port_log_odds_window.py)

    python3 -B experiments/short_port_log_odds_window.py
