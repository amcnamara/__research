# Almost-odd honest words and interpolation between the two pivot polarities

The complete pure 15+15 reduction can be chosen so that **every YES source has a perfect word with fewer than \(2^{-50}s\) even-parity literal triples**. Every exception occurs on the inactive side of its honest pivot. Here \(s\) is the original ternary row count. The connected, bounded-occurrence, growing old girth and strict \(3s/32\) NO loss survive. The additional choice is relative-accuracy integer weights on the finite proper inner-test support. The result also holds with any smaller prescribed constant upper bound on the honest exception density by fixing smaller reduction parameters. [Complete balanced source](gap-hardness-at-thirty-occurrences-on-the-repair-shore.md) · [Connected high-girth lift](growing-incidence-girth-at-the-hard-repair-shore.md)

There is an input-only randomized constructor when the exception density \(\epsilon\) and a computable exterior rank \(r\) satisfy \(\epsilon r=O(\log(s+2))\) and \(\epsilon\le1/16\). It gives a strict native witness with bounded error on that class. The algorithm reads the signed clauses and designated pivot names, or uses the earlier signed-multiplicity recognition rule. The rank counts differences between rows on opposite polarities of each pivot. On connected growing-girth perfect inputs of any fixed exterior degree \(D\ge512\), a sparse planting makes the sampled linear system itself inconsistent except with probability \(\exp[-\Omega(\epsilon r)]\). This matches the exponential dependence for the specified interpolation procedure. The full reduction provides a small constant honest density and can have extensive rank. The conditional complexity objective remains open. [Signed sampler](../experiments/interpolating_opposite_row_differences_on_the_near_odd_source.py) · [Predecessor on exact odd parity](choosing-the-active-pivot-polarity-before-the-exterior-word.md)

## The actual honest row distribution

Use the \(\{0,1\}\) convention in which a false literal has value zero. In Håstad's \(3S^{e}(u)\) test the honest pivot answer is fair. If false, the two exterior answers are opposite. If true, the exterior answers agree except with probability \(e\). In the latter exceptional case the ordinary row has two true literals. Everywhere else the triple has odd parity. The probability of even parity is exactly \(e/2\) at every fixed satisfying outer assignment. The \(F3S^\delta\) mixture draws an index uniformly from \(t=\lceil1/\delta\rceil\) possibilities. Its first noise is \(\delta\), and successive noises are multiplied by \(\lambda=\delta^{1+2/c}2^{-1/c}<\delta\), with the constant \(c>0\) in the test. Thus
\[
 \bar e=\frac{\delta(1-\lambda^t)}{t(1-\lambda)}
      \le \frac{\delta^2}{1-\delta}.
\]
This bound uses the schedule in the perfect-completeness test. [Håstad, Test \(3S^e\) step 4, Test \(F3S^\delta\) and Lemmas 6.6, 6.12–6.13](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/max3satl.pdf)

Condition first on the outer clauses coming from distinct copies as in the balanced reduction. This removes no inner choices conditional on an eligible outer tuple. Its satisfying \(W\)-assignments project onto all \(K=2^u\) Boolean \(U\)-assignments. Choose one representative \(y\) above each. For the two exterior queries to fold to one name, their restrictions must be equal or complementary. At these representatives those events have respective probabilities \(((1-e)/2)^K\) and \(((1+e)/2)^K\). The \(K\) values of the random \(f\) are independent, and each representative has a separate noise choice. The full satisfying domain can only reduce the two collision probabilities. The removed mass \(q\) is therefore at most \(2(3/4)^K\) for \(\delta\le1/2\). Increase the fixed repetition count to give \(q\le\eta\). For \(\eta=2^{-25}\) the collision bound already holds at \(K=64\).

Before removing collisions, at each folded pivot name the two signs have equal mass, since \(f\) and \(-f\) are equiprobable. On the normalized proper support, total signed imbalance, the sum of the absolute differences at the pivots, is at most \(q/(1-q)\). Choose positive integer weights giving pointwise relative error at most \(\rho\le\eta\) there. One may multiply the unnormalized positive probabilities by a common integer and round up. Taking the multiplier at least \(1/(\rho p_{\min})\), where \(p_{\min}\) is the smallest positive inner mass, bounds the relative increase from rounding up by \(\rho\). After normalization every density ratio lies between \(1/(1+\rho)\) and \(1+\rho\). The inner table types are finite at fixed parameters. One common multiplier over the types preserves the relative weights of outer choices and has constant cost per choice. Equivalently, rational fixed type weights can be chosen in the same intervals. This choice satisfies the original total-variation error requirement.

Let \(\ell\) be the fraction removed by trimming the heavier sign at each pivot of the rounded proper input. The total absolute probability change under relative rounding is at most \(\rho\), so \(\ell\le q/(1-q)+\rho\). Trimming deletes rows while keeping the honest word. Its new even fraction is at most
\[
  \frac{(1+\rho)\bar e}{2(1-q)(1-\ell)} .
\]
If the implementation only guarantees total variation \(\eta\) on the normalized proper distribution, the same argument allows an additive \(\eta\) in its pre-trim even mass and adds \(2\eta\) to the imbalance bound. The relative version is what gives the quadratic guarantee below.

For a balanced pivot with \(k_v\) old occurrences of each sign, any particular occurrence is represented equally often within its sign across all indexed 15+15 selections, counting repetitions by position. The common injection factor for 60 clone names is independent of the selected occurrences. The ceiling multiplicities give pivot weights in \([C k_v,(1+\eta)C k_v]\) before common factors. Consequently the coherent honest even fraction increases by a factor of at most \(1+\eta\). Both the square-cloud stage and the trimmed high-girth tuple stage repeat every preceding star equally often. On copied honest bits they preserve each of its thirty literal truth vectors. The component replication uses a common replication factor. In each connecting or padding star, each row has its own fresh exterior variable, so its literal parity can be made odd while keeping the old sites fixed. These operations preserve the one-sided location of every remaining exception.

In the **pure** final source the even fraction is bounded above by
\[
 \epsilon_{\rm lift}\le
 \frac{(1+\eta)(1+\rho)\delta^2}
      {2(1-\delta)[1-2q-\rho(1-q)]}.
\]
Taking \(\delta=\eta=\rho=2^{-25}\), with \(q\le\eta\), gives a strict bound below \(2^{-50}\). This choice obeys the earlier NO soundness budget since Håstad's soundness increment is at most \(5\delta/8\). Smaller fixed errors can be used with the same argument. On the optional mixed variant an opposite pair of three-literal rows always has one even triple. Its two fresh sites can satisfy both disjunctions after the pure word is constructed. The measured parity statement concerns the old literal triples. Both physical printers still score the true ordinary loss under their private completion. [Pointwise lifting identity](local-degree-transfer-for-five-row-source-loss.md)

## Cancel the pivot before sampling

Write the negation bits of row \(e=(p,a,b)\) as \(n_p,n_a,n_b\). Given the exterior word \(x\), the pivot bit requested by odd parity is
\[
 d_e(x)=1\oplus n_p\oplus n_a\oplus n_b\oplus x_{|a|}\oplus x_{|b|}.
\]
Pick a uniform pivot and, independently within it, one positive and one negative row. Request \(d_e(x)=d_f(x)\). This is a four-variable affine equation in the exterior bits. Let \(r\) be the binary rank of all its coefficient rows. The 29 differences to a single reference row at each pivot span the same space, since the complete bipartite graph of positive and negative rows is connected. There are at most \(2^r\) distinct global patterns of responses for all exterior words. If a full old word has even fraction at most \(\epsilon\), its exterior has disagreement probability \(\alpha\le2\epsilon\) by charging either sampled leg. Equality \(\alpha=2\epsilon\) holds if all its even rows lie on the inactive side, because only one sampled leg can then be even.

For a proposed \(x\), let \(i,j\) be the numbers of exterior literal pairs with equal truth bits on the positive and negative sides of a given pivot. The fraction of mismatched cross-polarity equations there is
\[
 Q(i,j)=\frac{ij+(15-i)(15-j)}{225}.
\]
Choose the pivot polarity with the smaller equal-pair count. Between \(x\) and the complement of every exterior bit, exactly one of the two words fails each of its active equal pairs. The smaller total loss, allowing a further optimization of every pivot separately, is at most \(\sum_p\min(i_p,j_p)/2\). Across the 256 integer count pairs,
\[
 \frac{\min(i,j)}{15}\le\frac{165}{137}Q(i,j).
\]
For \(i\le j\) with \(i\le7\), the denominator is minimized at \(j=15\), giving ratio at most one. For \(i\ge8\) it is minimized at \(j=i\), and checking \(8\le i\le15\) gives the maximum at \(i=11\). Thus total disagreement **strictly below \(137/440\)** suffices to pass \(3s/32\).

This price based only on the disagreement fraction has a literal equality control. Of 176 connected stars give 90 counts \(i=j=11\), the others \(i=0,j=15\). In 45 of the former stars make five equal pairs on each side false at a fixed exterior word. Make six false per side in the remaining 45. Use opposite literals on each unequal pair. Distinct sites within each star and one common exterior across stars suffice. The fraction is \(137/440\), and the fully optimized pivots lose exactly 495 of 5,280 rows at that exterior word and also at its complement. This gives equality at the strict cutoff for this readout.

The bank coefficient here prices solutions of a largest-multiplicity binary subsystem on growing connected packets. At the registered source degree the cut certificate below also compares all-bank and cyclic physical word selection on both literal printers. [Independent cut prices and literal words](independent-cut-prices-and-complete-words-on-the-connected-folded-sat-quotient.md)

## A bounded-time trial and its success probability

Draw \(m=3(r+1)\) independent cross-polarity equations and solve them by binary elimination. If they are inconsistent, discard the trial. Otherwise score an arbitrary solution and its exterior complement after minimizing each pivot's actual loss in each case. Let \(x^*\) denote the exterior of the near-odd word. The event that all sampled equations agree with \(x^*\) has probability \((1-\alpha)^m\). Conditional on this event, the independent samples are uniform on the equations satisfied by \(x^*\), counting their native occurrence multiplicities. For any exterior word disagreeing on at least \(\theta=137/440\) of the full list, its chance of also agreeing on the entire sample is at most \([(1-\theta)/(1-\alpha)]^m\). For \(\epsilon\le1/16\), the ratio is at most \(303/385\), and \(2(303/385)^3<1\). Union bounding over at most \(2^r\) response patterns shows that, conditional on the clean event, with probability at least one half *every* interpolant is good.

A uniform pair address can be drawn with fair bits using a fixed ceiling on rejection attempts. With \(\operatorname{bitlength}(4m)\) attempts per draw, the whole trial stays within this ceiling with probability at least \(3/4\). Conditional on staying within it, the addresses are still independent and uniform. The implemented trial therefore succeeds with probability at least
\[
  \frac38(1-2\epsilon)^{3(r+1)}.
\]
For a fixed promise \(\epsilon r\le C\log(s+2)\), polynomially many trials give success at least \(2/3\), with polynomial worst-case time on all inputs under the same fixed trial cap. For example \(12(s+2)^{\lceil7C\rceil+1}\) trials suffice using natural logarithms. Each accepted output is rescored on the signed ordinary clauses or the complete native print. No planted assignment or locations of the even rows are supplied. On a 1,860-row example with one inactive even row, the full odd system is inconsistent and the zero exterior loses 176, above the cutoff of 174.375. The rank is 118. Twenty-nine of 40 trials produced passing words, and both renamed microscopic inputs yielded zero loss. [Implementation and exact readout checks](../experiments/check_interpolating_opposite_row_differences_on_the_near_odd_source.py)

## When nearly all sampled systems are inconsistent

Use connected covers of growing old girth with fixed exterior degree \(D\ge512\), \(P\) pivots and \(n_E=60P/D\) exterior sites. The previous regular-cover construction supplies them for any such \(D\). Each exterior coordinate occurs in some cross equation. A basis consisting of actual four-variable rows therefore covers all \(n_E\) coordinates, giving \(n_E/4\le r\le n_E\). Fix a planted pivot word and exterior. Set every row to odd parity there, then invert one exterior literal with probability \(\beta\le1/8\), independently **only on its inactive 15 rows per pivot**. The planted word remains perfect. Its number of even rows is \(\mathrm{Bin}(15P,\beta)\). The other exterior sign per row can be chosen arbitrarily before these inversions. [Regular cover proof](rounding-the-exterior-pairs-before-optimizing-thirty-pivot-rows.md)

Each sampled cross equation has exactly one inactive row. Its sign error relative to the planted exterior is that row's noise bit. The \(m\) sampled inactive row identities are independent and uniform on \(15P\ge128r\) possibilities. For \(r\ge3\), \(m\le4r\). At every step a repetition has conditional probability at most \(1/32\). Fewer than \(2r\) distinct identities would require at least \(r\) repetitions, which by choosing their positions has probability at most \(2^{4r}32^{-r}=2^{-r}\).

Given the sampled addresses with \(L\ge2r\) distinct inactive rows, keep the first equation for each such row. Their right-hand deviations are independent Bernoulli \(\beta\) bits. Consistency requires that this vector lie in an affine subspace of dimension at most \(r\). Condition on free coordinates of an echelon description. Each of at least \(L-r\) independent pivot bits must take one particular value and has probability at most \(1-\beta\) of doing so. Consequently
\[
 \Pr[\text{all sampled equations are consistent}]
 \le 2^{-r}+(1-\beta)^r .
\]
This bounds the production of any word by this interpolation trial. It holds even when \(\beta\) vanishes with input size. When \(\beta r\gg\log s\), polynomially many trials have vanishing success, and there exist individual perfect inputs with honest even fraction between \(\beta/4\) and \(\beta\) on which their success is \(\exp[-\Omega(\beta r)]\). For example, apply concentration to the total noise count, then average the trial bound over that event. A fixed typical signing selected this way works for any chosen polynomial number of independent trials of the rule.

In the finite degree-512 control, 512 cyclic matchings on 540 sites on each exterior shore supply 276,480 original clauses. The rank is 1,060 and the honest exception count is 8,550. Each of the 16 sampled systems was inconsistent, and the smallest distinct inactive-row count was 3,133. This finite source checks the scoring and occupancy mechanism. The growing-girth versions come from the covers above. At \(D\) fixed, \(r\ge s/(2D)\) on regular instances and the small *constant* honest error established for the complete reduction does not imply the logarithmic product bound.
