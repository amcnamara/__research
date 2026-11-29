# Row-dependent opposition and the actual cost of a compact SAT exterior

On every nontrivial output of the registered compact \(15+15\) SAT reduction, every Boolean word leaves more than \(0.19763S\) of its \(S\) ordinary rows monochromatic in their three signed literal values. This includes the perfect-completeness promise. Even a selector that sees the entire word and individually chooses either exterior endpoint in every row must miss an opposition to its pivot on all those rows.

There is a constructive consequence of the same calculation. Supply any assignment of the named exterior sites. If it fails less than \(0.47225\) of the opposite-bank parity comparisons, orienting the pivots and completing the private sites gives a physical word of loss strictly below \(3S/32\). The general balanced-star test required a fraction below \(137/440\). The improvement here uses the two signed exterior literals jointly through the actual compact reduction. More than \(0.61167\) agreement with the odd row parities also suffices. Every perfect exterior on this image can be kept fixed and given pivot bits with odd-parity agreement above \(0.9999959\). The statements cover both original layouts and both promises. Finding a suitable exterior on every YES input remains open. [Compact SAT compiler](choosing-compatible-local-words-on-the-complete-balanced-printer.md) · [General comparison-histogram guarantee](pricing-the-full-opposite-bank-comparison-histogram.md) · [Unsigned cuts and bipartite components](the-unsigned-exterior-cut-on-the-genuine-compact-sat-image.md)

## The joint histogram after both lifts

Fix an arbitrary exterior word \(x\). At one pivot, let \(a,b\) count rows where the two signed exterior values agree, in its positive and negative banks respectively. Among those rows let \(i,j\) count the pairs that are both false. Write \(H_x\) for the empirical distribution over uniformly chosen pivots of the unordered record \(\{(a,i),(b,j)\}\). Let \(H_xK\) keep the two equal-pair counts and replace their false counts by independent \(\operatorname{Bin}(a,1/2)\) and \(\operatorname{Bin}(b,1/2)\), then forget bank order. This is well-defined even when \(a=b\). Taking an unordered record permits arbitrary received pivot gauges, including gauges chosen separately at every lifted star.

For the registered pure compact source with disclosed roles and \(\eta=2^{-25}\),
\[
                    d_{\rm TV}(H_x,H_xK)\le23\eta
                    \qquad\text{for every named }x.                 \tag{1}
\]
This controls the full histogram with one error allowance. Conditioning on a cell of small mass requires dividing by its mass.

In the complete tuple enumeration, replacing a chosen right row by the one with both literal signs reversed preserves its two endpoint names, multiplicity, bank, indices and outer scope. The folded right query samples uniform \(g_1\), with the transition to \(g_2\) commuting with simultaneous negation. Proper-row deletion and balancing keep the two tokens together. Reversals in all thirty tuple slots act independently, including after choosing distinct clone indices and filtering repeated scopes. Both-false and both-true exchange on each equal slot. Thus \(H_x=H_xK\) exactly there for every fixed assignment of the **indexed** names. Each of the sixty names in one star is distinct. Independent rounding at the global names therefore also proves this identity in expectation for arbitrary independent biases. [Håstad, *Some Optimal Inapproximability Results*, JACM 48 (2001), §6](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=38) · [Pair-preserving compiler involution](endpoint-votes-on-the-complete-complement-paired-printer.md) · [Scope filter and multiplicities](choosing-compatible-local-words-on-the-complete-balanced-printer.md#thirty-distinct-right-questions)

For any set \(B\) of records apply each lift to the full-star function \((1+1_B-K1_B)/2\), valued in \([0,1]\). On the square clouds, coupling the independent coordinates to their respective cloud means costs at most \(60\rho^\ell\le\eta\) on average. On the numeric clones, the trimmed tuple table changes each full star's product price by at most \(2^{60}3\tau<\eta\), where \(\tau=\eta/2^{62}\). At each stage a bound valid at all old words is valid at their independent global rounding. Undoing the factor two gives \(4\eta\). Group the copied connected components by their replication index to recover whole assignments of the preceding formula. Identifying a shared site keeps its bit fixed on each restriction. The joining and padding stars cost at most another \(\eta\), and the role-disclosing pendants at most \(18\eta\), since \(|1_B-K1_B|\le1\). Taking the supremum over \(B\) gives (1). The estimate permits any rule for obtaining \(x\) from the full instance. The empty-residual fallback has its explicit satisfying assignment. [Full-star coupling, atom boxes and connections](growing-incidence-girth-at-the-hard-repair-shore.md) · [Final row budgets](choosing-compatible-local-words-on-the-complete-balanced-printer.md#thirty-distinct-right-questions)

## Every choice of an endpoint misses a positive density

Set \(k=a+b\). At fixed \(x\) the two pivot values miss respectively \(i+b-j\) and \(a-i+j\) row oppositions. Under \(K\) their minimum has mean
\[
 J(k)=\frac{k-A(k)}2,\qquad
 A(k)=2^{-k}\sum_{t=0}^k {k\choose t}|2t-k|.
\]
The absolute unmarked signed exterior pair score \(|Q(x)|\le32\eta\), with \(Q(x)=\mathbb E_p k/15-1\), holds for both promises. For \(0\le k\le30\) one has
\[
             A(k)\le\frac{6435}{2048}+(k-15)\frac{6435}{65536}.
\]
The odd subsequence has decreasing successive slopes by the central-binomial formula, and \(A(2j)=A(2j-1)\) for \(j\ge1\). The displayed line joins the values at 15 and 17 and covers \(k=0\) as well. Applying (1) to the optimum divided by thirty gives, for the signed NAE loss \(N(w)\) of every full ordinary word,
\[
                     N(w)/S\ge\frac{1619}{8192}-31\eta
                                  >0.19763>3/16.                  \tag{2}
\]
This is also a lower bound on the fraction of row-specific selections that must fail if a passing comparison requires the chosen endpoint to be opposite the pivot. At mean \(k=15\) the scalar estimate has equality for \(k=15\) throughout.

For a particular word \(w\) let \(V(w)\) count its failed OR rows and let \(\bar w\) flip every ordinary site. Exactly \(N(w)=V(w)+V(\bar w)\). Write \(P(w)\) for the mean product of the three signed literal spins, \(+1\) being true. The pivot unary sums to zero. The sum \(U(x)\) of the two exterior unary means has \(|U(x)|\le40\eta\). Expanding the two constant truth corners gives \(4[V(\bar w)-V(w)]/S=U(x)+P(w)\). Hence **the passing word itself** has \(P(w)>83/2048-164\eta>0.04052\). A microscopic pass restricts to an ordinary pass because every false ordinary clause costs at least one microscopic row. Flipping just the exterior and reoptimizing pivots is different. It preserves \((a,b)\), and (1) bounds the change in optimized OR loss by \(46\eta S\). [Uniform unary and quadratic bounds](choosing-compatible-local-words-on-the-complete-balanced-printer.md#thirty-distinct-right-questions) · [Exact private completion](local-degree-transfer-for-five-row-source-loss.md)

## The ordinary loss and two scalar cutoffs

The best actual OR score at \(x\) is \(V_*(x)=\sum_p\min(i_p,j_p)\). By (1),
\[
 \left|\frac{V_*(x)}S-\frac1{30}\mathbb E_p L(a,b)\right|\le23\eta,\qquad
 L(a,b)=2^{-(a+b)}\sum_{i,j}{a\choose i}{b\choose j}\min(i,j).       \tag{3}
\]
Use \(P_*=\mathbb E_p|a-b|/15\) for the greatest signed cubic bias at this exterior. A positive pivot bit attains it when \(a>b\), a zero bit when \(a<b\). Either bit works in a tie. Two rows sampled one per bank request different odd-parity pivot bits with probability
\[
        \alpha=\mathbb E_p u,\qquad u=\frac{ab+(15-a)(15-b)}{225}.
\]
Both statistics are available from the requested parities before choosing a common pivot. Define
\[
 A=\frac{16333}{163840},\quad B=\frac{3231615}{16777216},\quad
 C=\frac{5464125}{917504},\quad u_0=\frac{57344}{121425}.
\]
Three exact affine bounds on the 256 integer cells suffice. In the table \(j_0=|a-b|\) and \(k=a+b\). Contact cells are listed up to interchanging banks.

| Bound | Affine price in rows per pivot | All contact cells |
|---|---|---|
| Lower | \(30A(1-j_0/15)+(3667/16384)(k-15)\) | \((7,7),(8,8),(0,15)\) |
| Upper | \((966857/4194304)k-Bj_0\) | \((0,0),(9,15),(10,15)\) |
| Upper | \(45/16+(3667/16384)(k-15)+C(u-u_0)\) | \((7,8),(0,15)\) |

One finite rational proof computes \(4L=k-2^{-k}\sum_{t=0}^k{k\choose t}|2t-k+a-b|\) and subtracts each displayed plane. The checker evaluates every cell, proves the required signs by integer arithmetic and verifies every listed equality. The expression follows by writing the difference of the two independent binomials as a shifted sum of \(k\) fair signs. [Exact prices and contacts](../experiments/check_opposed_endpoint_choices_on_compact_sat_stars.py)

Since \(\mathbb E k-15=15Q(x)\), each plane's normalized \(k\) error is smaller than \(4\eta\). Together with (3) this yields the following strict tests.

* Any passing exterior must have \(P_*>973/16333-27\eta/A>0.05956\). Every perfect exterior satisfies \(P_*\ge1-27\eta/A>0.9999919\). Furthermore a perfect exterior has \(a,b>0\) at a fraction at most \(92\eta\) of pivots. Indeed its observed histogram has zero probability of \(i,j>0\), whereas for \(a,b>0\) the reversal kernel assigns that event probability at least \(1/4\).
* \(P_*>144340/646323+54\eta/B\) suffices for a strict ordinary and microscopic pass. Equivalently an available odd-agreement fraction greater than \(0.61167\) suffices, even if its current pivot bits could be improved. The pivots in the returned word minimize the actual OR score.
* \(\alpha<u_0-810\eta/C\) also suffices. At the original \(\eta\) the right side is \(7339969/15542400=0.4722545424\ldots\).

The three zero-error cutoffs are respectively \(0.0595726443\), \(0.2233248701\), and \(0.4722585958\), rounded here. They are sharp consequences of the corresponding scalar statistic, \(\mathbb E k=15\), and the binomial histogram. For the first, put mass \(973/16333\) at \((0,15)\) and split the rest equally between \((7,7),(8,8)\). For the second, put respective weights \(501983,376885,413778\) over \(1292646\) at \((0,0),(9,15),(10,15)\). For the third, put \(1536/1619\) at \((7,8)\) and the rest at \((0,15)\). Each mixture has mean \(k=15\) and mean cost \(45/16\), exactly the strict cutoff per pivot. Realizability of these extremal histograms on the full upstream SAT image is open. In particular, an inequality from an abstract histogram does not decide the original promises. [Earlier comparison interpolation](almost-odd-honest-words-and-interpolation-on-the-balanced-shore.md)

## A bounded-time trial and actual microscopic words

Given \(x\), counting the four integers and choosing the cheaper pivot takes \(O(S)\) operations on the decoded rows. The signed path decoder recovers the received names, extends the assignment to every private site, and verifies the exact OR score on the complete input in polynomial time. The procedure also returns the parity-optimal pivot word. [Fixed-exterior evaluator and physical completion](../experiments/opposed_endpoint_choices_on_compact_sat_stars.py)

Without a supplied exterior, take \(2(r+1)\) independent opposite-bank comparisons where \(r\) is their binary coefficient rank. Solve their affine equations, score an interpolant and its exterior complement, and keep a word only after literal verification. If some full word has odd error \(\epsilon\le1/8\), its exterior \(x^*\) has comparison error \(\alpha^*\le2\epsilon\). All sampled equations respect \(x^*\) with probability \((1-\alpha^*)^{2(r+1)}\). Given that event, any response pattern of true error at least \(59/125=0.472\) survives each sample with probability at most \((1-59/125)/(1-\alpha^*)\). There are at most \(2^r\) response patterns. Since \(2[(1-59/125)/(3/4)]^2=15488/15625<1\), with conditional probability at least one half every interpolant passes the new comparison test. Capping uniform index generation as in the original algorithm gives end-to-end per-trial success at least \((3/8)(1-2\epsilon)^{2(r+1)}\) in bounded polynomial time. Thus \(\epsilon r=O(\log S)\) suffices for polynomial repetition; the fixed prescribed honest noise alone leaves this product uncontrolled. The former three-samples-per-rank procedure retains its original behavior. [Executable affine trial](../experiments/interpolating_opposite_row_differences_on_the_near_odd_source.py)

The direct checker exhausts 139,808 pivot choices and 27,648 weighted cells from literal folded query pairs with proper right names, distinct scopes and unequal clone indices. At zero square-cloud steps an adversarial clone assignment has joint-histogram discrepancy \(3/4\). At eight steps its discrepancy is \(0.07733949\). A perturbed numeric-clone table has maximum \(1/40\) over all 256 words. Two connected 3,840-row signings share every numbered scope, every full signed parity and the same perfect exterior. That exterior makes every pair opposite, which places these controls outside the nontrivial image by (2). Another fixed guide has \(\alpha=7/15\) and exactly the same equal-pair histogram on both. With spread reversal signs it gives 357 failed rows against cutoff 360. Concentrating the orientations raises this to 420. Both costs were reproduced on the two independently shuffled and switched 72,960- and 96,000-row prints with every supplied exterior bit held fixed. These comparator inputs show why (1) is needed to use the improved scalar threshold. [Full literal controls](../experiments/check_opposed_endpoint_choices_on_compact_sat_stars.py)
