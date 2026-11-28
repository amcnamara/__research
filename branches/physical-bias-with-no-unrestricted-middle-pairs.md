# Physical odds with two alternating words

With **zero unrestricted middle pairs**, a legal private order can make either first-bit value exponentially more likely on the unsigned 24-copy path. This holds at sufficiently strong fixed original-admissible strengths. The graph, matching tables and two feasible words are identical in the two layouts. The exponential rate is below the \(1/600\) SAT readout margin. At every original strength that margin requires a linear number of unrestricted pairs.

A related family with \(u\) unrestricted pairs has an exact uniform syndrome sampler of polynomial cost when \(u=O(\log K)\). For a fixed legal layout its full relative second moment can grow as \(\exp(\Omega(\log^2 K))\) with \(u=\Theta(\log K)\), even with optimal microscopic completion. On those same instances the geometric decrease of the true mass away from one end of each implication chain gives an **exact full physical draw** in expected \(e^{O(u)}\operatorname{poly}(L)\) time and a deterministic relative approximation to the count. Here \(L\) is the complete printed length. Constants in these bounds depend on the fixed strengths. [Support, uniform sampler and density threshold](sparse-unrestricted-pairs-in-three-matchings.md)

## A uniform comparison of two complete syndromes

Write \(a\) for an original fixed repetition, \(J\) for the selector equality multiplicity and \(k_s\) for the spacer length. Let \(\theta=3/(1024^{k_s+1}-1)\) and \(d=2/21325\). Choose an arbitrary subset of path sites to mark. Use the original equality letters as true buffers in each homogeneous phase. For every marked site, on the first two repeats of each of the 21 controls in each of its 24 copies, change \(c,1,c,1\) to \(c,c,1,1\). Buffer all other work and isolate the probe and demanded spacer. At the fixed strengths used below there are enough equality letters even when all sites are marked.

Suppose two complete syndromes differ at exactly eight sites. Four marked sites change from even to odd and four unmarked sites change from odd to even. The remaining sites agree. Write \(W_+\) for the physical mass after these changes and \(W_-\) before. Uniformly in the remaining syndrome,
\[
                         \log(W_+/W_-)\ \ge d\theta .
\]
The pair may be compared before imposing any matching observations. The following calculation explains its uniformity when many other sites have also been marked. [Eight-site switched-control calculation](planar-joins-on-the-physical-xor-path.md#a-change-of-physical-order-that-prices-a-failed-control) · [Single-rail variant with free neighboring orientations](uniform-feasible-joins-on-the-neutral-physical-grid.md)

In a homogeneous phase \(b\) the grouping increases the isolated-spacer coefficient by \(d\) for each false marked control. The baseline buffered coefficient is affine in the total number of false controls. On one unsigned path site the conditional mean native loss given odd parity exceeds that given even by \(\gamma_b>1/2\), independently of its parents. Conditioning on either complete syndrome leaves the same homogeneous parent law. The baseline contribution therefore cancels on exchanging four odd for four even sites. Only the four newly odd marked sites change the expected grouped coefficient. Hence the singleton spacer difference is \(4d\theta\gamma_b>2d\theta\). The empty-chart masses coincide at the common weight.

For \(J\) a multiple of five, set
\[
 \xi=\lambda^{2J/5-5},\qquad
 D=960\xi+8064a\theta,\qquad
 \zeta=1204\xi+[8072a+\max(2016a,(32J+1010)a+2)]\theta.
\]
Only polymers meeting the work zones of the eight changed sites can distinguish the syndromes. After those zones are deleted the normalized gases agree because each untouched parity likelihood is independent of its parents. The sum of the site rates deleted is at most \(D\), regardless of how the eight sites are placed. For \(\zeta\le1/16\) the induced-host insertion estimate costs at most \(12\zeta D\) beyond singletons. The difference of singleton selector terms costs at most \(960\xi\). The canonical majority restrictions add an absolute log error at most \(4\,2^{-N}\) with \(N\) physical selectors. Thus it suffices that \(960\xi+12\zeta D+4\,2^{-N}\le d\theta\). Choose \(J=k_s\) sufficiently large at fixed admissible \(a\), then take all sufficiently large \(N\). The estimates hold in both canonical phases, so their mass sums preserve the comparison. The certified example \(a=200000,\ J=k_s=190\) satisfies the original spacer bounds. The proof permits free physical parents. [Insertion estimate and strength test](planar-joins-on-the-physical-xor-path.md#uniform-error-after-the-other-parities-are-fixed)

## Opposite readings on the same cubic graph

Take \(8\mid K\). Use the \(K\)-cycle with alternating first and last matching edges. The middle matching consists of positive OR on \((2j,2j+3\bmod K)\). Its union is connected, simple and bipartite. The two feasible words alternate zero and one around the cycle. Choose the desired word \(w\) and mark exactly the \(K/2\) sites where it is one. Starting from its complement, flip successive disjoint eight-site segments. Each move changes four marked sites up and four unmarked sites down. The intermediate syndromes have positive physical weight on the underlying path. Only the two endpoints enter the final conditioning on the matchings. Multiplying \(K/8\) comparisons gives
\[
             \frac{\Pr(w\mid\text{three matchings})}
                  {\Pr(\bar w\mid\text{three matchings})}
                        \ge \exp(d\theta K/8).
\]
Exchanging the marked set with its complement interchanges the favored first bit. Both layouts use exactly the same multiset of native rows. The common-weight upper bound is \(2^{K/1200}\) for either physical odds ratio. Both endpoints can be listed and the exact disjoint-stage sampler draws their true mixture in expected polynomial time. [Common-weight physical ceiling](sat-from-equal-weight-words-in-three-binary-matchings.md#the-physical-comparison-at-a-common-weight)

## The full second moment on long chains

Use the root and \(u\) implication chains of the support construction, now assigning **eight physical sites** to every nonroot variable. Give each chain the same length \(\ell\) for the moment bound. The root cycle has \(2\max(3,u)\) sites. With root zero the label \(d_i\) counts the trailing ones in chain \(i\), from zero through \(\ell\). With root one there is a single feasible word, denoted by \(*\). Mark precisely the four sites of each nonroot variable that are odd when that variable is zero. Decreasing \(d_i\) by one converts one full variable from one to zero, thus making exactly the eight changes above. The other chains and the remaining portion of this one can have any feasible values.

Let \(h=(1+d\theta)^{-1}<1\), \(W_0=W(0,\ldots,0)\) and \(|d|=\sum_i d_i\) for a deficit vector. The local comparison gives \(W(d)\le W_0 h^{|d|}\). The total root-zero mass is at most \(W_0(1-h)^{-u}\). Hence either the root-one atom has conditional probability at least \(1/2\), or the zero-deficit atom has conditional probability at least \((1-h)^u/2\). The uniform law gives every word probability \(1/S\) for \(S=1+(\ell+1)^u\). Consequently its full moment with exact microscopic completion obeys
\[
            \frac{S}{4}(1-h)^{2u}\ \le\
                     C=S\sum_w p(w)^2\ \le S .
\]
Any other completion with the same syndrome law satisfies the lower bound by marginalization. Thus the logarithm of the worst cost is \(u\log(\ell+1)-O(u)\) or larger. For \(u=\lceil\log_2\ell\rceil\), the length \(K=8u\ell+2\max(3,u)\) gives the asserted superpolynomial moment. The uniform proposal outputs a feasible syndrome on every trial.

## An exact correction whose cost depends on the chain count

Allow unequal lengths \(\ell_i\) and let \(Z_h=\prod_i\sum_{j=0}^{\ell_i}h^j\). First choose between envelope masses \(Z_hW_0\) and \(W(*)\). This uses the weighted physical stage selector on the two specified words. In the former case draw each deficit independently with probability proportional to \(h^j\). Before acceptance the two unnormalized proposal weights are \(W_0h^{|d|}\) and \(W(*)\).

Accept the root-one word or the zero-deficit word with probability \(1/4\). At another word \(d\), the exact physical selector between \(W(d)\) and \(4h^{|d|}W_0\) produces a coin of bias \(p\le1/5\) for the former. The existing odds factory returns a coin of bias \(p/(1-p)=W(d)/(4h^{|d|}W_0)\) at constant expected coin cost. Indeed a \(2p\)-coin with uniform slack is available. On its success return one with probability \(1/2\) and otherwise restart the factory. A failed \(2p\)-coin returns zero, giving output probability \(p+p^2+\cdots\). Restart the label proposal if its acceptance coin fails. The accepted weight of every label is exactly its physical mass divided by four in these units. The success probability is at least \(1/(4Z_h)\), since the true partition includes \(W_0+W(*)\). Each two-stage weighted selection and the subsequent fixed-syndrome microscopic draw cost expected polynomial time in \(L\). The rational coefficients used in the stage selector have polynomial bit length. This proves an expected \(4(1-h)^{-u}\operatorname{poly}(L)\) bound. [Physical stage selector](../experiments/affine_physical_xor_path.py) · [Exact odds coin](../experiments/exact_padded_old_transfer.py)

The implementation has a shorter exact race when the fixed charts have common site rates \(r_v\) with \(\sum_v r_v\le1/2\). Choose a chart by its coefficient times its empty mass, then mark sites independently with probabilities \(r_v/(1+r_v)\). Thin each connected marked component \(A\) with the fixed-chart coin of bias \(w(A)/\prod_{v\in A}r_v\) and check the canonical majority. An accepted configuration with components \(A\) has weight proportional to \(\prod_Aw(A)\), since the common product envelope \(\prod_v(1+r_v)\) cancels. The empty mark passes with probability at least \(e^{-1/2}\). For larger totals the implementation uses the vacancy-based selector with its polynomial guarantee.

For the deterministic count, put \(g=(1+h)/2\), so \(h\le g^2<1\). The aggregate contribution from \(|d|>t\) is at most \(W_0g^{t+1}(1-g)^{-u}\). Choose \(t=O_h(u+\log(1/\epsilon))\) so the multiplier is at most \(\epsilon/4\), or retain the whole box if its maximum deficit is smaller. Enumerate at most \({u+t\choose u}\le2^{u+t}\) words, include \(*\), and sum their physical relative enclosures of accuracy \(\epsilon/4\). The tail is at most \(\epsilon/4\) times the retained true mass. Inflating the total upper endpoint accordingly gives relative accuracy \(\epsilon\) for \(0<\epsilon\le1\). This costs \(e^{O_h(u)}\operatorname{poly}_h(L,1/\epsilon)\). The tractable correction uses the proved layout-specific inequality. Exact full sampling for arbitrary private order at growing \(u=O(\log K)\) remains open.

## Literal controls

On two free selectors with all path parents free, exact integer transfer gives a positive bias at **each** of six eight-site comparisons on paths of length 8 and 16, including layouts favoring either endpoint. The normalized difference \((W_+-W_-)/(W_++W_-)\) lies between \(1.11\cdot10^{-13}\) and \(1.18\cdot10^{-13}\). On the 30-site chain of lengths two and one, direct transfer checks every neighboring deficit ratio across all seven feasible syndromes. These miniatures use two gate copies and short repetitions. A separate original-format printer permutes 72,775 rows and groups exactly 2,016 repeated controls. The checker also tests every accepted mass in a 379-label nonproduct example, the deterministic tail enclosure and the exact weighted-chart acceptance on microscopic physical stages. [Counter, layout constructor and exact physical draw](../experiments/physical_bias_on_sparse_matching_chains.py) · [Reproducible controls](../experiments/check_physical_bias_on_sparse_chains.py)

    python3 -Bu experiments/check_physical_bias_on_sparse_chains.py
