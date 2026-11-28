# Partial distance certificates for the native split-clause threshold

Uniform failed-clause repair can pass a fixed native tolerance even when linearly many clauses admit no progress certificate. Conversely the mandatorily split paired expander forces a constant total deficit per unit weight in **every** signed linear field, including fields on its padding variables. The resulting obstruction applies to the partial certificate below. The general walk on this expander still has an open hitting-time question. [Exact split transition and previous controls](uniform-repair-after-mandatory-occurrence-splitting.md)

## A quantitative test with uncovered and adverse rows

Let \(A\) be the printed signed clause matrix, with a positive occurrence represented by \(+1\). For a real vector \(y\) on sites let \(a=\|y\|_1>0\), \(s=Ay\), and \(\Gamma=\sum_e[-s_e]_+\). A row is covered when at least one of its sites has nonzero weight. Let \(\nu>0\) lower-bound \(\sum_{i\in e}y_i^2\) on all covered rows, and let \(K\) upper-bound the **simultaneous** number of uncovered failures. Put \(b=m'\min(\gamma,1/32)\) and \(B=\lceil b\rceil\). If \(B>K+2a\Gamma/\nu\), the expected number of uniform printed flips to native loss below \(b\), from every starting word, is at most
\[
       \frac{3a^2}{\nu\,[1-(K+2a\Gamma/\nu)/B]} .                         \tag{1}
\]
Indeed, use weighted Hamming distance \(D\) to the bit preferences \({\bf1}_{y_i>0}\), with weights \(|y_i|\). Conditional on the word, the exact expected change of \(D(2a-D)\), multiplied by \(3f\), is
\[
       -2(a-D)\sum_{e\ {\rm failed}}s_e-
                        \sum_{e\ {\rm failed}}\sum_{i\in e}y_i^2 .
\]
This is at most \(2a\Gamma-\nu(f-K)\). Stop the nonnegative quadratic at first passing and truncate at a finite time to obtain (1).

For an exactly balanced or favorable field on the mandatory split, the two opposite pad signs on a copy implication require \(y_{j+1}-y_j\ge|y_{\rm pad}|\) in the original fiber coordinates. Summing around a cycle forces zero pad weights and one common field \(z_i\) on its copies. A signed original ternary row therefore just requires \((A_{\rm old}z)_e\ge0\). For every zero-weight variable of degree \(d_i\), at most \(\lfloor d_i/2\rfloor\) descents can occur on its fiber. One valid \(K\) is the number of original work rows with no weighted literal plus the sum of these bounds on zero-weight fibers. Counting all complementary printed pad rows separately would overprice the uncovered part.

One can find the largest possible support of a field satisfying \(A_{\rm old}z\ge0\) in polynomial time. In the unit box maximize each of \(z_i,-z_i\) by linear programming. Collect a rational feasible witness for each coordinate with a positive optimum in at least one sign. Add these one at a time to a running feasible vector with an integer coefficient from \(1,\dots,n+1\), avoiding cancellation on every previously nonzero coordinate. The cone is closed under positive sums. The rational bit lengths remain polynomial, and the final support contains every coordinate that appears in any feasible vector. The hitting estimate (1) also depends on the weight ratio \(a^2/\nu\). Coherently assigning the signs of any such field already satisfies every covered work row and every copy implication.

As a connected example, use the cyclic balanced light/heavy source of \(4k\) original rows. Every \(L=\lceil2/\min(\gamma,1/32)\rceil\) sites introduce three new variables. Use the seven ternaries forbidding all their words except \(000\), then one connecting row positive on the heavy site and two new variables. There are \(t=\lfloor k/L\rfloor\) such triples. The degrees before splitting are at most eight. The light and heavy fields are 1 and 2, the new variables have field zero, and all printed scores are nonnegative. On the seven new rows, the three antipodal sign pairs force every feasible field on the new triple to vanish by three independent equations. Thus all seven work rows there are genuinely uncovered. The simultaneous bound is \(K=18t\), since its three fibers have degrees \(8,8,7\). Every nonzero row norm is at least two and \(a=16k+2t\). The printed row count is \(m'=7(4k+8t)\), so \(b\ge56t\). For every fixed gap and all large \(k\), (1) gives \(O(k^2)\) expected flips despite a linear number of necessarily uncovered clauses. The all-one light and heavy word with the added triples at zero witnesses satisfiability.

## A positive dual on every printed row of the paired expander

Use the planted signed coordinates of the paired proper frontend with shores \(P,Q\). Give each \(P\to Q\) work row multiplier 1, each \(Q\to P\) work row multiplier 2, and each of the eight pin rows multiplier 6. Their weighted sum vanishes in **every original column**. A \(P\)-core contributes \(-2+8-6=0\) and a \(Q\)-core contributes \(-4+4=0\). Each guard has four signs of each polarity among the eight pin rows, and the dummy signs occur in pairs. [Original clauses](failed-clause-repair-on-a-paired-bipartite-expander.md)

Retain the original multipliers on the post-split work rows. At a clone \(j\) let \(c_j\) be its single signed work contribution. Its fiber has \(\sum_j c_j=0\). Choose totals \(t_j\) on its outgoing consistency pair satisfying \(t_j-t_{j-1}=c_j\). Shift the cyclic partial sums so their minimum is 2. Their range is at most the sum of the positive contributions, equal to \(\tfrac12\sum|c_j|\le24\). Give each of the two printed rows at that arc multiplier \(t_j/2\). The private pad cancels and every clone column cancels. This builds an exact dual vector in \([1,13]\) on the actual printed rows. Site gauges and row or site permutations preserve the identity.

To quantify the deficit, begin on the original template with any site field \(z\). Let \(s_j=z_{j,x}+z_{j,y}\), and \(E_w\) be the total absolute row score of all directed work rows. Summing \(|s_i-2s_j|\) over arcs \(i\to j\) costs at most \(E_w\), using their two work equations. Each site has indegree and outdegree two, so the reverse triangle inequality yields \(2\sum_i|s_i|\le E_w\). Applying the work equations separately to both tail cores gives
\[
                 2\sum_{i,h}|z_{i,h}|\le E_w+4\sum_i|s_i|\le3E_w .
\]
For guards \(u,v\) and dummy \(d\), their three complementary pairs respectively bound \(|u-v|,|d|,|u+v|\) by half the sum of absolute scores of their designated pair. Use \(|u|+|v|=\max(|u+v|,|u-v|)\). Across all original sites it follows that \(\|z\|_1\le(3/2)\|A_{\rm old}z\|_1\).

For a full split field \(y\), write \(E_c,E_o\) for the sums of absolute scores on the printed consistency and work rows. On a fiber arc the two scores are \(\Delta_j+y_{\rm pad}\) and \(\Delta_j-y_{\rm pad}\). Thus both the total variation around its cycles and the sum of absolute pad weights are separately at most \(E_c/2\). Replace the copies on each fiber by their arithmetic mean \(z_i\). The mean absolute deviation of numbers in an interval of length \(R\) is at most \(R/2\). Indeed their variance is at most the mean square distance from the interval midpoint, hence at most \(R^2/4\). Here the cycle range is at most half its total variation and the length is at most eight. Thus the total absolute change to all copies is at most \(E_c\). Each copy occurs in one work row. Hence \(\|A_{\rm old}z\|_1\le E_o+E_c\), and
\[
        \|y\|_1\le8\|z\|_1+E_c+E_c/2
                    \le12E_o+(27/2)E_c .
\]
The positive dual gives \(E_o+E_c\le 2\sum_e\omega_e[-(Ay)_e]_+\le26\Gamma\). Combining the two estimates proves
\[
                          \Gamma\ge \|y\|_1/351.                          \tag{2}
\]
In particular the feasible nonnegative-score cone consists only of zero, even when no row coverage is requested.

The approximate certificate (1) also fails at every legal native threshold on this family for all sufficiently large sizes. A uniformly random printed word fails any uncovered proper row with probability \(1/8\). If \(K<B\le m'/32+1\), the uncovered row count is at most \(8K<m'/4+8\). Each remaining row has sum of absolute field weights at least \(\sqrt{\nu}\). Every printed site occurs at most five times, so \(5a\ge(3m'/4-8)\sqrt{\nu}\). By (2), \(2a\Gamma/\nu\ge2a^2/(351\nu)=\Omega((m')^2)\), exceeding \(B\). This argument concerns the stated uniform row-deficit proof. An averaged drift that uses the joint configuration of the actual failures may have a different sign.

The implementation checks the exact dual on every column of three printed instances, the two norm comparisons on signed trial fields, and the native uncovered budget on connected examples. [Dual constructor and literal field checks](../experiments/partial_fields_for_split_repair.py)

    python3 -B experiments/partial_fields_for_split_repair.py
