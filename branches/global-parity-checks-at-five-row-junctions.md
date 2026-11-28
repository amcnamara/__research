# Global parity checks on the signed five-row junction tables

The exact cold factors on a quadruple of signed source clauses have two positive values. Two global parity measurements of these factor outputs suffice for a \(9s\)-bit estimate of the entire printed log partition on a consistent-versus-far family, with one-sided error at most \(1/4\). Elimination on the signed source gives a deterministic estimator. There are connected inputs where all the separately contracted one- and two-junction messages and the joint laws of a linear number of packet weights agree, while the correct log partitions differ by more than \(18s\). Here \(s\) counts individual source clauses. The bare and decorated native printers use \(19s\) and \(25s\) proper clauses respectively. [Printed law and unrestricted accuracy target](sat-loss-at-five-row-private-junctions.md)

## Positive weights and the change in source size

Write \(t=2^{-256}\) and \(H_k\) for the exact sum of the path and private helpers at a source clause with \(k\) true literals. After fixing the common retained anchor, its closing pad is free. The complete native normalizer is \(2^{s+1}\sum_x\prod_C H_{k_C(x)}\) on all named source assignments \(x\). For each intact row of a ternary binary matrix \(D\), print the four clauses forbidding the corners of parity opposite to its charge \(y_i\). When \((Dx)_i=y_i\), these four corners are at Hamming distances \(1,1,1,3\) from the input triple. Otherwise the distances are \(0,2,2,2\). Thus the contracted packet takes values
\[
               A=H_1^3H_3,\qquad B=H_0H_2^3,\qquad
               \theta=B/A,\qquad 8t<\theta<16t.
\]
The last inequalities follow by exact substitution in the eight-term native table, for both variants. In particular \(252<-\log_2\theta<253\). This coefficient includes the degeneracy of every violated and satisfied packet. Put \(L=18\) in the bare printer and \(36\) in the decorated printer. The same table gives \(L\,t^{{\bf1}\{k=0\}}\le H_k\le 8L\,t^{{\bf1}\{k=0\}}\). [Clause table and integer checks](../experiments/check_sat_loss_at_five_row_junctions.py)

Start with \(r\) quadruples and \(n\le r/8\) named source variables. Replace any \(e\le r/256\) quadruples by one of their original four signed clauses apiece. The source has \(s=4r-3e\) clauses. Let \(f(x)\) count failed intact equations. After removing the common scale \(2^{s+1}A^{r-e}L^e\), the partition equals
\[
                 S=\sum_x\theta^{f(x)}
                        \prod_{j=1}^e H_{k_j(x)}/L.                 \tag{1}
\]
If an unused source variable is retained explicitly, its factor of two is included in \(n\). The code uses the named variables of the supplied source.

On an originally consistent charge, a solution satisfies every retained singleton. Hence \(0\le\log_2 S\le n+3e\). On a charge initially at Hamming distance at least \(7r/24\) from \({\rm im}\,D\), every word fails at least \(7r/24-e\) intact equations. A uniform word fails each intact equation with probability \(1/2\) and each ordinary clause with probability \(1/8\). By taking the arithmetic mean of the positive weights in (1) and bounding it below by their geometric mean, the far case has
\[
 n-\tfrac{253}{2}(r-e)-32e
 \ \le\ \log_2 S\ \le\ n+3e-252(7r/24-e).                        \tag{2}
\]
The YES lower endpoint exceeds the far upper endpoint by more than \(18s\). Indeed the excess after subtracting \(18s\) is at least \(11r/8-201e>0\). Each individual interval has width strictly below \(18s\). Its midpoint, with the known scale restored, gives the required \(9s\)-bit accuracy. These conclusions apply to arbitrary placements of the replacements. The deletion allowance here is charged against the promised distance of the original system.

The intact rows are consistent on YES and inconsistent on the far case. Their named charge is available by grouping the source clauses on their unordered triples, in any clause or literal order. Gaussian elimination distinguishes the two cases. There is also a classification test that uses just the two possible packet outputs on uniform-input data. Take a uniform \(h\in\ker D_{\rm intact}^{\mathsf T}\) and probe the parity of the indicators that the selected packets have value \(B\). On any input the answer is \(h\cdot y_{\rm intact}\). It always vanishes on YES. On the far case it is a fair bit, since the charge defines a nonzero linear functional on the dual. Two independent probes detect an inconsistent system with probability \(3/4\). A single probe with a two-sided decision also succeeds with probability at least \(2/3\) on each case by returning YES with probability \(2/3\) at a zero answer. The estimator then outputs the midpoint for the detected case. Every probe is specified in polynomial time from the scopes. [Signed estimator and probes](../experiments/parity_scores_at_five_row_junctions.py)

## An extensive ordinary part, including all its signed information

Let the intact subsystem now have \(m\) equations on \(n_A\le m/8\) junctions. Let the ordinary clauses use \(n_B\) junctions and share \(k\) of these with the intact part. Assume the projection of \(\ker D_A\) onto these \(k\) coordinates is surjective. Equivalently adjoining the \(k\) coordinate rows increases the row rank of \(D_A\) by \(k\). Every attainable syndrome then has equally many preimages at every assignment of the shared spins. Write \(S_A=\sum_{x_A}\theta^{|D_Ax_A+y|}\) and \(S_B=\sum_{x_B}\prod_j H_{k_j(x_B)}/L\). Summing over the shared assignment gives the exact identity
\[
             S=2^{-k}S_A S_B,\qquad n_B-32e\le\log_2 S_B\le n_B+3e.             \tag{3}
\]
The bounds again follow from the uniform ordinary-clause loss and the native table. The ordinary part may have arbitrary internal incidence, signs and frustration.

Assume the intact charge is consistent or at distance at least \(47m/160\). In the first case \(0\le\log_2 S_A\le n_A\). In the second its interval is \([n_A-253m/2,\ n_A-252(47m/160)]\). Add the endpoints in (3) and restore the scale \(2^{s+1}A^m L^e\), where \(s=4m+e\). For **up to one ordinary clause per intact equation**, the far interval width is at most \((253/2-252\cdot47/160)m+35e<18s\). The consistent interval width is at most \(n_A+35e<18s\). Thus the same signed decision and two-probe test produce the required score even at \(e=m\). All operations use exact ranks and fixed rational constants. The implementation encloses the two common log scales outward with an error below \(10^{-4}\) bit per factor, contained in the strict margins.

For matching local data use the connected regular tripartite matrices with degree 24, \(n_A=m/8\), and no nonempty dependence on at most \(d=\lfloor m/2^{24}\rfloor\) rows. The size of the union of Hamming balls around the image at relative radius \(47/160\) is at most \(2^{m(1/8+H_2(47/160))}\). Here \(H_2(47/160)<7/8\), equivalently \(160^{160}<2^{140}47^{47}113^{113}\). A far charge exists even in the balanced slice, which has size at least \(2^m/(m+1)\). For even class size there is also a balanced consistent charge by activating half of one class. Join an ordinary part at one variable of this core. Flipping all variables of two classes, one containing the common variable, preserves the syndrome and toggles that variable. The rank condition in (3) follows. The ordinary part can itself be a second such regular matrix in which every quadruple is replaced by one signed clause from a common consistent signing. Both the source graph and the printed native graph are connected. Before the replacement, any joint row dependence across the junction splits into two component dependences, since neither component row span contains that single coordinate form. Each component can have linear dual distance at fixed relative size. [Regular matrices and their distance proof](uniform-packet-failures-on-redundant-xor-clauses.md)

Consider an estimator supplied with all named scopes, the exact signed ordinary clauses and their tables, and the following observations under a uniform source assignment.

- For each intact packet it receives the distribution of its actual contracted value after pinning up to two of its three named junctions, for every pin choice.
- For any set of at most \(d\) intact packets it receives the joint law of their actual contracted values together with **every** ordinary-part source spin.

For the first observation each parity remains fair. For the second, the selected rows are independent, hence their failure bits are uniform, independent of the charge. The complete syndrome is also independent of the ordinary spins by the shared-kernel property. All such data coincide on the balanced consistent and far signings. The same holds for their moments, adaptive queries to these data and scalar contractions obtained by reweighting the observed packet values. The ordered signed corner list of each intact quadruple gives extra information and is used by the deterministic estimator.

In the pairwise log difference the entire ordinary factor in (3) cancels. The consistent score exceeds the far score by at least \((252\cdot47/160-1/8)m>18(4m+e)\) whenever \(e\le m/10\). Thus even a positive density of fully known signed ordinary clauses leaves a \(>18s\) split invisible to these local measurements. Any estimator receiving identical inputs has worst-case error greater than \(9s\), or success probability at most \(1/2\) on one signing. The \(7r/24\) and \(47m/160\) distance promises price this specific native estimator. They need not give the separate generic \(3s/32\) source-loss gap.

There is also a full sampling obstruction on consistent charges. Conceal the charge by \(y=D_AX_0\) for a uniform source word \(X_0\). Even the law of **all** intact packet outputs jointly with the ordinary spins is identical among these signings. For any proposed word the average probability over the charge that it fails fewer than \(m/4\) intact rows is at most \(p_D<2^{-m/128}\). To see this, condition on the second and third variable classes. Every fair first-class bit contributes \(j\) or \(24-j\) failures. For \(0<v<1\), its generating factor is at most \((1+v^{24})/2\). Taking \(v^{24}=1/3\) bounds \(p_D\) above by \(2^{-[1-H_2(1/4)]m/24}\). The exact native event has mass at least \(1-2^{n_A}\theta^{m/4}\) on consistent charges by (3). If the sampler generates \(T\) candidates from the shared data, then reads the whole signing to choose one or complete its helpers, some signing has full reverse moment at least
\[
                   \frac{(1-2^{n_A}\theta^{m/4})^2}{T p_D}.
\]
This uses the union bound on the proposed words and Cauchy–Schwarz on their native event. Giving the total number of charges can be accommodated by randomizing over balanced assignments in one class, at a factor at most \(m/24+1\) in the denominator. The bound allows dependent candidates. It concerns selection of the source word; a signed parity consistency decision alone is easier.

## Exact finite controls

The 120-row fixture has 15 source bits. Its two balanced charges have distances zero and 40. Gluing three copies at one source bit and replacing one actual quadruple in the third copy gives 360 original packets, one ordinary clause, 43 source bits and \(s=1437\). The printed loss was evaluated on complete source, retained, helper and pad assignments. Outward dyadic bounds on the positive sums certify the following floors of the full base-two log-partition difference.

| Original packets | Replacements | Source clauses | Bare printer | Decorated printer |
|---:|---:|---:|---:|---:|
| 120 | 0 | 480 | 10,084 | 10,107 |
| 360 | 1 | 1,437 | 30,001 | 30,069 |

A further test attaches 12 or 120 ordinary clauses to the intact 120-row fixture at two shared junctions from distinct classes. The code enumerates all 32,768 assignments on each piece. It verifies the four equal boundary multiplicities for each attainable syndrome and checks the \(9s\)-bit output against the actual joined partition for both signings and both printers. Using two junctions from the same class fails the rank test. The full suite also checks 147,456 literal named assignments, 576,200 conditional packet intersections, 2,048 global parity answers and 674,784 printed clauses across complete lifts. [Finite checker](../experiments/check_parity_scores_at_five_row_junctions.py)

    python3 -B experiments/check_parity_scores_at_five_row_junctions.py
