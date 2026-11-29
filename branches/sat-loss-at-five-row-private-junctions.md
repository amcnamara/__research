# SAT loss at shared private junctions of signed five-row packets

Identifying a private state across many five-row packets and permitting its literal sign to vary by incidence suffices to encode the minimum loss of any ternary SAT instance. The retained marked graph is planar and the correspondence holds at **every** fixed source assignment. The exact finite-temperature contraction below gives a source-gap threshold for a cold log-partition estimate. The private variable can have arbitrary degree. The earlier private-cycle guarantee requires its own incidence hypotheses. [Ordered packet model](counting-signed-edge-types-around-a-private-clause-cycle.md)

## The printed rows and their optimum

Let \(F\) have \(s\ge 1\) ternary clauses and \(q\le 3s\) used Boolean variables. Make these \(q\) variables shared private junctions. For each clause \((\ell_1,\ell_2,\ell_3)\), introduce three new retained vertices on a path \(v_0,v_1,v_2,v_3\), where \(v_0\) is a single common retained spin shared by all clauses. On edge \(u=v_{i-1}, v=v_i\) with source literal \(\ell=\ell_i\), print
\[
 (u\lor\neg v\lor h),\quad(\neg u\lor v\lor h)\qquad(h=\ell,\ r),
 \qquad (\ell\lor r\lor z).
\]
Here \(r,z\) are fresh private bits for this occurrence. This is the signed version of the five-row A packet. The two endpoint occurrences and the helper clause all use the same signed literal. With \(b=u\oplus v\) and \(a\) the truth bit of \(\ell\), the exact packet loss is
\[
 b(1-a)+b(1-r)+{\bf1}\{a=r=z=0\}.
\]
Close the retained path by preferring \(v_3\ne v_0\). For each of \(h=p,\neg p\) print \((v_0\lor v_3\lor h)\) and \((\neg v_0\lor\neg v_3\lor h)\), with one fresh pad \(p\). The four rows have loss one on equal ends and zero otherwise, independently of \(p\). There are \(19s\) proper, three-distinct-variable rows and \(q+10s+1\) named bits. Each retained path and its closing edge make a four-cycle, and distinct cycles meet only at their common anchor. Their marked edges may initially have zero retained coupling.

Alternatively print \((u\lor v\lor y),(\neg u\lor\neg v\lor\neg y)\) with a fresh retained \(y\) at every mark. This NAE triangle makes the three retained pair couplings nonzero after summing the character expansion of its loss; all three edges lie on the same planar face patch. Its minimum over \(y\) is zero for either difference. The decorated version has \(25s\) proper rows and \(q+13s+1\) named bits. Each source bit occurs by hypothesis, and both full clause incidence graphs are connected through the common retained anchor.

Fix any source assignment \(x\) and either anchor value. If a source clause is true, use difference one on any one true literal and zero on the other two. The resulting path closes with opposite endpoints. Set all \(r=z=1\) and choose each optional \(y\) to satisfy NAE. This incurs zero loss. For a false clause, an odd number of differences costs at least one in the five-row packets; an even number costs one on the closing edge. All zero differences attain one. Different clauses have independent remaining names. Consequently
\[
 \min_{\text{other bits}} V_{\rm printed}(x,\text{other bits})=V_F(x).
\]
Reading the named source bits of any printed word gives a source assignment with at most the printed loss. At the usual printed \(m/16\) tolerance all of these inputs have a trivial passing word, including source NO instances. Zero differences on every path and the preceding helper choices cost exactly \(s<m/16\). The construction preserves *absolute* optimum. The positive-integer printer, its lower bound for every completion, and its attaining assignment at each fixed source and anchor have been checked in Lean 4.19.0. [Formal theorem, axiom audit and literal comparison](lean-pointwise-loss-for-both-five-row-printers.md)

The minimum-loss identity also gives a comparison of Boolean sum-of-squares energy bounds. For every even degree $D\ge8$, the printed bound lies between the source bounds at degrees $D$ and $2D$. Odd-parity source corner constraints lift at the same degree. [Degree transfer and literal checks](local-degree-transfer-for-five-row-source-loss.md)

## How much cold precision decides the source?

Write \(t=2^{-256}\) and \(Z=\sum t^{V_{\rm printed}}\) over all named bits. At fixed \(a,b\), summing \(r,z\) gives
\[
 d_1(b)=2(1+t^b),\qquad d_0(b)=t^b\bigl(2+(1+t)t^b\bigr).
\]
In the decorated version multiply each \(d_a(b)\) by \(1+t\) for \(b=0\) and by 2 for \(b=1\). A clause with literal truth vector \(a\) contributes
\[
 H(a)=\sum_{b\in\{0,1\}^3} t^{{\bf1}\{|b|\ {\rm even}\}}\prod_{i=1}^3 d_{a_i}(b_i).
\]
After the anchor is fixed each difference vector has exactly one path lift. All \(s\) closing pads are free. Thus
\[
 Z=2^{s+1}\sum_{x\in\{0,1\}^q}\prod_C H(a_C(x)).
\]
Let \(H_k\) denote the table for \(k\) true literals. The coefficients of \(H_0/t,H_1,H_2,H_3\) are nonnegative. Their constant terms are respectively \((81,18,48,104)\) in the bare model and \((135,36,96,256)\) with the NAE triangles. To bound their values uniformly for \(0<t\le2^{-12}\), substitute \(2^{-12}\) in the eight-term polynomial above. The largest of the four upper values is strictly below 128 in the bare model and 257 in the decorated model. The rational comparisons are reproduced by the checker. Taking \(L=18\) or \(36\) respectively gives
\[
 H_k\ge L\quad(k>0),\qquad
 H_k<8L\,t^{{\bf1}\{k=0\}}\quad(0\le k\le3).
\]
Divide \(Z\) by the known factor \(2^{s+1}L^s\). Its normalized value is at least one in the perfect YES case. When every source assignment loses at least \(g\) clauses it is strictly below \(2^{q+3s-256g}\). For \(g\ge s/16\), the base-two logs of the two cases are separated by more than \(10s\). For \(g\ge 3s/32\) they are separated by more than \(18s\). In either case an additive error of half the stated separation suffices. These constants count all original named bits, including free pads and the common orientation. The earlier \(6m\)-bit budget allows \(114s\) or \(150s\) bits on the two encodings.

Håstad's perfect-completeness Max-E3-SAT gap with soundness \(7/8+1/32\) gives \(g\ge3s/32\) on the source NO instances. A polynomial-time cold estimator with additive error \(9s\) bits on **every** output of this construction would therefore decide an NP-hard source promise. A uniform bounded-error quantum estimator with that guarantee would give \(\mathrm{NP}\subseteq\mathrm{BQP}\), hence \(\mathrm P=\mathrm{NP}\) under the external premise \(\mathrm P=\mathrm{BQP}\). The construction supplies the reduction. The estimator, or an equally strong witness operation on this family, remains open. [Håstad, *Some Optimal Inapproximability Results*, Theorem 6.5](https://johanhastad.se/optimalinap.pdf)

The checker sums all \(16{,}384\) bare and \(131{,}072\) decorated named assignments of a signed clause, including both anchor values and every setting of its three source bits. It checks each minimum and compares the literal partition to the formula at \(t=1/2\) and \(2^{-256}\). A source of all eight sign triples on the same three variables has exactly one violated clause for every assignment. Removing the triple forbidding \(000\) yields a perfect YES input. The normalized log partitions for the seven- and eight-clause controls round down to \(6,-245\) in the bare model and \(7,-245\) in the decorated model. [Literal checker](../experiments/check_sat_loss_at_five_row_junctions.py)

## What an estimator or sampler must retain

On a source YES formula, the true projected cold law of the \(q\) junction bits assigns probability less than \(2^{-18s}\) to assignments losing at least \(3s/32\) source clauses. Indeed the same upper sum over just those words is below \(2^{q+3s-24s}\), and the normalized denominator is at least one. Scoring those source clauses is polynomial. Thus sampling only the named source junctions within total variation \(1/4\) on every YES image would also suffice for the bounded-error decision. On a source NO every output fails that verification. The original printed pass with loss \(s\) contains no such guarantee.

There is already an obstruction to replacing the remaining three-bit clause table by a sum of pairwise log weights **pointwise**. Take \(s\) disjoint positive source triples and glue the retained anchors as above. In one test distribution choose a uniform even-parity word independently on each triple, and in the other choose uniform odd parity. Every one- and two-bit marginal agrees, even across clauses. The difference of the expected true projected log weights per clause, including all helper sums, is
\[
 \tfrac14\log_2(H_0H_2^3/(H_1^3H_3)).
\]
The preceding bounds give \(H_0H_2^3/(H_1^3H_3)<8^4\,2^{-256}=2^{-244}\). Thus the two expected scores differ by more than \(61s\) bits. Any finite sum of arbitrary one- and two-source-bit functions, including cross-clause terms and a constant, has the same mean under the two tests. Its worst word error exceeds \(30.5s\) bits. This rules out that pointwise proof of a \(9s\)-bit estimate even on the connected printed version of these easy inputs. Keeping a three-bit factor and summing independent clauses works exactly on this control. Errors can also cancel after summation on more general inputs. Neither possibility is tested by the pairwise obstruction.
