# Active sites and work-clause flips in the re-split paired expander

Use the four matching lanes of the printed paired expander, with \(k\) vertices per shore \(P,Q\). The first two matchings are directed from \(P\) to \(Q\), the last two from \(Q\) to \(P\). There are \(16k\) proper source rows. Splitting every occurrence and printing both paddings of each cycle implication gives \(m'=112k\) proper rows. At a clone word the exact native loss is \(f=w+c\), the count of failed work rows plus the number of \(10\) descents on the copy cycles. A uniformly chosen failed printed row either gives three equally likely work flips, or at a descent gives its two endpoint flips and a hold on the clones. [Original clauses and expansion](failed-clause-repair-on-a-paired-bipartite-expander.md) · [Exact projected walk](uniform-repair-after-mandatory-occurrence-splitting.md#the-projected-transition-and-the-score-on-all-printed-rows)

## Exact cost at prescribed active sites

Call a site active when **any** copy of either old core is one in the planted coordinates. For its two active sets \(A\subseteq P,\ B\subseteq Q\), let \(N^+(j)\) be the two receivers of \(j\)'s outgoing arcs. Then
\[
 \min_{\text{words with active sets }A,B} f
 = |A|+|\{j\in B:N^+(j)\not\subseteq A\}|
 \ \ge\ \max(|A|,|B|).
\]
The lower bound holds for any cyclic order of each variable's occurrences. At an active \(P\)-site, any inconsistent fiber among its two cores, guards and dummy pays a descent. If they are all constant, an active core forces at least one of the eight original pin rows to fail. These charges are private to the site. For an active \(Q\)-site with an inactive receiver, an inconsistent core fiber pays a descent. Otherwise some whole core is one and its work row at the inactive receiver is false. These charges have different tail sites and are disjoint from the \(P\) charges. At most \(|A|\) vertices of \(Q\) can have both receivers in \(A\), since each receiver has indegree two.

For equality use the actual lane order. At each active \(P\)-site make the four consecutive incoming positions of its first core one and leave all its other sites zero. This costs exactly one descent, passes its pins and supplies a true literal to all incoming work rows. At an active \(Q\)-site with both receivers in \(A\), make the entire first core one. At each remaining active \(Q\)-site make only its first incoming position one. All other copies are zero. Every work clause now passes, and the descents give the displayed price. Each pair of complementary padding clauses costs the same for either pad value.

## The actual passive start

In fiber order, the compiler word represented by physical zero has the following old clone patterns. The eight pin rows at a pinned site come first. In each matching an arc prints its two tail-core clauses consecutively.

| Fiber | Length | Clone values |
| --- | ---: | --- |
| Either \(P\) core | 7 | \(1010000\) |
| Either \(Q\) core | 6 | \(010011\) |
| First \(P\) guard | 8 | \(00101011\) |
| Second \(P\) guard | 8 | \(00100101\) |
| \(P\) dummy | 6 | \(010101\) |

Here is a finite derivation independent of the graph size. When the gauge decides an occurrence, the two consistency pairs contribute \(\Pr(\text{next}=0)-\Pr(\text{previous}=1)\) to the expected loss difference between assigning one and assigning zero. Each unresolved neighbor is fair, and the last occurrence uses the assigned first site as its successor. The remaining contribution is plus the probability that both other work literals are false for a negative occurrence, and minus that probability for a positive occurrence. Choose one exactly when the sum is strictly positive. Within each pin packet and each successive matching lane, disjoint vertices of the same role have the same earlier decisions. Induction reduces the calculation to one site per shore with two arcs in each direction and the original two rows per arc. This gives the table, \(4k\) failed pin rows, \(6k\) failed arc rows and \(17k\) descents, for initial loss \(27k\). The calculation retains the private pads as independent fair bits while assigning the earlier clones. Summing each complementary pair removes the pad exactly.

Let \(D\) count second-center Hamming departures from this physical zero, including the centers representing pads. For all sufficiently large instances the published passive comparison gives
\[
  \Pr_{\rm passive}(D>k/16)\le 2^{1+N/32-\kappa k/32}
        \le 2^{1-574k},
\]
using \(N\le28m'=3136k\) and \(\kappa\ge21504\). Site complementation preserves Hamming differences. [Passive pin estimate](passive-completion-after-supplying-the-entire-port-mask.md) · [Use on the actual starting law](failed-clause-repair-on-a-paired-bipartite-expander.md#the-actual-passive-start)

One explicit gap calibration starts from a proper bounded-occurrence source of maximum degree \(d\ge8\), NO gap \(\gamma_0\le1/8\), with the paired YES templates included. This can use the ordinary promise-preserving template recognition. Rounding a nonconstant length-\(d_i\) fiber to majority changes at most \(\lfloor d_i/2\rfloor\) original rows and it has at least one descent. Thus every split word rounds to old loss at most \(w+\lfloor d/2\rfloor c\). At most seven rows are printed per original proper triple, so \(\gamma=\gamma_0/(7\lfloor d/2\rfloor)\) is a valid fixed NO gap for this re-split reduction. Its native threshold \(b=m'\min(\gamma,1/32)\) on these templates satisfies \(b\le k/2\). The formulas below retain \(b\) for other calibrations.

## A time-uniform condition on the actual work flips

At a \(Q\)-site write \(s,t\) for the two core one-counts. Define
\[
   m(s,t)=\tfrac12+\tfrac12(1-s/6)(1-t/6),\qquad
   M(X)=\prod_{j\in Q}m(s_j,t_j).
\]
Independently rounding each core to a uniformly chosen clone value would make \(M\) the mean of \(2^{-\#\text{active rounded }Q}\). The function is separately affine in every fiber count. Conditional on any particular failed \(10\) implication, the three printed choices respectively decrease that count, increase it or hold. Their conditional mean of \(M\) is exactly its current value. This remains true for every past history and any values of the physical pads.

At an actual work-row step record \(R=M(X_{\rm after})/M(X_{\rm before})\). Put \(G_t=\prod R\) over the work steps through time \(t\). All other steps contribute a factor one to \(G_t\). Then \(M(X_t)/G_t\) is a positive martingale up to absorption, with the process held afterward. Each work outcome leaves the quotient unchanged and the consistency outcomes preserve its conditional expectation. At an active \(Q\)-site, \(m\ge1/2\), and at an inactive one \(m=1\). By the exact cost bound, passing \(f<b\) therefore requires \(M\ge2^{-b}\).

An individual clone or pad change can increase \(M\) by at most \(7/6\), since a change in one local factor has magnitude at most \(1/12\). At physical zero \(M=(5/8)^k\). The maximal inequality for the positive martingale, first to finite horizons and then by increasing limits, now gives the actual passive-start bound for every \(r>0\),
\[
 \Pr\{\text{some }t:\ f(X_t)<b,\ G_t\le r\}
   \le 2^{1-574k}+ (5/8)^k(7/6)^{k/16}\,2^b r .
\]
In particular if \(b\le k/2\) the chance of passing with \(G_t\le(17/16)^k\) is at most \(2^{1-574k}+(19/20)^k\). The last comparison follows by raising the bases to the sixteenth power. This counts arbitrarily many consistency moves, including cases where they create a new work failure. A negative \(Q\)-core flip can add up to \(\log(7/6)\) to \(\log G\). Its actual contribution is smaller when its other core is nearly full. A positive \(Q\)-core flip debits this account, and all work flips outside these cores have zero contribution. At a stopping time the same inequality with the then-current \(M\) applies to the work product accumulated after that time.

There is also a comparison for the number of updates. For a fiber of length \(d_i\) with \(s_i\) ones put \(H=\sum_i s_i(d_i-s_i)\). A chosen descent lowers its conditional mean by \(2/3\). A chosen work update increases it by at most seven. Here \(H\le83k\), with value \(78k\) at physical zero. Up to the \(r\)-th work update or earlier absorption, truncation and nonnegativity give an expected number of printed steps at most \(3H(X_0)/2+23r/2\). In particular awaiting repairs cannot hide an exponentially long consistency-only delay.

The fixed-threshold polynomial-horizon question still requires the probability of a sufficiently large accumulated work factor on a trajectory reaching small active sets. The martingale bound prices only passages with the displayed constraint on \(G_t\). [Literal minimum, gauge and transition checker](../experiments/active_core_sets_on_the_split_expander.py)

    python3 -B experiments/active_core_sets_on_the_split_expander.py
