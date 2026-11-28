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

## First and repeated transmissions across an arc

There is an obstruction to turning a single isolated incoming clone into a branching lower bound. Consider an auxiliary episode with one core fiber and no later immigrants. Give each end of every \(10\) consistency edge rate one, using the same endpoint choices as the printed walk. Also delete a one at either outgoing slot, or at the \(P\) pin, at rate one. At each occupied outgoing slot record attempted emissions to its receiver at rate two. This represents the two positive work choices when a head pair is empty. It charges every potential negative work choice even when the actual receiver could suppress it. In the actual walk multiple emissions can meet the same already active receiver, and suppression then changes both the birth and deletion clocks.

Start with one of the four incoming clones equal to one. Until its first outgoing position is reached, the neutral-only fiber has a consecutive run of ones with fixed left endpoint. The right endpoint expands and contracts at equal rates, and the run starts at length one. Reaching a position at forward distance \(\ell\) before dying has probability \(1/(\ell+1)\), by stopping the run length at zero or \(\ell+1\). Extra deletions at the \(P\) pin can only decrease this hitting probability. This follows by coupling the elementary consistency birth and death clocks separately, which preserves inclusion of the one sets. The nearest outgoing position is at least one step away in \(Q\) and two steps away in \(P\). Thus counting at most two distinct children per episode gives a two-generation mean bound of \(2/3\), for any choices of incoming slots at the children.

The exact roles give stronger bounds. On a \(Q\) fiber let the outgoing slots be \(4,5\) in zero-based order. On a \(P\) fiber they are \(1,2\) with pin \(0\). A nonzero fiber eventually empties in finite mean time. From a mixed word one can repeatedly delete the one at a descent, and from a full word an outgoing deletion first creates a descent. The expected integrated number of active deletion slots equals the starting number of ones, since the two consistency choices give zero drift in that count. For \(Q\) all deletion slots are outgoing. Thus one seed emits exactly two attempts in expectation.

For \(P\) the total attempts from each incoming position lie strictly between \(3/4\) and \(5/6\). The expected number of **distinct** receivers signaled before extinction is below \(13/25\) on \(Q\) and \(1/4\) on \(P\). Here is an integer certificate. Let \(K(x,y)\) be the rates of consistency moves and unconditional deletions on a fiber of at most seven bits. For total emissions take \(a(x)\) to be twice the number of occupied outgoing slots. Starting from the bounds \(0\) and \(2|x|\), iterate
\[
     v'(x)=\bigl[a(x)+(16-\textstyle\sum_yK(x,y))v(x)
                               +\sum_yK(x,y)v(y)\bigr]/16
\]
1,024 times. The initial upper bound follows from the integrated deletion identity and the bounds persist by positivity. For the probability of ever emitting at a single specified slot, take \(a(x)\) twice its occupancy, subtract \(a(x)\) also from the holding coefficient, and start with \(0\) and \({\bf1}_{x\ne0}\). Add the two slot probabilities after 512 iterations. These recursions uniformize at rate 16 and every coefficient is nonnegative. Comparisons use integers with a common power-of-16 denominator. For example, from the last \(P\) incoming slot the total lies in \([0.7574,0.7581]\) and the distinct count in \([0.2435,0.2437]\), rounded outwards.

If each attempted emission is assigned its own independent fresh episode, the computed two-generation mean exceeds \(3/2\). If each of the two neighbors can instead start only one independent single-clone episode, it is below \(13/100\), even using the most favorable entry position at each child. Neither calculation models two arrivals interacting in the same household. That interaction is already present on a tree.

### Repeated arrivals on a single link

For an isolated outward exploration to depth two, allow a root with a single infected incoming clone to send arbitrarily many signals to its two children. A child has no other source of incoming core ones and the root receives no immigrants. Each child begins empty and can interact with its own receivers. Then the expected number of distinct grandchild sites ever seeded is below \(7/10\). This test includes repeated transmissions to a child and their feedback on the root.

Use unit exponential clocks per failed row and possible literal choice, which gives the same sequence of updates as uniform printed repair. Fix one root outlet \(j\) and its child. Before this child first reaches any outgoing slot, its two core fibers contain either no ones or one consecutive run on one of the fibers. The left endpoint is its designated incoming position. While that position is occupied the parent row is satisfied and cannot seed the other fiber. On \(P\) the pin lies just before the first outlet, so a pin deletion before hitting that outlet can only remove the current right endpoint. Ignore this deletion for an upper bound. A nonempty run increases or decreases by one at rates one and one. From zero it becomes length one at rate two when the parent's transmitting bit is one.

In the upper process keep the parent's neutral rates and delete its transmitting bit at rate one when the child is empty. Suppress every other parent work deletion. These rules dominate the real parent's bit set and the child's run length up to first arrival at the child's outgoing slot. For the parent, neutral births require a one predecessor and neutral deaths a zero successor, both compatible with inclusion. If the upper child is empty so is the lower one, and a shared tail bit can be removed in both. For the child, births from zero respect the parent inclusion, the two interior length moves are common, and the extra real pin choice can only shorten the real run. The untracked child may shield any of the omitted parent deaths. This comparison does not require independence between children.

The transient states are \((x,\ell)\), a \(d\)-bit parent fiber and child length \(0\le\ell<L\), excluding the empty pair. The distance from the child's inlet to its first outlet plus one is \(L\). For root core \(u=0,1\), the two \((j,L)\) choices are \((1,5-u),(2,3-u)\) on \(P\) and \((4,6-u),(5,4-u)\) on \(Q\). Reaching \(L\) is success. Each child that reaches its first outlet can seed at most two different grandchildren. Bound the expected count by twice the sum of the two hitting probabilities.

For an integer upper enclosure, set \(2^{32}\) at success, zero at the empty pair and \(2^{32}\) initially on all transient states. Uniformize the transition rates at 16. Replace each transient entry by its transition average rounded **up** to the nearest integer. Iterating 3,072 times preserves an upper bound on the infinite-horizon hitting probability in units of \(2^{-32}\). Over 2,936 transient states in the eight tables, the resulting upper bounds on the grandchild count, maximized over the root's incoming slot, are \(0.58864,0.66494\) for the two \(P\) cores and \(0.61866,0.69479\) for the two \(Q\) cores, all rounded upwards. The upper bound on this two-level experiment cannot be iterated by restarting each grandchild with one seed, since its parents may continue to supply it. A finite expander can also feed both of its incoming arcs.

The work-factor condition has a concrete limitation on the actual printed walk. Set every first \(Q\) core coherently to one, all second cores to zero, and all other sites to zero. Only the \(2k\) outgoing work rows of those full cores fail. A tail choice has \(R=7/6\), while the other two choices have \(R=1\). The conditional mean work factor is \(19/18\). Immediately after one such tail removal the predecessor is still one, so a legal consistency choice fills the hole, restoring the entire word without canceling the recorded factor. Repeating this two-step cycle can make \(G\) arbitrarily large while keeping all \(Q\)-sites active. A corresponding cycle at the canonical physical-zero word removes its last \(Q\) tail clone and restores it from its predecessor, earning \(16/15\) each time. These are possible trajectories with explicit native scores, and their probabilities depend on the schedule. [Integer emission and repeated-arrival certificates](../experiments/split_core_transmission_first_visits.py)
