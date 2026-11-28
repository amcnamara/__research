# Site-dependent failed-row rates on the split expander

The same native clauses admit an exact-witness repair walk with a fixed choice of two positive row weights. On the canonical re-split paired expander give every pin work row and every consistency row belonging to a \(P\) site weight \(w\). Give each remaining printed row weight one. At every step choose a failed printed row proportionally to its weight and choose one of its three literals uniformly. From **every** initial printed word this walk reaches zero native loss in expected \(O_w(k)\) steps for every fixed \(w>1410\). At \(w=1410\) the mean is \(O(k^2)\). Here \(k\) is the size of each shore. This produces a passing raw word using only the row roles on this family. The full physical distribution has further variables and weights. [Printed construction and row roles](active-core-sets-in-the-resplit-paired-expander.md)

## An explicit charge on occurrence counts

Use the ungauged occurrence coordinates, conjugating each native literal choice by the fixed output gauge. Occurrence numbers give the two old cores at each site, the two guards and the dummy at each \(P\) site. The following polynomials contribute to the charge \(H\).

| Variables | Count | Contribution |
| --- | --- | --- |
| Each \(P\) core | \(s\) of 7 | \(p(s)=3s(232-s)/2\) |
| The two guards at one \(P\) site | total \(S\) of 16 | \(g(S)=21S(32-S)/4\) |
| Its dummy | \(s\) of 6 | \(d(s)=3s(6-s)/2\) |
| Each \(Q\) core | \(s\) of 6 | \(q(s)=693s+\epsilon\,3s(13-s)/2\) |

Take \(0\le\epsilon\le1\). Then \(0\le H\le14525k\). At a failed cycle implication the two ends change its count by minus one and plus one, and the third genuine choice changes only the pad. Its mean charge change is the centered second difference divided by three. This gives \(-1\) for a \(P\) core or dummy, \(-7/2\) for a guard, and \(-\epsilon\) for a \(Q\) core.

Each of the eight pin work clauses at a \(P\) site has mean change at most \(-1\) whenever it fails. A false core pin has one core decrement of at least \(657/2\) and either guard increment costs at most \(651/4\). A guard-only row at local guard values \(01\) or \(10\) gives one decrement and one increment of \(S\), whose combined change is \(-21/2\). At values \(11\) the two decrements also sum to at most \(-21/2\). The remaining choice can increase \(d\) by at most \(15/2\). These inequalities apply on the split occurrences at any private pad or dummy word.

A false \(Q\)-to-\(P\) arc loses at least \(693+3\epsilon\) on its tail choice and gains at most \(693/2\) on each head choice. Its mean change is at most \(-\epsilon\). A false \(P\)-to-\(Q\) arc loses at least \(657/2\) on its tail, and gains at most \(693+18\epsilon\) on either head. Its mean change is at most \(705/2+12\epsilon\).

Let \(F_P\) be the number of failed \(P\)-local rows, \(C_Q\) the number of failed \(Q\) cycle implications, and \(F_{PQ},F_{QP}\) the two directed failed arc counts. Then \(F_{PQ}\le4F_P\). Each such arc needs an active \(P\) site, any such site pays at least one local failure, and it supplies four outgoing work clauses. In fact, either some fiber at the site pays a descent or all five fibers are constant. In the constant case an active core forces a pin failure if both guards are zero, and any other guard word forces a forbidden-pair failure.

In continuous row-clock time, summing the marked changes bounds the generator by
\[
  {\cal L}H\le -(w-1410-48\epsilon)F_P-\epsilon(C_Q+F_{QP}).
\]
The rate of actual printed steps including pad choices is
\[
     w F_P+C_Q+F_{QP}+F_{PQ}\le (w+4)F_P+C_Q+F_{QP}.
\]
For \(w>1410\) take \(\epsilon=\min(1,(w-1410)/96)\). Before reaching zero loss the mean change per registered step is at most \(-\delta_w\), where
\[
   \delta_w=\min\big(\epsilon,(w-1410-48\epsilon)/(w+4)\big)>0 .
\]
Stopping at the first solution or after \(T\) steps gives mean absorption time at most \(14525k/\delta_w\) as \(T\) increases. Maintaining the two lists of failed rows uses the native bounded occurrences. Fixed rational weights, for example \(w=1506\), give an implementation on the labeled printed family using expected linear word-RAM operations with bounded-integer draws.

At \(w=1410\) use \(\epsilon=0\). The mean change of \(H\) is nonpositive. At each failed printed row at least two choices change a count, and every such change has magnitude at least \(3/2\). This includes the dummy because \(s(6-s)\) has nonzero integer differences at every adjacent pair. Hence \(\mathbb E[(\Delta H)^2]\ge3/2\). For \(A=14525k\), the nonnegative charge \(H(2A-H)\) has mean change at most \(-3/2\) before absorption. Its initial value is at most \(A^2\), proving the quadratic bound.

The endpoint \(1410\) is attained in the drift test for this displayed unperturbed charge. Make both cores at every \(P\) site coherently one, the guards coherently \(01\), every dummy zero, and every \(Q\) site empty. One local row per pinned site fails and attains mean \(-1\). Its four outgoing rows each attain \(705/2\). The resulting generator is \((1410-w)k\). The actual walk with \(w=1\) has an early exponential obstruction and its later hitting probability remains open. [Equal-rate bounds](receiver-protection-in-the-unit-rate-split-walk.md)

The checker verifies 3,687 local count and literal cases, then evaluates 24 full weighted native generators with 2,880 genuine choices, including both exact endpoint signs. [Rational drift checker](../experiments/site_weights_for_the_split_walk.py)

    python3 -B experiments/site_weights_for_the_split_walk.py
