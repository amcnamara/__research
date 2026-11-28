# A coherent rounding along the literal split-expander walk

On the paired expander with every occurrence split, there is a joint process consisting of the actual clone walk and one old bit per fiber. Conditional on the recorded native history, each old bit is a uniformly chosen copy value and these bits are independent across fibers. Consistency repairs leave this coherent word fixed. A work opportunity on three coherent fibers acts exactly like a uniform old-row opportunity with its chosen flip retained with probability inversely proportional to the fiber length.

On the actual unit-rate walk, a passage below the calibrated threshold requires a burst of work opportunities touching still-inconsistent fibers, or at the largest calibrations a final word with many such fibers. The bound below is exponential from the original passive starting law. A counted opportunity includes the clock of a row currently satisfied by its occurrence bits. This distinction prices work that an inconsistent copy prevents the coherent word from performing. [Actual clusters, calibrated score and passive initialization](active-core-sets-in-the-resplit-paired-expander.md)

## Preserving the rounding after every recorded native outcome

Use \(n=2k\) graph sites, \(8n\) old work clauses, and the same clone fibers, cycle implications and two paddings as in the printed walk. Put independent rate-one clocks on every work row and every effective cycle implication. A satisfied test has no effect. At a failed work row choose an occurrence uniformly. At a failed cycle implication the three equally likely choices delete the left one, add the right one, or flip its physical pad. Removing the marks of satisfied rows gives exactly the uniform failed-printed-row process at arbitrary pad values. [Projection to occurrences](uniform-repair-after-mandatory-occurrence-splitting.md#the-projected-transition-and-the-score-on-all-printed-rows)

In a fiber of length \(d\) with \(s\) ones attach a bit \(Z\) with probabilities \(h_s(1)=s/d\) and \(h_s(0)=1-s/d\). Initially draw the bits independently conditional on the native state. At a chosen descent, keep the attached bit and draw the native outcome \(j\), of count change \(\delta_j\in\{-1,1,0\}\), with probability
\[
                          \frac{h_{s+\delta_j}(Z)}{3h_s(Z)} .
\]
These probabilities sum to one by affinity in \(s\). Averaging gives each native outcome probability \(1/3\). Conditional on its recorded outcome, Bayes' rule gives the new law \(h_{s+\delta_j}\) for the unchanged attached bit. At a work flip raising \(s\), change a zero attached bit to one with probability \(1/(d-s)\). At a work flip lowering \(s\), change a one attached bit to zero with probability \(1/s\). Other bit values are retained. Each kernel gives the required new Bernoulli law. All other fibers keep their independent conditional distributions. This proves the claimed joint law by induction, including at native stopping times. Unreachable zero denominators never enter an update.

At each work opportunity use the same slot and a common uniform variate to compare the actual attached-bit change to the following suggested change from the **current** coherent word. If that old row fails, flip its chosen old variable with probability \(1/d\). Otherwise hold. An opportunity is discrepant if the two resulting words differ. On three coherent queried fibers the words necessarily agree. One can count only discrepancies that reduce the actual charge below the suggested one in the next bound. [Executable coupling and native history controls](../experiments/coherent_shadow_of_the_split_repair_walk.py)

## The inverse-length old walk still has a drift barrier

Write \(a,b\) for active counts in the \(P,Q\) shores of an old word, \(u=a+b\), and \(F\) for its number of failed arc rows. The expander and its balanced orientation give \(F\ge\min(u,n-u)/5\) and \(F\ge2|a-b|\). A pinned active site incurs at least one additional old pin violation. Define an additive charge \(V\) as follows. Inactive sites contribute zero. Every active \(Q\) contributes \(50/49\). A doubly occupied \(P\) contributes one. A singly occupied \(P\) contributes one plus \(0,3/7,3/7,4/7\) at guard words \(00,01,10,11\), respectively. The source is the original proper degree-eight paired family on the four oriented matching lanes. [Literal source and expansion](failed-clause-repair-on-a-paired-bipartite-expander.md#the-printed-clauses)

Sum the three possible changes at an old failed row, with each change divided by its selected variable's fiber length. At a failed \(P\to Q\) arc the sum is at least \(2(50/49)/6-(11/7)/7=17/147\). At a failed \(Q\to P\) arc it is at least \(2/7-(50/49)/6=17/147\). At any singly active \(P\) the pin rows together give \(-1/28\). At \(00\) the contribution is \(-1/7+2(3/7)/8\). At a single guard it is \((4/7-2(3/7))/8\), and at two guards it is \(2(3/7-4/7)/8\). The total is zero for inactive and doubly active sites. Consequently in the band
\[
                        n/2\le V\le17n/32
\]
the unnormalized drift is at least
\[
 \frac{17}{147}F-\frac a{28}
 \ \ge\ \left(\frac{17}{147}-\frac1{112}\right)F-\frac u{56}
 \ \ge\ \frac{13}{13328}u .
\]
Here \(u\le V\le17n/32\) gives \(F\ge3u/17\), and \(V\le11u/7\) gives \(u\ge7n/22\). At a uniform potential work opportunity divide by \(24n\), including the three slots of all \(8n\) work rows. The suggested charge change \(D\) therefore has mean greater than \(\mu=2^{-17}\) throughout the band, with \(|D|<2\). In particular, for \(\theta=2^{-21}\),
\[
       \mathbb E e^{-\theta D}\le e^{-\theta\mu/2} .
\]
This follows from \(e^{-\theta D}\le1-\theta D+2\theta^2 e^{2\theta}\).

## The price of a native crossing

Between work opportunities the attached bits stay fixed. In a traversal of the band let \(J\) count work opportunities and \(I\) charge one for each harmful discrepancy. At a work mark the actual charge gain plus twice the increment of \(I\) is at least the suggested gain. Thus
\[
               \exp[-\theta(V+2I-\mu J/2)]
\]
is a supermartingale up to band exit, with both counters reset on entrance. Conditional on any entrance from above, the initial charge is at least \(17n/32-2\). The probability of crossing below \(n/2\) before returning above, with
\[
                      I\le n/128+2^{-19}J,                               \tag{3}
\]
is at most \(\exp[-\theta(n/64-2)]\). Apply optional stopping at the exit or a finite truncation and then take increasing limits. Up to \(T\) native printed steps the actual attached bits can enter the band at most \(T+1\) times, regardless of how many satisfied clock marks have elapsed. One may replace \(I\) in the sufficient event (3) by the number of potential work opportunities touching any inconsistent fiber.

At physical zero the \(Q\)-core counts are both three out of six. The \(P\)-core counts are two out of seven and the two guard one-fractions are \(1/2,3/8\). Hence the mean initial charge is \(k(213/343+75/98)\). Changing at most \(k/16\) physical centers affects at most that many site charges, each by less than two. Even this coarser deduction leaves mean charge above \(3n/5\); using the exact upper change \(11/7\) leaves a fixed linear margin. The mean initial active \(Q\) count is at least \(3k/4-k/16\). The passive tail on more departures is at most \(2^{1-574k}\). Conditional independent rounding across sites and Hoeffding's inequality give \(V>3n/5\) and more than \(5k/8\) active \(Q\) sites with failure probability \(e^{-\Omega(k)}\) under the actual passive initialization.

Write \(b_*\le k/2=n/4\) for the calibrated strict native cutoff. At a native pass both native active counts are less than \(b_*\), so the same is true in **every** consistent-with-fiber-support rounding. If \(b_*\le3k/8\), its charge is at most \((11/7+50/49)b_*<n/2\). For every \(b_*\le k/2\) the same conclusion holds if the terminal native word has at most \(n/2000\) inconsistent fibers. Indeed each such fiber can add at most eight failed old work rows under any rounding, and already pays at least one native descent. The rounded old score \(f_o\) is at most \(f+7n/2000\le(1/4+7/2000)n\). The old inequalities \(f_o\ge a+F\ge u/2+3F/4\) first give \(u<n/2\), then \(u\le20f_o/13\) and \(a\le f_o-u/5\). Thus \(V\le(50/49)u+(27/49)a\le(1243/637)f_o<n/2\).

For polynomial \(T\), except with probability \(e^{-\Omega(k)}\), any such native pass by step \(T\) has a prior traversal with more harmful discrepancies than (3). Equivalently, if the attempted native work rows touching inconsistent fibers in **every** interval obey the budget in (3), such passage has exponentially small joint probability. The current unit-rate theorem permits unrestricted work outside the tested traversal. Its condition still requires controlling the actual bursts of work within a traversal, and the largest cutoff also permits a mixed terminal word.

Exact replay checks 4,368 native slot outcomes and 34,944 conditional rounding atoms on small printed formulas. The pin and arc constants are attained in the single-site enumeration. A unit-rate marked trace on the original paired fibers recorded 4,940 descent updates, 743 native work repairs and 504 discrepancies, including missed coherent opportunities. [Checker and replay](../experiments/coherent_shadow_of_the_split_repair_walk.py)

    python3 -B experiments/coherent_shadow_of_the_split_repair_walk.py
