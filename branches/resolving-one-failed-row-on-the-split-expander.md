# Resolving one failed row on the split expander

Give a single false native work triple its ordinary clock and allow its three initially coherent fibers to make their usual consistency moves. When the three fibers have returned to coherence with that row satisfied, exactly one old variable has changed. If the fiber lengths are \(d_1,d_2,d_3\), the probability of changing variable \(i\) is
\[
                         \frac{1/d_i}{\sum_j 1/d_j}.                   \tag{1}
\]
Choosing a uniformly failed old row at each such boundary and resolving it fully gives exponentially small probability of a native pass through any polynomial number of printed steps on the paired expander. This incorporates every failed trial at the chosen row, the genuine padding choices, and intermediate native words. The ordinary equal-rate walk can also update other work rows on these fibers before coherence. [Equal-rate native bounds](receiver-protection-in-the-unit-rate-split-walk.md)

## The literal resolution time

At a coherent false row its next work mark changes one uniformly chosen occurrence to the value satisfying that literal. Until that value fixes or disappears, its copies form a single contiguous interval. For a satisfying one the initial occurrence is its left endpoint. For a satisfying zero it is the right endpoint. There is a unique \(10\) descent. At rates \(1/3,1/3\) the interval gains or loses a copy at its moving end, and a pad mark leaves its length fixed. In particular the initial literal remains true throughout the interior of this excursion, so the same work row stays satisfied. This argument uses either literal sign and every possible cyclic slot.

Starting at length \(l\) in a fiber of length \(d\), the probability of fixation is \(l/d\) and the mean absorption time is \(3l(d-l)/2\), by the linear and quadratic difference equations with absorbing endpoints. Extinction returns the three words to their exact starting configuration. Success makes the chosen old variable change coherently. Each new trial chooses \(i\) with probability \(1/3\) and succeeds with probability \(1/d_i\), proving (1). With work rate \(\lambda>0\) on the selected row and consistency rate one, the mean duration is
\[
                   \frac{3/\lambda+(3/2)\sum_i(d_i-1)}{\sum_i1/d_i}.
\]
At \(\lambda=1\) the mean is \(567/10\) on a \(P\)-to-\(Q\) arc, 63 in the reverse direction, 84 on a core pin, and \(378/5\) on a guard-only clause. At any instant exactly one allowed row is failed, so at unit rates these are also the mean numbers of registered printed steps. This construction agrees with the original clock process on the three fibers up to the first work flip coming from another row. Conditioning on the absence of future interference can reweight trial durations.

## Uniform choices at coherent boundaries

Start from the actual passive native word. First run only failed consistency clauses until all fibers are coherent. Then repeatedly choose a uniformly failed old work row and perform the full resolution above. All literal choices are uniform. During the initial phase the independent rate-one clocks in each fiber produce a final bit with one-probability equal to its initial one-fraction. This follows from the bounded martingale given by the number of ones, and finite mean absorption follows from the drift of \(s(d-s)\). An ultimately active \(Q\) site must have been active at every earlier instant of this phase. [Neutral absorption and passive concentration](coherent-rounding-during-the-split-expander-walk.md)

Write \(n=2k\) for the total sites, \(a,b\) for the active counts on \(P,Q\), \(u=a+b\), and \(F\) for the number of failed old arc clauses. Use the expansion and degree bounds \(F\ge\min(u,n-u)/5\) and \(F\ge2|a-b|\). Put
\[
       g=2/23,\qquad x=10/23,\qquad y=40/69,\qquad
       \beta=4831/4669,\qquad A=167/667.
\]
Inactive sites contribute zero to \(V\). Each active \(Q\) contributes \(\beta\), and each doubly occupied \(P\) contributes one. A singly occupied \(P\) contributes one plus \(0,x,x,y\) at guard words \(00,01,10,11\), respectively.

Under (1) a failed \(P\)-to-\(Q\) arc chooses its tail with probability \(3/10\), with the remaining probability split equally across heads. The corresponding reverse tail probability is \(7/19\). The two minimum mean gains are therefore \(7\beta/10-3(1+y)/10\) and \(12/19-7\beta/19\), both equal to \(A\). At a core pin the core has weight \(4/11\), each guard \(7/22\). At a guard-only row the guards each have weight \(3/10\). Summing the mean changes over the false pin rows gives \(-g\) at every singly occupied pinned site, and zero at all other sites. For a single occupied core at \(00\) the sum is \(-4/11+7x/11\). At one guard it is \(3(y-2x)/10\), and at two it is \(3(x-y)/5\).

On the interval \(99n/200\le V\le101n/200\) the sum over false rows is at least
\[
             A F-ga\ge(A-g/4)F-gu/2 .
\]
Here \(u\le V\le101n/200\) gives \(F/u\ge99/505\), and \(u\ge99n/[200(1+y)]\). Division by at most \(8n\) failed work clauses gives conditional mean charge gain at least \(53757/1021635200>2^{-15}\). Each boundary jump has magnitude below two. For example, \(e^{-2^{-18}V}\) is a supermartingale up to exit by Taylor's inequality. At each entrance from above the distance to the lower boundary is at least \(n/100-2\), so the downward crossing probability is \(e^{-\Omega(n)}\). A union bound permits polynomially many episodes, including episodes still in progress at the deadline.

At physical zero the mean final charge after neutral relaxation is \(k(24/49+(20/49)(x/2+3y/16)+3\beta/4)>1.39k\), and the mean active \(Q\) count is \(3k/4\). With at most \(k/100\) passive departures the means change by at most \(2k/100\) and \(k/100\), respectively. Independent rounding and the passive comparison put the initial coherent charge above \(3n/5\) and the active \(Q\) count above \(5k/8\) with exponentially high probability. The latter rules out any native pass during initial neutral relaxation.

Suppose a native word passes the calibrated cutoff \(b_*\le n/4\) during a later episode. It differs from the preceding coherent word in at most one fiber, affecting at most eight work rows. The old score \(f_o\) of that preceding word is at most \(n/4+8\). Since \(f_o\ge a+F\ge u/2+3F/4\), expansion first gives \(u\le n/2\) for all large \(n\), then \(u\le20 f_o/13\) and \(a\le f_o-u/5\). Consequently
\[
    V\le \beta u+(1+y-\beta)a
      \le \big[20\beta/13+(1+y-\beta)9/13\big] f_o
      \le (4597/9338)n+O(1)<99n/200.
\]
Thus a passage even during a mixed interval requires the rare downward boundary crossing. Each completed episode uses at least one registered step. Polynomially many runs still have exponentially small passing probability and hence exponential full physical second moment for any completion of a selected visited word.

The checker reconstructs 1,024 rooted native interval words and 4,112 marked generator equations for absorption times and winning probabilities. It verifies 160 local pin and arc drift cases as well as the final rational separation. [Reproducer](../experiments/resolving_one_failed_split_row.py)

    python3 -B experiments/resolving_one_failed_split_row.py
