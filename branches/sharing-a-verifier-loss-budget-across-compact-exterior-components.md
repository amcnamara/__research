# Sharing a verifier loss budget across compact exterior components

**Theorem 1, November 29, 2026 UTC.** Partition the original exterior components of the compact distinct-contact 15+15 SAT reduction into arbitrary nonempty blocks \(B\). In a block use one raw value for each actual pivot, even when it occurs on both sides. Let \(m_B,n_B\) be its numbers of clauses and exterior sites, \(f_B(z)\) its true minimum loss at boundary \(z\), and \(\pi_B=\Pr(f_B\le d_B)\) for a product prior. At \(\eta=2^{-25}\) and any total ceilings \(\sum_B d_B\le3s/32\), every prior putting at least 0.38 on each value of every pivot satisfies
\[
                 \sum_B\log(1/\pi_B)>5.7\cdot10^{-9}s .
\]
At fair pivots the right side is \(0.00051999s\). More than 11% of all original rows then lie in blocks with \(\pi_B\le\exp(-m_B/18000)\). The bounds include perfectly satisfiable reduced inputs and data-dependent partitions. For a single block they also bound the chance of passing after unrestricted exterior completion. Even changing 6% of the fair pivots with full knowledge of the signed input leaves probability below \(\exp(-5.6\cdot10^{-9}s)\). [Compact image and original bulk estimates](choosing-compatible-local-words-on-the-complete-balanced-printer.md)

**Theorem 2.** For each block there is a signed graph price \(J_B\), computed below by graph traversal. At fair bits, meeting the singleton and two-event Shearer inequalities for the signed resampling graph at verifier-sized ceilings requires
\[
           \sum_{\Pr(f_B>d_B)>1/2} J_B > 0.02112s .
\]
The price can vanish even with arbitrarily many repeated pivot contacts. Same-sign repeats on consistent marked components with no forced-equal internal chord cost zero. Under a bit floor of 0.40 the required price exceeds \(0.00205s\), and it remains positive at floor 0.391. A graph-free assertion for arbitrary resampling rules is given by Theorem 1. The earlier separate-ceiling theorem uses distinct contacts within each component and has a stronger floor there. [Separate ceilings and the signed binomial estimate](the-verifier-price-of-permitting-positive-loss-at-every-exterior-component.md)

## The true sublevel probability

Write \(D_B(y)\) for the rows where both exterior literals are false under \(y\), and \(\tau_B=\min_y|D_B(y)|\). The sites of different original components are disjoint, so \(\tau_B=\sum_{C\subset B}\tau_C\). Fair exterior bits give \(\tau_B\le m_B/4\). The original bulk estimates give \(\tau=\sum_B\tau_B\ge(1/4-18\eta)s\) and \(n_E=\sum_B n_B\le40\eta s\). A pivot occurs fifteen times with each sign in the complete input. For a parameter \(0<\lambda\le1/2\) and pivot bit probabilities \(q_v\), write \(H_\lambda=\sum_v(\lambda-\min(q_v,1-q_v))_+\).

If \(\pi_B>0\), some fixed exterior word succeeds with probability at least \(\pi_B/2^{n_B}\). Choose any \(\tau_B\) demanded rows from this word. Their active count \(N\) is a sum of independent contributions indexed by distinct **pivots**. A pivot with \(u,v\) demands of its two signs contributes either \(u\) or \(v\). Its squared range satisfies \((u-v)^2\le15(u+v)\). The mean of the sum is at least \(\lambda\tau_B-h_B\), where \(h_B\) sums the positive deficits below \(\lambda\) of just the chosen row activation probabilities. Only one sign of each pivot can contribute, so \(\sum h_B\le15H_\lambda\). Hoeffding's lower tail yields
\[
       \lambda\tau_B-h_B-d_B
       \le \sqrt{(15\tau_B/2)\,[n_B\ln2+\log(1/\pi_B)]}.
\]
Zero-range sums obey this directly. Adding and using Cauchy–Schwarz gives
\[
 \sum_B\log(1/\pi_B)\ \ge\
 \frac{2(\lambda\tau-15H_\lambda-\sum_B d_B)_+^2}{15\tau}
          - n_E\ln2.                                                    \tag{1}
\]
A zero \(\pi_B\) makes the left side infinite. At a genuine floor use \(H_\lambda=0\), bound the numerator with \(\tau/s\ge1/4-18\eta\) and the denominator with \(\tau/s\le1/4\). This gives the stated exponents and \(0.0000200s\) at floor 0.40. Summing marginal log probabilities in (1) does not require independent blocks. For one common draw, passing all blocks implies passing the single block at their total ceiling, so the corresponding one-block estimate applies directly. [Hoeffding, JASA (1963)](https://doi.org/10.1080/01621459.1963.10500830)

At fair bits retain blocks satisfying \(d_B\le0.107m_B,\ \tau_B\ge0.245m_B,\ n_B\le m_B/10000\). Their combined row fraction is at least
\[
  1-\frac{3/32}{0.107}-\frac{18\eta}{0.005}-400000\eta>0.1118.
\]
On any retained block, the preceding fixed-word argument bounds \(\log\pi_B/m_B\) above by \((\ln2)/10000-2(0.245/2-0.107)^2/(15/4)<-1/18000\). Independent local rejection there costs at least \(\exp(m_B/18000)\) proposals. Exact conditional generation can still be efficient.

For the single block, a pivot flip changes \(f\) by at most 15. This follows at fixed exterior word by counting both signed banks and then taking minima. With \(P=s/30\), a subsequent \(0.06P\) arbitrary edits can save at most \(0.03s\). Apply (1) at floor \(1/2\) and ceiling \((3/32+0.03)s\). The exponent per \(s\) exceeds \(5.6\cdot10^{-9}\). Attempts can be selected or correlated arbitrarily as long as each original pivot marginal law over the *whole word* has the specified product form, or is a mixture of such eligible product laws. A union bound prices \(T\) attempts. On reduced YES, either microscopic printer has a zero-loss word and at most \(16s+1\) variables. At \(t=2^{-256}\) the full target gives native loss below \(3s/32\) mass at least \(1-2^{1-8s}\). Its loss bounds the optimized ordinary cost from below at its decoded pivots. Event Cauchy–Schwarz gives full second moment at least \((1-2^{1-8s})^2\exp(5.6\cdot10^{-9}s)/T\) even for edited fair attempts with arbitrary remaining completion. The single-block constants in (1) give stronger exponents for unedited attempts. [Pointwise ordinary-to-native loss transfer](enumerating-every-exterior-component-in-the-balanced-sat-reduction.md)

## Which common bits have to conflict

Set \(E_B=\{f_B>d_B\}\). For a fixed order of its distinct named bits and original prefix \(\alpha\), put \(a_i=\Pr(E_B\mid\alpha,x=i)\) and \(a=\Pr(E_B\mid\alpha)\). Starting at a failed word, retain the original bit \(i\) with probability \(\min(1,a/a_i)\), otherwise flip it. Continue the conditioning with the **original** bit. Values with \(a_i=0\) never occur along a failed word. Given the original prefix and earlier coins, the original mass of \(i\) is \(\Pr(x=i)a_i/a\). Thinning its surplus, when positive, transfers exactly the other value's deficit. Every output bit consequently has its unconditioned marginal given all previous outputs. Coordinates outside the block stay fixed. This restores the product law from its conditional law on \(E_B\).

For each possible strict difference \(a_i>a_{1-i}\), allow a flip \(i\to1-i\). Join distinct blocks if one of their allowed flips increases the other's indicator at any boundary. Use the undirected union of both tests. A nonneighbor cannot newly fail because every individual change weakly decreases its indicator at every intermediate word. Thus these are resampling oracles on the given graph. A jointly exposed set with constant conditional failure probability in **every joint fiber** can be put first and frozen. For a pivot unique within a block the event is monotone in its row activation. If it is essential, full support gives a strict difference in the unconditioned bit fibers. Averaging the prefix differences in any order recovers this strict difference. Thus a flip against that activation is possible in every order, and opposite essential unique contacts in different blocks produce an edge. The proof below only needs edges of this last kind. [Harvey and Vondrák, resampling oracle conditions](https://arxiv.org/abs/1504.02044)

## A price read directly from the signed repeat graph

In a block mark all rows whose pivot occurs at least twice **in that block**. At each marked binary edge impose that its two exterior literals have opposite truths. For a pair of signed literals \(a,b\), this is the parity \(y_{|a|}\oplus y_{|b|}=1\oplus[a<0]\oplus[b<0]\). Find connected components of these constraints, including isolated exterior sites. Call a component pinned if its constraints are inconsistent. For repeated pivot \(v\) let \(r_v^\pm\) count its two signs. Charge \(\max(r_v^+,r_v^-)\) if any of its rows touches a pinned component, and \(\min(r_v^+,r_v^-)\) otherwise. Call the sum \(M_B\).

Among unmarked rows let \(N_2,N_1\) count those with two or one pinned endpoints. Let \(N_=\) count unmarked rows whose endpoints lie in the same consistent component and whose literal truths are forced equal by its marked parities. Distinct endpoints are guaranteed on the received print. Define
\[
                    J_B=M_B+(3N_2+N_1+N_=)/4.                           \tag{2}
\]
In particular if repeats are single-sign and all marked components are trees of diameter at most the simple exterior girth minus two, then \(J_B=0\). An extra unmarked chord there would close a shorter cycle.

Let \(R=\{B:\Pr(E_B)>1/2\}\) and take any vertex cover \(U\) of the high opposite-unique-essential edges. Put \(I=R\setminus U\) and \(p=\sum_{I}m_B/s\). Assume each high block in \(I\) has a feasible boundary at its ceiling, as follows from the singleton Shearer condition. At each pivot select the sign of all its essential unique occurrences in \(I\), or any sign if there are none. The cover makes this possible. Write \(b_I\) for the total selected-sign rows in \(I\).

In a block of \(I\), take one genuine feasible pair \(z^*,y^*\) at its ceiling. On every pinned marked component keep \(y^*\), and on every other component choose independently one of its two satisfying parity gauges uniformly. Repeated pivots touching pinned components keep \(z^*\). On all other repeated pivots choose the value activating the more numerous sign. Thus at most \(M_B\) repeated rows are inactive. Every marked row on a consistent component already has a true exterior literal, and all marked rows on pinned components have their original pivot and exterior values. Initially activate each unique row except those demanded by this exterior word. The cost at the resulting pair is at most the cost at \(z^*,y^*\). Now activate every unselected-sign unique row as well. Its bit is inessential to the threshold at every boundary, so the final boundary is still allowed, even if its best completion changes.

At this final boundary all the remaining inactive unique rows are selected-sign and demanded by the initial exterior word. For two distinct unpinned components that demand has probability \(1/4\). For one pinned endpoint it is at most \(1/2\), for two at most one. On a common unpinned component it is either zero or \(1/2\), with the latter requiring equality of literal truths. These excesses over the quarter baseline are covered by (2). Any final completion must pay at least \(\tau_B\) less the **number** of inactive rows. Taking expectations and adding proves
\[
                \sum_{B\in I}d_B\ \ge\ \sum_{B\in I}\tau_B-b_I/4-\sum_{B\in I}J_B.
\]
This comparison uses a separate witness within each block. The signs selected to bound \(b_I\) are common across the whole collection.

## Combining the two estimates at the original constants

For \(B\notin R\) use \(\pi_B\ge1/2\) in the fixed-word estimate. The sum of the square-root errors is at most \(s\sqrt{(225/2)\eta\ln2(1-p)}\), since \(\sum_{B\notin R}\tau_B\le(1-p)s/4\), every block has at least two sites and \(n_E\le40\eta s\). Mark exactly the components of \(I\) in the original signed star bound. With \(j(p)=\mathbb E|\operatorname{Bin}(15,p)-\operatorname{Bin}'(15,p)|/30\) for independent binomials, \(b_I/s\le[p+j(p)+81\eta]/2\). Paying the total binary deficiency \(18\eta s\) once yields
\[
\begin{split}
 \frac{\sum_B d_B}{s}
 &\ge \frac{\lambda}{4}+(1/8-\lambda/4)p-\frac{j(p)}8
 -\sqrt{(225/2)\eta\ln2(1-p)}-(18+81/8)\eta\\
 &\quad-\frac{H_\lambda}{2P}
 -\frac{\sum_{B\in I}J_B+\sum_{B\in U}(\lambda m_B/4-d_B)}{s}.       \tag{3}
\end{split}
\]
Every edge within \(R\) violates the two-vertex polynomial \(1-\Pr(E_B)-\Pr(E_D)>0\). Under the two-event test take \(U=\varnothing\). The first line of (3), minimized over \(0\le p\le1\), exceeds \(0.114876, 0.106475, 0.095804, 0.093768\) respectively at \(\lambda=0.5,0.45,0.40,0.391\). The certificate uses the 4,000 rational intervals and the signed-binomial monotonicity proved for the separate thresholds, with the increased variance from repeated contacts. The literal replay on 14,752 raw boundaries exercises all four contributions in (2), 224 semantic thresholds and 448 grouped quantile checks. This prices a family of constructors on the original reduced inputs. It leaves acquisition of a passing word there open. [Signed mark theorem](the-verifier-price-of-permitting-positive-loss-at-every-exterior-component.md) · [Grouped literal and rational certificates](../experiments/check_grouped_loss_budgets_on_the_compact_verifier.py)
