# How many shared bits orient local moves on the signed expander?

For the balanced hidden-gauge family, the advice needed for a passing move is determined up to fixed factors and an additive constant by a fractional covering problem on the **actual graph balls**. Use the connected degree-nine double with \(n=2s^2,\ 4\mid s\), and the original physical strengths. The signs are the differences of a balanced raw word \(h\). Each candidate flip mask can inspect, at site \(v\), the signs on edges incident to its radius-\(d\) ball. The vertices it can reach by a path of such local edges include \(B_t(v)\) for \(t=d+1\), and every edge it can inspect has both ends in this ball. Every site receives the same \(b\)-bit message computed from all signs. Each message specifies \(R\) masks whose local functions are fixed before seeing the signing. A raw-invariant step can use the complete signing, current state and physical weights to choose its move. [Expander and local mask model](global-flips-from-local-signs.md)

Define \(\tau_t\) as the minimum of \(\sum_c x_c\) over nonnegative \(x_c,y_v\) satisfying
\[
          y_v+\sum_{c\in B_t(v)}x_c\ge1,\qquad
          \sum_v y_v\le 3n/4.                                          \tag{1}
\]
Thus mass placed on vertices must cover a total of at least \(n/4\), counting at most one at each site. The graph determines the entire linear program. At every radius, including growing radii, the following bounds hold.

* If \(2^{b+1}R(2/3)^{\tau_t/2}+e^{-n/9216}<1\), then for sufficiently large \(n\) some balanced signing gives passing probability at most \(T2^{-n}\) by time \(T\) from zero. Any report chosen among the visited words, with any physical completion, has full importance moment at least \(2^{n-2}/T\).
* There is a constant \(C_{\lambda,\xi}\) determined by the original fixed body penalty \(\lambda\) and native NO gap \(\xi>0\) such that at most \(C_{\lambda,\xi}\lceil\tau_t\rceil-1\) orientation bits suffice on every balanced signing. Up to \(\lfloor\log_2R\rfloor\) of these can be carried by the selected mask index. The raw word is computable in polynomial time and passes the original threshold. From zero, exact Metropolis using this mask accepts with probability one.

For \(\tau_t\to\infty\), the least total \(b+\log_2R\) for guaranteed polynomial-time-horizon escape has order \(\tau_t\). In particular a polynomial menu requires \(\Theta(\tau_t)\) broadcast bits when \(\tau_t/\log n\to\infty\). If \(\tau_t=O(\log n)\), some polynomial menu suffices with zero broadcast bits, since globally informed selection is permitted. The constructive guarantee is the native passing event. Its one-step raw output has a single atom and therefore infinite reverse second moment against the strictly positive physical target.

## The dual weights price a common message

The dual of (1) maximizes \(W-3nz/4\), where \(W=\sum_v w_v\), over
\[
          0\le w_v\le z,\qquad \sum_{v:c\in B_t(v)}w_v\le1
                  \quad\text{for every }c .
\]
Choose an optimal solution. The independent random seeds defining the hard gauge are indexed by the identity matching. Each matched pair gets opposite bits in a fair orientation. For a fixed message and mask rule let \(I_v\) indicate disagreement of its resulting bit with \(h_v\). Simultaneous gauge complementation keeps the signed input fixed, so each \(I_v\) is fair. Every matching seed can affect only vertices whose ball contains one of its two ends. The sum of \(w_v/2\) over all such vertices is at most one.

For nonnegative local functions \(g_v\) of independent seeds with incident weights \(\alpha_v\) summing to at most one at every seed, repeated Hölder gives \(\mathbb E\prod_v g_v^{\alpha_v}\le\prod_v(\mathbb E g_v)^{\alpha_v}\). Apply Hölder at each seed with exponents \(1/\alpha_v\) on the incident functions and a constant factor for the unused weight. Zero-weight functions can be omitted. This permits overlapping signed neighborhoods of unequal sizes. [Unweighted sign calculation and underlying concentration result](global-flips-from-local-signs.md#pairing-the-gauge-bits)

On \(\sum_v I_v\le n/4\) the weighted sum \(\sum_v w_v I_v/2\le nz/8\). Use \(g_v=3^{-I_v}\) and \(\alpha_v=w_v/2\). Markov's inequality bounds the probability by
\[
       3^{nz/8}(2/3)^{W/2}\le(2/3)^{(W-3nz/4)/2}=(2/3)^{\tau_t/2},
\]
using \(3\le(3/2)^3\). Interchanging zero and one gives the same bound on the opposite tail. Take a union over every message and every mask, including messages that would not be sent on this signing. The matched gauge also has \(f_h(0)\ge39n/16\) except with probability \(e^{-n/9216}\). Hence under the stated condition one balanced gauge has this zero-word loss and all its candidate masks satisfy \(n/4\le |a\oplus h|\le3n/4\).

All words in \(|x|<n/48\) then fail the strict passing test. A first exit \(y=x\oplus a\) from this ball has \(|y|\ge n/48\) and distance from \(h\) between \(11n/48\) and \(37n/48\). The spectral cut bound gives \(f_h(y)\ge(8-5\sqrt2)(11/48)(37/48)n>5n/32\). In the physical two-chart bound, summing the passive term over \(|y|\ge n/48\) costs at most \(2^{-217n/192}\) relative to the zero-word weight. Summing the active term over \(f_h(y)\ge5n/32\) costs at most \(2^{-69n/32}\), since its exponent saving is \(95(5/32)-1-11-11/16=69/32\). The union of possible first exits has mass at most \(2^{-n}\pi_X(0)\) for large \(n\). Stationary domination at each step, followed by a union over \(T\), proves the hitting result even after earlier compositions. The passing event has physical mass above \(1/2\), giving the claimed moment by Cauchy–Schwarz. [Physical shell and stationary argument](global-flips-from-local-signs.md#physical-probability-of-a-first-exit)

## Cover a constant fraction first

Start with no anchors. Repeatedly place an anchor whose radius-\(t\) ball covers the most new vertices, until at least \(n/7\) are covered. This takes at most \(\lceil\tau_t\rceil\) anchors and uses only the unsigned graph. To prove it, fix an optimal fractional solution and write \(X_v=\sum_{c\in B_t(v)}x_c\). Equation (1) gives \(\sum_v\min(1,X_v)\ge n/4\). If \(q\) vertices are covered, the mean number of new vertices for a center drawn with probabilities \(x_c/\tau_t\) is at least \((n/4-q)/\tau_t\). For \(\tau_t\ge1\), the first \(\lceil\tau_t\rceil\) greedy choices thus cover at least \([1-(1-1/\tau_t)^{\lceil\tau_t\rceil}]n/4>n/7\), unless the stopping rule was reached earlier. For \(\tau_t<1\) the first choice already covers more than \(n/4\).

Choose \(\delta=\min\{\xi/4,1/[32\log_2(1/\lambda)]\}\). The degree-nine double satisfies \(|B_1(S)|\ge(1+1/20)|S|\) for \(|S|\le n/2\). Indeed its Laplacian gap is at least \(8-5\sqrt2\), so its edge boundary has size at least \((8-5\sqrt2)|S|/2\), with at most nine boundary edges per outside vertex. Once more than half the graph is covered, the remaining uncovered set shrinks by a factor at least \(1+1/20\) on each outward step. This follows by applying the same expansion to the new uncovered set, whose entire one-neighborhood was previously uncovered. Thus with
\[
   l=\left\lceil\log_{21/20}(7/2)\right\rceil+
      \left\lceil\log_{21/20}(1/(2\delta))\right\rceil ,
\]
expanding the greedy covered region by \(l\) steps covers at least \((1-\delta)n\). If \(A\) is the greedy list, replace its anchors by all vertices of \(A'=B_l(A)\). The resulting coverage at the **original reach** is \(B_t(A')=B_l(B_t(A))\). There are at most \(C_{\lambda,\xi}\lceil\tau_t\rceil\) anchors, with \(C_{\lambda,\xi}=1+9(8^l-1)/7\). Both the chosen list and its local propagation paths can be computed by breadth-first search and greedy counting in polynomial time. The parameter-dependent bound on list size is deliberately coarse.

From the signs on a spanning tree choose a consistent gauge \(h\). Broadcast \(h(c)\oplus h(c_0)\) for every anchor except a designated first one \(c_0\). At a covered vertex choose a predetermined shortest path to a covering anchor, use the signs along it and return the corresponding relative gauge bit. All edges used are locally accessible. Put zero at an uncovered site. This yields a word \(g\) with at most \(\delta n\) disagreements with \(h\) or its complement, hence \(f_h(g)\le9\delta n<\xi(9n)/2\). With \(R\) available choices the sender may omit up to \(\lfloor\log_2R\rfloor\) bits and the globally informed selector can choose their correct completion in the menu. A full radius-\(t\) dominating set similarly yields an exact gauge with one relative bit per anchor after the first.

To verify the move's physical acceptance, the balanced hidden gauge gives \(f_h(0)\ge(8-5\sqrt2)n/4>9n/40\). Since \(N\le11n\) and \(2\lambda\le2^{-95}\), the two-chart estimate gives \(W(0)\le2^{1+N/16}b_-^M\). Fixing active selectors at \(g\), choosing the correct guards and summing all free rewards gives \(W(g)\ge2^N\lambda^{9\delta n}b_-^M\). Their ratio is at most \(2^{1-15N/16+9n/32}\le2^{1-21N/32}\). The flip \(x\mapsto x\oplus g\) is an involution, so its Metropolis kernel preserves the raw physical law. From zero its acceptance decision is exactly one at original strengths and needs no atom-weight oracle. The kernel at a general starting word can use the physical weights as allowed in the model. [Clamped inequality and gauge update](passive-escape-on-a-signed-expander.md#a-tree-gauge-gives-an-executable-half-size-update)

## Actual volumes before a ball covers the graph

Writing \(b_{\max}=\max_c |B_t(c)|\), the uniform dual \(w_v=z=1/b_{\max}\) gives \(\tau_t\ge n/(4b_{\max})\). An upper certificate chooses a collection \(U\) of centers with large balls and gives each the same fractional weight \(w=n/(4\sum_{c\in U}|B_t(c)|)\). Whenever \(w\max_v|U\cap B_t(v)|\le1\), total fractional coverage is exactly \(n/4\) and \(\tau_t\le w|U|\). These two rational certificates coincide on 14 of 16 square-grid fixtures. Some values at \(n=8{,}192\) are

| Local sign radius \(d\) | Certified interval for \(\tau_{d+1}\) | Greedy anchors to cover \(n/7\) |
| ---: | ---: | ---: |
| 0 | \(1024/5\) | 118 |
| 1 | \(1024/33\) | 18 |
| 2 | \([1024/193,\,2048/385]\) | 4 |
| 3 | \(2048/1867\) | 1 |

At reach four the largest single ball contains 1,867 of the 8,192 vertices. The two nonmatching certificate ratios across all fixtures are below \(1.015\). The checker also decodes 48 full or partial gauges using only signed paths to the chosen anchors and checks their printed clause losses. It verifies 36 weighted moment and tail inequalities by exact enumeration of matching seeds, and verifies the passive and active shell savings. [Exact checks](../experiments/broadcasts_on_signed_expander_balls.py)

    python3 -B experiments/broadcasts_on_signed_expander_balls.py
