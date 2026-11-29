# Early receiving-pair correlations in the native split walk

Let \(P_\tau\) be the occurrence word of the original equal-rate re-split paired-expander walk, starting from its actual passive law. Take either clock time \(1/32\) or the deterministic registered update \(j=\lfloor k/4\rfloor\), with \(k\) sites on each shore. At each endpoint, sampling independent blocks of at most \(w\le k\) sites gives a reverse second moment of at least
\[
             C(P_\tau,Q)\ \ge\
             (1-T e^{-c k})_+^2\,e^{c'k/w}/T.                         \tag{1}
\]
The positive constants are absolute for this family. Each of the \(T\) candidate laws can choose its own partition from the entire input, use arbitrary joint laws inside its blocks and edit up to \(k/2^{28}\) whole sites after observing all candidates. Their draws may be coupled, and the procedure may select any one of them. The target may also include extra registers or the entire trajectory if its projection has the specified endpoint; arbitrary completion with this projection inherits (1). For polynomial \(T\) and \(w=o(k/\log k)\), the total variation distance tends to one. These are laws of the native walk at early update counts. Whether the walk ever passes its source verifier in polynomial time from the passive start remains open. [Native walk and threshold](active-core-sets-in-the-resplit-paired-expander.md)

## Four pairs in the printed clauses

Give each of the three literal choices in every effective row a Poisson clock of rate \(1/3\). A ring registers when its row fails. At a cycle descent one of the three choices holds the clone word, accounting for the private pad. For a core occurrence its three operative clocks consist of a work choice and two neutral choices, addition from its predecessor and deletion toward its successor. The per-matching witnesses use one genuine work row \((\neg a,b,c)\) for each arc. Here \(a\) is the specified tail, \(b\) is the first core at the addressed slot and \(c\) is the second. The following slots and lanes start at zero. At physical zero the masks for the two old core identities are \(1010000\) on \(P\) and \(010011\) on \(Q\).

| Tail shore and slot | Tail lane | Head shore and slot | Rare donor and head events |
| --- | ---: | --- | --- |
| \(P,1\) | 0 | \(Q,0\) | \(a=1,\ b=1\) |
| \(P,2\) | 1 | \(Q,3\) | \(a=0,\ b=1\) |
| \(Q,4\) | 1 | \(P,4\) | \(a=0,\ b=1\) |
| \(Q,5\) | 1 | \(P,6\) | \(a=0,\ b=1\) |

At the first matching \(a,b,c\) initially vanish and the immediate predecessors of \(a,b\) are one. At each of the other three, \(a=1,b=c=0\); the predecessor of \(b\) is zero and is a positive work occurrence. For rare indicators \(X,Y\) in the table, both initially zero, the initial values of \(3{\cal L}X,3{\cal L}Y,(3{\cal L})^2(XY)\) are respectively \((1,1,3)\) on the first matching and \((1+d,1,d)\) on the other three, where \(d=0\) at \(Q,4\) and \(d=1\) elsewhere. The first pair has covariance \(t^2/18+O(t^3)\) from the deterministic word. The opposite dependence on the other matchings occurs because a death at the donor and a birth at the head compete for the same failed row.

For a window \([t_-,t_+]\) write \(u=t_-/3,\ x=t_+/3\). The following bounds come from events on clocks assigned only to the two sites. They hold uniformly throughout the window, also if a stopping time chooses an endpoint within it. They require the canonical initial bits on the five named clones \(a,b,c\) and the predecessors of \(a,b\). The other sites and the other initial values at these sites are unrestricted.

* On the first matching the joint rare event has a sufficient clock event of probability at least
  \[
       L_+=(1-9x)\big[(u-u^2/2)^2+(1-u)^2u^2/2\big].
  \]
  Silence both possible deletion clocks at each predecessor and at \(a\), the neutral deletion at \(b\), and both births at \(c\) through \(t_+\). A work occurrence which can only add is harmless if also silenced. Demand the neutral additions at \(a,b\) by \(t_-\). A disjoint alternative has no neutral addition clock at \(b\) by \(t_-\) and has a neutral addition at \(a\) followed by a work-head clock at \(b\). The waiting time for the latter ordered pair is Erlang of order two; integration over the time simplex gives probability at least \(e^{-u}u^2/2\). On either event the two rare bits persist. Conversely \(a=1\) requires its addition opportunity, and \(b=1\) requires its neutral opportunity or a donor addition followed by the work head. These necessary envelopes have probabilities at most \(x\) and \(x+x^2/2\).
* On the other matchings, each rare single has a sufficient event of probability at least \(L_s=(1-5x)(u-u^2/2)\). For \(a=0\), silence neutral readdition of \(a\) and both births of \(b,c\), then require the donor work choice. For \(b=1\), silence both deaths of \(a\), both births of \(c\), and neutral deletion of \(b\), then require the work head. Use silence through \(t_+\) and the requested ring by \(t_-\). A simultaneous \(a=0,b=1\) anywhere in this window requires a clock event of probability at most \(H_-=x^2/2+4x^3\). If the last birth of \(b\) was a work choice, \(a\) was then one. Its subsequent death while \(b\) stays one must use the neutral mark. If the last birth of \(b\) was neutral, its originally zero predecessor must have had one of two birth opportunities. One of the two donor death clocks and the neutral head clock must also have rung. The three sets of required clocks are disjoint.

Different edges of any one matching use disjoint sets of marked clocks because every clock has a unique changed clone (or holds). Necessity or sufficiency of each local event is pathwise. This gives independent upper and lower envelopes even though other rows can depend on exterior bits. The checker also allows the unknown exterior to change adversarially from one ring to the next. [Original clause reconstruction and finite event automata](../experiments/check_correlated_endpoints_of_the_native_split_walk.py)

## The passive initializer and registered endpoint

Let \(D\) count departures from physical zero on the \(48k\) named occurrence centers. Either enlarged passive chart puts any specified \(h\) of these centers in its defect set with probability at most \((2^{32}\lambda)^h\), where \(\lambda\le2^{-21504}\). The majority conditioning costs a single factor of two. A union over \(\lceil 2^{-30}k\rceil\) named centers, using \({48k\choose h}\le(48ek/h)^h\), shows that \(D\le 2^{-30}k\) except with probability \(e^{-\Omega(k)}\). In a fixed matching \(D\) departures compromise at most \(D\) edge certificates. [Named-center inclusion estimate](irreversible-guard-pairs-in-the-native-split-walk.md#joint-occurrences-at-the-passive-start)

The initial score at physical zero is \(27k\) and each clone change affects it by at most two. Until \(j=\lfloor k/4\rfloor\) steps, the registration intensity on \(D\le k/100\) stays between \(26.48k\) and \(27.52k\). Conditional on successive states the residence times are independent standard exponentials divided by the respective registration rates, using fresh exponential samples. Thus the time of step \(j\) is in \([1/112,1/104]\) except with probability \(e^{-\Omega(k)}\): the upper intensity times \(1/112\) is strictly less than \(k/4\), and the lower intensity times \(1/104\) strictly exceeds it. The true passive process has no pass before this early endpoint except on the same exceptional event, by the score bound. Use \((u,x)=(1/336,1/312)\) for this window, or \((1/96,1/96)\) at the fixed clock.

## Tests against arbitrary within-block laws

Every block of at most \(k\) sites has at least \(2/5\) times its size in boundary edges. Summing and dividing by two gives at least \(2k/5\) crossing edges. Select a matching containing at least \(k/10\) of them. For candidate marginal probabilities \(q_X,q_Y\) on each selected edge, classify these edges by the first applicable row in the table. Retain a largest class \(G\), so \(|G|\ge k/30\). The test uses the average of the indicated indicators over \(G\).

| Matching | Classification | Required true frequency |
| --- | --- | --- |
| First | \(q_X>(21/20)x\) or \(q_Y>(21/20)x\), separate classes in that order | corresponding single \(\le(33/32)x\) |
| First | both at most \((21/20)x\) | joint \(\ge(23/20)x^2\) |
| Other | \(q_X<(17/20)x\) or \(q_Y<(17/20)x\), separate classes in that order | corresponding single \(\ge(7/8)x\) |
| Other | both at least \((17/20)x\) | joint \(\le(5/8)x^2\) |

Each true requirement holds except with probability \(e^{-ck}\) by the independent clock envelopes, allowing \(D/|G|\le 30/2^{30}\) spoiled observations. In the candidate law the joint mean on a crossing edge is \(q_Xq_Y\), since its endpoints are in different blocks. Each row's candidate mean is on the other side of its true threshold by a fixed amount even after adding or removing \(30/2^{28}\) from the observed frequency. The strict rational comparisons for both windows are in the checker. Since \(G\) is a matching, an edit at one site affects at most one observation.

Contract blocks to vertices in the multigraph on \(G\); its maximum degree is at most \(w\). Greedily color its edges in at most \(2w-1\) colors. In each color all observations are independent. For \(d\) colors, Hölder applied to the centered exponential moments and Hoeffding's bound within colors give
\[
 \mathbb E\exp\!\left(z\sum_{e\in G}(I_e-\mathbb E I_e)\right)
       \le\exp(dz^2|G|/8).
\]
Consequently a candidate meets its true test after any allowed edits with probability at most \(e^{-c'k/w}\). Intersect the \(T\) candidate-specific true tests. The true endpoint belongs to that intersection with probability at least \(1-T e^{-ck}\); the selected output belongs with probability at most \(T e^{-c'k/w}\) by a union bound over raw candidates. Cauchy–Schwarz on that event proves (1). The same test holds conditional on any fixed typical initializer when partitions are allowed to depend on the observed initializer and that initializer is retained in the comparison. Marginalizing an unrestricted shared random input can itself introduce correlations across blocks.

The literal checker reconstructs 1,134 distinct matched clock labels over its three prints, checks 108 pair derivatives from the actual failed-row choices, and verifies 984 reachable local automaton states with 18,426 potential transitions. It scores 287,616 original printed rows. The concentration bounds above are asymptotic.

    python3 -B experiments/check_correlated_endpoints_of_the_native_split_walk.py
