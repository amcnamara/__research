# A SAT bit on bounded neutral matching cycles

Fix a target error \(0<\varepsilon<1/2\). There are original-admissible fixed physical strengths and a constant \(B\), independent of the input size, for which estimating the first parity on two opposed perfect matchings to constant accuracy decides SAT. Every alternating cycle has length at most \(B\). The two first-bit sectors have exactly equal numbers of feasible words. At a given source size the same matchings work on all inputs. The signed clauses enter through the order of the original private rows. For instance take \(\varepsilon=1/128\) and estimate the first-bit probability to additive \(1/4\).

For fixed work repetition \(a\) and sufficiently large equality and spacer strengths \(J=k_s\), put \(\theta=3/(1024^{k_s+1}-1)\). The construction uses maximum cycle length
\[
               B=O_{D,\alpha}\!\left(\frac{1+\log(1/\varepsilon)}{a\theta}\right).
\]
Here \(D\) and \(\alpha\) are absolute source occurrence and gap constants. At these same strengths all orders admit exact full sampling below a constant times \(1/(a\theta)\). A single free reported cycle of length \(B\) has a positive error floor, and driving its error to \(\varepsilon\) requires length of order \(\log[(1-\varepsilon)/\varepsilon]/(a\theta)\) as the system grows. For fixed error bounded away from \(1/2\), these three bounds place the easy and hard lengths on the same scale up to constants. The size of those constants is substantial. [All-order error floor and exact sampler](sampling-short-neutral-opposition-cycles.md) · [Signed physical interaction](signed-pair-interactions-from-physical-row-order.md)

## Repeating the physical interaction

Each site has \(c_0=504\) distinct native controls with \(a\) repeats apiece. Use \(k=\lfloor a/c_0\rfloor\) complete crossing rounds on each selected pair. In round \(h=0,\ldots,k-1\), control \(i\) on the left uses repeat \(hc_0+j\) opposite control \(j\) on the right with repeat \(hc_0+i\). At a unary site use repeats \(2h,2h+1\) of each control. Each four-letter block has its own two original true equality buffers. The reference order puts one true buffer after each work control. The crossed order puts the two work controls together, followed by their two buffers. All unused work and the probe keep their ordinary buffers. The number of physical letters and the work zones at every path site stay within the original inventory.

The signed pair identity and unary identity therefore have common multiplier
\[
          \eta=k d\theta,\qquad d=2/21325 .
\]
The bonus for a satisfied signed pair is \(\eta\gamma_b^2\), and a satisfied unary gains \(\eta\gamma_b\), in each homogeneous chart \(b\). The gap \(\gamma_b\) of the two parity-conditioned mean native control losses satisfies \(1/2<\gamma_b<2\). To see the upper bound put \(u=1-2p_b\), where \(p_0=\lambda/(1+\lambda)\), \(p_1=2\lambda/(1+\lambda)^2\), and \(\lambda=(2559/2560)^a\le2^{-96}\). The exact derivative gives
\[
       \gamma_b=\frac{48\lambda p'_b}{p_b}
                       \frac{u^{23}}{\sum_{j=0}^{47}u^j}
                \le u^{-24}<2 .
\]
Both functions have \(0<\lambda p'_b/p_b\le1\), and \(u\ge1-4\lambda\). Their lower bound \(1/2\) and parent independence hold before summing over any shared parent. [Derivative and signed rewards](signed-pair-interactions-from-physical-row-order.md#two-distinct-controls)

For complete equal-weight words subtract all the displayed signed and unary rewards from the true log mass in chart \(b\). Denote the remaining function by \(E_b\), up to an arbitrary chart constant. Write \(K\) for the number of physical parity sites and \(N\) for the selector count. For \(J\) divisible by five, set
\[
\begin{aligned}
 \xi&=\lambda^{2J/5-5},\qquad
 \zeta=1204\xi+[8072a+\max(2016a,(32J+1010)a+2)]\theta,\\
 e&=144\xi+12\zeta[144\xi+(144(7+8J)a+1)\theta],\\
 e_{\rm loc}&=120\xi+12\zeta(120\xi+1008a\theta).
\end{aligned}
\]
At \(\zeta\le1/16\), the absolute error difference for any two such words is at most \(Ke+4\,2^{-N}\). If they differ on \(s\) sites, it is also at most \(s e_{\rm loc}+4\,2^{-N}\). For the latter estimate delete the work zones of precisely the changed sites from each normalized fixed-word gas. They have at most \(120s\) selectors and \(1008as\) spacers. The gases agree off these zones, including after averaging shared parents. The insertion estimate at site \(v\) differs from its singleton coefficient by at most \(6r_v\zeta\) with \(r_v\) the site rate. Subtracting the two sequences of insertions costs at most \(12s\zeta(120\xi+1008a\theta)\). All singleton spacer differences have already been included in the rewards, since the buffered baseline depends only on total parity weight. The singleton selector differences cost at most \(120s\xi\). The majority restriction gives the displayed canonical error. Only the arrangement of existing repeats changed, so these estimates are independent of the number \(k\) of rounds. [Whole-word error](signed-pair-interactions-from-physical-row-order.md#a-bound-uniform-over-every-word-of-a-common-weight) · [Local insertion estimate](planar-joins-on-the-physical-xor-path.md#uniform-error-after-the-other-parities-are-fixed)

## A switch graph and a separate anchor at each clause

Use a perfect-completeness gap reduction with \(m\) ternary clauses, occurrence cap \(D\), and NO loss at least \(\alpha m\) for some fixed rational \(0<\alpha\le1/8\). Constant disjoint replication makes \(r=\alpha m\) integral. Include the multiplicities of repeated literals in \(D\), and pad the old register to \(3m\) bits with unused names. [Boolean bounded-occurrence conversion](pinned-gibbs-clauses.md#pg-pin-a-fixed-boundary-exposes-soft-sat) · [Dinur, *The PCP theorem by gap amplification*](https://doi.org/10.1145/1236457.1236459)

Use \(q=\lceil\sqrt m\rceil^2\le4m\) switch bits \(Y_j\), one per vertex of the square Margulis–Gabber–Galil graph. The first \(m\) sites each hold one old clause and one private anchor \(F_j\). Delete loops and retain the multiplicities of the four forward generators. Maximum degree is eight and every set \(S\) of size at most \(q/2\) has \(|\partial S|\ge(2/5)|S|\). The adjacency bound \(5\sqrt2\) on the mean-zero space gives the stronger coefficient \((8-5\sqrt2)/2\) by testing the centered indicator. Deleted loops cross no cut. Each graph edge gets \(w=20\) identical signed rewards for equal switches. [Formal spectral bound for these generators](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html)

For clause \((a_j,b_j,c_j)\) use the two guarded ternary clauses \((\neg Y_j,a_j,d_j)\) and \((\neg d_j,b_j,c_j)\). Each ternary \((i,l,s)\) produces two signed triangles \((i,l,t)\) and \((\neg t,s,F_j)\), with its own \(t\). Reward each opposed pair of signed literals in each triangle. The first \(r\) clauses also earn one pair reward for \(Y_j\ne F_j\). Finally every \(F_j\) earns \(P=11\) unary rewards for zero. Write \(S(x)\) for the number of satisfied binary rewards, \(A(x)\) for the number of zero anchors, and
\[
                          H_b(x)=\gamma_b^2 S(x)+\gamma_b P A(x).
\]
There are \(p=q+7m\le11m\) bits, including all helpers, anchors and padding. When an anchor changes to zero, at most five binary rewards can be lost, since it has four triangle incidences and at most one calibration. The net ideal gain is at least \(\gamma_b(11-5\gamma_b)\ge\gamma_b\).

With every anchor zero and all switches unanimously \(y\), maximizing over the private helpers at a fixed old word \(u\) gives
\[
            S_{\max}(u,y)=w|E|+8m+y(r-2V(u)).
\]
Here \(V(u)\) is the number of old clause failures. Each NAE triangle rewards two edges if its three literals are nonconstant, zero otherwise. Optimizing the two triangle helpers recovers the two guarded OR failure bits, then optimizing \(d_j\) charges one failure precisely when \(Y_j=1\) and old clause \(j\) fails. Thus on YES a satisfying old word at unanimous one exceeds every unanimous zero by \(r\) pair rewards. On NO unanimous zero exceeds every unanimous one by at least \(r\). [Exact clause and triangle tables](sat-from-row-order-on-neutral-matching-cycles.md#turning-the-two-promises-into-opposite-signed-cut-optima)

For arbitrary switches, take their majority \(y\), with ties assigned zero. Replacing all minority switches by \(y\) gains \(w|\partial S|\) graph rewards on their set \(S\). At most \(3|S|\) other binary rewards are lost, counting the two triangle incidences and one possible calibration at each vertex. The net increase is at least \(5|S|\). Round the anchors first, then the minority, keeping the old variables fixed. Every wrong-majority word is therefore below one fixed correct unanimous word by at least \(\gamma_b^2\alpha m\) in \(H_b\). On YES this comparison covers every word with \(V(u)\ge\alpha m/2\) as well. If its rounded majority is one, it loses at least \(2V(u)\) pair rewards against the satisfying word. If its majority is zero, it loses \(r\).

## Fixed matching lengths and a named bit

Make \(R\) replicas of every binary and unary reward. Each logical bit is a free alternating cycle. Use two sites of opposite parity for each incidence slot. The two fixed perfect matchings connect consecutive pairs and then consecutive offset pairs around the cycle. Reserve slot zero for reporting and extra space. The following slot counts work for every formula of the given size.

| Role | Number of cycles | Opposed slots per cycle |
| --- | ---: | ---: |
| Switch | \(q\) | \((8w+3)R+3\) |
| Private anchor | \(m\) | \((5+P)R+3\) |
| Old coordinate | \(3m\) | \(2DR+3\) |
| Private guard and triangle helpers | \(3m\) | \(4R+3\) |

The two rails of every endpoint give the two crosses needed for its signed reward. Each unary uses the rail odd exactly when its anchor is zero. All these physical sites are disjoint. The reported first path site is the positive rail in slot zero of \(Y_0\). Put \(B_0=2\max(8w+3,5+P,2D,4)+6\). Cycle lengths are at most \(B_0R\), and \(K\le11mB_0R\). Both first-bit values have exactly \(2^{p-1}\) physical parity words, all of weight \(K/2\). The matchings, physical variables and row multiset depend only on size and fixed parameters. One may also apply the earlier site renumbering to fix the entire row order and encode the formula only in the second matching. A redundant third layer can connect all cycles into a simple cubic observation graph. [Rail placements and the two fixed encodings](sat-from-row-order-on-neutral-matching-cycles.md#a-matching-graph-fixed-by-size)

In either chart the true log mass of orientation \(x\) is \(A_b+\eta R H_b(x)+E_b(x)\). Choose admissible \(a\ge1008\) and take \(J=k_s\) sufficiently large through fixed multiples of five to have
\[
                11 B_0 e\le\eta\alpha/32,\qquad B_0 e_{\rm loc}\le\eta/4 .
\]
Such strengths exist since \(\xi/\theta\to0\) and \(J\zeta\to0\), while \(\eta/\theta=kd\) is fixed. They can be chosen independently of the desired error. Put \(h=\lceil\log_2(1/\varepsilon)\rceil\) and choose
\[
                 R=\left\lceil \frac{128(1+h)}{\alpha\eta}\right\rceil,\qquad T=\eta R .
\]
Compare every wrong-majority word with the fixed correct unanimous witness in its own canonical chart. Sum at most \(2^p\) weights, pay \(Ke+4\,2^{-N}\le T\alpha m/32+1\), and use \(\gamma_b^2\ge1/4\). The full wrong-majority probability, and on YES also the probability of old loss at least \(\alpha m/2\), are bounded by
\[
                       \exp(1+11m-7T\alpha m/32)<\varepsilon/2 .
\]
The same estimate bounds their union on YES. For fixed error this decays exponentially in \(m\).

To price the first bit itself, take any word in which the named switch disagrees with the majority. Its connected component \(C\) in the graph induced by switches of that value has \(s=|C|\le q/2\). Every exit meets the opposite value. Flip exactly \(C\), retaining arbitrary anchors, old bits, private helpers and other switches. The binary gain is at least \(5s\), and at most \(B_0Rs\) physical parities change. The local comparison therefore bounds the log ratio of initial to repaired chart weight by
\[
           -5\gamma_b^2Ts + B_0Rs\,e_{\rm loc}+4\,2^{-N}\ \le\ 1-Ts .
\]
For a fixed \(C\) the flip is injective. There are at most \(8^{2(s-1)}\) connected sets of size \(s\) containing the named vertex, by the walks obtained from rooted spanning trees. Summing first within the canonical chart and then over its true probability gives
\[
    \Pr[Y_0\ne\operatorname{majority}(Y)]\le
         \frac{\exp(1-T)}{1-64\exp(-T)}<\varepsilon/2 .
\]
These bounds hold for each unknown chart weight. The true first bit consequently reports the SAT promise with error at most \(\varepsilon\). Because \(k\ge a/1008\), this proves the stated physical length bound. For fixed strengths and fixed target error the entire printed path has size \(O(m)\). With a variable error goal its size is \(O(m[1+\log(1/\varepsilon)])\) at the same strengths.

## Full proposals that ignore row order

Fix \(\alpha=1/8\). Give each of \(m\) independent old variables one repeated-literal clause requiring its own hidden value, with \(8\mid m\). All inputs are YES, have occurrence cap three, and have the same opposed matching lists. For signature \(v\) the raw loss is \(d_H(u,v)\). The old word read directly from the physical law falls inside the strict Hamming ball of radius \(m/16\) about \(v\) with probability \(1-\exp(-\Omega(m))\). The physical path is connected, and the optional cubic observation graph is connected as well.

Take a menu of \(L\) possibly nonuniform laws for reading these \(m\) named old coordinates, fixed across the row orders of this family. Even if the actual input chooses the member or mixture and supplies any full conditional completion, averaging the sum of the \(L\) proposal ball masses over \(v\) gives at most \(L\,2^{-m[1-H_2(1/16)]}\). Here \(H_2\) is binary entropy. Some \(v\) gives this upper bound simultaneously on the maximum ball mass. Cauchy–Schwarz on the event then gives the full second moment
\[
             \sum_x P_v(x)^2/Q_v(x)\ \ge\
             (1-e^{-\Omega(m)})^2\,2^{m[1-H_2(1/16)]}/L .
\]
At fixed strengths and error, \(K=\Theta(m)\). Thus polynomial menus ignoring the row order on the old-coordinate marginal can have exponential cost in the physical path length even when every observation cycle has bounded length. A sampler reading the entire signed order is outside this bound. A uniform BQP estimator for the constructed bit would place SAT in BQP and yield \(P=NP\) under the external hypothesis \(P=BQP\). Obtaining that estimator remains open.

## Reproducible controls

The checker enumerates 2,048 literal guarded assignments, 3,072 anchor repairs, 66,064 switch cuts and 26,524 rooted minority repairs on square sides two through four. It also compares 3,232 explicit repeated-row positions with their directly indexed originals in the two fixed-scope encodings. On 64 old clauses and original strengths \(a=200000,\ J=k_s=190\), it certifies the inequalities at target error \(1/128\). The sufficient full-sampling cutoff, the necessary first-cycle lower bound used by the check, and the constructed maximum cycle length have 1,877, 1,883 and 1,935 binary digits. The lower bound on correct majority log odds exceeds 15,870. One hundred indexed native-row checks cover the 1,977-bit inventory and distinguish opposite promises with the same observation scopes. These large-size checks use exact inequalities and individual rows. The four-site microscopic transfer and the complete short-cycle draws are separately reproducible. [Constructor and indexed native rows](../experiments/bounded_cycles_for_a_sat_bit.py) · [Cut and physical checks](../experiments/check_bounded_cycles_for_a_sat_bit.py) · [Microscopic full-law control](sampling-short-neutral-opposition-cycles.md)

    python3 -Bu experiments/check_bounded_cycles_for_a_sat_bit.py
