# Exact-witness hitting times for the microscopic heat bath

Use the original fixed-strength physical compiler and the \(n\ge3\) positive clauses \((x_i\lor x_{i+1}\lor x_{i+2})\) on the cycle. Let \(\tau\) be the first time the raw word satisfies all clauses, counted in single-site updates. Let \(S\) be the number of microscopic sites, and put \(h=\lceil n/3\rceil\), \(b=3h-n\). Starting every site at zero, the ordinary uniform random scan has
\[
 \Pr(\tau\le T)=0\quad(T<h),\qquad
 \Pr(\tau=h)=\frac{n}{h}\binom{h+b-1}{b}\frac{h!}{(2S)^h}.
\]
For every sequence of polynomial update budgets \(T\ge h\), the hit probability is \(\exp[-\Theta(n)]\) on every legal layout. The mean hitting time is \(\exp[\Theta(n)]\). At \(0.41\) sweeps the hit probability is at least \(2^{-n}\) on every legal layout for all sufficiently large \(n\). The constants in the asymptotic bounds can depend on the fixed compiler strengths. [Earlier shell and witness bounds](cold-joint-scan-on-the-positive-triple-cycle.md)

## The last update of a raw bit

Let \(a\) be the number of private controlled edges per body clause. On any source of maximum raw occurrence \(D\), either value of a raw bit has full microscopic heat-bath probability at least
\[
             \delta_D=\frac{1}{1+(342/341)^{(4D+1)a}}.
\]
A raw bit can affect at most four body clauses per original occurrence and one source pin. Each changed private edge has weight either 341 or 342. The fields on the ternary sites cancel in the conditional odds, and the spacer controls are always true. This bounds the likelihood ratio of the two bit values in both directions, uniformly over all other microscopic coordinates. Take \(D=3\) and write \(\delta=\delta_3\) on the cycle. [Literal edge tables and gate clauses](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

Fix a deadline \(s\) and the list of sites updated up to that deadline. Assume this list was chosen independently of the heat-bath marks, as in random scan. For each raw site, use independent uniform marks at its visits, assigning the interval \([0,\delta_D)\) to its initial value in every local environment. If that site's *last* mark falls in this interval, its bit at the deadline equals its initial value regardless of every intervening interaction. An untouched site still has its initial value. For a common Bernoulli certificate of probability \(\delta_D\) per site, give untouched sites independent dummy marks. The selected last or dummy marks are independent across sites conditional on the list.

Suppose \(M\) initially violated clauses use pairwise disjoint sets of raw variables, each of size at most three. A clause remains false whenever all its certificates occur. These sufficient events are independent at the fixed deadline and have probabilities at least \(\delta_D^3\). A union bound over deadlines gives
\[
              \Pr(\tau\le T)\le (T+1)(1-\delta_D^3)^M.
\]
This bound allows arbitrary starting private coordinates and any mark-independent site schedule. It also bounds success when a rule selects a visited word using the observed trajectory. On the all-zero raw cycle use \(M=\lfloor n/3\rfloor\). More generally, \(f_0\) initially false width-three clauses at maximum occurrence \(D\ge1\) contain a disjoint collection of size at least \(f_0/(3D)\), since each greedy choice removes at most \(3D\) clauses. Thus a positive initial density of false clauses gives an exponential upper bound on exact-witness hits through polynomial time on bounded-occurrence families.

The equilibrium source marginal itself assigns exact satisfaction exponentially small probability on this cycle. Conditioning any one raw bit on a subset of other raw bits preserves the same floor by averaging. Requiring the three zeros of a disjoint triple in succession therefore has conditional probability at least \(\delta^3\). This gives stationary witness mass at most \((1-\delta^3)^{\lfloor n/3\rfloor}\). Pinning any one satisfying cover to ones gives the lower bound \(\delta^h\). The native passing test permits fewer than \(\gamma n/2\) failed clauses, and the physical target has large mass on that event. Its later-time hitting probability is a separate question. [Native passing event](completing-raw-words-on-the-full-spin-reduction.md)

## The first possible witness

A one satisfies at most three of the cyclic clauses, so every cover has size at least \(h\). Such covers exist by placing ones with cyclic gaps of at most three. To count minimum covers, distinguish a starting one and list the \(h\) clockwise gaps. Each gap has length 1, 2 or 3 and their sum is \(n\). Writing each as three minus its deficit gives a total deficit \(b=3h-n\in\{0,1,2\}\). Every nonnegative allocation of this deficit to \(h\) gaps is allowed. There are \(n\binom{h+b-1}{b}\) rooted covers, with each labelled cover counted \(h\) times. Thus the counts at \(n=3h,3h-1,3h-2\) are respectively \(3,n,n(h+1)/2\).

To hit at step \(h\), the first \(h\) sites must be distinct raw sites of one minimum cover, and each update must write one. Along each of these update orders all private ternary endpoints are still zero. Every controlled edge has \(T_c(0,0)=342\) for either Boolean control, so each updated raw bit is exactly fair, including after the preceding raw flips. Each cover has \(h!\) update orders, each with probability \((2S)^{-h}\) of selecting those sites and writing all ones. This proves the exact formula. At fixed strengths \(S=O(n)\) uniformly over legal layouts. Keeping just one cover and using \(h!\ge(h/e)^h\) already gives an \(\exp[-O(n)]\) lower bound on every budget \(T\ge h\).

## A witness by \(0.41\) sweeps on every layout

Give each microscopic site an independent rate-one Poisson clock with independent update marks. Put \(t=2/5\), and let \(j_i\) count the incident clauses in which \(i\) is the first literal. Since \(\sum_i j_i=n\), rotating any fixed minimum cover around the labelled cycle gives some cover \(I\) of size \(h\) with \(\sum_{i\in I}j_i\le h\).

For each \(i\in I\), require a raw update by time \(t\), and write \(s_i\) for its last such update. Keep the three incident gates, the selectors of the \(j_i\) first-literal clauses, and its own pin selector silent up to \(s_i\). Conditional on the last raw update times, each required clock needs to be silent through the largest time assigned to it. The joint silence probability is at least \(\prod_{i\in I}e^{-(4+j_i)s_i}\), because a maximum is bounded above by the sum. This accounts for overlapping clauses when \(3\) does not divide \(n\).

Under this silence condition, only the raw site's pin affects its heat bath at \(s_i\). The original pin-pair certificate uses the clocks and marks of its own private pairs and its own raw mark. At any time \(s\le t\) that certificate sets the raw bit to one with probability at least \(1-e^{-aD(1-e^{-s})}\), where
\[
       D(q)=q\left[\frac{(33/50)(1-q)}{342}-\frac{q}{341}\right].
\]
The certificates use disjoint randomness across the cover, and each is sufficient for every history of the other sites. Once set, the bit stays at one through \(t\) by the definition of \(s_i\). [Pin-pair certificate and error integral](cold-joint-scan-on-the-positive-triple-cycle.md#a-local-clock-event-that-forces-a-raw-one)

The last raw update has density \(e^{-(t-s)}\,ds\) on \((0,t]\), with the missing mass at no update. Integrating the joint lower bound therefore gives \(\Pr(X_i(t)=1\text{ for all }i\in I)\ge\prod_{i\in I}G(j_i)\), where
\[
       G(j)=e^{-t}\int_0^t e^{-(3+j)s}\big[1-e^{-aD(1-e^{-s})}\big]\,ds.
\]
The integrand in brackets is nonnegative, so Hölder's inequality makes \(G\) log-convex in \(j\), and it is decreasing. The cover average of \(j_i\) is at most one. Thus the product is at least \(G(1)^h\). The integrated error bound at the original strengths gives
\[
       G(1)\ge e^{-t}(1-e^{-4t})/4-0.0028>0.13>1/8 .
\]
The event gives a satisfying word at time \(t\). The probability of more than \(\lceil0.41 S\rceil\) updates by then is at most \(e^{-S/10000}\), with \(S>169000n\). Consequently the discrete hit probability is at least \(0.13^h-e^{-S/10000}\ge 2^{-n}\) for all sufficiently large \(n\). This shows an exponential separation on every layout from the clamped-equilibrium start's upper bound \(2\lceil0.41S\rceil1000^{-n}\) at this deadline. [Clamped shell estimate](passive-start-raw-word-chains.md#a-connected-example-at-the-original-separation-constants)

## Mean hitting time

From any microscopic state and after any history, random scan can update a fixed minimum cover once each in the next \(h\) steps, in any order. The conditional probability of selecting those sites and setting all of them to one is at least \(p_n=h!(\delta/S)^h\). Thus \(\Pr(\tau>jh)\le(1-p_n)^j\) and \(\mathbb E\tau\le h/p_n=\exp[O(n)]\). From raw zero let \(q_n=(1-\delta^3)^{\lfloor n/3\rfloor}\). At \(T=\lfloor1/(4q_n)\rfloor\) the last-update bound gives \(\Pr(\tau>T)\ge1/2\) for all sufficiently large \(n\). Hence \(\mathbb E\tau\ge T/2=\exp[\Omega(n)]\). Dividing by \(S\) gives the same exponential order in sweeps. [Exact finite checks](../experiments/last_update_exact_witness.py)
