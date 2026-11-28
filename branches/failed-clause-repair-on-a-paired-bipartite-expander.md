# Uniform failed-clause repair misses the native threshold on a paired bipartite expander

There are connected satisfiable proper ternary frontends of maximum occurrence eight on which the probability of passing by any polynomial number of uniform failed-clause repairs from the exact augmented-ring passive center law is \(\exp[-\Omega(n)]\). Here \(n\) is the number of graph sites, the printed frontend has \(m=8n\) clauses, and the proof rules out even old loss \(f<m/32\). Thus it covers every registered \(gs=m\min(\gamma,1/32)\) at its original legal fixed strengths. The walk uses the printed old clauses and verifies at time zero and after every flip. Its choice of a failed row and then one of that row's literal variables are both uniform. [Free-copy verifier](checking-the-free-copy-of-the-augmented-endpoint-ring.md) · [Exact original-passive initialization](passive-and-no-sampling-on-the-augmented-port-window.md)

The input to the existing ring constructor is already proper and of degree eight. The family can also be included in a complete SAT gap reduction preserving its original NO gap, as specified below. Running an additional occurrence-splitting transformation on these finished rows produces a different walk.

## The printed clauses

Take a simple four-regular bipartite graph with \(n=2k\) sites of equal shores \(P,Q\). Each set \(U\) of size \(u\) has at least \((2/5)\min(u,n-u)\) undirected boundary edges. Such graphs exist for all sufficiently large \(k\), as proved below. Orient an Euler tour to give each site two incoming and two outgoing arcs. Give each site two core bits \(x_i,y_i\). For every arc \(i\to j\) print
\[
                  (\neg x_i\lor x_j\lor y_j),\qquad
                  (\neg y_i\lor x_j\lor y_j).
\]
A site is active when at least one of its cores is one. A crossing from an active site to an empty site fails exactly as many rows as there are one cores at its tail. All other arcs pass.

Every \(i\in P\) also has its own guard pair \(h_i,l_i\) and dummy \(d_i\). Print \((\neg x_i\lor h_i\lor l_i)\) and \((\neg y_i\lor h_i\lor l_i)\). For each guard word \(r\in\{01,10,11\}\), take the two guard literals jointly false at \(r\) and append in turn \(d_i,-d_i\). When the guards are zero these eight pin rows cost the number of one cores. At a nonzero guard word exactly one pin row fails irrespective of the cores and dummy. An active pinned site always costs at least one pin failure.

There are \(4n\) arc rows and \(4n\) pin rows. A core occurs twice as a head and four times as a target, with one further occurrence on \(P\). Each guard occurs eight times and the dummy six. All rows have three distinct variables, the incidence graph is connected, and the all-zero word is perfect. Name all core sites on \(P\) first, then all core sites on \(Q\), then the guards and dummies. Place the two cores of each site consecutively.

## Every passing word lies below a gap in a site statistic

Let \(a,b\) be the active counts in \(P,Q\), \(u=a+b\), and \(F\) the number of failed arc rows. An Eulerian cut has as many outgoing as incoming arcs. At most \(2a\) arcs out of active sites in \(Q\) can enter active \(P\), and the same bound with the sides exchanged applies on \(P\). Hence
\[
      F\ge \tfrac15\min(u,n-u),\qquad F\ge2|a-b|,\qquad f\ge a+F.       \tag{1}
\]
Give each empty site charge zero. Give an active \(Q\)-site charge \(7/6\). A \(P\)-site with two one cores has charge 1. With one one core it has charge \(1+w(r)\) at its guard word, with
\[
                  w(00)=0,\quad w(01)=w(10)=3/8,\quad w(11)=1/2.
\]
Write \(V\) for total charge. Thus \(u\le V\le(3/2)a+(7/6)b\). Since \(a\ge u/2-F/4\), a word with \(f<n/4=m/32\) has \(f\ge u/2+3F/4\) and \(u<n/2\). By (1) it has \(u<5n/13\), \(a<n/4-u/5\), and
\[
            V\le 7u/6+a/3 < 11u/10+n/12 < 79n/156.                    \tag{2}
\]

## Drift of the literal walk

Sum the three changes of \(V\) over the literal choices at each failed row before normalizing. A failed \(P\to Q\) row can lose at most \(3/2\) by a head flip. Each of the two target flips adds \(7/6\), so its sum is at least \(5/6\). A failed \(Q\to P\) row loses at most \(7/6\) at its head and gains at least one for either target choice, also giving \(5/6\).

At a singly occupied pinned site with guards \(00\), the sum is \(-1+2(3/8)=-1/4\). At \(01\) or \(10\) the guard moves contribute \(-3/8+1/8\), with a neutral dummy flip. At \(11\) they contribute \(-1/8-1/8\). The sum vanishes at an empty site. It also vanishes at a doubly occupied site. At \(00\), flipping a core leaves one core with charge 1, and flipping a guard keeps the double. At nonzero guards the only failed row uses the guards and dummy. Thus the total over all failed rows is at least \((5/6)F-a/4\). Every single flip changes \(V\) by at most \(3/2\).

In the interval \(79n/156\le V\le17n/32\), we have \(u\le17n/32\), whence \(F\ge3u/17\). Since \(a\le u/2+F/4\), the unnormalized sum is at least
\[
               (37/48)F-u/8\ \ge\ 3u/272.
\]
Here \(V>n/2\) implies \(u>n/3\). Divide by the actual \(3f\le24n\) choices to get \(\mathbb E[\Delta V\mid X]\ge1/6528\) everywhere in the interval. For \(\theta=1/16384\), Taylor's inequality and \((9/8)\theta e^{3\theta/2}<1/6528\) make \(e^{-\theta V}\) a supermartingale until the walk leaves it. At every entrance from above, the charge is at least \(17n/32-3/2\). Optional stopping at a lower exit, an upper exit, or a finite deadline bounds the probability of reaching the lower boundary on that entrance by
\[
                    \exp[-\theta(31n/1248-3/2)].                        \tag{3}
\]
The interval has width \(31n/1248\), larger than one jump for all sufficiently large \(n\).

## The actual passive start

In the planted coordinates the deterministic zero gauge used by the compiler first maximizes conditional expected loss over the cores in \(P\). At the first core of such a pair, setting it to zero contributes 1 from its four incoming rows with two other random bits. Setting it to one contributes \(1/2\) from its two outgoing rows and \(1/4\) from its pin row. Other incident rows are precisely those counted. At the second core its zero contribution rises to 2 because its mate is already zero. Core decisions at other \(P\)-sites do not affect these comparisons. After every \(P\)-core is zero, each \(Q\)-core strictly favors one, which fails both its outgoing rows. Thus the word represented by physical zero has all \(P\)-sites empty and all \(Q\)-sites doubly occupied, and \(V=7n/12\), independent of the final choices of guard values.

Let \(D\) be the second-center Hamming departure from this gauged zero. The passive comparison at a fixed first array keeps half the pin penalties on these departures, with the single-ring interface factor below 2. Summing the other defects gives, uniformly in the first array and then upon averaging,
\[
       {\Pr}_{\mathrm{passive}}(D\ge h)
          \le 2^{1+N/32-\kappa h/2}.
\]
Here \(N\le28m=224n\) at all large sizes and \(\kappa\ge21504\). At \(h=n/32\) this is at most \(2^{1-329n}\). A smaller departure leaves \(V\ge 7n/12-3n/64>17n/32\). [Passive center penalty and interface bound](passive-completion-after-supplying-the-entire-port-mask.md)

For any cap \(T\) a union bound over at most \(T+1\) entrances, together with (2) and (3), gives
\[
 \Pr\{\exists t\le T:\ f(X_t)<m/32\}
       \le 2^{1-329n}+(T+1)\exp[-(31n/1248-3/2)/16384].                \tag{4}
\]
Polynomially many fresh passive starts retain the exponential bound. The estimate applies to any stopping or selection rule using these verified words. On a true YES physical draw the second centers pass \(gs\) with probability at least \(1-8\,2^{-3N/64}\). Consequently any full proposal completing a center word selected from polynomially many such trajectories has relative second moment \(\exp[\Omega(n)]\), by Cauchy–Schwarz on the pass event. A solver allowed to change the chosen word by another rule is outside this comparison.

## Existence and construction of the base graphs

In the four-regular bipartite configuration model on two shores of \(k\) vertices, pair all left stubs with right stubs by a uniform permutation. For a candidate small side of a cut, let the two selected fractions be \(p,q\), let \(s=(p+q)/2\le1/2\), and let \(b'\) be the fraction of all \(4k\) edges crossing the cut. Set \(\delta=(p-q)/2\). The four frequencies for the two endpoint membership bits are
\[
    z=(s-b'/2,\ b'/2+\delta,\ b'/2-\delta,\ 1-s-b'/2).
\]
The exact matching probability is the hypergeometric probability with its given row and column sums. Multiplication by \({k\choose pk}{k\choose qk}\) bounds the expected count of cuts of that type by a polynomial in \(k\) times
\(\exp\{k[4H(z)-3H(p)-3H(q)]\}\), with natural entropy and binary \(H\) on scalar arguments.

A bad cut has \(b'\le s/5\). For fixed \(s,b'\), the exponent is largest at \(\delta=0\). Indeed, writing \(S(t,\delta)=1/(t+\delta)+1/(t-\delta)\), its second derivative in \(\delta\) is \(-4S(b'/2,\delta)+3S(s,\delta)+3S(1-s,\delta)\). The last two terms total at most \(6S(s,\delta)\), while \(S(b'/2,\delta)\ge10 S(s,\delta)\) on the feasible interior. Boundary cases follow by continuity. At zero imbalance the entropy increases with \(b'\) up to \(2s(1-s)\), as can be seen from the sign of \(z_{11}z_{00}-z_{10}z_{01}\). Evaluate at \(b'=s/5\). Half the exponent per \(k\) is
\[
     R(s)=-H(s)+2sH(r)+2(1-s)H(rs/(1-s)),\qquad r=1/10 .
\]
Set \(t=(1-s)/s\ge1\). The derivative of \(R(s)/s\) with respect to \(t\) is \(-\log[(1+1/t)(1-r/t)^2]<0\), since \((1+h)(1-h/10)^2>1\) for \(0<h\le1\). Consequently \(R(s)/s\le-2\log 2+4H(1/10)<-0.08\). This beats the polynomial type and Stirling factors for cut sizes at least \(C\log k\) with sufficiently large constant \(C\).

For a smaller set of \(w\) vertices a bad cut needs at least \(9w/5\) internal edges. Choose the vertices, then their participating left stubs. The chance that \(j\) specified left stubs hit selected right stubs is at most \((w/k)^j\), by sampling without replacement. A union bound is at most \({2k\choose w}2^{4w}(w/k)^{9w/5}\le[C'(w/k)^{4/5}]^w\), summable to \(o(1)\) through \(C\log k\). Hence the required expansion holds with probability tending to one. Simplicity in the fixed-degree bipartite configuration model has limiting probability \(e^{-9/2}>0\). Conditioning on simplicity preserves the expansion conclusion and supplies the distinct rows above. Positive expansion implies connectedness. [Lu and Székely, regular bipartite configuration model, Theorem 8](https://people.math.sc.edu/lu/papers/matchings.pdf)

The clause printer takes the directed graph as input in linear time. If a complete reduction from arbitrary SAT inputs is required, recognize the canonically ordered templates just printed and use their own proper rows when matched. This recognition checks the arc list, degrees and literal signs in polynomial time. All such templates are satisfiable independently of their expansion. On all other inputs apply the ordinary complete proper gap reduction, and apply the same zero gauge and packet-ordered augmented-ring compiler in both cases. All NO inputs retain the original gap and every YES still has a perfect extension. The expansion proof selects the hard subfamily without requiring the compiler to test expansion. The result rules out a guarantee over all legal proper frontends and on this specified complete reduction. A guarantee restricted to outputs of the particular preprocessor that always splits every input occurrence has a narrower domain.

## Recovering a perfect word directly from the printed signs

Identify the arc rows as the rows containing no degree-eight site. The sites appearing in them are precisely the cores. At a \(P\)-core the planted value satisfies its less frequent sign, with three occurrences against four, and at a \(Q\)-core the counts are two against four. This remains true under every site gauge. Set all cores by this rule. Each guard appears beside a degree-seven core in one of its two pin rows. Make its literal in such a row false. This sets both guards to their planted values, and the dummy may be arbitrary. The resulting word satisfies every printed row. The decoder is linear in the input length and needs neither the graph, a site labeling nor a specified gauge. The checker verifies its returned old loss on 45 independently signed and permuted inputs. It also builds the ordinary augmented-ring geometry from the 64-row control.

The literal checker exhausts both directions of each type of failed arc, every guard word, and all 6,561 possible core multiplicity patterns on \(K_{4,4}\). It exercises the deterministic gauge and native walk on 8, 32 and 128 sites. At 128 sites the seeded trajectory finishes 5,000 flips at loss 70 against threshold 32. Equation (4) supplies the asymptotic claim. The unary/binary clone-and-pad examples admit polynomial exact repair on this same walk. [Constructor and exact controls](../experiments/failed_clause_walk_on_paired_expander_sites.py) · [Positive controls](when-uniform-failed-clause-repair-passes.md)

    python3 -B experiments/failed_clause_walk_on_paired_expander_sites.py
