# The transition into first polarization on the genuine folded SAT lift

November 29, 2026. Start the original affine heat bath from independent fair exterior bits on a single signed layout of the complete folded SAT regularizer. Let \(\tau\) be its first visit, including time zero, to \(S>0.0004,\ R>S/4\), the region required by the native verifier. On typical successful layouts, for \(1\le T\le\exp(10^{-8}N)\), a first entrance by time \(T\) obeys the following inequalities except with exponentially small probability. Write \(x=X_{\tau-1}, y=X_\tau\) when \(\tau\ge1\).
\[
 \tau\ge1,\quad S_x\le0.0004,\quad A_y>0.40 S_y,\quad
 A_y+Q_{x+y}>0.065,\quad R_y+R_{x+y}>0.065.                 \tag{1}
\]
Here \(A_y\) is the signed advantage of the **actual designated type comparisons** evaluated at the empirical biases of \(y\), and \(Q_{x+y}\) is the unsigned quartet correlation of its changes from the preceding word. Thus an entrance with \(Q_{x+y}\le0.005\) gives signed advantage exceeding \(0.060\). These bounds include a single jump directly into a strongly polarized region. On certified NO inputs entrance itself has exponentially small probability. On typical genuine YES layouts (1) holds with exponentially high probability even **conditional on entrance**, and conditional on a first entrance whose word passes the strict verifier. The one-step probability of the latter event is at least \(0.05\exp(-4.31\cdot10^{-15}N)\). This gives an exponential floor. The polynomial-time joint entrance and passage probability on general YES inputs remains open. [Original compiler](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md) · [Native polarization condition](clone-polarization-at-native-passage-on-the-genuine-folded-sat-lift.md)

## Profiles and the fair initial distribution

There are \(P=mL\) pivots, \(D=3571320\) occurrences at each exterior clone, \(N=60P/D\) clones and \(d=P/N=59522\). Set \(a=1-(98303/98305)^2,\ \beta=-\log(1-a),\ q=a/(2-a)\). For a word \(w\), write \(b_v(w)\) for the mean of \((-1)^{w_i}\) among the \(n_v\) clones of type \(v\), \(\lambda_v=n_v/N,\ S_w=\sum\lambda_v b_v^2,\ R_w=\sum\lambda_v b_v^4\). A measured quartet \(e\) has four distinct base types and target sign \(s_e\). With multiplicity and cyclic address as printed, define
\[
 A_w=P^{-1}\sum_e s_e\prod_{v\in e}b_v(w),\qquad
 Q_w=P^{-1}\sum_e \prod_{v\in e}b_v(w).
\]
Each measured endpoint has type weight at most \(f=1+225/L\) times \(\lambda_v\). The arithmetic-geometric mean bound gives \(|A_w|,|Q_w|\le f R_w\). The real received word has an integer count \(W(w)\) of missed comparisons. The polynomial \(A_w\) is its type-based prediction before the signed socket labels are revealed.

Use \(\epsilon_0=8\cdot10^{-7}\). Each of the \(P\) proper marks is fair under \(X_0\). Its measured site degrees satisfy \(\sum_i d_i^2\le D\sum_i d_i=4DP\). Bounded differences give
\[
 \Pr\{W(X_0)>(1/2+\epsilon_0)P\}\le
 \exp(-\epsilon_0^2 N/120)=\exp[-(5.33333\ldots)10^{-15}N].
\]
Charge this event once for the whole trajectory. The remaining initial subprobability is dominated pointwise by \(2^{-N}\exp\{\beta[(1/2+\epsilon_0)P-W(x)]\}\). The same bound holds at each subsequent time because the transition preserves the unnormalized weight \(e^{-\beta W}\).

In one signed socket pool and at any fixed word, use independent raw bits of the empirical type proportion, conditioning on the true counts. For two fixed words use their empirical **joint** four-state proportion. These counts are multinomial modes. The product of their inverse conditioning probabilities is \(\exp[O(m\log(1+P))]=\exp[o(N)]\) at the published growing replication. The number of possible one- and two-word type profiles has the same bound. Before conditioning the distinct pivot slots are independent, and the signs and addresses are the exact deterministic ones.

For a signed profile let \(I(b)=\tfrac12[(1+b)\log(1+b)+(1-b)\log(1-b)]\). Its uniform probability is at most \(\exp[-N\sum_v\lambda_v I(b_v)]\). Multiplying the pivot factors \(1-a\Pr(\mathrm{wrong})\), then using the arithmetic-geometric mean inequality across them, bounds the stationary comparison for that profile. Its logarithm per clone is at most
\[
 -\sum_v\lambda_v I(b_v)+
 d\{\beta(1/2+\epsilon_0)+\log(1-a/2)+\log(1+q A_w)\}+o(1).
\]
On \(S\ge0.0004,\ R\ge S/4,\ A_w\le 0.4 S\), use \(I(b)\ge b^2/2+b^4/12\) and \(\log(1+q A_w)\le0.4q S\). The result is below \(-3.20\cdot10^{-7}+o(1)\). On the certified NO base, every coherent assignment gives a signed sixty-bit law within \(2^{-48}\) of uniform. Average over independent base bits with means \(b_v\). The four distinct type names make each signed product exactly its expectation. Averaging the 225 addresses and allowing their incomplete cyclic periods gives \(|A_w|\le2\cdot2^{-48}+O(225/L)\) for every profile. The bound for all \(S\ge0.0004\) is then below \(-0.00018+o(1)\).

The earlier native-polarization proof bounds a visit to \(S\ge0.0004,\ R\le S/4\) at a log rate below \(-0.000028+o(1)\) before typical-layout conversion. Increasing its initial allowance from \(10^{-7}\) to \(\epsilon_0\) adds only \(7\cdot10^{-7}d\beta<0.00000170\). Its separate bound on a native pass at \(S\le0.0004\) has still larger slack. These facts ensure the predecessor at first entrance satisfies the bound in (1). The initial probability of \(S>0.0004\) itself is at most \(\exp[-0.0002N+o(N)]\).

## Two successive words on a fixed signed layout

Write \(C_x\) for the set of marks correct at \(x\), and \(K(x,y)\) for the original transition. Draw an independent opportunity at every pivot with probability \(a\), retain every offered row correct at \(x\), and draw a uniform solution of the retained equations. For any fixed \(x,y\) there is an exact identity
\[
 e^{-\beta W(x)}K(x,y)
 =2^{-N}\,\mathbb E_F\!\left[2^{r(F)}
             {\bf1}_{F\subseteq C_x\cap C_y}\right],
 \qquad F\sim{\rm Bern}(a)^P.                                \tag{2}
\]
In fact a common retained set \(F\) has conditional probability \(a^{|F|}(1-a)^{|C_x|-|F|}\) and affine mass \(2^{r(F)-N}\) at \(y\). The stationary factor supplies the missing closed-row powers. Rank \(r(F)\) is the rank of the actual binary incidence rows. If two previous fills are given, the number of new rows retained at the next sweep which were wrong on the older fill is binomial with its exact current-correct/previous-wrong count and probability \(a\). Reopening any previously exposed address uses the original four names.

For \(1\le z\le2\) use \(2^{r(F)}\le(2/z)^N z^{|F|}\), by \(r(F)\le N,|F|\). At the four signed sockets of a pivot, the common-correct indicator is the product of the two correct indicators. Its independent-layout expectation averaged over all pivots is
\[
 B=(1+A_x+A_y+Q_{x+y})/4.
\]
The target squares to one in the last term. The independent joint profile of two fair words has entropy cost \(J=\sum_v\lambda_v D(P_v(x,y)\Vert U_4)\), with \(P_v\) their empirical law. Apply initial domination to the old word, then (2), condition the actual socket quotas, and use Jensen across pivots. Summing all pairs of the indicated type profile costs at most the exponential with log per clone
\[
 -J+\log(2/z)+d\{\beta(1/2+\epsilon_0)+\log(1-a+zaB)\}+o(1).                 \tag{3}
\]
For \(B>0\) the minimizing \(z\) is \((1-a)/[(d-1)aB]\) clipped to \([1,2]\), and \(z=2\) suffices at \(B=0\). This calculation sums the true transition from the preceding draw, with the retained constraints and their affine multiplicity.

Changing coordinates from \((x,y)\) to \((y,x+y)\) preserves uniformity and joint entropy. Subadditivity gives \(J\ge\sum_v\lambda_v[I(b_v(y))+I(b_v(x+y))]\). In fact \(I(b)\ge0.68b^4\) on the entire interval. For \(t=b^2>0\) the first 24 terms of \(I(\sqrt t)/t^2\) are \(\sum_{k=1}^{24}t^{k-2}/[2k(2k-1)]\). This is convex. Its tangent at \(t=0.978\) has both endpoint values above \(0.68\); the omitted terms are positive.

Take \(f\le1.000001,\ z=31/20\). When \(S_x\le s=0.0004\), (3) is bounded by
\[
 -0.68u+\log(2/z)+
 d\{\beta(1/2+\epsilon_0)+\log[1-a+za(1+1.000001(s+u))/4]\}+o(1)
\]
with \(u=R_y+R_{x+y}\). It also holds with \(u=(A_y+Q_{x+y})/1.000001\), since \(0.68u\le J\) and the same upper bound on the common-correct probability applies. The derivative is positive up to \(u=0.065\); at that endpoint the expression is below \(-0.0003854+o(1)\). This excludes either small sum in (1) and allows arbitrary joint distributions of the two bits in each cloud.

Uniform exponential bounds above are on the layout expectation of the restricted trajectory measure. The prescribed separated switch lists number \(\exp[o(N)]\), and each fixed list preserves the signed-pool measure. Sum over lists before selecting the actual good repair. Markov's inequality gives bounds on typical fixed successful layouts. The worst one-step rate \(3.20\cdot10^{-7}\) permits per-time probability below \(\exp[-10^{-7}N]\) after this conversion. The dominated stationary and pair sums on each such layout bound **every** time, so the union through \(T\) costs only \(T\). The fair-initial tail was charged separately.

## Conditioning on an actual passing entrance

On a typical genuine YES layout the honest coherent word misses \(k\le(1+225/L)2^{-49}P\) received marks. Closing the opportunities on those \(k\) rows in the first sweep has probability \((1-a)^k\) independent of the start. The signed deletion and rank theorem gives native passage with conditional probability at least \(0.06\) on the remaining honest system, with all \(k\) removed marks charged back. This result uses the optimized better orientation and true private completion at the strict cutoff \(45P/16\). [One-sweep comparison on the actual layout](which-initially-correct-marks-are-forced-on-the-actual-signed-sat-lift.md#native-completion-and-the-wrong-mark-test)

Here \(\beta k/N\le4.31\cdot10^{-15}\) for large \(L\). Subtract the initial-already-polarized probability and the probability of passing outside the region on the first sweep. The latter includes the once-charged fair-initial tail of rate \(5.33333\ldots\cdot10^{-15}\). These subtractions leave at least \(0.05\exp[-4.31\cdot10^{-15}N]\) on \(\tau=1\) with a native pass. Dividing the preceding exceptional probabilities by this lower bound proves the conditional statements, uniformly in \(1\le T\le\exp(10^{-8}N)\). The argument uses a lower bound on a particular successful first sweep and an upper bound on all exceptional histories.

## Same-layout folded prototype

The finite control uses two genuine folded pair arrangements and their two whole-frame complements, with sixteen clones per type, 960 exterior bits and 57,141,120 original-degree pivots. At each sweep the geometric opportunity stream and fair affine solve use the same socket matching. Both orientations are scored jointly over every pivot at the stopping word. These selected finite tapes test the implementation and distinguish the two verdicts on entrance; they use four prototype frames from the full upstream support. On each tape three named stars in both orientations also received explicit private completions on both numbered printers.

| Seed | First sweep | Opportunities | Retained | Retained now, wrong one fill earlier | Reused opportunities | Native loss | Complement loss |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2620 | 1 | 2287 | 1129 | 0 | 0 | 160712461 | 160706798 |
| 2680 | 3 | 2389 | 1203 | 18 | 0 | 159711832 | 159707363 |
| 2685 | 13 | 2405 | 1225 | 24 | 1 | 161298914 | 161293888 |
| 2703 | 16 | 2247 | 1101 | 39 | 1 | 161990889 | 161996333 |
| 2705 | 3 | 2360 | 1232 | 16 | 0 | 164471983 | 164464428 |

The strict finite cutoff is 160709400. The first tape passes only in the complemented orientation. The checker also compares (2) and the rank bounds at three rational values of \(z\) on all 4,096 ordered word pairs of a signed system with conflicting repeated rows. [Exact transition and entrance checks](../experiments/check_two_word_flux_at_folded_sat_polarization.py) · [Received matching, stop and true verifier](../experiments/first_polarized_fill_on_received_folded_socket_marks.py)
