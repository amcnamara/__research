# Recent selector writes before a cold cycle passes

On the connected positive consecutive-triple cycle, start every microscopic site at zero and use the original fixed strengths for \(\gamma=1/3500\). Let \(3\mid n\), choose the first position outside \(3\mathbb Z\) in each ordered triple as its first literal, and allow every legal selector placement and physical ring order. Write \(f_t\) for the number of false native clauses. Under the actual single-site scan the probability of ever reaching \(f_t<n/7000\) through \(\log24\) sweeps is \(\exp[-\Theta(n)]\). This includes the discrete deadline \(\lfloor S\log24\rfloor\) for \(S\) microscopic sites. [Physical compiler](interior-selector-marginal.md) · [Earlier deadline at this tolerance](native-loss-from-early-selector-votes.md)

There is a necessary condition on every later pass through any polynomial horizon. For an interval \(I\), let \(P(I)\) and \(C(I)\) count **distinct** raw-pin and clause selectors, respectively, that wrote one at their own clock in \(I\). Retaining a one counts as a write. Put \(D(I)=3P(I)+5C(I)\) and \(\tau=\log16\). Except on an event of probability \(e^{-\Omega(n)}\), a pass requires

\[
\begin{array}{ll}
 D([\tau,t])>n/140000 & (t\ge\log24),\\
 D([t-3\log(5/2),t])>n/8000 & (t\ge\log250),\\
 D([t-3\log32,t])>3n/5 & (t\ge\tau+3\log32).
\end{array}
\]

The last bound requires more than \(3n/25\) different selector sites. On the discrete scan every passing index after \(14S\) needs that many distinct writers in its preceding \(\lceil11S\rceil\) updates, with the same confidence through polynomial horizons. The three bounds and the upper bound through \(\log24\) even allow a controller to choose every selector label at its ring using the entire past. All raw, gate and ternary updates use the physical conditionals. The earlier occupation bound follows integrated *current* activity and allows an active selector to contribute by silence. [Occupation bound](selector-occupation-in-the-joint-scan.md)

## The sixteen local clocks

A target clause meets three raw bits, their three pin selectors, and five consecutive clauses with one gate and one selector each. Its sixteen local Boolean clocks are independent and have rate one. The four outer raw values at offsets \(-2,-1,3,4\) may take any joint word at a local update. A single exterior choice must apply to every row of that update. At a raw or gate clock compare the printed rows at its values zero and one. Let \(p\) count newly false rows and \(m\) newly true rows on changing zero to one. Moving a violation between two guards contributes to both counts.

For \(q=1-e^{-t}\) use the private-row reference mean \(h(q)=(2q/3)(1-6q/5)\) and its exact upper and lower offsets \(b_+(q),b_-(q)\). The independent endpoint field marks bound the actual exponent of each row on every Boolean history. With \(\eta=1/2000\) the log odds of one in base \(342/341\), divided by the repetition count \(a\), lie between
\[
 (p-m)h-pb_- -mb_+ -(p+m)\eta,\qquad
 (p-m)h+pb_+ +mb_- +(p+m)\eta
\]
except on the union of the relevant row-envelope exceptions. Each row costs at most \(2e^{-a\eta^2/2}\) at an independent Boolean clock. This uses the unconditional envelopes on the original colored ring. They include both endpoints' last residual marks. [Exact quadratic offsets and their derivation](selector-votes-through-the-cold-pin-reversal.md)

Take the minimum of the lower quadratic and the maximum of the upper one over a time slab in \(q\). A strictly positive lower bound exceeding \(\eta\) permits a comparison write of one with certainty, paying for the adverse extreme heat-bath mark of length at most \((341/342)^{a\eta}\). A nonnegative lower bound permits a lower write-one probability of \(1/2\). Use the reflected rules at the upper endpoint. If \(p=m=0\), the physical write is exactly fair. Take the union interval over the sixteen exterior words. All resulting rate endpoints are in \(\{0,1/2,1\}\).

Call a raw or gate ring bad if any of its potentially read envelopes fails, or its mark is in either adverse extreme interval. There are at most sixteen work rows per clock. The original compiler bound \(a>169000/\gamma\) gives \(a\eta^2/2>73\) and \(a\eta/342>800\). Thus the probability charged per ring is less than \(10^{-18}\). This is a bound at an independent clock time using local exogenous data, without conditioning the envelopes on the past. Within any of the fixed windows below the number of bad rings exceeds \(10^{-9}n\) with exponentially small probability. Indeed each source site's count is bounded by a fixed-mean Poisson count, and has expectation at most the window length times \(10^{-18}\) per clock. Counts at source distance greater than a fixed constant read disjoint work endpoints, Boolean clocks and marks, including when different rows are consecutive on the physical ring. Color their bounded-degree dependency graph. In each color the independent counts have log moment generating functions bounded by \(z\mathbb EX+O(z^2)\) near zero, uniformly by their Poisson second exponential moments. Exponential Markov bounds and a union bound give the assertion also over polynomially many fixed windows. [Microscopic coupling](native-loss-after-the-private-pin-reversal.md)

## Summing lower probabilities across overlapping clauses

For a local function \(v\) on the sixteen bits and a local clock \(i\), minimize
\((1-u)v(x^{i0})+uv(x^{i1})\) over its interval for \(u\). Let \(Bv\) be the average of these sixteen minima. At a selector ring the interval is \([0,1]\) in the unrestricted calculation. In the second calculation it is the singleton \(\{0\}\) after \(\tau\). For a slab duration \(s\), propagate its terminal values backwards by
\[
 H_s v=e^{-16s}\sum_{j\ge0}\frac{(16s)^j}{j!}B^jv .
\]
This lower bound allows the minimizing choices to depend on the remaining number of rings. It also gives a simultaneous concentration proof for globally coordinated choices. Concavity of \(B\) gives \(\partial_s H_sv\le16(BH_sv-H_sv)\). The exact slab functions, composed backwards from the terminal indicator of three zeros, therefore have nonnegative drift under every allowed update when combined with the rate-one jump clocks. They take values in \([0,1]\) and agree at each slab boundary.

In the second calculation, at the first post-\(\tau\) one-write by any of the eight associated selectors, replace that root's value permanently by one until the chosen terminal time. At this ring the replacement dominates the value at a comparison write of zero, even if the choice of label uses the selector's mark. A pin selector can cause this replacement at three roots, and a clause selector at five. At the terminal time the sum of the values is at most \(f_t+D([\tau,t])\). In the unrestricted calculation the terminal sum is \(f_t\).

For precision about the use of the envelopes, construct prospective raw and gate writes at their real rings by clipping the actual conditional probability to the allowed band for the *actual* four exterior values and changed rows. Use the same uniform raw or gate mark. For every uncharged root containing this clock its comparison interval includes that band. These prospective writes agree with the real writes outside the counted bad rings. The physical trajectory always continues from its real values. For the sum of the root functions, compensate the increments towards the prospective values against their predictable intensities. The derivative inequality makes the remaining drift nonnegative. The difference between the real and prospective increments costs at most five per bad ring. At most five roots use any given clock, and the total relevant clock intensity is at most \(4n\). The compensated jump martingale therefore has jumps of absolute size at most five and conditional second moment rate at most \(100n\). On any fixed horizon its downward deviation by \(\epsilon n\) costs \(e^{-\Omega_\epsilon(n)}\), by the exponential martingale inequality, or by expanding \(e^{-zy}-1+zy\le z^2y^2e^{5z}/2\). This proof uses the correct predictable intensity even when the color environment and selector decisions depend on the whole observed history.

There are exactly \(n/3\) roots of each residue. At any chosen endpoint the appropriate terminal sum is consequently at least the sum of the three initial-state bounds, each weighted by \(n/3\), minus the concentration slack. To cover the entire interval from \(\log d\) to \(\log e\), retain just the clauses already false at \(\log d\) whose three raw clocks stay silent. Given the past, the mean retained fraction of these clauses is \((d/e)^3\), with exponential concentration to any fixed additive fraction of \(n\) by bounded dependence. The retained failures persist throughout the interval and the distinct-writer count from \(\tau\) increases. Together the clock, martingale and survival errors can be taken below \(10^{-6}n\).

## Certified finite values

The computation uses integer values scaled by \(2^{30}\). It floors each Bellman average after dividing by 32. For adjacent grid points \(z_0>z_1\) in \(e^{-t}\), it uses the exact no-ring weight \((z_1/z_0)^{16}\), a rational lower bound for \(16\log(z_0/z_1)\), and floors every Poisson coefficient. It discards terms after 64 rings and rounds the final nonnegative weighted sum down. Monotonicity and positivity make every reported value a lower bound. All products and sums fit in signed 64-bit arithmetic since the coefficient sum is at most the scale. The table gives the floor in millionths of the three-residue average after multiplying by \((d/e)^3\), before the \(10^{-6}\) slack.

| Selector rule in the calculation | \(d\) | \(e\) | Persistent lower bound in millionths |
|---|---:|---:|---:|
| Unrestricted | 19 | 22 | 177 |
| Unrestricted | 22 | 24 | 145 |
| Write zero after \(\log16\), or charge the affected roots | 24 | 26 | 169 |
| Same | 26 | 29 | 156 |
| Same | 29 | 33 | 168 |
| Same | 33 | 40 | 195 |
| Same | 40 | 55 | 274 |
| Same | 55 | 90 | 595 |
| Same | 90 | 250 | 644 |

Through \(\log19\) silent triples alone have mean at least \(19^{-3}>1/7000+10^{-6}\). The first two rows cover every subsequent time through \(\log24\). The other seven give \(f_t+D([\tau,t])\ge3n/20000\) throughout \([\log24,\log250]\). Each of the three residues is evaluated over all \(2^{16}\) local words. The checker constructs 12,582,912 directed flip counts, compares 6,576 complete row masks to the independent literal printer and checks four successive-slab controls against exact fair-refresh character expectations. [Rational checker](../experiments/check_cold_cycle_clock_game.py) · [Integer Bellman evaluation](../experiments/cold_cycle_clock_game.cpp)

    python3 -B experiments/check_cold_cycle_clock_game.py

## A rolling test for actual one-writes

For \(s\ge\tau\), the exact quadratic upper envelope satisfies \(h+b_++\eta<-3/50\). At a good gate ring with its selector zero, writing zero repairs the guard and can only repair its tail. At a good raw ring with its incident gates and selectors zero, only its passive pin changes, forcing zero. Both conclusions hold regardless of the exterior raws and all earlier colors.

For \(t\ge\tau+3u\), give each of the eight local selectors at least one ring in the first of the three consecutive intervals of length \(u\) ending at \(t\). Give each of the five gates at least one in the second and each of the three raws at least one in the third. The independent clock event has probability \((1-e^{-u})^{16}\). If its selector sites never write one during this window, all eight are zero after the first interval. All five gates become zero during the second and stay there on good rings. All three raws become zero during the third and stay zero. Charge at most five roots for each bad ring. The clock indicators have bounded dependence even under a global selector controller, since they read only the independent clocks. Thus
\[
 f_t + D([t-3u,t]) \ \ge\ n\big[(1-e^{-u})^{16}-10^{-6}\big]
\]
simultaneously for all qualifying times through any polynomial horizon, for either \(u=\log(5/2)\) or \(u=\log32\). For the uniform-time assertion take a sufficiently fine fixed grid. Within a grid interval, each raw ring changes \(f\) by at most three, and removing a selector ring at the left window endpoint can lower \(D\) by at most five. The number of relevant rings across each such short interval is bounded by a Poisson variable of mean at most \(3n\) times its length. This leaves room inside the stated slack with exponentially high confidence, including at the first qualifying time.

For \(u=\log(5/2)\) the window starts no earlier than \(\tau\) at \(t\ge\log250\). The probability is \((3/5)^{16}\), which supplies both the second distinct-writer bound and the continuation of the first one. For \(u=\log32\), \((31/32)^{16}-10^{-6}-1/7000>3/5\). At discrete indices after \(14S\), the physical elapsed time since zero exceeds \(\tau+3\log32\), and the previous \(\lceil11S\rceil\) clock gaps cover more than \(3\log32\) time, except with exponentially small probability simultaneously over polynomially many indices. These are ordinary Poisson waiting times. For the actual homogeneous chain the independent count by \(\log24\) reaches its floored mean with probability at least one half, transferring the continuous upper bound on hitting. The early exact satisfying-word event supplies the matching exponential lower bound. [Early witness and discrete scan](exact-witness-times-in-the-joint-scan.md)

## Two continuations of the same cold prefix

Run the entire actual scan through \(\tau\). One continuation writes zero at every subsequent selector ring. Its chance of a pass by any polynomial deadline beyond \(\log24\) is \(\exp[-\Theta(n)]\). Another continuation writes one at every subsequent selector ring. By \(\tau+\log(4/\delta)\), at most \(\delta N\) selectors are still zero except with probability \(e^{-\Omega(n)}\), by the independent first rings. They stay within this bound. Choose the fixed \(\delta=\gamma/9000000\) from the active-window repair estimate and begin the repair at an integer time also exceeding \(\log1000\). The estimate gives a pass within a further \(\lceil2700\log(8/\gamma)\rceil\) time with probability \(1-e^{-\Omega(n)}\). Its proof uses the inactive population, the unchanged raw and gate clocks, and the private-row envelopes, so it applies to this continuation. Both continuations preserve all other microscopic updates. [Active-window repair](native-loss-after-the-private-pin-reversal.md)

The equilibrium physical target passes with probability at least \(1-0.55^N\). Choosing any visited raw word through \(\log24\) from \(R\) actual runs, followed by arbitrary microscopic completion, has reverse importance second moment at least \((1-0.55^N)^2e^{\Omega(n)}/R\). The same bound holds on polynomial horizons when later candidate passing outputs are restricted to those violating the proved recent-writer test, with the zero raw word as fallback. It follows by applying Cauchy–Schwarz to the passing event. The unrestricted later hit probability under the actual microscopic selector votes remains open. [Physical pass mass and completion](completing-raw-words-on-the-full-spin-reduction.md)
