# Spatial precursors through the cold selector reversal

On the original positive consecutive-triple cycle, start every microscopic Boolean and ternary site at zero. On the site-ordered affine selector torus, essentially every root satisfies the published spatial precursor test as the early selector bias reverses. The rooted test with one-quarter density holds through \(\log30\) sweeps. The discrete predecessor test with one-eighth density holds at **every regular root simultaneously through 125 sweeps**, including in the later alignment regime. These statements hold at all original fixed strengths and \(0<\gamma\le1/2\). At the benchmark \(\gamma=1/3500\) actual native passage through \(\log30\) still has probability \(\exp[-\Theta(n)]\). [Original clause order and native bound](adaptive-private-rows-through-the-cold-reversal.md) · [Definition of the two precursor tests](nucleating-a-selector-core-in-the-cold-scan.md)

The cold selector marginal also stays exponentially distinguishable from equilibrated passive majority through \(T_\lambda=\log(1/(32\lambda))\) sweeps after the early writes. At \(\gamma=1/3500\) the original constants give \(T_\lambda>232{,}000\). Any rule returning the actual selector values by this deadline on the YES cycle incurs an exponential full physical importance moment. Native passage determined only from the raw clause variables remains open beyond its certified time window.

## An actual one surviving the reversal

Use independent rate-one clocks, so one unit of continuous time is one sweep in expectation. There are \(N=L^2=\Theta(n)\) selectors. At a regular nonprobe vertex the eight neighbors are distinct. A last ring at time \(s\) before \(T\), with at least five neighbors still untouched at \(s\), sees a strict zero majority. In an early time band the actual microscopic update writes one except for a small private-row or binary-mark error. A successful write remains one throughout \([s_1,T]\) whenever \(s\le s_1\).

Here are constants applicable even at the smallest original repetition counts. Write \(q=1-e^{-s}\). On \(3/10\le q\le8/15\), the reference color score \(h(q)=(2q/3)(1-6q/5)\) is at least \(16/125\). Put \(s_1=\log(15/7)\), \(d=342/341\) and \(\eta=1/64\). The four-trit comparison gives a lower and upper bias error of \(0.00066,0.00054\), uniformly for adaptive boundary colors and row truth histories. At a given ring, the score average for a prescribed bundle of \(b\) copies lies within \(0.00066+\eta\) of \(h\) except with probability \(2e^{-b\eta^2/2}\). There are at most sixteen directed equality bundles of \(aJ\) copies and five work bundles of \(a\) copies at the site. Toggling the selector against a strict majority has a net gain in the early exponent counts of at least \(2J-2\), with total count at most \(8J+5\). Thus its exponent favoring a one, before the single probe, is at least
\[
 a\left[(2J-2)\frac{16}{125}-(8J+5)(0.00066+1/64)\right]>0.039a.
\]
The bracket increases in \(J\ge3\). At \(a>338000\), \(a/(2\cdot64^2)>58\log2\) and \((0.039a-1)\log d>55\log2\). The probability of an exception at a prescribed ring is less than \(\varepsilon_0=2^{-48}\). [Controlled color moments and original repetition bounds](three-core-occupation-at-all-cold-cycle-strengths.md) · [Early score and literal switching signs](adaptive-private-rows-through-the-cold-reversal.md)

We will select times using **only the selector clock schedules**. Conditioning on all these schedules preserves the joint error bound \(\varepsilon_0^j\) at any \(j\) designated rings with disjoint private stars and the stated untouched neighbors. The independent private clocks and marks retain their laws. The four-site backward bound permits all adapted binary controls and boundary colors at its own clocks, including controls that know the fixed schedules. Each private-bundle deviation has its own Chernoff multiplier. Multiply the positive single-cell backward values for the disjoint bundles to bound their joint moment. The independent extreme binary marks can be fixed before that calculation. Summing the alternatives gives the product of the single-star prices. The \(J\) repeats of each direction have the same truth at every instant, and the bound tests their single aggregate score. This avoids a union price growing with \(J\).

The clock part alone has probability \(p_T=I e^{-T}\) at each such site. Indeed the last ring has density \(e^{-(T-s)}ds\). At \(z=e^{-s}\), each neighbor independently remains untouched with probability \(z\). For \(B(z)=\Pr(\operatorname{Bin}(8,z)\ge5)\) put
\[
 I=\int_{7/15}^{7/10}\frac{B(z)}{z^2}\,dz
  =\left[14z^4-28z^5+20z^6-5z^7\right]_{7/15}^{7/10}
  =\frac{1617993083}{4374000000}>0.3699.
\]
The wider early band at \(\gamma=1/3500\) gives \(I_*=0.975860017\ldots\) with limits \(9/50,71/72\) and \(s_1^*=\log(50/9)\). Its coefficient at the upper reversal endpoint \(T=\log(150/23)\) is \(p_T^*=0.149631869\ldots\).

For fixed \(T\ge s_1\), the number of actual one-writes from the narrow band still held at \(T\) exceeds \(e^{-T}N/3\) except with probability \(e^{-\Omega_T(N)}\). To see this, first use \(T=s_1\). The clock indicators have bounded dependency, losing only \(O(L)\) exceptional vertices. Conditional on those schedules, partition the eligible stars into a bounded number of classes with disjoint private cells. The joint error estimate bounds their factorial moments by those of independent errors with rate \(\varepsilon_0\). Thus fewer than \(0.005e^{-s_1}N\) eligible sites fail except with exponentially small probability. Thin the actual successful sites by their independent future no-ring indicators through \(T\). The slack \(I-0.005>1/3\) gives the claim. At the benchmark one obtains any coefficient less than \(I_*(1-\varepsilon_*)\) in the corresponding wider band, where \(\varepsilon_*\) is the earlier per-ring bound. In particular the honest density exceeds \(0.149\) at the upper reversal endpoint. Each survivor is active throughout the interval starting at the end of its band.

## A connected patch containing its root

Let \(R=\lfloor\log N/(8\log192)\rfloor\). Except for \(O(N^{5/8})\) roots, affine addresses within radius \(R+1\) with distinct integral linear parts cannot coincide. The linear parts form the four-regular free tree of the horizontal and vertical shears \(A,B\). Remove in addition the \(O(8^{R+1})\) roots near the probe. Every vertex used below has eight distinct neighbors. These facts apply to composite side lengths. [Modular coincidence bound and free-shear projection](tied-selector-updates-and-the-active-three-core.md)

From a remaining root take the horizontal spine \(v,Av,\ldots,A^{k-1}v\) with \(k=\lceil R/2\rceil\). At each spine site take all four signed vertical lifts, then all four horizontal lifts from each of those ends, then all four vertical lifts again. The successive layers contain \(4,16,64\) different sites per spine position. Distinct linear words are separated by the good-root property. For fixed shear signs, the translations at the first two steps are distinct since the vertical offset is visible in the second coordinate and the horizontal offset is then visible in the first. At the third step the first translation coordinate, up to sign, is \(2\sigma c+b\) for \(\sigma=\pm1\), \(b,c\in\{0,1\}\). It determines both offset bits. The second coordinate then distinguishes the last offset. These integer offsets are distinct modulo sufficiently large \(L\). The reduced words from the different spine positions and layers have different linear parts unless the position, signs and layer agree.

Keep the whole spine. Add every active candidate in the three layers together with its path to the spine. The resulting set is connected, contains its root, lies inside its radius-\(R\) ball and contains at least \(R/2\) sites. Let \(A_j\) count active sites in layer \(j\), including \(A_0\) on the spine. A sufficient condition for at least one-quarter density is
\[
                        4A_0+3A_1+2A_2+A_3\ge k .
\]
Indeed a chosen site at distance \(j\) adds at most \(j\) sites, and all chosen endpoints are distinct.

There is a deterministic density certificate on any selector word of mean \(b\). Every affine address is a permutation of the torus. Counting addresses with multiplicity before discarding exceptional roots, the mean displayed score is \(112bk\) and its maximum is \(112k\). At least \((112b-1)/111-o(1)\) of the roots meet the test whenever this is positive. In particular the honest survivors through \(\log30\) have \(b>1/90\). More than \(1/500\) of all roots already pass the rooted one-quarter test, with failure probability \(e^{-\Omega(N)}\), simultaneously from \(s_1\) through \(\log30\). This implication uses a common set of surviving sites throughout.

In fact a fraction \(1-o(1)\) of roots pass throughout this interval with failure probability at most \(\exp[-\Omega(N/(\log N)^{5/2})]\). Use the naked clock certificates up to \(T=\log30\). Their expected weighted score for each good root is \(112Ik/30>1.37k\). Altering one selector clock schedule can change at most nine indicators, each of weight at most four. Only \(O(k)\) schedules enter the score. Bounded differences makes a naked score below \(5k/4\) an event of probability \(e^{-\Omega(k)}\). For disjoint clock neighborhoods these events are independent. Losing more than \(k/4\) score to actual errors requires more than \(k/16\) eligible sites to fail. Greedy separation at distance greater than two supplies at least \(t=\lceil k/1040\rceil\) disjoint stars among them, since at most 65 sites are within distance two. Conditional on the clock schedules the chance is at most \(\binom{85k}{t}\varepsilon_0^t=e^{-\Omega(k)}\). The same product bound applies for a collection of roots with disjoint neighborhoods, using one choice of \(t\) stars per root.

Color roots so the clock neighborhoods of their displayed \(85k\) sites are disjoint within each color and their private stars cannot meet across roots. \(D=O(k^2)\) colors suffice because each of \(O(k)\) relevant affine address maps is a permutation and each site has bounded degree. For each type of failure and any \(j\) roots of one color, the joint probability is at most \(\beta_k^j\) with \(\beta_k=e^{-\Omega(k)}\). For the total \(Y\) of that type, the binomial moment expansion followed by Hölder gives \(E e^{Y/D}\le\exp((e-1)\beta_kN/D)\). Threshold \(N/\sqrt{k}\) gives the claimed tail. Add the deterministic excluded roots. A maximal independent active set gives a control on what the rooted test implies. It has density at least \(1/9\), an empty active three-core, and an extensive number of rooted dense patches by the deterministic bound.

## The discrete predecessor test through 125 sweeps

Put \(g=\lfloor R/16\rfloor\). The published discrete test marks a root if its radius-\(R\) ball contains any connected set of size \(g\) to \(8g+1\) with active density at least \(1/8\). The set can lie anywhere in the ball. At **every** good root this test succeeds simultaneously throughout \([s_1,125]\), with failure probability at most \(\exp[-N^c]\) for an absolute \(c>0\) and all sufficiently large \(N\).

In the linear shear tree take all tips at depth \(b=R-g-1\). From each tip extend one path of \(g\) new vertices without backtracking. Choose the pure linear lifts. Designate \(m=\lceil33g/256\rceil\) positions on each path, with zero-based indices \(\lfloor256j/33\rfloor,\ 0\le j<m\). They are separated by at least seven steps. The first target lies strictly beyond the tip, so targets in sibling cones are at distance at least four. Their nine-site affine clock stars are disjoint, since any identification would give intersecting projections in the tree. Within each star the two lifts of any one direction are distinct. There are \(M=4\cdot3^{b-1}\) candidate paths.

At \(T=125\) the number \(K\) of paths whose \(m\) naked clock certificates all occur is binomial with mean \(Mp_T^m\). Since \(I>1/4\),
\[
 \log(Mp_T^m)\ \ge\
 g\left(15\log3-\tfrac{33}{256}(125+\log4)\right)-O(1)>g/6-O(1).
\]
With failure probability \(\exp[-\Omega(Mp_T^m)]\), at least half this mean occurs. Conditional on all the selector clocks, the times and list of surviving paths are fixed. Fewer than \(g/8\) honest active sites on such a path requires at least \(m/33\) errors because \(g/8\le32m/33\). The joint star estimate bounds the probability all \(K\) paths fail by
\[
                      (2^m\varepsilon_0^{\,m/33})^K .
\]
This tends to zero doubly exponentially in \(g\). The stars remain disjoint even across the clock-selected paths. Union over all \(N\) roots costs only a polynomial factor. On a winning path the actual early writes surviving to \(T\) verify its density at every intervening time. The total microscopic clock rate is the number \(S\) of microscopic sites. Poisson concentration at \(s_1\) and 125 transfers this simultaneous statement to all ordinary update indices between \(\lceil(s_1+\xi)S\rceil\) and \(\lfloor(125-\xi)S\rfloor\) for every fixed positive timing slack \(\xi\).

## Return to an equilibrated phase and native passage

Write \(\lambda\) for the physical penalty per failed body clause. In the original compiler \(4\lambda^{\gamma/16}\le1/16\), \(Jh-B\ge1\) and \(\rho^{2D_1}\le2\). The integrated weight of any minority set of size \(k\), at fixed nonselector Boolean values and relative to the empty minority set of the same phase, is at most \(\zeta^k\) with \(\zeta=\lambda^{Jh-B}\rho^{2D_1}\le2\lambda\). Hence at either exact equilibrium phase
\[
 \Pr(k\ge4\zeta N)\le 2^{-4\zeta N}(1+2\zeta)^N
                      \le e^{-(4\log2-2)\zeta N}.
\]
The bound survives arbitrary mixing over the other Boolean coordinates. The full YES target has passive-majority probability at most \(0.55^N\) for the original constants. [Original phase and weight comparison](interior-selector-marginal.md)

At \(T_\lambda=\log(1/(32\lambda))\), at least \(e^{-T_\lambda}N/2\) sites have never rung with exponentially high probability. All these sites stay zero through that time. From \(s_1\) onward, more than \(e^{-T_\lambda}N/3\) sites simultaneously retain actual early ones with the same confidence. Both counts exceed \(4\zeta N\). Thus on this deterministic interval the cold trajectory is exponentially separated, in the observed selector count, from either conditional equilibrium law. At the benchmark \(T_\lambda\ge(336000-5)\log2>232000\). At all original strengths \(T_\lambda\ge187\log2>125\).

For a proposal returning any inspected state through \(T_\lambda\), consider the event that the number of zeros is below \(4\zeta N\). Its full target probability tends to one exponentially, while its proposal probability is \(e^{-\Omega_{\lambda}(N)}\), even with selection among polynomially many honest trajectories. Cauchy–Schwarz therefore gives exponential full importance cost. Any completion must preserve the observed selector word for this comparison. For the passive equilibrium target use the analogous low-ones event on returns restricted to \([s_1,T_\lambda]\). The onset of passive equilibrium at later times and the probabilities of raw verifier passage after \(\log30\) at \(\gamma=1/3500\) remain undecided.

There is also a same-deadline passing comparison at 125 for fixed \(0<\gamma<2e^{-375}\). Each originally zero consecutive triple remains false throughout if its three raw clocks never ring. At time 125 the mean fraction of such triples is \(e^{-375}\), and bounded overlap gives exponential concentration as \(n\) grows. Hence actual native passage by 125 is exponentially unlikely throughout this tolerance range even though the spatial precursor occupies all good roots. The earlier explicit early witness supplies the exponential lower bound. [Early exact witness and untouched triples](cold-joint-scan-on-the-positive-triple-cycle.md)

## Checks

    python3 -Bu experiments/spatial_precursors_on_the_cold_selector_cycle.py
    python3 -Bu experiments/adaptive_private_rows_in_the_cold_scan.py
    python3 -Bu experiments/cold_selector_core_histories.py

The first suite checks 11,160 literal switching cases, both last-ring integrals, the rational cone exponent, and 9,265 affine addresses. On the 61-by-61 torus an independent set with 1,063 active sites has an empty three-core and 118 verified rooted quarter-density patches in the finite test. The cone test checks 46,080 disjoint-star addresses, all target roundings up to size 4,096 and 516 joint failure inequalities. [Checker](../experiments/spatial_precursors_on_the_cold_selector_cycle.py)
