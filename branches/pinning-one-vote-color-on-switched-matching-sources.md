# Pinning one color by its literal votes on switched matching-error sources

There are connected satisfiable proper tripartite OR sources on which **all six possible one-color vote pins** prohibit every word with ordinary loss below \(3s/32\). The algorithm may read the entire signed input, choose any shore and either orientation of its literal-majority votes, and optimize the other two shores exactly. At fixed sufficiently high regular degree the obstruction holds at any prescribed incidence girth, even after changing up to \(n/18\) of the pinned bits, where \(n\) is the size of one shore. An explicit growing family has pairwise-linear scopes and a direct arithmetic generator. Its 1,329,408-row instance has strict passing cutoff 124,632. All six residual minima are at least 125,209.

The earlier 17,152-row fixture behaves differently. On its first wrong-vote signing the six exact residual minima are \(17,27,23,17,17,23\). The balanced wrong-vote signing there also has passing completions under every pin even though the tested failed-row trajectories missed them. These conclusions use the original signed clause loss at each report. [Previous vote fixtures](signed-literal-votes-at-a-wrong-parity-minimum.md) · [Deterministic one-shore response on the finite control](rounding-one-shore-after-literal-majority-pins.md)

## Uniform exclusion at fixed degree

Use the typed degree-24 configuration layers of the previous construction. Each shore has two equal site types with a bit \(\tau_j\). In 33 of the 64 layers in a packet use all four even type triples and in the other 31 use all four odd ones. For each type in each layer independently permute its three stub columns, with each site in the corresponding half shore occurring twelve times. There are \(s=Dn\) rows and \(D=1536\) times the number of packets. Align the schedule of relative forbidden corners \(h\) with the layers. In the 33 even layers use eight copies of each odd \(h\), followed by one additional \(111\). In the 31 odd layers use seven copies of each even \(h\) and one additional copy of each of the three weight-two vectors. The unmarked forbidden corner is \(\tau\oplus h\), hence odd. Reserve one whole packet in 128, allowing any nonzero odd forbidden corner there. Change any matching of at most \(n\) rows to nonzero even corners. Zero is still a perfect word. A site switch \(w\) translates this description and the target word.

Every undamaged site receives exactly \(33/64\) of its regular literal votes for \(w\oplus\tau\), since every layer gives it equal degree. Even after reserving packets and changing one incident matching row, \((127/128)(33/64)D-1>D/2\). The signed input thus has strict votes \(v=w\oplus\tau\). Define the three planted-coordinate means \(m_j=n^{-1}\sum_{i\in j}(-1)^{y_i\oplus w_i}\) for an arbitrary candidate \(y\).

At each type triple, every one of the four forbidden odd raw corners occurs in at least seven of its regular layers. Under the random stub permutations, the endpoints of one row are independent and uniformly distributed within their own half shores. Summing over the eight equally indexed type triples is equivalent to choosing each whole-shore endpoint uniformly. The probability of odd candidate parity is \((1-m_1m_2m_3)/2\). The least seven occurrences per type and corner, divided by the mean 32 layers per type, give a lower bound on the expected regular loss before matching changes.
\[
 \mathbb E V_{\rm reg}(y)\ \ge\
 \frac{127}{128}\frac{7s}{64}(1-m_1m_2m_3).
\]
This bound allows completely different behavior within and between site types.

Expose the uniformly permuted distinguishable stubs one entry at a time. Two possible values for the next entry admit a bijection of continuations by a transposition. At most two row indicators change, so each martingale increment has absolute value at most two. There are at most \(3s\) exposures. Azuma's inequality and a union bound over every assignment give simultaneous lower deviations at most \(s/512\) except with probability \(2^{3n}\exp[-Dn/(24\cdot512^2)]\). Take \(D=1536\cdot128^2=4\cdot24\cdot512^2\), or any larger multiple of \(1536\cdot128\). The probability of a violating word is exponentially small. The existing same-model proof gives the incidence soundness and rank with probability tending to one, and positive limiting probability of avoiding every cycle shorter than any prescribed constant. Thus the events coexist at fixed degree. The two-dimensional parity kernel implies connectedness and determines the three shores from the input. The optional restrictions on reserved signs can be imposed after choosing the scopes. [Stub model, girth and reserved signs](signed-literal-votes-at-a-wrong-parity-minimum.md)

Arbitrary matching changes cost at most \(s/D=n\) rows, simultaneously for every matching. Every word in the resulting instance satisfies
\[
 \frac{V(y)}s\ \ge\ \frac{127}{128}\frac7{64}(1-m_1m_2m_3)
                         -\frac1{512}-\frac1D .                         \tag{1}
\]
At \(m_1m_2m_3\le1/9\) the right side exceeds \(3/32\). Thus every passing word has positive product greater than \(1/9\), and absolute correlation greater than \(1/9\) on **each** shore. A whole shore of votes or complemented votes is balanced relative to \(w\). Changing \(r\) of its bits gives absolute correlation at most \(2r/n\). This proves exclusion through \(\lfloor n/18\rfloor\) changes with arbitrary choices on all other sites.

On the native five-row target the passing event has mass at least \(1-2^{-18s}\). Any proposal preserving such an edited pin in every candidate therefore has infinite complete reverse moment. With an independently fair fallback shore and at most \(n/36\) further informed changes there, passage requires initial absolute mean greater than \(1/18\). Even choosing among all three shores after seeing the randomness, the probability is at most \(6e^{-n/648}\) per fair word by Hoeffding. For \(T\) trials the full cost is at least \((1-2^{-18s})^2e^{n/648}/(6T)\). The argument permits arbitrary private completion and arbitrary optimization of the free variables. [Native passing-event transfer](odd-source-row-bases-on-satisfiable-high-girth-clauses.md)

## A concrete linear source with all six certified minima above the cutoff

Let \(q\ge193\) be prime with \(q=1\bmod64\). In each shore take sites \((u,x)\), \(u\in\{0,1\}\), \(x\in\mathbb F_q\). Split nonzero slopes into 64 multiplicative classes, indexed by their discrete logarithm modulo 64 at the generator used by the printer. A slope \(d\) in class \(t\) uses each type triple of parity \(\mathbf1_{t\ge33}\) and all cyclic locations \((x,x+d,x+2d)\). Use the same layer corner \(h(t)\) as above. Every site has degree \(D=2(q-1)\), each shore has \(n=2q\) sites and \(s=4q(q-1)\). Every pair of sites in different shores determines its unique possible slope. The parity of that slope class then determines the third type. Thus two distinct rows share at most one site. A full matching is available by taking one slope of class zero at type \(000\) and one of class 33 at type \(111\). Change these \(2q\) rows to arbitrary nonzero even corners. Any other matching is also allowed. The votes remain \(w\oplus\tau\) as \(33D/64-1>D/2\).

The homogeneous binary kernel consists of the four even whole-shore flips. Over a splitting field of characteristic two the cyclic shift is diagonalizable because \(q\) is odd. At each nonzero frequency \(m\), a homogeneous word satisfies \(A+\zeta^{md}B+\zeta^{2md}C=0\) for every slope \(d\) of any given type triple. Three distinct slopes in that triple give three distinct roots of this quadratic, forcing its three Fourier coefficients to vanish. At frequency zero the eight type equations force equality within each shore and an even overall sum. This also proves connectedness. The construction is deterministic at growing degree.

Fix shore \(j\) at vote orientation \(c\). In planted coordinates the fixed bit equals \(\tau_j\oplus c\). For a surviving row \(h_j(t)=c\). Define a real kernel on the slopes by
\[
 K(0)=0,\qquad K(d)=\mathbf1_{h_j(t)=c}\,(-1)^{\mathbf1_{t\ge33}} .
\]
Let \(\lambda=\max_{m\ne0}|\sum_d K(d)e^{2\pi i md/q}|\). Replacing the two free endpoints by independently uniform locations within their types gives mean loss at least \(7s/64\), since the pinned shore is balanced. The error of this replacement on an arbitrary word is at most \(q\lambda\).

For the error calculation write \(F_u,G_v\in\{-1,1\}^q\) for the two free shores' spin words at their respective types \(u,v\). For a fixed type triple the constant and single-site terms of the forbidden-corner indicator have identical sums before and after replacement. The sign of its pair term is \((-1)^{1+\tau_j+c}\), because the forbidden corner is odd. Summing over \(\tau_j,u,v\) gives, up to an overall sign, one quarter of the centered convolution pairing of \(F_0-F_1\) and \(G_0-G_1\) with \(K\). The spacing between the two free shores multiplies the slope by either one or two, which only permutes nonzero frequencies. Both difference vectors have norm at most \(2\sqrt q\). Parseval's identity gives the stated \(q\lambda\). Including the matching gives the finite certificate
\[
             \min V \ \ge\ 7s/64-q\lambda-2q .                         \tag{2}
\]

At \(q=577\), the following integer bounds certify each minimum on the actual formula. The strict passing cutoff is 124,632.

| Pinned shore | Vote, \(\lceil\lambda\rceil\) upper bound | Certified minimum lower bound | Complement, \(\lceil\lambda\rceil\) upper bound | Certified minimum lower bound |
| --- | ---: | ---: | ---: | ---: |
| First | 32 | 125,786 | 31 | 126,363 |
| Second | 27 | 128,671 | 31 | 126,363 |
| Third | 32 | 125,786 | 33 | 125,209 |

For a reproducible certificate let \(\tilde K(x)=K(-x)\). Every nonzero frequency has at least \((q-1)/64\) copies of its Fourier coefficient, by multiplicative invariance. Consequently
\[
 \lambda^{32}\le
 \frac{q[(K*\tilde K)^{*16}](0)-(\sum_dK(d))^{32}}{(q-1)/64}.
\]
All convolutions are cyclic integer convolutions. The checker compares this bound with integer 32nd powers and independently checks the centered six-pin identity on literal rows at \(q=193\). It streamed all 1,329,408 rows at \(q=577\), verified all 3,988,224 pairs were distinct, every vote was strict, the full matching was disjoint and the switched planting had zero loss. [Explicit source and integer spectral bound](../experiments/cyclotomic_one_color_vote_sources.py) · [Literal and exact arithmetic checks](../experiments/check_cyclotomic_one_color_vote_sources.py)

For every such prime with \(q\ge65537\), \(\lambda\le6\sqrt q\). Indeed \(K\) is constant with values \(k_t\) on the 64 classes, supported on 31 or 33 classes. Multiplicative Fourier expansion gives \(64\hat K(m)\) as a sum of the class-transform coefficients times Gauss sums. At \(m\ne0\) the trivial character sums to \(-1\). Every nontrivial character has Gauss sum of absolute value \(\sqrt q\), by expanding its squared norm and summing first over the nonzero second argument of the additive character. Parseval on 64 classes and Cauchy–Schwarz on the 63 nontrivial terms bound the numerator by \(33+\sqrt{63\cdot64\cdot33q}\le384\sqrt q\). Equation (2) exceeds \(3s/32+ s/128\) for \(q\ge65537\). Changing at most \(n/128\) pinned bits therefore still precludes passage. There are unbounded primes of the required residue, for example prime divisors of the pairwise coprime Fermat numbers \(2^{2^k}+1\) have the order of two equal to \(2^{k+1}\). The indexed construction exposes its type partition, so its votes and types themselves recover the planting for a sampler free to change all three shores.

## All 18 residuals on the registered 17,152-row control

Discard a signed row when its pinned literal is true and retain its two free literals otherwise. This preserves the ordinary loss exactly at every completion. Strong components of the literal implication graph decide zero loss and supply a lifted word whenever feasible. On the planted-vote print all six minima are zero. On the first wrong-vote print every one-color flip of the vote word satisfies every undamaged unreserved clause. Its relative vector is a unit whereas the forbidden relative corners are \(111\) or even. For any fixed pin at least one of these three words has the required orientation. At general degree this gives a deterministic input-only loss bound \(s/128+n\) on that signing.

The table gives certified intervals for the optimum on the finite wrong-vote signings. Each entry lists the vote pin followed by its complement. The verifier requires fewer than 1,608 failures.

| Shore | First signing, exact minima | Balanced signing, certified intervals |
| --- | --- | --- |
| First | 17, 27 | [492, 966], [548, 1,077] |
| Second | 23, 17 | [490, 951], [552, 1,094] |
| Third | 17, 23 | [487, 943], [549, 1,087] |

The lower certificates are clause-disjoint unsatisfiable subformulas. For one reported failed binary clause \(a\lor b\), give implication paths from \(a\) to \(\neg a\) and from \(b\) to \(\neg b\). The two paths and that clause cannot all hold. The checker replays each literal edge and disjointness across certificates. For the first signing with a majority pin, pair a clause false at a candidate with a distinct clause false at the free-word complement. Mixed clauses have exactly one true literal at the candidate and propagate flips. Routes from each endpoint of the first clause to both flipped endpoints of the second yield both contradictory paths by contraposition. This certifies every loss in the stated first-signing upper words. The balanced upper witnesses use the published deterministic one-shore rounding. The six exact balanced optima within the displayed intervals remain undetermined. [One-shore completion](rounding-one-shore-after-literal-majority-pins.md)

From a fair start on the two free shores, repeatedly choose a uniformly random failed residual clause, then flip a uniformly random endpoint. The executable scores the original loss at the start and every move. All 18 first-signing runs passed by 1,024 moves. None of the 18 balanced-signing runs did. Their smallest visited losses ranged from 1,842 to 2,130. These are finite observations. The growing exclusions follow from (1) and (2) for **every** residual word and hence every walk length. The archive checks all 36,900 original trajectory losses, 384 literal small-case transitions and both physical lifts on 2,264,064 printed clauses. [Residual solver and path certificates](../experiments/one_color_vote_residuals.py) · [Complete finite replay](../experiments/check_one_color_vote_residuals.py)
