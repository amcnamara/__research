# Single-site heat baths from the supplied matching optimum

On the guarded matching print, a physical single-site heat bath started from the supplied optimum needs exponential time even to change one original bit. This holds on every guarded YES at \(t=2^{-256}\) for both native printers, including when the deterministic optimal mediators and both spectators are supplied and only the native private variables are sampled. In \(T\) updates the probability of seeing another verified marked list is at most \(T\,2^{-400000G}\), where \(G\) counts gates. The stationary probability of that mark exceeds \(1/2\). The print has size \(\Theta(G^2)\), so the delay is superpolynomial in the actual number of physical sites. [Guard, public optimum and marked probability](finite-native-penalties-for-intersecting-matching-errors.md)

## The boundary of one legal raw word

Write \(x\) for the \(n\le318G+2\) base bits and \(w\) for the reference. Each of the \(s=1792G\) base rows is a signed ternary clause. Even literal truth parity marks a parity error. At \(w=0\) a word is legal when its erroneous rows are disjoint. Let \(D_0(x)\) count intersecting erroneous pairs. Let \(D_1(x)\) count intersecting correct pairs. The \(P\) intersecting row pairs each carry three mediated four-bit parity checks, with \(L=11G\) repetitions per leg. There are \(B=21G\) reference groups. After summing the auxiliary source bits and *all* native private variables, the marginal at \((x,w)\) is proportional to
\[
               W(x)d^{Bw}u^{D_w(x)},\qquad
 W(x)=\prod_{e}H_{j_e(x)},\qquad
 u=\left(\frac{2r^L}{1+r^{2L}}\right)^2 .
\]
Here \(j_e(x)\) is the number of true signed literals, \(r=H_0H_2^3/(H_1^3H_3)<2^{-252}\), and \(d=H_0H_1/(H_2H_3)<1\) on each printer. All legal words have the same literal histogram. This marginal is used to price transitions of the original microscopic chain. [Physical marginal and both reference orientations](temperature-prices-on-the-native-matching-compiler.md)

Every raw site belongs to at least sixteen clean rows, all correct at every legal word. In each side-nine module, a coordinate on any of the three shores lies in eight distinct clean base triples. For the third shore the equation is \(2j-i=k\bmod9\) with \(i\ne j\). Each such triple prints at the four even addresses of its three twin pairs. Exactly two addresses contain the chosen raw twin. Gluing coordinates across modules retains at least this many different rows. A single-site flip now turns these sixteen rows into errors that all meet at the flipped site. Other errors can disappear without affecting these pairs. Switching only \(w\) counts the same sixteen previously correct rows as a collision set. Thus every neighbor of a legal \((x,0)\) in the space of base bits and reference has \(D\ge\binom{16}{2}=120\). In particular no two distinct legal base words are single-site neighbors. [Clean geometry and matching characterization](flat-native-weights-on-boolean-matching-explanations.md)

Let \(F_x\) be the complete microscopic fiber over the fixed legal \((x,0)\), and let \(\partial F_x\) be all microscopic states over those \(n+1\) neighboring base/reference words. An original site has degree at most 32, hence a flip changes \(W\) by a factor at most \((H_3/H_0)^{32}\). The native sums satisfy \(H_3\le4096\) and \(H_0\ge t\), by including the all-zero private differences and using \(t\le1\). Consequently \(H_3/H_0\le2^{268}\). At the reference neighbor \(W\) is unchanged. With \(\pi\) the *full* Gibbs law, the normalized boundary obeys
\[
 \frac{\pi(\partial F_x)}{\pi(F_x)}
 \ \le\ h_G=(n+1)2^{268\cdot32}(4r^{2L})^{120}
 \ \le\ 2^{-650000G}.
\]
Indeed \(n+1\le321G\le2^{9G}\), and \(120\cdot2\cdot252\cdot11=665280\). The positive constant in the exponent is at most \(268\cdot32+240=8816\). These estimates compare neighboring fibers directly and hold even when the particular initial raw word has exponentially small stationary mass.

For any kernel \(K\) preserving \(\pi\) that can change at most one base or reference bit per update, the equilibrium outgoing flow from \(F_x\) is at most \(\pi(\partial F_x)\). The cut of any collection of legal words at \(w=0\) satisfies the same relative bound, by summing the fiber estimates. In particular for the cut of the baseline list on a guarded YES, \(\pi(S)\le1/3\) since there are at least three equally weighted legal lists. For reversible random single-site heat baths, the Rayleigh quotient of its indicator bounds the spectral gap above by \(3h_G/2\). This prices the equilibrium cut before making any assumption on the start.

## The actual initialization

The conditional \(\pi(\cdot\mid F_x)\) has a simple exact generator. At every pair there are two parity channels in their favored parity and one in the opposite parity. In each favored channel the unique optimal mediator has probability \(1/(1+r^{2L})\). In the other channel either mediator satisfies exactly one of its two legs, and the two mediator weights agree. These choices are independent given \(x,w\). The two reference spectators are independent fair bits. Given the resulting augmented source, draw the common native anchor fairly. Conditional on it, each printed clause has its own finite private table for the path spins, helpers, decoration when present, and closing pad. The existing native completion draws each of these with its true relative weight. This gives an exact complete start in expected time polynomial in the explicit print. [Physical initializer and true clock conditionals](../experiments/native_clocks_on_matching_penalties.py) · [Native private sampler](../experiments/winding_at_signed_five_row_junctions.py)

The supplied ordinary optimum also fixes every mediator to a *particular* minimizing value and fixes both spectators. Its conditional probability among the auxiliary choices in \(F_x\) is
\[
             \tfrac14\,2^{-P}(1+r^{2L})^{-2P}.
\]
Accordingly the microscopic initializer at this specified augmented word, drawing its genuine native private conditional, is bounded pointwise by \(\Gamma\,\pi(\cdot\mid F_x)\), where \(\Gamma=4\,2^P(1+r^{2L})^{2P}\). Fixing the native anchor as well costs at most another factor two. Each base row meets at most \(3(32-1)=93\) others, so \(P\le83328G\) and in either case \(\Gamma_{\rm used}\le2^{3P+3}\). Combining constants in the *unrounded* boundary estimate gives
\[
         \Gamma_{\rm used}\,h_G
          \le 2^{-(665280-9-249984)G+8819}
          \le 2^{-400000G}.
\]
The proof also covers conditional equilibrium across all auxiliary variables, where the factor is one. If only \(x\) is specified and the reference is sampled thermally, its initial probability of being one is at most \(u^{120}\) from the exact marginal, adding that quantity to the bound for initialization at \(w=0\).

## Named physical clocks and full importance cost

Start in \(F_x\) from either law. For a predetermined sequence of \(\pi\)-invariant microscopic kernels the law at every time \(j\) is bounded by \(\Gamma_{\rm used}\pi/\pi(F_x)\), by positivity and invariance. A first exit lands in \(\partial F_x\), giving
\[
      \Pr(\tau_{\rm first\ exit}\le T)
         \le T\,\Gamma_{\rm used} h_G .
\]
This argument includes nonreversible invariant kernels under the same restriction on how many original bits can change. A complete single-site heat bath of a physical site is invariant because it samples that site's conditional given all other microscopic bits. This holds for the reference, mediators, native anchor, private path sites, helpers, decorations and closing pads individually. A predetermined private-site clock cannot cause an exit. For a deterministic schedule with \(A\) base or reference clocks, the same bound uses \(A\) in place of \(T\). Independent random clock schedules may be conditioned on their names before applying the estimate. In continuous time with a rate-one clock on every physical site, the expected count of relevant clocks over time \(s_0\) is \((n+1)s_0\), giving a bound \((n+1)s_0\,2^{-400000G}\). A random sweep in discrete time can instead be counted by its precise number of updates. The mean first-exit time is exponential in \(G\) under either convention.

For the actual random heat bath the order of this *first change* has a matching exponential upper bound. At a base site \(v\) at most \(32\cdot93\) pairs involve an incident row. In each such pair \(v\) lies in two of its three channels, since the third scope is the symmetric difference of the two row scopes. Each occurrence in a channel contributes \(4L\) ordinary clauses. In a native block the signed base literal appears in three printed clauses. Thus at most \(d_v=3(32+8L\cdot32\cdot93)\) microscopic clauses depend on \(v\). Regardless of every other physical spin, when its clock rings the probability to change its present value is at least \(t^{d_v}/2\). A rate-one clock on just that site already gives mean first-exit time at most \(2t^{-d_v}=2^{O(G)}\). Uniform discrete clocks cost an additional polynomial factor for choosing the site. This upper bound ends at the first change of a base or reference bit. Reaching a new *valid marked list* can require further changes.

On YES the known baseline list has no marked row, whereas the target event \(E=\{w=0,D_0=0,\text{marked}\}\) has mass \(>1/2\). Before the first exit every report has the original unmarked raw bits. For any output selected from at most \(T\) updates, even allowing a new private completion that retains its visited base and reference, Cauchy–Schwarz on \(E\) yields
\[
                        C(\pi,Q)\ \ge\ \frac{2^{400000G}}{4T}.
\]
An explicit larger move provides a control. When two valid raw words of different lists are supplied at \(w=0\), their fibers have exactly equal stationary mass. From either fiber move to the other and resample every auxiliary and private variable by the conditional above, leaving all other states fixed. This kernel is reversible by equality of the two fiber masses and it reaches the second list in one update from the first. The construction needs the second word. A uniform efficient generator of such a marked word on every guarded YES remains open.

## Literal controls

The checker scores all 6,276 base-site flips on the two ten-gate guarded sources. The collision counts range from 120 to 511, and flipping the reference creates 438,432 collisions on each. A two-row source permits full enumeration of the deterministic optimizing start given its fiber, including the mediator and spectator multiplicities. Across both printers and two temperatures the 3,072 augmented words give 96 such comparisons.

To check physical clock rates, for each affected ordinary clause the code enumerates the joint histogram of its present native loss and its change under a proposed base-site flip, at either common anchor. Convolution across the actual printed clauses gives the law of the total change \(\Delta\) under the private conditional. Its average of \(t^\Delta/(1+t^\Delta)\) gives the microscopic flip probability. All sixteen forward/reverse pairs obey detailed balance with the measured augmented-source masses. In each finite control this rate is strictly below the direct heat bath on the marginalized source. Eight generated complete native starts also passed 232 named literal clock checks, with the raw, reference, mediator and private clocks treated separately. Four known-fiber swaps used both printers. [Reproduce with the Python checker](../experiments/check_native_clocks_on_matching_penalties.py)
