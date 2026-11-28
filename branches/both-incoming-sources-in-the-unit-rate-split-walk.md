# Both incoming sources in the unit-rate split walk

Use the registered paired-expander YES family with \(k\) sites on each shore, all occurrence cycles and complementary padding rows present. Its native passing threshold is \(0<b\le k/2\). The actual repair selects a uniformly random failed printed row and then a uniformly random literal. Equivalently run independent rate-\(1/3\) clocks for each of the three choices per effective row, including the pad choice at a cycle descent. Satisfied rows have no effect. This gives the exact projected trajectory at its printed update times. All statements below use the original equal rates. [Printed score, canonical clone patterns and passive estimate](active-core-sets-in-the-resplit-paired-expander.md)

## A necessary deficit on both incoming lanes

For a target site \(v\) let \(m_v\in\{0,\ldots,4\}\) count live tail occurrences in its four incoming work rows, two from each of its two parents. Let \(r_v\) be one when any of the eight positive receiving occurrences in these rows is one. On either shore write \(R=\sum r_v\) and \(Z_h=|\{v:m_v<h\}|\) for \(1\le h\le4\). At every time a native pass implies \(R<b\) on both shores, since the loss bounds the number of active sites on each shore.

There is a stronger deterministic inequality at the passing state. Write \(A,B\) for the active sites of \(P,Q\), respectively, and \(F_{PQ},F_{QP}\) for the respective failed arc rows. The private pin or descent charges at active \(P\) sites give \(f\ge |A|+F_{QP}\). The active-set proof also gives \(f\ge |B|+F_{PQ}\): count the \(P\) charges and, for every active \(Q\) with an inactive receiver, one \(Q\) descent or a failed \(Q\)-to-\(P\) row. At most \(|A|\) of the active \(Q\) sites can have both receivers in \(A\). All \(P\)-to-\(Q\) rows are unused in this charge. On either shore an inactive target with any live incoming tail has its own failed arc row. Hence \(k-Z_1\le f\) on each shore. At a pass both shores have more than \(k-b\) entirely unfed targets at the same time.

When \(r_v=0\), each live incoming tail has two distinct head choices that create a one. These contribute total rate \(2m_v/3\). The four pairs of head occurrences are disjoint. A positive receiving occurrence can lose a one only at its outgoing cycle's delete-left choice. Thus \(r_v\) can drop only when precisely one of the eight occurrences is occupied, at rate at most \(1/3\). Other neutral births can only improve the lower bound. For the exact generator,
\[
 {\cal L}R\ge \tfrac23\sum_{r_v=0}m_v-\tfrac13R
 \ge \tfrac23\sum_{j=1}^4(k-Z_j-R)_+-\tfrac13R .
 \tag{1}
\]
The last sum counts the minimum total live input to the \(k-R\) uncovered targets for the observed histogram. In particular, writing \(\beta_h=2h/3\), \(\lambda_h=(2h+1)/3\), the first lower bound gives \({\cal L}R\ge\beta_h(k-Z_h)-\lambda_h R\).

Fix a window \(W>0\) and error \(\epsilon>0\). Through any polynomial clock horizon, with probability \(1-e^{-\Omega_{W,\epsilon}(k)}\), every pass at every \(t\ge W\) satisfies on each shore, simultaneously for all four \(h\),
\[
 \frac{\lambda_h}{k(1-e^{-\lambda_hW})}
 \int_{t-W}^t e^{-\lambda_h(t-s)} Z_h(s)\,ds
 \ \ge\
 1-\frac{(b/k+\epsilon)\lambda_h}{\beta_h(1-e^{-\lambda_hW})}.
 \tag{2}
\]
Indeed \(R-\int{\cal L}R\) is a martingale with unit jumps and predictable quadratic variation at most \(64k\) per unit time. All effective row clocks together have rate \(64k\). On intervals of length \(W+2\) beginning at integers, its maximum displacement exceeds \(\epsilon k/4\) with exponentially small probability, by the bounded-jump exponential martingale. A polynomial union bound controls all intervals. Partial integration bounds the martingale term weighted by \(e^{-\lambda_h(t-s)}\) on any subinterval of length \(W\) by \(\epsilon k\). Integrate the generator inequality with that factor and use \(R(t-W)\ge0\), \(R(t)<b\). This proves (2) for arbitrary history-selected passing times.

At \(W=6,\epsilon=1/10000\), the weighted fractions in (2) exceed \(0.247,0.374,0.416,0.437\), respectively. In particular at some **single time** in the preceding six units the two shores together have more than \(0.494k\) target sites with no live incoming tail in either lane. The simultaneous integral bounds also apply when the deprived sites change during the window. These are constraints on source occurrences alone. Their probability at late times under the unrestricted process remains open.

The tail histogram gives another bound from any observed word at a native stopping time. Put \(B=\lceil b\rceil\) and \(s=e^{-2u/3}\) for a future hold of length \(u>0\). Each currently live tail survives throughout the hold if neither its negative work-tail nor its neutral delete-left clock rings. These two clocks are disjoint across all \(8k\) tail occurrences. Each target therefore has an independent certificate of continuous input coverage with probability \(1-(1-s)^{m_v}\), conditional on the observed word. By the deterministic coverage inequality a pass in this hold requires fewer than \(B\) certificates on *both* shores. Its conditional probability is at most
\[
    \prod_{S=P,Q}\ \inf_{0<z\le1}
    z^{1-B}\prod_{v\in S}\Big[z+(1-z)(1-s)^{m_v}\Big].
\]
Thus information about both source sites can protect an interval even if no target currently has a full six-bit core. No independence between actual site activities is assumed.

## An incoming signal from the actual passive start

There is an unconditional extension of the initial no-pass window. With probability \(1-e^{-\Omega(k)}\), the equal-rate walk from its supplied passive physical law has no native pass through continuous time 33 or its first \(\lfloor 33.5k\rfloor\) printed steps.

Use the published 256-state comparison for each of the two six-bit cores at a \(Q\) site. Its state consists of a lower core word \(w\) and two lower receiver shields. Neutral updates are the actual directed-cycle maps. An unshielded live outlet loses its tail on its tail mark or sets its shield on either of its two positive head marks. One dedicated delete-left mark erases the shield. The two delete clocks of its pair of receivers in \(P\) can be predictably permuted so that disappearing last coverage always uses that dedicated clock. Lower core words stay below their actual words coordinatewise. A lower core once empty stays empty if no extra input is allowed. Write \(r_s(c)\) for the probability that state \(c\) still has a nonempty core after time \(s\). Monotonicity in its initial ones follows from the common neutral, tail and shield maps. [Exact lower core and marked-clock construction](receiver-protection-in-the-unit-rate-split-walk.md#a-lower-process-for-each-of-the-two-outgoing-literals)

Start a canonical \(Q\) pair at \((w,h)=(50,0)\) on each core. Follow four additional source streams belonging to its two actual \(P\) parents. The first matching lane uses position 1 of each of the two cores of its parent, reaching slots 0 and 1 at \(Q\). For each tail core in this lane, position 0 initially has a one. Until its possible neutral or pin deletion, each at rate \(1/3\), its add-right choice sets position 1 to one. Discard this donor if a deletion rings first. After the birth, retain position 1 until its possible neutral or work tail deletion, each at rate \(1/3\). In the second matching lane both position-2 tails are one already and are retained by the same two-clock rule, reaching slots 2 and 3. An allowed donor supplies a signal at the first of either head choices on its own row while retained. At that instant at least one of the *actual* two receiver bits in that slot is one, because a satisfied row with a live tail already has such a bit.

The density and cumulative probability of a signal from one initially live second-lane donor are
\[
 f_2(u)=\tfrac23e^{-4u/3},\qquad F_2(u)=\tfrac12(1-e^{-4u/3}).
\]
For a first-lane donor the certified birth density is \((1/3)e^{-u}\). Convolving it with \(f_2\) gives
\[
 f_1(u)=\tfrac23(e^{-u}-e^{-4u/3}),\qquad
 F_1(u)=\tfrac16-\tfrac23 e^{-u}+\tfrac12e^{-4u/3}.
\]
All four donor streams use disjoint exogenous clocks. At a physical \(P\) source, the tools for its first arc use positions 0 and 1 and its second arc uses only position 2. The dedicated receiver clocks used by the \(Q\) lower chains belong to the other \(P\) positions 3 through 6. The density of the first signal being stream \(i\) at time \(u\) is therefore \(a_i(u)=f_i(u)\prod_{j\ne i}(1-F_j(u))\), with two copies of each lane's law. This selection is independent of the two lower \(Q\) chains until that signal.

Use only the first signal before a fixed time \(U\). Let \(c,d\) be the two lower states just before it. If both core words are empty, claim no recovery. Otherwise augment the indicated slot in a lower core whose actual receiver bit is one, leaving both shields intact. The choice may depend arbitrarily on the past. For future duration \(s=T-u\), let \(c^+\) and \(d^+\) denote the two possible single-core augmentations. Given the pre-signal states, the gain in the probability of uninterrupted **site** survival is at least
\[
 \min\{[r_s(c^+)-r_s(c)](1-r_s(d)),\
       [r_s(d^+)-r_s(d)](1-r_s(c))\}.
 \tag{3}
\]
The two future lower chains have independent clocks. The baseline survival probability at \(T\) is \(1-(1-r_T(50,0))^2\). Add (3), times the indicator that the pair is still alive, integrated against both independent pre-signal state laws and \(a_i(u)\,du\).

At \(T=32,U=4\) the rational calculation gives a baseline above \(0.4661088\). The four additions from slots 0 through 3 exceed \(0.0026965,0.0003701,0.0213181,0.0193034\). At \(T=33,U=5\) the baseline exceeds \(0.4568483\), and the four additions exceed \(0.0031274,0.0004415,0.0240101,0.0217961\). Thus a canonical site with the required donor positions has uninterrupted survival probability above \(0.50622\) through time 33, uniformly over all choices of receiving core. A passive departure can spoil at most one of the canonical site tests, since each needed \(Q\) position or initial donor position checks just one target. The passive law has at most \(k/100\) departures except with probability \(2^{1-9k}\). The certified density at the two deadlines therefore has respective mean floors above \(0.50469\) and \(0.50116\).

The exponential lower-tail bound also allows interdependent choices of receiving core. Consider each good site's local state, including its donor status and whether its first signal was spent. For the remaining horizon take the largest conditional expectation of \(e^{\theta I}\), where \(I\) is its final failure indicator, over the two choices at its signal. An earlier empty pair is recorded as failed. These positive backward values solve the finite-state backward equations with a maximum at the one decision. With arbitrary predictable choices across sites, the product of their backward values is a supermartingale, since each independent clock updates only one local factor and its conditional drift is nonpositive. The fixed initial product bounds the joint failure moment by that of independent Bernoulli failures with the displayed per-site floor. Chernoff's inequality gives more than \(0.5011k\) surviving \(Q\) sites through time 33 except with exponentially small probability, after allowing the passive departures. Each such site is active at all earlier times. The old bound supplies \(31k\) printed steps by time 28 except with exponentially small probability. During \([28,33]\) the rate of registered steps is the actual native loss, at least \(0.5011k\) on the same survival event. The counting-process exponential martingale then gives at least another \(\lfloor2.5k\rfloor\) printed steps with exponentially high probability. This proves the claimed native deadline.

Each edit of a raw occurrence can deactivate at most one of the certified sites. Thus even after choosing any visit through the first $\lfloor33.5k\rfloor$ printed updates of polynomially many passive-start runs and changing up to $k/1000$ raw bits, the chance of a native pass is exponentially small. The full physical YES law passes with probability $1-e^{-\Omega(k)}$. Cauchy–Schwarz on that event gives an exponential full order-two importance moment for any conditional completion. [Physical passing mass and edit comparison](receiver-protection-in-the-unit-rate-split-walk.md#the-first-possible-passing-step-from-physical-zero)

The same computation supplies a renewal statistic \(J_T(X)\) at any native stopping time. At each \(Q\) site start its two lower cores at their observed six-bit words with shields zero. Each live incoming tail uses the density \(f_2\). An empty first-lane tail with live preceding pin position uses \(f_1\). All other tails give zero signal density. Use the corresponding first-arrival product over the four slots. Add the baseline and (3) for the two respective starting laws, then sum these probabilities over the \(k\) sites. The previous product supermartingale applies with heterogeneous success bounds, so
\[
 J_T(X)\ge b+\eta k
 \quad\Longrightarrow\quad
 \Pr_X(\text{pass during the next }T)\le \exp(-2\eta^2k).
\]
Here each probability in \(J_T\) may be replaced by the executable lower enclosure. At fixed \(T,U\) and precision, the number of local types and the cost per type are independent of \(k\). The canonical type itself has no full \(Q\) core and clears the renewal threshold through time 33. Establishing enough later returns to this region from the passive law would extend the horizon further.

For the numerical enclosures divide time into intervals of length \(1/64\) at deadline 32 and \(1/256\) at deadline 33. Uniformize the 256-state core at rate \(16/3\). Apply the first ten Poisson terms with downward-rounded nonnegative weights and integer transitions in units of \(2^{-40}\), separately for the forward state distribution and the backward survival and extinction probabilities. The two backward lower bounds give the corresponding upper bounds by complementation. Within a donor bin the forward law is bounded below by its left-end law times the no-ring probability. Monotonicity of survival in the remaining time bounds (3) using the two bin endpoints. The elementary exponentials in the donor density have alternating Taylor enclosures. The checker sums the minimum in (3) exactly on the resulting integer bounds. [Two-source uniformization and controls](../experiments/two_incoming_sources_on_the_split_expander.py)

The separate native checker verifies all 4,096 local head and inlet words, the 704 disjoint donor clock labels on a 32-site-per-shore print and 391 exact projected step scores on a four-site-per-shore print. In three seeded runs on random matching controls with \(k=128\), the minimum losses through time 2,048 were 193, 194 and 196. At the deadline, 2, 1 and 2 of the 128 \(Q\) sites had no live incoming tail. These finite observations start at the canonical word. The probability theorem above uses the actual passive distribution on the calibrated family. [Native simulator and inlet checks](../experiments/check_split_expander_inlet_histories.py)
