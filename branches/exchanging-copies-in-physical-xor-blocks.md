# Ordering two copies in each physical XOR block

Take the connected path with \(k+1\) vertex bits and 24 private copies of the XOR across each edge. The sampler sees the complete printed instance, including its physical layout. It emits whole blocks in path order and can use all earlier ordered blocks. Suppose only that at each reachable prefix its probabilities of \(10\) and \(01\) on the first two positions of the next block are equal. At every permitted original fixed choice of compiler strengths there are legal layouts, one for each sufficiently large \(k\), on which **every such sampler** has full physical relative second moment \(\exp(\Omega(k))\). The same layout works for all these proposals, including those with exact physical conditional completion. The constants can depend on the fixed strengths. [Connected path and four-clause packets](product-weights-on-repeated-terminal-witnesses.md#transfer-to-the-full-positive-spin-law)

In particular, the theorem permits arbitrary prefix-dependent distributions of the copy count and arbitrary mixtures of charts symmetric within their next block. Conditioning a mixture on a prefix only changes its chart weights. The homogeneous active law can update the phase posterior from every observation and still has this symmetry before each new block. On the selected physical layout, with probability \(1-\exp(-\Omega(k))\), a positive fraction of encountered prefixes admit two ordered 24-bit continuations with the same number of ones and a conditional probability gap bounded below by a fixed positive constant.

## A marked pin and its full XOR packet

Write \(G_2,G_3\) for the first \(\lfloor k/2\rfloor\) and the remaining blocks, respectively. Each output has a variable pin and four raw XOR clauses, one for each forbidden triple \((1\oplus x\oplus y,x,y)\), in output-first order. Designate the first two printed copies left and right. In group \(G_d\), hold \(d\) of the \(a>3\) existing physical repetitions of the left pin together as one unit. Every other body edge is a single unit. Choose a uniform order of all units, append the probe and put the exceptional demand on its outgoing bridge. In each block independently choose a fair assignment of the two output packets to their two collections of selector slots. Exchange the variable-pin slots and all four matched output-first clause slots together. Their parent literals have identical signs and order. The grouped pin always belongs to the printed left copy. All choices use the original clauses, occurrence counts, spacer lengths and coupling strengths. [Compiler and selector slots](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

Use the six-unit transfer comparison for the literal 341/342 ring. In its symmetric representation \(L_0,L_1\) correspond to false and true body edges, including the following undemanded bridge. There are \(M=O(k)\) units at fixed strengths. For each six-type multiplicity vector there is a Perron direction \(b\) for which the average circular trace over unit orders is at most \(3(M+1)^6\) times the product of the scalar activities \(b^\top L_c^d b\). In the other direction, for *every* such \(b\) the product is at most a polynomial times the averaged trace, uniformly in the word. The probe and its exceptional demand change the comparison by fixed factors. The transfer proof uses only the unit multiplicities and the common similarity of the two letters. It therefore applies to these XOR pin repetitions. [Trace bounds and treatment of the probe](unequal-wings-in-the-physical-diamond.md#two-ways-to-order-the-repetitions-of-an-existing-pin-clause)

For a fixed \(b\), put \(F_i=b^\top L_0^i b,\ T_i=b^\top L_1^i b\) and \(\lambda_b=(F_1/T_1)^a\). After dropping the common true-unit factor, each ordinary false clause has activity \(\lambda_b\). A false marked pin instead has activity \(\lambda_b\kappa_d\), where
\[
             \kappa_d=\frac{F_d/T_d}{(F_1/T_1)^d}.
\]
The Perron projectors form a compact set, all activities are strictly positive there, and \(\max_{d=2,3}|\kappa_d-1|\ge\eta>0\). Indeed rank one gives \(F_2^2=F_1F_3\). Both \(\kappa\)'s equal to one would give \(T_2^2=T_1T_3\), forcing \(b\) to be an eigenvector of the positive definite \(L_1\). Then \(F_2=F_1^2\) forces \(b\) into the positive eigenspace of \(L_0\). The literal matrices have no such common eigenvector. [Matrix and compactness calculation](unequal-wings-in-the-physical-diamond.md#a-conditional-odds-gap-for-at-least-one-group)

Sum the unnormalized scalar law over the packet assignments. Fix the exterior source values, including all other output copies and all parent variables. Match a completion of \(01\) to one of \(10\) by exchanging the two printed copy values and their assignments to the two collections of slots. Keep the selectors, rewards and private gates fixed at their slots. For each of the four forbidden rows, its output, parents, selector and gate then give exactly the original ordinary factor at its slot. The ordinary pin penalties also agree. The marked pin at \(01\) is true. At \(10\) its extra factor is \(\kappa_d\) exactly when the selector previously serving the one-valued right output is zero. Consequently the two conditional weights satisfy
\[
       r=\frac{W(10)}{W(01)}
        =1+(\kappa_d-1)\Pr(t_{\rm right}=0\mid 01,\text{ exterior}).
                                                               \tag{1}
\]
For each fixed assignment of slots and other Boolean variables, the two values of that selector have weight ratio bounded above and below by fixed positive constants. Changing it affects only its pin, reward and boundedly many selector couplings. Every scalar clause ratio lies in a fixed compact subinterval of \((0,\infty)\). The inactivity probability in (1) is therefore at least \(c_0>0\) after summing. Likewise, conditionally on all exterior values, the probability of an unequal pair is at least \(c_1>0\). To see this, hold the slots and hidden Boolean variables fixed and compare the four assignments of the pair directly. A change touches only two pins and the bounded number of gate row clauses reading the two outputs. Positive lower bounds survive marginalization in both comparisons.

Let \(D_j={\bf1}_{10}-{\bf1}_{01}\) for the first two positions in block \(j\), and \(\mathcal F_{j-1}\) be the complete output prefix through block \(j-1\). Choose the group \(d\) with \(|\kappa_d-1|\ge\eta\). In the fixed scalar law, at **each** prefix and each \(j\in G_d\), the conditional mean of \(D_j\) has the sign of \(\kappa_d-1\) and absolute value at least
\[
             \beta=\frac{c_1 c_0\eta}{2+\max_{b,d}|\kappa_d-1|}>0 .
\]
Indeed at complete exterior the mean is the unequal probability times \((r-1)/(r+1)\). Averaging over the unexposed exterior preserves this signed bound.

## A test that tolerates arbitrary memory

For \(m=\lfloor k/2\rfloor\), use the common output event
\[
      E=\left\{\left|\sum_{j\in G_d}D_j\right|
                   \ge\beta |G_d|/2\ \text{for some }d\in\{2,3\}\right\}.
\]
For any law the increments \(D_j-\mathbb E[D_j\mid\mathcal F_{j-1}]\) are conditionally centered in an interval of length two. The conditional Hoeffding bound gives a one-sided tail at most \(\exp[-u^2/(2|G_d|)]\) for their sum on either group at deviation \(u\). Under each scalar law the signed drift on its chosen group gives \(\Pr(E^c)\le\exp(-\beta^2m/8)\).

Average the unnormalized physical laws over unit orders and packet assignments, then normalize. At each Boolean word and slot assignment apply the upper trace comparison for its multiplicities. For each of the at most \((M+1)^6\) selected directions, the lower comparison summed over all words and assignments bounds its scalar partition by a polynomial times the averaged physical partition. Thus the averaged probability of \(E^c\) is at most \({\rm poly}(k)\exp(-\beta^2m/8)\). This is a mixture of actual normalized layouts weighted by their partitions. Some legal layout attains at most this failure probability. One deterministic specification is the first layout maximizing \(\pi(E)\) in a fixed enumeration of the legal choices above. This specifies the layout by finite exhaustive search.

For every tested proposal the score is conditionally centered given the full past. The same tail inequality in both directions on each group gives \(Q(E)\le4\exp(-\beta^2m/8)\). This remains true if later blocks disclose all earlier orientations. For example, start with a uniform one-hot 24-bit block and give the next symmetric block count 24, 0 or 12 according as the first score was positive, negative or zero. Observing the later count identifies the earlier score. The conditional estimate used here follows the emission order. On the selected layout \(\pi(E)\ge3/4\) for large \(k\). Cauchy–Schwarz on the full configurations projecting to \(E\) gives
\[
          C_{\rm full}=\sum_\omega\frac{\pi(\omega)^2}{Q(\omega)}
             \ \ge\ \frac{\pi(E)^2}{Q(E)}
             \ \ge\ \frac9{64}\exp(\beta^2 m/8).
\]
The same argument allows a limited amount of position bias. If in each group every proposal path has the absolute value of its summed predictable drift at most \(\beta |G_d|/4\), the bound holds with exponent \(\beta^2m/32\).

## Equal-count words at physical prefixes

On that fixed layout put \(\delta_j=\mathbb E_\pi[D_j\mid\mathcal F_{j-1}]\). Except on an event of probability \(4\exp(-\beta^2m/32)\), both centered group sums have absolute value below \(\beta |G_d|/4\). Intersect with \(E\). On some group \(\sum_{G_d}|\delta_j|\ge\beta|G_d|/4\), so at least \(\beta |G_d|/8\) of its indices have \(|\delta_j|\ge\beta/8\), since \(|\delta_j|\le1\). For each such actual prefix, writing \(p(w)\) for its conditional next-block probability gives
\[
       \delta_j=\sum_{u\in\{0,1\}^{22}}[p(10u)-p(01u)].
\]
Some pair thus has absolute probability gap at least \(\beta/(8\cdot2^{22})\). These two words have the same number of defective copies for either value of the parent XOR. Even a single pair and preference direction recur on a positive fraction of that trajectory's prefixes, by pigeonholing over the fixed \(2^{23}\) choices.

The exact checker sums 196,608 ordered output-packet contributions with both parent bits fixed, free gate and pin selectors on a degree-eight expander, and three boundary assignments. It checks 72 marked odds against (1) and both signed exponential estimates at 585 adaptive prefixes with 4,096 terminal histories. A 24-site control checks the future-histogram example. The shared literal transfer checks cover 2,304 multiletter unit orders and 1,524 probe traces. [XOR packet and causal checks](../experiments/exchangeable_xor_blocks.py) · [Six-type controls](../experiments/diamond_wing_exchange.py) · [Probe controls](../experiments/permuted_cycle_body_edges.py)

    python3 -B experiments/exchangeable_xor_blocks.py
    python3 -B experiments/diamond_wing_exchange.py
    python3 -B experiments/permuted_cycle_body_edges.py
