# Writing a public SAT word after a rejected local walk test

[With a fixed uniform scan](what-a-fixed-site-walk-can-read-on-a-signed-sat-restriction.md), the branch rate changes after dephasing but every branch remains uniform inside a parity fiber. A connected signed example loses the ability to write the public answer.

**A final witness can come from a failed projection.** On the [expanding signed restrictions](the-cost-of-local-quantum-projections-between-noisy-sat-temperatures.md), start with the attainable hot state. A polynomial sequence of measured controlled local walk powers can end at any specified exterior word with inverse-polynomial probability. Even the very first useful outcome is rare. Its full probability on the two actual endpoint weights is about one in 98 million. It supplies a way to read and change sites using the walks.

On the support-preserving unate subfamily we obtain the target from the numbered formula, and the final readout passes the original verifier on both layouts. The prior classical method already returns this word. The new result concerns the power of the permitted walk operations. Finding a target on all YES inputs, preparing the full cold distribution and achieving this transfer with a single fixed kernel remain open.

## Which operations are used

Use the original $N$ exterior sites and retained $m$ signed row tests. Their error count $E$ gives the amplitude state proportional to $`w^{E/2}`$, with $`w=e^{-\beta}`$. Use the [genuine hot initialization](surviving-signed-sockets-at-the-last-noisy-sat-cell.md) at $`w_h=w_{2777}`$ and end at $`w_c=w_{2778}`$. Grant the joint typical event in the [cut estimate](the-cost-of-local-quantum-projections-between-noisy-sat-temperatures.md#same-received-problem-a-cut-within-one-group). It makes the hot mass on one low-loss sector exponentially small. [Stopping immediately](observation-noise-moves-the-full-named-sat-witness-transition.md#on-which-of-these-words-does-the-original-verifier-pass) also gives exponentially small native passage on this family.

Allow selection of a reversible walk at the current temperature. Each kernel changes at most one specified bit. It may read the rows meeting that bit and use one other specified bit, possibly distant, as an enable condition. The controller can measure, record outcomes and choose subsequent controlled powers. All operations on the system before final readout occur through these powers. The controller does ordinary computation on the public input. There is no claim for spatially local control or for filters restricted to the all-positive branch.

Grant [the incoming-state angle estimate and its retained-work test](the-angle-cost-of-repeatedly-measuring-a-gibbs-cut.md). On replay the five-step example gives summed error $`3.12503566`$ and actual all-yes mass $`.00741577149`$. At 62 steps that mass is $`1.06386438\cdot10^{-20}`$. Neither number controls the mass that a different procedure can move into the final passing sector.

### A degree-one site in the received restriction

Find a leaf $`\ell`$ by counting incidences after the registered pruning. Such a site exists with high probability even fixing the successful full socket geometry. Each exterior degree is $`D=3571320`$ among $`P=59522N`$ rows, each with 60 distinct sites. Before pruning, the chance of degree one in the uniform sample of $`\lceil1.04N\rceil`$ rows tends to $`Dc(1-c)^{D-1}`$, where $`c=1.04/59522`$. This is a positive constant, albeit very small.

Given the unique row through a particular site, the remaining draws come from $`P-D`$ rows. Each other site on that row has mean additional count at most $`62.400001`$ for large $N$. With $`a=62.400001`$, the chance any of the other 59 sites gets at least 128 more draws is at most

```math
 59\exp(128-a-128\log(128/a))\lt 2.1\cdot10^{-10}.
```

Indeed the factorial moments of a hypergeometric count are bounded by powers of the mean, giving the Poisson generating function upper bound at positive argument. Thus the expected number of surviving degree-one sites is linear. Exchanging two raw indices changes at most 120 site counts. Only these sites can cross the pruning threshold, affecting at most $`120\cdot129+2`$ rows and hence at most 60 times this many final degrees. The bounded-difference estimate for exposure without replacement proves the claim. The sign flips do not change these counts.

## One controlled cube on clean work

For each fixed assignment off a selected site let $v$ be the conditional amplitude vector, the normalization of $`(w^{E_0/2},w^{E_1/2})`$. Write $d$ for a unit vector perpendicular to it. On enabled fibers take the lazy kernel $`K=(I+H)/2`$, where $H$ redraws the site from this conditional law. Disabled fibers hold. Let $`T|x\rangle=\sum_y\sqrt{K(x,y)}|x,y\rangle`$, let $S$ exchange registers, and put $`U=S(2TT^\dagger-I)`$. Use the ordinary row loader and its inverse to express this walk with zero initial work.

On an enabled fiber $`T^\dagger ST=(I+vv^\dagger)/2`$. The walk fixes $`Tv`$, takes $`Td`$ to $`STd`$ and takes $`STd`$ to $`STd-Td`$. Hence $`U^3Td=-Td`$. Disabled loads are fixed. After unloading, a Hadamard test of the controlled cube measures the projection onto all enabled difference rays, with work returned clean on both outcomes. The other outcome measures its exact complement.

These walks may have multiple stationary directions. If irreducibility is required, mix each kernel with mass $`\eta`$ of the all-site random-scan lazy heat bath at the same weight. Use the true combined transition probabilities. The change of the load isometry in norm is at most $`\sqrt{2\eta}`$ by the classical square-root bound and orthogonal first registers. The projection onto its image changes by at most twice this. Telescoping three steps and comparing the loaded ideal output, which returns clean, costs $`O(\sqrt{\eta})`$ per test. This comparison needs no bound on arbitrary extensions of the loader off clean inputs.

## The actual path mass

In each leaf fiber order the states by satisfaction then failure of its only row. The amplitude direction at step $j$ is $`(\cos\theta_j,\sin\theta_j)`$ for $`\theta_j=\arctan\sqrt{w_j}`$. Here $j$ indexes a mesh between the two endpoint temperatures, with $`w_0=w_h`$ and $`w_n=w_c`$. The basis order can depend on the other bits. Test the leaf at each destination, retaining both outcomes. The initial direction is positive. Given either direction, the probability of changing it at step $j$ is $`q_j=\sin^2(\theta_j-\theta_{j-1})`$, independent of those bits. Consequently the final difference outcome has unnormalized mass

```math
 Q_n=\frac{1-\prod_{j=1}^n(1-2q_j)}2,\qquad
 Q_1=\frac{(\sqrt{w_h}-\sqrt{w_c})^2}{(1+w_h)(1+w_c)}
 \simeq 1.01796426\cdot10^{-8}.
```

On every monotone mesh the sum of the $`q_j`$ is at most $`(\theta_0-\theta_n)^2\lt10^{-6}`$ and at least $`4(\theta_0-\theta_n)^2/(\pi^2 n)`$ by the sine chord and Cauchy–Schwarz. Retaining just the histories with one change already gives

```math
 Q_n\ge (1-\sum_j q_j)\sum_j q_j\ge Q_1/(3n).
```

This includes the [original fine grid](exchanging-named-words-across-the-noisy-sat-temperature-transition.md#a-conditional-fine-grid-operation) in inverse temperature. At 2,048 steps the last-change-only history with all preceding outcomes positive has mass $`2.42545\cdot10^{-15}`$, while all odd histories have mass $`4.97053\cdot10^{-12}`$. A full initial dephasing actually raises the one-jump trigger to $`(w_h+w_c)/[(1+w_h)(1+w_c)]\simeq .04443571`$. This use of the rejected outcome needs no advantage from initial coherence.

## From the difference outcome to the verified word

Abort on the final positive outcome. On the retained branch each data bit other than the leaf can be read by enabling a leaf test precisely when that bit is one. The two outcomes report the bit without altering the leaf difference direction within each surviving fiber. After these reads the data are classical. No coherent preservation of an unknown superposition is needed.

To change data bit $i$, fix all other data at their current values. Work in the four-dimensional space of $`i,\ell`$. Let $`u,v`$ be the old and desired leaf difference rays with $i$ fixed respectively to its old and desired value. Let $g$ be the difference ray of $i$ with the leaf fixed at the desired final leaf bit. Each of the three ray projections is exactly one of the enabled tests above. Transfer from $u$ to $g$, then from $g$ to $v$.

For a move between two rays of squared overlap $p$, measure the destination. After each failure measure the starting ray, keep either outcome, then measure the destination again. The state stays in the two-ray span. A destination failure always leaves the perpendicular ray there, so the probability of another failure after the intervening test is $`p^2+(1-p)^2`$. At cap $k$ on destination tests the full success mass from a unit start is

```math
 R_k(p)=1-(1-p)(1-2p(1-p))^{k-1}.
```

Charge exhaustion as an abort. The overlap is a product of two squared coordinates. Pruning bounds the energy change by 128, and at the leaf by one. Thus $`p,1-p\ge w_c^{129}/4\gt2^{-740}`$, using $`w_c\gt1/50`$. For the complement bound it suffices to bound one squared coordinate away from one. Since $`2p(1-p)\ge\min(p,1-p)`$, take

```math
 k=1+\lceil2^{740}\log(2N/\epsilon)\rceil .
```

Conditional on the trigger, all at most $`2N`$ moves succeed with probability at least $`1-\epsilon`$. Measuring the leaf then gives the prescribed bit with probability at least $`w_c/(1+w_c)\gt .0227`$. Even insisting on the exact specified word gives unconditional probability at least $`.0227(1-\epsilon)Q_1/(3n)`$ before numerical error. The cost per attempt is at most $`3(n+N+4Nk)`$ controlled walk steps, plus polynomial computation and the hot preparation. The huge constant matters for the controls below.

Choose total state and operation error below one quarter of this probability, dividing the gate allowance by the capped length. The initial approximation is exponentially good on the typical event. Conditional energies, the two-outcome loaders, and even the mixed loaders with $`O(N)`$ outcomes per row can be computed reversibly to the required polynomial bit precision. Select $`\eta`$ by the same telescoping budget if using the mixed kernel. Keep distinct classical control records or discard them after use, resetting only fresh work. No free postselection or uncontrolled repetition is needed. Inverse-probability repetition with fresh preparations gives constant success with a polynomial worst-case cutoff on both signs.

### Which target is available

On the expanding unate signings take the permitted support-preserving trim, distinct old triples, repetition length at least four and the ordered numbered native layouts. Use [the received unate inverse](charged-small-piece-cuts-on-expanding-five-occurrence-sat-inputs.md#a-word-recovered-from-the-same-expanded-clauses), including divisor trials, the signed gauges and connector completion. The true chart assigns each old variable its occurring polarity. The resulting evaluations give the honest clean word on the primary rows. Count connector rows adversarially. Under the same typical estimates the true exterior has total received loss below $`.0011m`$ and is inside the low sector $`E_*\le .011M`$ in the previously chosen group. Here $M$ counts its raw selected rows. Indeed the true group cost is at most $`(1/1025+2\cdot10^{-11})M`$ on the retained core, and overall the honest clean error and connector fraction are each below $`10^{-12}`$ before the noise and the small pruning allowance.

Try each candidate with a fresh capped attempt, preserving the true one in the list. This costs at most a polynomial factor even when a different chart also yields a perfect word. After measurement minimize the pivots, fill the private path bits and count the actual numbered clauses against the strict $`45P/16`$ threshold. On the exact true target the loss is zero. Changing the leaf affects at most $D$ old rows and one retained test, also acceptable for large inputs. Even if only the true exact target is credited, an inverse-polynomial amount of final mass reaches the low sector from a hot initial state of exponentially small mass there. Failure at the trigger and failure while writing have both been charged. The algorithm may decline when no leaf or valid chart is found. It checks any returned word on the input itself.

The classical chart already solves this particular family without quantum operations. This calculation excludes a general final-passage obstruction based solely on locality of the changed sites under the stated controls. It does not provide the missing all-YES computation.

## A finite clock check on the two printers

[The executable test](../experiments/writing_a_public_sat_word_after_a_local_walk_rejection.py) at `b0f772640` recovers both permuted layouts, 38,760 and 51,000 clauses. Its small source has 68 pivots and 61 exterior sites. A majority parity on each repeated exterior pair followed by propagation supplies the target from the clauses. Both possible final leaf bits have literal loss zero at cutoff $`191.25`$. The 64 retained measurements comprise 63 copies of mask $A$ and one mask $B$ replacing one site by the leaf. We compare clean signs and a deliberately atypical 31 reversed copies of $A$. This is a repeated-mask control, separate from the growing expander event.

The two independent checks give an exact hot initialization by preparing two tilted syndrome bits, 59 uniform bits and solving the independent pivots reversibly. Summing the two syndrome parities and four pairs of bank costs over the 29 disjoint exterior pairs and one three-site component gives direct hot passage about $`.47318779`$ in the measured orientation. The direct draw is cheaper on these controls.

For the full transfer, put the leaf provisionally at its desired bit. Let $`a,b`$ be the two syndromes relative to the target and $j$ the number of flipped copies. The energy is $`e(a,b)=b+j+(63-2j)a`$. Sum backwards through the 60 writes from $`(0,0)`$. A bit already correct has weight one. The other predecessor has $`c=1-a`$, $`d=b\oplus B_i`$. With $`W=w_c^{e(a,b)}`$, $`V=w_c^{e(c,d)}`$, multiply its weight by

```math
 R_k\left(\frac{w_c^{1-d}}{1+w_c}\frac{W}{W+V}\right)
 R_k\left(\frac{w_c^{1-b}}{1+w_c}\frac{V}{W+V}\right).
```

These are the two actual overlaps. Sum the initial data with weights $`w_h^{e(a,0)}`$, since the leaf normalization cancels, then divide by $`2^{59}(w_h^j+w_h^{63-j})`$. This counts every data word and all retry outcomes. Outward rounding at 896 bits gives intervals of width below $`10^{-40}`$. Conditional completion after the trigger satisfies the following bounds on both layouts.

| Destination tests per move | Clean | 31 flips |
| --- | --- | --- |
| One | $`\lt 2\cdot10^{-18}`$ | $`\lt 2\cdot10^{-18}`$ |
| One million | $`\lt 2\cdot10^{-18}`$ | $`\gt 1-10^{-9}`$ |
| $`2^{400}`$ | $`\gt 1-10^{-25}`$ | $`\gt 1-10^{-25}`$ |

Multiply by $`Q_1`$ for the actual one-jump pass mass. The large clocks were evaluated by interval exponentiation. The checker also realizes 40 full row-loader cubes including both guard polarities and compares 336 unnormalized retry histories against the formula.

[Lean 4.19](../lean/ColdWalkLeaf.lean) at `72dd944a2` checks the two-vector cube identity, repeated failure factor and finite one-change bound. Run `lean --trust=0 lean/ColdWalkLeaf.lean` with mathlib on the search path. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The walk implementation, target acquisition and asymptotic input estimates are separate arguments. A clean signed archive reproduced these checks and the earlier retained-work examples.
