# The cost of local quantum projections between noisy SAT temperatures

[Final mass on a rejected branch](writing-a-public-sat-word-after-a-rejected-local-walk-test.md) can reach a verified computed answer from the actual hot start. A selectable local kernel with one enabling bit suffices when intermediate accuracy is dropped. It still needs the target from the input and gives no cold distribution.

[The nonlocal affine update](a-nonlocal-affine-reflection-at-the-noisy-sat-projection.md) can change linearly many sites. Its hard subset still distinguishes the energy phases, yielding the required near invariance on the centered cut vector even for suitable adaptive thinnings. Its first reflected site draw at the true adjacent input has an efficient classical comparison.

**A polynomially fine temperature path still encounters an exponentially slow local walk.** On a growing family of the original noisy YES restrictions, the stationary probability of an intermediate received loss in one fixed group of equations is exponentially small throughout the entire interval. At a balanced cut this gives an exponentially small spectral gap. There is a second obstruction even if one asks for good yes branches only on the **actual preceding Gibbs states**. The sum of their trace-norm errors is bounded below by $`49/400-o(1)`$ for phase filters using polynomially many local walk steps. It cannot be made arbitrarily small by subdividing the interval.

Grant [the supplied-projector path](exchanging-named-words-across-the-noisy-sat-temperature-transition.md#a-conditional-fine-grid-operation) at `8fd9996d9`, including its two endpoint estimates. The path is a quantum annealing procedure by successive projections, as in [Somma, Boixo, Barnum and Knill](https://doi.org/10.1103/PhysRevLett.101.130504). We test implementing each projection by phase detection on a reversible walk at the destination temperature. Our estimate covers controlled forward and inverse powers, with arbitrary processing of the control registers. It leaves general quantum preparation, other operations on the system and direct constructions of passing words open.

## Same received problem, a cut within one group

Use the [signed five-use expander family](charged-small-piece-cuts-on-expanding-five-occurrence-sat-inputs.md#a-genuine-old-source-and-its-two-clause-distribution) with a satisfying signing, for example its unate controls. Take the original complete ordered bank reduction with the permitted small rounding, deletion and collision errors, independent signed sockets, separated repairs, $N$ named exterior sites and lift size $L$. Select $`\lceil1.04N\rceil`$ full rows without replacement and prune rows touching a site of selected degree above 128. Flip retained right sides independently with probability $`q=1/1025`$. For the surviving $m$ rows let $E$ count received errors. Use the positive normalized amplitude vector $`\psi_\beta`$ of the named Gibbs law $`\pi_\beta(x)\propto e^{-\beta E(x)}`$. The interval runs from the exact hot weight $`w_{2777}=3124503/134217728`$ to $`w_{2778}`$ with $`\beta=-\log w`$. We work throughout on a joint typical event as in [the original noisy comparison](observation-noise-moves-the-full-named-sat-witness-transition.md), intersected with the successful main print.

A group here is all core stars on **one subset of distinct old copies** used in the outer repetition. The fixed number of copies and repetition length give constantly many such groups, each of positive fixed mass. Their old right scopes include the copy names. Different groups therefore use disjoint exterior types. Signed socket matching and the repairs preserve types. Keep all connectors, treating their rows separately. Let $`M=\Theta(m)`$ count raw selected core rows in the chosen group. Let $`E_*`$ count the errors on its **retained** rows only. This counts real received sign failures. Even the group membership can be private to the proof.

The honest clean error fraction in the full system is at most $`30\cdot 2^{-50}`$. Choose a group before sampling with core fraction at most $`10^{-12}`$ of clean errors, possible by averaging. Use the cut

```math
 A=\{E_*\le .011M\}.
```

We will show, simultaneously along the full interval,

```math
 \pi_\beta\{.008M\le E_*\le .014M\}\le e^{-10^{-6}M},
 \qquad \pi_{\beta_h}(A)+\pi_{\beta_c}(A^c)=o(1). \qquad (1)
```

The result needs no synchronization of the different outer-copy groups. We do not deduce suppression of the same interval for the **sum** of their energies. Nor do the old endpoint estimates alone give a uniform bound. The log spacing exceeds .00135, so even the change of a single $`.01m`$ error exponent can exceed both endpoint tail rates.

## Keeping the actual layouts

We give the accounting to apply the [noisy cloud estimate](observation-noise-moves-the-full-named-sat-witness-transition.md#on-which-of-these-words-does-the-original-verifier-pass) to this group. As there, a cloud consists of the named clones of one exterior type. An irrelevant common site translation may be removed in the analysis, leaving constant clean right sides across copies of each base star.

* Write $`D=3571320`$, $`c=1.04`$. For each core star type $i$ with $L$ copies, its raw count $`M_i`$ divided by $`60L/D`$ is within $`10^{-11}`$ of $c$, with high probability. This follows by concentration for sampling without replacement and the polynomial number of types. Extend the flips to the entire selection. Their empirical fraction in each type is within $`10^{-11}`$ of $q$ by the same argument. These events can be taken before the matching.
* At each connected component of the unjoined printer at most two joins are incident. There are at most $`31^2`$ connector stars per join with at least $`2\cdot31^2/\eta`$ core repetitions, $`\eta=2^{-48}`$, or one with $`2/\eta`$. This gives at most $`2\eta`$ as the ratio of incident connector stars to core stars even within the group, including the paired sign copies. The number of incident selected connector rows is below $`10^{-12}M`$ on the count event. Their actual factors lie in $`[w,1]`$ and so cost at most $`4\cdot10^{-12}M`$ in log comparisons at any boundary condition. This bound does not require deleting them or assuming independence.
* For clouds $v$ in this group put $`n_v=Ld_v/D`$, with $`d_v`$ including connector positions. Their sum $`N_*`$ differs from $`M/c`$ by less than $`10^{-10}M`$. All socket pairs remain independent uniform permutations by signed type before repairs. By the [exposure and repair estimates](surviving-signed-sockets-at-the-last-noisy-sat-cell.md#expose-the-retained-socket-counts-before-their-bijections), each base group loses at most $`10^{-8}`$ of its selected rows before repairs, and repairs change $`o(L)`$ masks or pruning decisions overall. Thus upper bounding a retained weight by the raw pre-repair weight costs at most $`(4\cdot10^{-8}+o(1))M`$ in logarithms throughout the slightly extended temperature range below.

Fix an assignment outside the group's clouds. Denote the log partition per raw selected group row by the log of the **uniform-site mean** over the group divided by $M$, cancelling factors from rows wholly outside and including any incident connectors. Set

```math
 \ell(\beta)=\log((1+w)/2),\qquad
 g(\beta)=-q\beta-\ell(\beta),\qquad
 d(\beta)=g(\beta)-(\log2)/c .
```

The conditional log partition per row is at least

```math
 \ell(\beta)+\max(0,d(\beta))-10^{-9}. \qquad (2)
```

For the first lower bound use the [independence of the hard subset](observation-noise-moves-the-full-named-sat-witness-transition.md#what-an-affine-draw-needs-from-its-hard-equations) through cell 2903. A Bernoulli subset of the core's retained rows is independent with probability $`1-o(1)`$, by restriction from all rows and monotonicity. On independence its normalized contribution is one. Replacing the number of retained rows by $M$ only weakens this lower bound. The second lower bound uses the honest core assignment with at most $`(q+2\cdot10^{-11})M`$ received failures, by the two count estimates and preservation of its bits on same-type switches. Charge its uniform-site mass $`2^{-N_*}`$ and the connector allowance. These two comparisons give (2) simultaneously.

## A price for mixed stars

For a fixed assignment use absolute bit bias $`y_v`$ on each cloud. Let $H$ denote binary entropy in natural logarithms and $`I(y)=\log2-H((1-y)/2)`$. Under uniform site bits a given vector of signed counts costs at least $`\sum_v n_v I(y_v)`$ in the negative log probability. For this fixed word under independent placement, write $a$ for the clean signed parity mean on a row, so $`|a|=\prod_{i=1}^{60}y_i`$ using its incident types. After dividing out $`e^\ell`$, the placement factor per row, geometrically averaged over the prescribed flips in this base type, is bounded using

```math
 f(a)=(1+ta)^{1-q}(1-ta)^q,\qquad t=(1-w)/(1+w),\qquad
 f(1)=e^g=1+\tau .
```

Replacing the empirical flip rate by $q$ costs at most $`4\cdot10^{-11}`$ per row. For $`0.999w_{2778}\le w\le1.001w_{2777}`$, we have $`.94\lt\tau\lt .95`$, $`2f'(1)\gt1`$ and $`f'(0)\lt1`$. The concavity of this weighted geometric mean gives monotonicity on the interval of parity means. On $`u\in(0,1]`$, $`2u f'(u)\ge f(u)-1`$, so $`(f(u)-1)/\sqrt u`$ is nondecreasing. Thus $`f(a)\le1+\tau\sqrt{|a|}`$.

Set $`z_i=\tau y_i^{30}`$. Hölder bounds $`\log(1+\prod_i z_i^{1/60})`$ by the mean of the $`\log(1+z_i)`$. A star having a low endpoint $`y_i\le .1`$ and high endpoint $`y_j\ge .97`$ saves **at least .005** in this log bound. Combine their two terms first, replacing that pair in Hölder by $`1+\sqrt{z_i z_j}`$ at weight $`2/60`$. The saving is at least

```math
 \frac{\log(1+.94\cdot .97^{30})-2\cdot .1^{15}}{60}\gt .005 .
```

After summing, the contribution per incidence apart from this saving is

```math
 J(y)=\log(1+\tau y^{30})-I(y)/c .
```

This uses the mean over core slots of the original complete tuples. Replacing raw counts by that mean costs less than $`10^{-10}`$ per row. Extra cloud sockets from connectors only increase the entropy cost. For $`y\lt.97`$, $`J(y)\le-.05 y^2/c`$ since $`I(y)\ge y^2/2`$ and $`1/2-c\cdot.97^{28}\gt .05`$. For $`y\ge.97`$, writing $`z=(1-y)/2`$, we have $`J(y)\le d+5\cdot10^{-11}`$. Indeed on $`0\le z\le.003`$ the derivative of $`c\log(1+\tau(1-2z)^{30})`$ is below $`-24`$ and $`H(z)-24z\le\log(1+e^{-24})`$. On $`[.003,.015]`$, use $`H(.015)`$ and $`1-2z\le.994`$ to get $`J(y)\le d`$.

Let $`\gamma,r`$ be the core slot fractions of high and intermediate biases respectively. Let $b$ be the fraction of core stars having both a low and high endpoint. For a prescribed vector of cloud counts the expected contribution to the uniform-site mean thus has log per row at most

```math
 \ell+\gamma d-.00048r-.005b+10^{-7}. \qquad (3)
```

More precisely use the expectation with the good pruning and repair event as an indicator. Dominate by the raw weight with its pruning allowance, then drop the indicator. Conditioning independent placements to the exact count at the mode of every signed pool gives the true matching law at cost $`\exp(o(L))`$. The count vectors themselves also number $`\exp(o(L))`$. The displayed allowance covers these terms, (2)'s error if taking a ratio, and the errors above for sufficiently large inputs. It is valid to use a raw weight upper bound independent of all assignments outside this group. Thus no union bound over the outside assignments is needed.

## Why dilution across clouds does not fill this interval

The [true pair distribution on the expanding source](charged-small-piece-cuts-on-expanding-five-occurrence-sat-inputs.md#actual-multiplicities-and-the-price-threshold) supplies a quantitative cut bound. For the old clause-by-variable incidence $B$, let $`K=BB^\top/15`$. Its norm off constants is at most $`(6+4\sqrt2)/15\lt .8`$. Consider the first exterior endpoints of a prescribed row in each bank. In the ideal draw, conditional on these clauses the entries of the first right tables and their initially independent indices are independent uniform choices. With the copies in canonical order the two clause vectors have transition $`K^{\otimes u}`$, where $u$ is the repetition length. For $F$ the conditional probability of a high site given one vector, and $`a=\mathbb EF`$,

```math
 \Pr[\text{first high, second outside high}]
 =a-\langle F,K^{\otimes u}F\rangle
 \ge .2a(1-a).
```

Indeed $`0\le F\le1`$ and the norm bound tensorizes by positivity. The ideal marginal of every slot agrees with that of this first endpoint. The second table in an individual row is a signwise translate of a uniform table by the independent test pattern, hence also uniform after folding.

Use the stated fine precision of that comparison or finer, including at least $`2^{42}`$ indices. The direct row variation bound there is $`h=3e+5e/(1-e)`$ with $`e\le2^{-40}`$. The two rows cost at most $`5h+6/J_0+4e`$ with $`J_0`$ indices, including the shared pivot and distinct-index requirement. These estimates apply within the fixed subset of copies since the collision and relative rounding bounds apply there, and pivot trimming is internal to it. Whole-star sign reversal preserves all memberships. Thus the error is below $`10^{-6}`$ for the joint test and for each marginal. In particular $`|a-\gamma|\le10^{-6}`$. If $`.2\le\gamma\le.8`$ and $`r\le.01`$, subtracting the possible intermediate endpoint gives $`b\gt.02`$. If $`r\gt.01`$, the intermediate cost alone exceeds $`4.8\cdot10^{-6}`$. In either case (3) is strictly below (2) by more than $`4\cdot10^{-6}`$ after allowances.

When $`\gamma\lt .2`$ apply (3) at $`\beta+s_0`$, $`s_0=.00099`$, charging $`s_0\cdot.014`$ for moving the numerator back on $`E_*\le.014M`$. When $`\gamma\gt .8`$ use $`\beta-s_0`$, subtracting $`s_0\cdot.008`$ on $`E_*\ge.008M`$. Both lie in the extended range. In that range

```math
 .0225\lt-\ell'\lt .023,\qquad .0216\lt d'\lt .022 .
```

Compared to (2) at the actual weight, use $`\gamma d\le\max(0,d)`$. The respective savings before allowances are at least

```math
 .00099(.0225-.2\cdot.022-.014)=.000004059,\qquad
 .00099(.008+.8\cdot.0216-.023)=.0000022572 .
```

This also applies at the endpoints. For the remaining extreme in each endpoint test, $`d(\beta_h)\lt-.000021`$ and $`d(\beta_c)\gt.0000079`$, so (3) directly suppresses high $`\gamma`$ at the hot end and low $`\gamma`$ at the cold end.

We have uniform conditional upper bounds on the unwanted masses by random variables with expectations at most $`\exp[-2\cdot10^{-6}M]`$ for sufficiently large inputs, absorbing the finite union. Take Markov on a mesh of spacing at most $`1/m`$ with linearly many points, to rate $`1.5\cdot10^{-6}`$. Moving within a mesh interval changes a Gibbs probability by a factor at most $e$ because $`0\le E\le m`$. This proves (1). The conclusion is conditional on the usual joint typical instance events. The exponential bound after conditioning is a probability over a Gibbs word, not a bound on every possible layout.

## From the stationary cut to a quantum walk

Consider a reversible Markov matrix $`P_\beta`$ on named words, stationary for $`\pi_\beta`$, making moves that change $`E_*`$ by at most $`.003M`$. Changing up to $`.003M/128`$ sites suffices. Its stationary one-way flow $`\Phi_\beta`$ across $A$ is at most $`B_*=e^{-10^{-6}M}`$ by (1). For $`p_\beta=\pi_\beta(A)`$, the Rayleigh quotient on the centered indicator bounds the usual spectral gap by $`\Phi_\beta/[p_\beta(1-p_\beta)]`$. Some point has $`p_\beta=1/2`$ by continuity. Even on a mesh of log spacing at most $`1/m`$, the first point above half has odds between 1 and $e$ by comparing unnormalized weights on both sides. This gives a mesh gap below $`6B_*`$.

For instance use the lazy single-site heat bath with probability

```math
 P_\beta(x,x^{(i)})=\frac{1}{2N}
       \frac{\exp(-\beta E(x^{(i)}))}
       {\exp(-\beta E(x))+\exp(-\beta E(x^{(i)}))}
```

and a hold for the remaining mass. Here $`x^{(i)}`$ flips site $i$. The row isometry $`T|x\rangle=\sum_y\sqrt{P_\beta(x,y)}|x,y\rangle`$ is implementable on zero ancillas by computing the at most $`N+1`$ weights from the received rows and loading the normalized amplitudes by prefix rotations. The site index is erasable from the two names of the words. Computing energy differences, rotations and their inverses costs polynomial work in the input size and precision bits on **both** signs. A walk step in arc space is

```math
 U=S(2TT^\dagger-I)
```

with $S$ swapping endpoints. Equivalently conjugate by the row loading unitary so that inputs and intended outputs are ordinary site states with zero work. Write the following vectors in arc space, suppressing $T$.

The state $`\psi_\beta`$ is fixed by detailed balance. Its centered part $`D_\beta=({\bf1}_A-p_\beta)\psi_\beta`$ satisfies

```math
 \|(U-I)D_\beta\|^2
 =\sum_{x,y}\pi_\beta(x)P_\beta(x,y)
        ({\bf1}_A(x)-{\bf1}_A(y))^2
 =2\Phi_\beta.
```

This identity exhibits a near-fixed direction seen by the actual incoming state. It avoids assuming a cost from a sufficient phase-estimation upper bound.

## Pricing the incoming states themselves

At each destination $`\beta_j`$ allow any instrument made of controls and controlled forward or inverse walk steps at that temperature, with control-only gates between them. Include phase estimation, ancilla processing and measurements by dilation. Charge a power by the number $`T_j`$ of walk steps it uses. Retain the system and its clean work space for the test, undoing the row loading. The control starts fresh. Denote the actual subnormalized yes output by $`\rho`$, on input $`u=\psi_{\beta_{j-1}}`$. The intended output is $`a^2|\psi\rangle\langle\psi|`$ with $`\psi=\psi_{\beta_j}`$ and $`a=\langle\psi,u\rangle`$. Write $`\epsilon_j`$ for the trace norm of the difference.

Write $`p_j=p_{\beta_j}`$, and $`p_*`$ for the cut probability at the midpoint of this step. Put $`r=p_j-p_*`$. Then $`\langle D,u\rangle=-ra`$, by multiplying the two square-root Gibbs densities. The destination vector is fixed exactly, and the walk changes $D$ in norm by at most $`\sqrt{2B_*}`$. Consequently, writing $`h=\langle\psi|\rho|\psi\rangle`$,

```math
 \left|\langle D|\rho|\psi\rangle+rh\right|
 \le T_j\sqrt{2B_*}.
```

To see this, contract the system output against $`\psi`$. The resulting control vector is exactly $a$ times the yes control vector with walks replaced by identities. Against $D$ it is $`-ra`$ times that vector up to the displayed norm error, by telescoping on the output bra. Taking the inner product gives the bound. It also holds for different controlled walks in ordinary site coordinates sharing the two estimates.

Now $`D+r\psi=({\bf1}_A-p_*)\psi`$ has norm at most one. Test the trace error against this vector and $`\psi`$. The ideal matrix element is $`ra^2`$. For a uniform step size $`s\le1/m`$ the [overlap estimate](exchanging-named-words-across-the-noisy-sat-temperature-transition.md#a-conditional-fine-grid-operation) gives $`a^2\ge e^{-1/2}\gt1/2`$. Hence

```math
 |r|\le 2(\epsilon_j+T_j\sqrt{2B_*}). \qquad (4)
```

Even if the other components switch at different temperatures, no monotonicity of the cut is needed. Differentiate the finite Gibbs law using **total** energy. Then

```math
 |p''_\beta|
 =\left|\mathbb E_\beta[({\bf1}_A-p_\beta)(E-\mathbb E_\beta E)^2]\right|
 \le\mathrm{Var}_\beta E
 =-\frac{d}{d\beta}\mathbb E_\beta E .
```

Integrating against the triangle kernel of height $`s/2`$ on each step gives

```math
 \sum_j |p_j-2p_*+p_{j-1}|
 \le \tfrac{s}{2}(\mathbb E_h E-\mathbb E_c E)\le\tfrac12 .
```

By (1) the endpoint change is at least $`99/100`$ for large inputs. Summing (4) and the second differences therefore proves

```math
 \boxed{\sum_j \epsilon_j +\sqrt{2B_*}\sum_j T_j\ \ge\ 49/400.}
```

In particular the local phase method cannot supply the stipulated projections with vanishing total error at polynomial cost, even for the actual uniform mesh and the actual preceding states. Polynomially many gates at sufficiently small inverse-polynomial error change this lower bound by $`o(1)`$. The conclusion concerns realizing the individual instruments. It does not exclude a different sequence that succeeds at the final test despite large individual errors.

## Original verification and controls

The [genuine hot preparation](surviving-signed-sockets-at-the-last-noisy-sat-cell.md) already has bounded polynomial cost on both signs and exponentially small state error on typical inputs. Stopping there gives exponentially small native passage even with retained-profile repair. Supplying ideal projections at the stated mesh would give joint all-yes probability at least $`e^{-1/2}`$ from the ideal start. At the cold endpoint the original optimized word on either native layout then passes except with exponentially small probability on typical good YES inputs. The usual trace and instrument errors subtract from that **joint** guarantee. A verified word must still be checked on the actual clauses. Dephasing the hot site register destroys this particular protocol even with the first projection supplied. At any site word $x$, comparison with all its bit flips bounds the maximum atom at weight $w$ by $`(1+w^{128})^{-N}`$, since changing $k$ sites costs at most $`128k`$. The first ideal yes probability on any diagonal state is at most this maximum for its destination.

The expanding YES family itself admits easy signings. The argument rules out an implementation with the claimed precision even there. It neither establishes a total SAT decision nor needs an unproved complexity assumption. The general middle band for unrestricted sources and efficient nonlocal projections remain unresolved.

[The checker](../experiments/local_walk_projections_inside_the_noisy_sat_interval.py) at `91fde21f9` uses rational logarithm enclosures, the 625 Latin incidence products and 120 fractional cuts. It checks 4,608 actual controlled powers on tiny signed parity schedules by applying the arc reflection and swap, including nonmonotone candidate cuts and asymmetric signs. These are finite matrix controls. On a six-spin complete graph with four equal parity copies per pair and a one-bit field, the cut separates words of weight less than three from the rest. A 64-step detector with yes branch $`(I+U^{64})/2`$ has trace error about 0.006805 at flow $`3.94\cdot10^{-20}`$ and hybrid cost $`1.80\cdot10^{-8}`$.

[Lean](../lean/LocalPhaseHalfSteps.lean) at `755c627fd` checks the real scalar implication (4) for the signed difference and the finite sum from the trace, walk, overlap, curvature and endpoint hypotheses. Replay `lean --trust=0 lean/LocalPhaseHalfSteps.lean` under Lean 4.19 with mathlib on the search path. `LocalPhaseHalfSteps.branch` and `LocalPhaseHalfSteps.total` use only `propext`, `Classical.choice` and `Quot.sound`. The estimates establishing the hypotheses are arguments above. The clean archive also reproduces [the earlier endpoint tests](../experiments/check_equilibrium_transport_across_noisy_sat_temperatures.py) and [the two native layout controls](../experiments/check_where_observation_noise_moves_the_named_sat_transition.py).
