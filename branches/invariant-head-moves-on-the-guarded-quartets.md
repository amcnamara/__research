# Invariant head moves on the guarded quartet path

On the connected quartet family an invariant update can choose the false heads it changes and charge the reverse choice exactly. In one homogeneous reference the critical radius is $`0.376989\,n`$ at $`\epsilon=2^{-356}`$, where $n$ counts heads. Below the strength-dependent critical fraction by any fixed margin, every invariant update schedule has exponentially small probability of passing the original verifier in polynomial time. Above it, one reversible update passes with probability $`1-e^{-\Omega(n)}`$. On the full physical law at each original fixed strength and every private order, a radius of $0.35n$ still fails over polynomial time, while $0.3775n$ suffices in one step.

## A crossing between Hamming shells

Take $`8\mid n`$ and the four signed suffixes $`(h_i,\pm z_i,\pm z_{i+1})`$ on a cycle. The $m=4n$ proper old clauses have loss $d$, the number of false heads, and pass exactly when $`d\lt n/4`$. Leave the shared bits untouched in the constructed moves. The switch starts at zero and all $2n$ old bits start fair. In the homogeneous reference the unnormalized mass at a decoded word is proportional to $`\epsilon^{n/8}`$ for switch zero and $`\theta^d`$ for switch one, with $`a=(1+\epsilon)/2`$, $`\theta=a^2\epsilon`$, and $`0<\epsilon\le2^{-356}`$. The guards and private helpers have been summed. [Literal family and weights](heat-bathing-the-decoded-word-after-summing-guard-helpers.md)

Use natural logarithms and $`H(t)=-t\log t-(1-t)\log(1-t)`$ with the usual endpoint values. The mass of switch-one shell $j$, relative to the total switch-zero mass, is
```math
        2^{-n}\binom nj\epsilon^{-n/8}\theta^j,\qquad
        f(t)=H(t)-\log2-\tfrac18\log\epsilon+t\log\theta .
```
Its log divided by $n$ is $`f(j/n)+O(\log(n+1)/n)`$ uniformly. The function is concave, with maximum at $`\theta/(1+\theta)`$. It is positive at zero and negative at $1/8$, since $`f(1/8)=H(1/8)-\log2+(\log a)/4`$. Let $`t_*`$ be its unique zero to the right of its maximum and put $`\alpha_*=1/2-t_*`$.

Suppose a crossing from zero to one edits at most $`\alpha n`$ heads with $`\alpha<\alpha_*`$. Choose $`t<1/2`$ with $`t>1/4`$ and $`t-\alpha>t_*`$. Until the first crossing or first cold visit to $`d\lt tn`$, the live law is dominated by the invariant unnormalized mass divided by the total cold mass. This holds initially with equality on the cold sector and propagates through every invariant kernel, also after deleting trajectories. The chance per step of the cold exit is bounded by a fair binomial lower tail. Every other exit ends in a switch-one shell $`j\ge(t-\alpha)n`$, whose total relative mass is at most $`(n+1)\exp[n f(t-\alpha)]`$. Both terms are exponentially small. A union bound covers polynomially many steps and restarts. The lower bound permits nonreversible kernels, exogenous schedules and arbitrary changes within the same sector.

For the upper bound take an integer $h$ within the radius. At switch zero select $h$ of the $d$ false heads uniformly, make them true and propose switch one. At switch one select $h$ true heads uniformly, make them false and propose switch zero. Stay if there are too few eligible heads. For a proposed forward pair let $j=d-h$. The forward Hastings ratio is
```math
 R(d,j)=\epsilon^{-n/8}\theta^j
       \frac{\binom d h}{\binom{n-j}h}
       =\epsilon^{-n/8}\theta^j\frac{\binom nj}{\binom nd}.
```
Use acceptance $`\min(1,R)`$ or $R/(1+R)$ and the reciprocal ratio in reverse. Either rule gives detailed balance for each pair. Under the fair initializer $`d/n\to1/2`$ exponentially outside fixed neighborhoods. For $`h/n\to\alpha\in(\alpha_*,1/2)`$ the log ratio per head tends to $`f(1/2-\alpha)>0`$ and $`j\lt n/4`$ with exponentially high probability. A larger allowed radius can use this same move. At $`h=\alpha_*n+O(1)`$ the one-step passing probability tends to $1/2$. The derivative of the log-shell exponent in $d/n$ is $`f'(t_*)-H'(1/2)<0`$. The binomial central limit theorem puts asymptotically half the mass on each side of an $`n^{1/4}`$ window about $n/2$. Beyond that window on the typical range the sign and divergence of the log ratio follow from its nonzero slope and the uniform $`O(\log n)`$ counting error. [Hastings](https://doi.org/10.1093/biomet/57.1.97)

At $`\epsilon=2^{-356}`$ the invariant cutoff is $0.376988954$. The state-selected conditional redraw without correction had cutoff $0.376750700$, and a block prescribed before observing the heads required $0.755617978$. The binomial ratio is the correction for choosing from the current errors. [Conditional redraws and fixed blocks](how-many-heads-must-cross-with-the-affine-switch.md)

## How the physical cold law changes when one old bit flips

Write $`M_y(x)`$ for the true unnormalized mass at one complete old word and switch value, summing all physical variables and helpers. For $y=0$ the reference mass summed over the two phases is a constant $`c>0`$ independent of $x$. We first prove bounded differences for $`\phi(x)=\log M_0(x)`$ on the uniform $2n$-bit cube.

Fix a phase and a complete helper word. Its syndrome has a positive expansion in connected sets of changed selectors and opened spacers. The host for individually specified edge parities has closed-neighborhood rate $`\zeta<1/8`$. For a physical site $v$ with rate $`r_v`$ (either $`\lambda`$ or $`\theta_{\rm sp}`$), the sum of the activities of all connected components containing $v$ is at most $`\sum_{s\ge1}r_v(4\zeta)^{s-1}\le2r_v`$. This also bounds the probability that $v$ is occupied in that phase after imposing the canonical majority. Removing the component of $v$ leaves an admissible support, including at a tied selector count. For each specified component its weight factors from the remaining ones. [Rooted-set sum and majority rule](physical-xor-tables-with-the-parents-supplied.md#weighted-incidence-at-the-original-strengths) · [Host and marked ratios at specified parities](observing-the-parity-of-the-physical-xor-outputs.md#summing-the-marked-physical-table)

Suppose two complete syndrome patterns of the same weight differ on at most $s$ edges. Their empty masses agree in each phase on this unsigned path. Exclude every mark in the work zones of those edges, including their incident spacers. All remaining terms are the same in the two sums. At a changed edge its unmarked reference parity factor is independent of its parents, and its normalized factor integrates to one even if another edge reads the same parent. In particular a parent pin outside the excluded zones can be marked. An edge zone has at most 120 selectors and $`1008a_{\rm rep}`$ spacers. By the union bound the retained mass is at least $`1-\delta_s`$ of each phase mass, for
```math
 \delta_s=2s w,\qquad
 w=120\lambda+1008a_{\rm rep}\theta_{\rm sp}
 \le120\,2^{-96}+\frac{1008}{102400(225/8)} .
```
Here the original quartet host satisfies $`D_0/a_{\rm rep}\ge225/8`$, $`D_0\kappa\le1/100`$, and $`\theta_{\rm sp}<\kappa/1024`$. Thus the ratio in either direction is at most $`(1-\delta_s)^{-1}`$ whenever $`\delta_s<1`$. This comparison uses the smaller fixed-syndrome host. [Printed strength and incidence bounds](sampling-the-guarded-quartet-physical-path.md#marked-coefficients-and-their-neighborhoods)

At switch zero, flipping a head leaves every first guarded clause true. It changes exactly four subset coordinates in each of four such clauses and preserves their total weight. Keep its helpers unchanged, giving $s=16$. Flipping a shared bit affects two neighboring quartets. Permute the four helper labels within each quartet by exchanging the two signs on the flipped suffix position. This bijection preserves the number of false guarded clauses, leaves all other packets alone and hence preserves the total syndrome weight. The two affected packets span $s=112$ edges. Sum the comparisons over these bijective helper words and both phases. Head and shared flips of $`\phi`$ consequently have absolute differences bounded by $`L_h<0.0114`$ and $`L_z<0.082`$, respectively. These constants follow from $`-\log(1-v)\le v+v^2/[2(1-v)]`$.

## A polynomial-horizon physical obstruction

Conditional on all the other old bits at switch zero, each head has error probability at least $`p=(1-\delta_{16})/(2-\delta_{16})>0.497`$. The same holds on every partially exposed head prefix. Coupling the successive heads with independent uniforms shows that their number of errors stochastically dominates $`\mathop{\mathrm{Bin}}\nolimits(n,p)`$ under the normalized physical cold law.

The initializer is fair. Let $`\mu=\mathbb E_{\rm fair}\phi`$ and $`\gamma=1/20000`$. Discard starts with $`\phi<\mu-\gamma n`$. Their probability is at most $`\exp[-2\gamma^2 n/(L_h^2+L_z^2)]`$, by bounded differences. The remaining initial law is dominated pointwise by $`2^{-2n}\exp(-\mu+\gamma n)M`$. This domination persists through every invariant update and after killing trajectories. If hidden variables are retained, initialize them from their true physical conditional at the supplied old word and switch. The same comparison then holds on full atoms.

Hoeffding's conditional moment lemma along the independent input bits gives $`\log\mathbb E_{\rm fair}e^\phi-\mu\le n(L_h^2+L_z^2)/8`$. Indeed each exposed-coordinate martingale increment has conditional range at most the corresponding difference bound. Therefore the probability per time of a surviving cold visit to $`d<0.475n`$ is at most
```math
 \exp\{n[\gamma+(L_h^2+L_z^2)/8-2(p-0.475)^2]\},
```
which decays exponentially even with the rounded constants above. To bound the first crossing from a surviving word, one can also use the original domination $`M/(2^{2n}c)`$, since every $`M_0(x)\ge c`$. Editing at most $0.35n$ heads lands at $`j\ge n/8`$. In either chart the switch-one to switch-zero atom ratio there is at most $`a^{n/4}\le0.51^{n/4}`$. The physical envelope adds $`F<\exp(0.08n)`$ in the numerator. This exit probability is again exponentially small. Every pass requires one of these exits, giving the polynomial-horizon bound. A proposal selecting a word from polynomially many such visits, followed by any completion retaining it, has exponential full relative second moment since the true conditional passes with probability at least $`1-2^{-6m}`$. [Original physical envelope and verifier](switch-crossings-under-the-physical-affine-evidence-law.md)

For a single update directly from the fair initializer the obstruction extends to $`h\le3n/8`$. The initial cold tail below $`(1/2-\xi)n`$ is exponentially small for any fixed $`\xi>0`$. A crossing from outside it reaches $`j\ge(1/8-\xi)n`$. Each chart satisfies $`f(1/8)<-0.08`$, so one can choose $`\xi>0`$ small enough at the fixed strengths that this tail still costs more than $F$. A cold-to-cold pass is covered by the preceding cold bound.

## An executable physical crossing

For the two candidate states, let $`R_{\rm phys}=[M_1(x')/M_0(x)]\binom d h/\binom{n-j}h`$. The lower physical mass contains both empty-chart terms and the upper physical mass is at most $F$ times their sum. Hence $`R_{\rm phys}\ge F^{-1}\min_b R_b(d,j)`$, where $`R_b`$ is the homogeneous formula at phase $b$. Set $`h=\lfloor151n/400\rfloor`$, or $`37.75\%`$ of the heads up to rounding. At $z=1/2-151/400=49/400$, every phase has
```math
 f_b(z)\ge H(49/400)-(142/400)\log2>0.08.
```
For the strict comparison one may use $`400^{400}4^{32}>49^{49}351^{351}2^{142}11^{32}`$ and $`e<11/4`$. Thus on an exponentially typical neighborhood of the initial shell the physical ratio is exponentially large. The Barker rule $`R_{\rm phys}/(1+R_{\rm phys})`$ accepts, and the resulting word passes, with probability $`1-e^{-\Omega(n)}`$.

The physical choice requires only four of the guarded-quartet charts. Fix all shared old bits and the head values of each candidate at its switch. Each quartet then has 16 allowable local words, corresponding to the four free helpers. Restrict its 32-entry table to these words and recompute its empty mass. The same marked coefficients and host bounds apply since all boundaries are supplied and the conditional quartet tables still factor. Multiply the two switch-one phase prefactors by $`\binom d h`$ and the two switch-zero prefactors by $`\binom{n-j}h`$. The exact vacancy-coin race and its canonical-majority test now return switch one with the required Barker probability. The same pair of weighted candidates is used in reverse. This implements an exactly invariant decoded kernel in expected polynomial bit time from either sector, using the printed path and the registered observations. The new decoded state can be completed by selecting its helpers from these restricted packet charts and filling the physical path at the resulting syndromes. The exact physical critical radius between the proved bounds over polynomial horizons remains open. [Full guarded-quartet construction](sampling-the-guarded-quartet-physical-path.md)

## Reproduction

Run `python3 -B experiments/invariant_head_moves_on_guarded_quartets.py`. The checker verifies 13,122 forward and reverse pair flows against the literal helper-summed clauses at two strengths. It checks 384 changes of a head or a shared bit in the emitted 56-coordinate quartet packets, and uses rational arithmetic for the physical constants. On a dispersed three-edge, two-copy miniature it independently contracts the printed color matrices and checks six constrained masses and three corresponding Barker probabilities against deterministic enclosures. It also draws an exact transition from each switch using the four-chart procedure. The all-size radius bounds follow from the inequalities above. [Implementation and checks](../experiments/invariant_head_moves_on_guarded_quartets.py)
