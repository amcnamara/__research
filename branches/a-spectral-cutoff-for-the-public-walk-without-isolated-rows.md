# A spectral cutoff for the public walk without isolated rows

**The two arc terms pass the correlated-phase check.** For the [long scan on the retained SAT rows](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md), an arbitrary diagonal phase can tie an isolated check to another component. The low-energy estimate at the adjacent weights still holds. In fact the spectral step requires only linearly many retained checks, bounded incidence and at most one shared site between distinct checks. They can all belong to one connected component.

The [independent check](../experiments/checking_both_arcs_and_the_cold_spectral_edge_on_retained_sites.py) uses all work outputs. The proof below gives an exponentially accurate cutoff for both terms. Transferring a passage bound still requires a short-time estimate for the chosen input phases.

## A component test

Let $N$ be the number of exterior sites. Count violated retained signed parity checks by $E$. The initial unit vector $`\psi`$ has amplitudes proportional to $`a^{E(x)/2}`$ at the [hot weight](../experiments/included_rows_at_one_common_sat_temperature.py) $`a=3124503/134217728`$. Let $b$ be the adjacent weight $`780069/33554432`$ or the same weight $a$. Given all bits but site $i$, let $`B_i`$ project onto the positive conditional amplitude vector at weight $b$. Write
```math
 h_i=I-B_i,\qquad H=\sum_i h_i,\qquad 0\le H\le NI.
```

On an isolated retained check of width 60 the two uniform parity states give a plane. Each $`B_i`$ of that check restricts to projection onto the normalized vector proportional to $`(1,\sqrt b)`$ in order of increasing loss. Thus the check contributes energy 60 with probability
```math
 z=\frac{(\sqrt a-\sqrt b)^2}{(1+a)(1+b)}
```
on the hot state before phasing. At the adjacent weights $`z\gt1.01727\cdot10^{-8}`$. Let $J$ sum all terms on $s$ such components. For any diagonal unitary $V$,
```math
 \langle V\psi,e^{-H}V\psi\rangle
 \le\langle V\psi,e^{-J}V\psi\rangle
 \le\langle\psi,e^{-J}\psi\rangle
 =(1-z(1-e^{-60}))^s .
```
The first step uses the commuting positive complement. The second uses entrywise nonnegativity of the exponential, obtained by extracting the scalar and expanding the sum of the $`B_i`$ in a power series. Only after removing $V$ do we factor the input. At equal heat, $`V=I`$ instead gives a stationary state.

## A conditional test with no component assumption

Suppose $`m\ge cN`$ for a fixed $`c\gt0`$, each retained row has 60 sites, each site has at most 128 retained incidences and distinct rows meet in at most one site. Signs are arbitrary. We will obtain exponentially small squared mass below $`\delta N`$ for some fixed positive $`\delta`$ in either case below.

- At the adjacent weights use any diagonal phase.
- At equal heat use $`e^{i\pi E/4}`$ times any product of single-site phases. Both results allow mixtures, including complete dephasing by random site signs.

The density condition alone is cheap on the original successful geometry. From $`59522N`$ rows with $`3571320`$ occurrences per site choose $`\lceil26N/25\rceil`$ without replacement. Conditional on a selected row, the number $X$ of other selected hits at one of its sites has mean at most 63 for large $N$. Its binomial moments satisfy $`\mathbb E\binom Xj\le63^j/j!`$ by sampling without replacement. Hence $`\Pr[X\ge128]\le e^{63}2^{-128}`$. A union bound on 60 sites leaves more than $`1.03N`$ rows in expectation after pruning. Swapping two positions in the sample order changes this count by at most $`2(1+60\cdot129)`$ since only threshold crossings affect other rows. Reveal the selected positions in order, coupling each two possible draws by transposition. The bounded-difference martingale inequality gives $`m\ge N`$ except with probability $`e^{-\Omega(N)}`$.

Join two sites if some retained row contains both. At least $`60m/128`$ sites have positive degree and the maximum degree is at most $`59\cdot128`$. Greedily choose a set $C$ of linearly many positive-degree centers at mutual distances at least four by deleting balls of radius three. Pair each center $i$ with any one neighbor. No row meets two of these pairs. Given all unpaired sites, the hot law therefore factors across pairs. Set $`G=\sum_{i\in C}h_i`$. These projectors commute. Their exponential $`e^{-G}`$ has nonnegative entries and acts separately on the pairs conditional on the unpaired sites.

For the adjacent weights drop $V$ in this last exponential moment as above. Fix the partner bit. The conditional probability of excitation at $i$, for $`d=|E(x_i=1)-E(x_i=0)|`$ with all other bits fixed, is bounded by
```math
 \frac{(\sqrt{a^d}-\sqrt{b^d})^2}{(1+a^d)(1+b^d)}
 \ge\frac{(a^d-b^d)^2}{4a^d(1+a^d)(1+b^d)}.
```
Flipping the partner adds or subtracts two from the **signed** difference, since they share exactly one check. Thus at least one branch has $`1\le d\le128`$. Each branch has conditional probability at least $`p=a^{128}/(1+a^{128})`$, even conditioning also on the center. The checker verifies by rational arithmetic that $p$ times the minimum right side over these 128 integers exceeds $`\gamma=10^{-422}`$.

At equal heat keep the stated phase. It still factors across pairs after the exterior is fixed. The two possible relative phases between the center values differ by a quarter turn. At least one has distance at least $`1/\sqrt2`$ from one. Since the input and bath have matching conditional magnitudes the excitation probability on this branch is at least $`a^{128}/(2(1+a^{128})^2)`$, again giving more than $`\gamma`$ after multiplying by $p$. We have in both cases
```math
 \langle V\psi,e^{-G}V\psi\rangle
 \le(1-\gamma(1-e^{-1}))^{|C|}\le e^{-8\delta N}
```
for some fixed $`0\lt\delta\le1/2`$. The constants here are asymptotic.

## Moving the bound to the full energy

An operator comparison between the exponentials would be unsafe here. For perspective, the subregion estimate of [Arad, Kuwahara and Landau, Theorem 2.2](https://arxiv.org/pdf/1406.3898#page=7) charges boundary interactions. Our selected terms can have an extensive boundary. We use the integer spacing of $G$ instead.

Each $`h_\ell`$ commutes with all but at most one center projector. Sites that do not share a check can have common diagonal controls but neither updates a control of the other. Two distinct centers cannot both be adjacent to $`\ell`$. Thus $H$ moves the $G$ count by at most one in its joint projector decomposition. Write $`Q_j=1_{G\ge j}`$, $`P=1_{H\le\delta N}`$ and $`a_j=\|Q_jP\|`$. We have $`Q_jH=Q_jHQ_{j-1}`$ for integer $`j\ge1`$.

Choose a unit $x$ in the low space attaining $`a_j`$ (the zero space is trivial). Since $Hx$ is still in that space, $`\|Q_jHx\|\le\delta N a_j`$. On $`y=Q_jx`$, positivity of $`H-G`$ gives
```math
 j\|y\|^2\le\langle y,Hy\rangle
 \le\|y\|\,\|Q_jHy\|.
```
Subtracting the contribution of the intervening level in $`Q_{j-1}x`$ and using $`\|H\|\le N`$ yields, for $`j\ge\delta N`$,
```math
 (j-\delta N)a_j\le N\sqrt{a_{j-1}^2-a_j^2}.
```
Indeed $`\|(Q_{j-1}-Q_j)x\|^2\le a_{j-1}^2-a_j^2`$. [BandedSpectralComparison.step](../lean/BandedSpectralComparison.lean) proves the corresponding squared step with the actual previous projection of $x$, taking the stated energy, norm, orthogonality, band and maximizing-vector bounds as hypotheses. Use the real inner product on the complex space. In the project mathlib checkout run `lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/BandedSpectralComparison.lean` with Lean 4.19.0. The axiom print lists `propext`, `Classical.choice` and `Quot.sound`.

From $`\lceil2\delta N\rceil`$ through $`k=\lceil3\delta N\rceil`$ each step costs a factor at most $`1/(1+\delta^2)`$ on the squared overlap. Thus $`a_k=e^{-\Omega_\delta(N)}`$ as an upper bound. The part of the input below $k$ in $G$ has squared norm at most $`e^{k-8\delta N}`$ by the exponential moment. The other part has projection onto $P$ of norm at most $`\|P Q_k\|=a_k`$. This proves the edge exclusion for $H$.

## One cutoff for all arc outputs

Let $T$ load the square roots of the transition probabilities of the uniform single-site heat bath with half holding, $S$ reverse the arc, and $`U=S(2TT^\dagger-I)`$. For the symmetric conditional basis $`T^\dagger ST=I-H/(2N)`$ by detailed balance. We compare with the clean projection in [Apers and Sarlette, Proposition 1](https://arxiv.org/pdf/1804.02321v2#page=6). Write $`u=H/N`$ and $`\theta=\arccos(1-u/2)`$. The identities $`UT=ST`$ and $`UST=2ST(I-u/2)-T`$ give for every integer $t$
```math
 U^tT=T b_{1-t}(u)+ST b_t(u),\qquad
 b_t(u)=\frac{\sin(t\theta)}{\sin\theta}.
```
Use $`b_t(0)=t`$. This follows in both directions from $`b_0=0,\ b_1=1,\ b_{t+1}=(2-u)b_t-b_{t-1}`$. Projecting clean would drop work outcomes.

Here is a uniform polynomial cutoff for $`|t|\le T_0`$. Put $`M=N+\lceil T_0\rceil+1`$, $`\alpha=\delta/8`$ and $`q=\lceil\alpha M\rceil`$. On $`I=[\delta/2,3/2]`$ use $`x=(u-\delta/2)/(3/2-\delta/2)`$ and
```math
 W(u)=\Pr[q\le\mathrm{Bin}(M,x)\le M-q].
```
Multiply both coefficients by $W$, set the resulting functions to zero off $I$ on $`[0,2]`$ and extend periodically. On $`[\delta,1]`$ both $x$ and $`1-x`$ are at least $`\delta/3`$. Bounding the two tails by the moment of two to the negative binomial count gives $`1-W\le2\exp((\alpha\log2-\delta/6)M)`$. Using the **same** cutoff means the replacement acts exactly as $`U^tT W(H/N)`$. On the given input the norm error is at most this tail plus $`\|PV\psi\|`$.

Each resulting function on $I$ is a polynomial of degree at most $`2M`$ in $x$ with absolute coefficient sum at most $`15^M`$. The binomial expansion costs $`3^M`$, and the recurrence costs at most $`5^M`$ since the coefficient sum of $`2-u`$ is at most four. Each function vanishes to order at least $q$ at both ends. The interval length is at least one, so integration by parts $q$ times bounds the modulus of Fourier coefficient $`k\ne0`$ by
```math
 15^M\left(\frac{2M}{\pi |k|}\right)^q .
```
For a fixed $L$ with $`15(2/(\pi L))^\alpha\lt1/2`$, summing over $`|k|\gt LM`$ gives an exponentially small tail for large $M$ by integral comparison. On $I$ the original sine denominator is bounded away from zero. Each retained coefficient is therefore bounded in terms of $`\delta`$ alone, giving total absolute weight $`O_\delta(M)`$.

For $`T_0=o(N\log N)`$, each retained term is an evolution $`e^{i\pi kH/N}`$ of duration $`o(\log N)`$, followed by $T$ or $ST$. Grant the [parent short-time packing estimate](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md) on its typical noisy prints for its permitted phases, including products on bounded lists of full parities with bounded usage. The first load keeps the site word and the second changes at most one bit, covered by its extra edit. Thus summing the passing norms and squaring gives superpolynomially small joint passage for all work outcomes at the adjacent weights. This includes a choice of attainable syndrome within $`10^{-8}m`$ of the observed one, arbitrary preimage, $`N/200000`$ further edits and optimal private bits, with strict loss below $`45\cdot59522N/16`$. Keep the parent preparation and circuit errors in addition. Arbitrary diagonal phases have only the spectral guarantee here. No statement follows for arbitrary intermediate operations or general SAT algorithms.

## Replays

Run `python3 experiments/checking_both_arcs_and_the_cold_spectral_edge_on_retained_sites.py` with NumPy from the repository root. The signed source `e33449e50` and the formal step `daeea9154` support this check.

- On five sites use binary masks 3, 12 and 24 with all eight sign choices. If $`r_j`$ are their failures in order starting at zero, couple the isolated and overlapping components by $`(-1)^{r_0r_1}i^{r_0r_2}`$. Test also the positive vector and a lowest positive-energy mode. At both weights the 432 direct arc vectors through powers from $`-127`$ to $211$ agree with both coefficients to within $`5\cdot10^{-13}`$. Clean readout can omit over $0.0029$ of the probability.
- On 179 sites take three full 60-site rows with targets 101, the last two sharing one site. Uniform fibers of the three independent parities are invariant under the calculation with each physical arc label retained. Each flip permutes the appropriate fibers and transition probabilities are constant on them. This gives eight sectors with 180 directions, including holding. The 18 comparisons through powers $`-3,2,9`$ agree within $`6\cdot10^{-14}`$. The three adjacent-weight moments in the component test were about $`0.99694834,\ 0.99701328,\ 0.99999998982`$. These rows test the operators, without an entire private SAT print.
- On the eight-site path with alternating signs the smallest eigenvalue of $`e^{-G}-e^{-H}`$ was about $`-0.01264`$ at both weights. This numerical warning motivates the band proof. Centers 0, 3 and 6 already have the required commutation on this path. With full-energy ceiling $1.1$ at adjacent weights the three high-space overlaps were about $`0.61264,\ 0.12347,\ 0.00606`$. The script also checks 8256 conditional differences and the exact cutoff polynomials at $`\delta=1/4`$ for $`M=64,128,257`$ as arithmetic controls.
