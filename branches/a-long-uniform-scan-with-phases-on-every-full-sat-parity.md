# A long uniform scan with phases on every full SAT parity

[A fresh second load](a-second-long-walk-after-releasing-the-signed-sat-arc.md) preserves negligible passage after the eighth-root phase on the received errors, with the original partner retained, or with specified direction and unload operations.

[Allowing phases on individual literal pairs](one-quantum-phase-on-each-signed-sat-pair.md) still gives negligible passage at the adjacent cold weight by tracing distinct omitted partners and bounding the total squared response.

**On the genuine noisy signed lift, the probability of native passage after a single near-linear power decays faster than every inverse polynomial.** Start with the available hot amplitudes at cell 2777. Apply an arbitrary product of public phases on the full star parities, including all unselected stars. Load the actual uniform lazy heat bath at 2778, apply $`o(N\log N)`$ coherent steps, and read the site word. The bound counts all work outcomes. It holds even with the original whole-fiber repair allowance.

The even flips behind the bound preserve every full-star parity visible in a small region. They need not be symmetries of the global instance. Reading the individual pairs can break this argument, as in the [inconsistent cycle](a-long-walk-on-overlapping-signed-pairs-with-no-perfect-phase-label.md). The genuine case with pair phases remains separate.

## Scope and input costs

Use the [original noisy signed ensemble](observation-noise-moves-the-full-named-sat-witness-transition.md). There are $N$ exterior sites, $`P=59522N`$ pivots with 60 sites each, and $`D=3571320`$ occurrences per site. Select $`\lceil26N/25\rceil`$ stars without replacement, remove selected rows touching any selected degree above 128, and independently reverse each remaining target with probability $`1/1025`$. Denote the resulting $m$ rows and targets by $`A,h`$. We work on a joint typical event for the successful noisy lift, with the estimates specified below. The result applies in particular to the growing good YES family. It is conditional on typicality and gives no uniform probability bound over atypical prints.

Write $`E(x)=|Ax+h|`$, and $`w_h,w_c`$ for the weights at cells 2777 and 2778. Use the [positive hot preparation](surviving-signed-sockets-at-the-last-noisy-sat-cell.md) with amplitudes proportional to $`w_h^{E(x)/2}`$, including the cost of erasing its work. Let $`\psi`$ denote the ideal state. Its bounded-time implementation on the stated event has exponentially small error in the replication parameter $L$, up to chosen synthesis precision. The ordinary hot comparison uses the same preparatory law. The [true cold law](observation-noise-moves-the-full-named-sat-witness-transition.md#on-which-of-these-words-does-the-original-verifier-pass) passes on typical good YES inputs. Access to the cold kernel suffices to implement the steps here. No cold state or satisfying word is supplied.

The phase may be a single function of $E$, or a product of functions of individual parity bits on **all** original 60-site masks. We also allow a product of phases depending on bounded lists of those parity bits, each bit used in boundedly many lists. Arbitrary one-bit linear signs on the named data may be included. Coefficients, gauges and lists can be chosen after reading the whole print. A product takes polynomial time when the functions and choices do. For a cost table on $E$, compute, phase and uncompute the public integer. More generally the proof admits polynomial sums of such products with polynomial total absolute coefficients in the input amplitude, charging heralds in the joint probability. A bounded table on $E$ has such an expansion by the ordinary finite Fourier transform on $`m+1`$ bins.

Take the [uniform random-site kernel](what-a-fixed-site-walk-can-read-on-a-signed-sat-restriction.md#the-symmetry-of-the-complete-experiment), holding half the time and otherwise redrawing the selected site from its conditional law. Write $T$ for the square-root row load, $S$ for arc reversal, $`U=S(2TT^\dagger-I)`$, and $V$ for the phase. The output is the first register of $`U^t TV\psi`$, with integer $`|t|\le T_0=o(N\log N)`$. The gates load all $`N+1`$ probabilities by the public row computation and use the same weight throughout the power. Computing the signs, loading rows and implementing each reflection take polynomial time, with the same clock enforced even on malformed inputs and NO. The obstruction below is $`N^{-\omega(1)}`$ for the ideal procedure. Exponentially accurate implementations cost polynomial overhead, or add the total preparation and circuit error to the bound. Polynomially many starts or powers with this accuracy still have negligible joint probability. A controlled selection with only polynomially many powers also obeys the bound by the triangle inequality. Arbitrary operations changing the site register during the scan are outside the test.

We use the [original numbered loss](sat-loss-at-five-row-private-junctions.md). Choose the better pivot and all private bits separately in every allowed orientation. After measuring $x$ one may even choose any attainable syndrome within $`10^{-8}m`$ bits of $`Ax`$, any preimage of it, and another $`N/200000`$ site edits. The returned word must have strict loss below $`45P/16`$ on the full original print.

## The hot law on a small patch

Let $X$ be the full binary incidence matrix, including the omitted rows. Use the following earlier results simultaneously.

- [Full short expansion](short-pair-products-and-long-triangle-audits-on-signed-sat-stars.md) gives boundary weight above $`55j`$ on every nonempty $`j\le b=\Theta_D(L)`$ full rows. The scaling $`P=n_0 L,\ n_0\le L^{1/4}`$ gives $`L=\Omega(N^{4/5})`$. The full incidence has the stated girth, so distinct stars meet in at most one site.
- In the [hot affine representation](surviving-signed-sockets-at-the-last-noisy-sat-cell.md#the-dependent-hard-set-mass-is-exponentially-small), sample a hard row subset $K$, then take the uniform solution on it. Its subset law is within $`\exp[-\Omega_D(L)]`$ in total variation of independent retention at $`p_h=(1-w_h)/(1+w_h)`$.
- The [thicker subset estimate](observation-noise-moves-the-full-named-sat-witness-transition.md#what-an-affine-draw-needs-from-its-hard-equations) at $`p_1=.96152>p_h`$ bounds the chance of row nullity above $`\eta L`$ by $`\exp[-\Omega_D(L)]`$ on typical fixed geometries for any sufficiently small fixed $`\eta>0`$.

For a set of sites $B$ of size at most $`N^{1/2}`$, let $`Z(B)`$ be the set of parity vectors supported in $B$ given by at most $b$ full rows. This is a subspace. Each representing set has size at most $`|B|/55`$ by expansion. Thus the symmetric difference of any two is still short. This statement concerns the full rows, even when the walk uses a proper subset.

Consider the marginal of the actual hot law on $B$. Except for mass $`\exp[-\Omega_D(L)]`$, it is a mixture of uniform affine laws invariant under every translation orthogonal to $`Z(B)`$. Indeed, condition first on the thicker subset. Removing the columns in $B$ increases row nullity by at most $`|B|`$. On the good event at most $`2^{\eta L+|B|}`$ row subsets have boundary confined to $B$. Thin independently to $`p_h`$. The probability of keeping even one such subset of size greater than $b$ is at most
```math
 2^{\eta L+|B|}(p_h/p_1)^b .
```
Choose $`\eta`$ small. Transfer the estimate to the true subset law. The equations of the projected uniform solution are exactly the combinations of its checks with boundary supported in $B$, by binary elimination. All their directions now belong to $`Z(B)`$. The bound is uniform in the choice of $B$ on the same typical geometry. We never condition a large family of patches on separate typical geometries.

### Extending the flips used by the verifier

Take $`\ell=\lfloor N^{1/3}\rfloor`$ omitted stars pairwise at distance at least three in the full row intersection graph, and let $C$ be their union of sites. Every other row meets $C$ in at most one site. Fix $`B\supset C`$ as above. Every translation on $C$ flipping an even number in each packed star extends to a vector on $B$ orthogonal to $`Z(B)`$.

To prove this, a member of $`Z(B)`$ supported entirely in $C$ has a short representation. Remove all packed stars from that representation. The remaining rows still have boundary inside $C$. It has weight at most their number, contradicting expansion unless no rows remain. Thus only the packed parities constrain the desired flip. Ordinary elimination now extends it.

[The Lean check](../lean/GaugeOnRetainedPatches.lean) at `8a26c231a` uses the actual binary incidence and XOR operations of [ShortParity](../lean/ShortParityBoundary.lean) and [AffineProjection](../lean/FiniteAffineProjectionFourier.lean). Under the expansion, separation and size assumptions, `closed` checks closure, `root` the packed restriction, `extend` the elimination of one free position at a time, and `realize` the combined extension. No hypothesis of a global kernel move is needed.

## Evolution for a short physical time

The symmetric discriminant is $`T^\dagger ST=I-H/(2N)`$, where
```math
 H=\sum_i H_i,\qquad H_i=I-B_i.
```
Here $`B_i`$ is the symmetric version of the single-site conditional redraw. For fixed neighbors it is the rank-one orthogonal projector onto the two conditional square roots. In particular $`0\le H\le N I`$. Each term has norm at most one and is supported on the center and the other sites in its incident retained equations. The uniform degree cap bounds term size and the number of other intersecting terms by constants.

For every $`|s|\le S_0=o(\log N)`$, first test **the entire packed event** on the state $`e^{isH}V\psi`$. Let $O$ be any norm-one diagonal test on $C$. Truncate the evolution to terms within an intersecting-term path of length $`r=\lfloor c\log N\rfloor`$ from $C$, obtaining $`H_W`$ supported on $W$ including $C$. The Heisenberg error is $`N^{-\omega(1)}`$. For precision, use the [Lieb–Robinson recursion of Nachtergaele, Ogata and Sims, equation 2.9](https://arxiv.org/pdf/math-ph/0603064v1#page=3) on the finite system. Comparing with the truncated evolution by Duhamel integration requires commutators with omitted terms. Iterating the recursion starts with an intersecting term, continues only along intersecting terms, and can return a nonzero initial commutator only after reaching the boundary. With constants enlarged to absorb the first and last steps the bound is
```math
 C_1 |C|(1+|s|)\sum_{j\ge r-1}\frac{(C_2|s|)^j}{j!}.
```
There are at most a constant times $`|C|C_3^j`$ paths with a specified length, including the final adjacent omitted term. The stated tail follows since $`S_0/r\to0`$. No polynomial growth assumption on graph balls is required. Choose $`c>0`$ sufficiently small that $`|W|=O(N^{5/12})`$.

Enlarge $W$ to $B$ by including the supports of every retained equation touching $W$, and every full row in any phase gate touching $W$. The number of sites grows by at most a constant factor, so $`|B|\le N^{1/2}`$ eventually. Fix any extended translation $g$ from the preceding lemma. Every incident row just included is itself in $`Z(B)`$. Hence translating $W$ by $`g_W`$ commutes with $`H_W`$, whose terms have their whole support inside $W$.

We need the actual input **off-diagonal** entries. Reduce the phased pure state to $W$ by conditioning on the exterior computational bits and averaging the normalized conditional pure states. They depend only on the boundary values on $`B\setminus W`$. The Gibbs ratios use the incident equations, and all outside-only phases cancel in a density matrix. Shifting the boundary by $`g_{B\setminus W}`$ translates the inside conditional vector by $`g_W`$, up to a constant phase from the linear signs. The weights in this mixture are the ordinary hot marginal of the boundary. By the patch estimate they are invariant up to exponentially small total variation. This proves approximate invariance in trace distance of the reduced state and preserves it after the truncated evolution. For a dephased input use the diagonal conditional mixtures, or average over independent site sign characters. Applying the argument directly to conditional vectors avoids multiplying a locality error by the dimension of the patch.

Consequently the packed readout is within $`N^{-\omega(1)}`$ in total variation of its average over all the even flips, uniformly in the packing. For each translation the error holds for **any** diagonal test of norm at most one. Averaging costs no factor for the number of translations.

### The native cutoff, including repair

Use the [coherent translation and near-kernel theorem](the-native-witness-changes-at-two-adjacent-retained-sat-temperatures.md#the-entire-retained-fiber-and-a-change-of-its-parities). After the allowed repair, any candidate is within $`N/60000`$ edits of the measured word plus one of $`2^{O(n_0)}`$ typewise translations. Include both orientations and the one extra edit needed later for a swapped arc. The available slack follows from $`10^{-5}+1/200000<1/60000`$.

If some such word passes, before the edits its translated cost is at most $`2.8125P+DN/60000=2.8135P`$. Draw the packing successively from omitted stars avoiding the forbidden radius-two neighborhoods. By the [packed loss test](the-native-witness-changes-at-two-adjacent-retained-sat-temperatures.md) the conditional expected mean is below 2.814, since at least $`P-m-O_D(\ell)`$ choices remain. Thus with probability at least $`1/2815`$ some translate has packed mean at most 2.815.

For a fixed packing, test this **union** as one observable $O$, before paying the locality error. Under the averaged law, conditional on the packed parities the stars have independent uniform assignments of the specified parities. This remains true after any fixed translation with the parities changed accordingly. The [exact two-bank count](../experiments/shared_ports_and_flat_native_prices_after_fixed_walks.py) gives mean loss above 2.8171 for either parity, with each loss between zero and 15. Hoeffding and a union bound charge at most
```math
 2^{O(n_0)}\exp\!\left(-2\ell(2.8171-2.815)^2/225\right)
      =\exp[-\Omega(\ell)] ,
```
using $`n_0=O(N^{1/5})`$. Apply the single locality error and then average the packings. The short physical-time state has negligible probability of any allowed hit. This controls the verifier event directly and does not infer it from a one-site mean.

## Why a long discrete power is covered

A direct linearization at the mean energy can fail when the spectrum touches zero. We instead exclude a fixed interval at that edge and expand the remaining walk amplitudes into a polynomial sum of short physical times.

### Isolated rows at the two true weights

On every successful geometry a full 60-site row meets at most $`60(D-1)`$ other stars. In the uniform raw sample its probability of being chosen with none of those neighbors is bounded below by a positive constant for large $N$. For sample fraction $`\alpha\to1.04/59522`$, the fixed-scope probability has lower limit at least $`\alpha(1-\alpha)^{60(D-1)}`$, using the limiting fraction on the right. Each such row survives pruning and is isolated. A transposition changes the isolated count by at most $`2(1+60(D-1))`$. The without-replacement martingale bound therefore gives at least $`c_0N`$ isolated rows except with probability $`\exp[-\Omega_D(N)]`$, for a very small fixed $`c_0>0`$. The estimate is asymptotic and does not predict an observable isolated count on practical sizes.

Let $`H_{\rm iso}`$ sum all terms on those components. Its complement uses disjoint sites, hence commutes with it. For arbitrary diagonal phases, positivity gives
```math
 \langle V\psi,e^{-H}V\psi\rangle
 \ \le\ \langle V\psi,e^{-H_{\rm iso}}V\psi\rangle
 \ \le\ \langle\psi,e^{-H_{\rm iso}}\psi\rangle .
```
Indeed $`e^{-H_{\rm iso}}`$ is entrywise nonnegative by the power series for the sum of the nonnegative $`B_i`$ after extracting the constant scalar. For an isolated row use the two normalized uniform vectors on correct and incorrect parity. Their span is invariant. Each conditional projector acts there as the projector onto $`(1,\sqrt{w_c})/\sqrt{1+w_c}`$, regardless of the received sign. The hot vector has $`w_h`$ in this formula. The energy on this component is therefore zero or 60 with excited probability
```math
 z=\frac{(\sqrt{w_h}-\sqrt{w_c})^2}{(1+w_h)(1+w_c)}>10^{-8}.
```
The two weights are $`3124503/134217728`$ and $`780069/33554432`$ in the [implementation](../experiments/included_rows_at_one_common_sat_temperature.py). The rational bound follows by rationalizing and replacing $`(\sqrt{w_h}+\sqrt{w_c})^2`$ by $`4w_h`$. The product on all isolated rows bounds the last inner product by $`(1-z(1-e^{-60}))^{c_0N}`$. For some fixed $`\delta>0`$ the squared spectral mass of $`V\psi`$ on $`H<\delta N`$ is exponentially small by Markov. The argument also covers a dephased input by averaging over site sign characters. No concentration of $H$ about a single spectral mean is needed.

At the **same** hot temperature this proof also works for the specific starting phase $`e^{i\pi E/4}`$. This phase factors over isolated components, where the excited probability is now $`4w_h\sin^2(\pi/8)/(1+w_h)^2`$. For the dephased state in this case, each isolated component is a fixed full-rank diagonal mixture and is not supported on the ground space. It contributes a constant factor strictly below one. The zero phase at the same temperature leaves the coherent hot state stationary. We have not used a uniform edge exclusion for every other phase at equal temperature.

### Fourier truncation with the discarded arcs retained

For $`u=H/N`$ write $`\theta(u)=\arccos(1-u/2)`$. The [projected Chebyshev formula of Apers and Sarlette, Proposition 1](https://arxiv.org/pdf/1804.02321v2#page=6) gives the clean amplitude. We use both coefficients in the [arc recursion](when-a-fresh-quantum-walk-step-selects-a-classical-sat-word.md#longer-powers),
```math
 U^tT = T\,\frac{-\sin((t-1)\theta)}{\sin\theta}
               +ST\,\frac{\sin(t\theta)}{\sin\theta}.
```
The recurrence follows by multiplying by $`S(2TT^\dagger-I)`$ and using $`T^\dagger ST=I-H/(2N)`$. It holds for negative times as well, with continuous endpoint values. Each coefficient on the whole interval has modulus at most $`1+|t|`$.

Multiply each coefficient by a fixed smooth cutoff supported in $`(\delta/2,3/2)`$ and equal to one on $`[\delta,1]`$. The discarded vector costs at most a polynomial times the square root of the spectral exception. Expand on a period of length two. For Fourier index $k$ outside $`|k|\le C(N+T_0)`$, the phase derivatives
```math
 \pm t'\theta'(u)-\pi k,\qquad t'\in\{t,t-1\},
```
have absolute value at least $`\pi|k|/2`$ by taking $C$ large. After dividing the phase by $`|k|`$ all higher derivatives are bounded on the cutoff support. Integrating by parts any fixed number $q$ of times gives a uniform $`O_q(|k|^{-q})`$ coefficient bound there, so the omitted tail is superpolynomially small in supremum norm. The kept coefficients have bounded individual modulus and polynomial total absolute weight. Every kept evolution is $`e^{i\pi k H/N}`$, at absolute physical time $`O(1+T_0/N)=o(\log N)`$.

Apply the short-time result to the passing projection in each summand. Loading $T$ preserves the site marginal. Loading then swapping $`ST`$ can move the word by only one bit. This is why the repair allowance above included an extra edit. The norm of the passing component of each summand is at most the square root of a superpolynomially small probability, uniformly. Sum the norms with their absolute coefficients, including the spectral and Fourier errors, then square. This is the desired bound on the **whole** walk, with no assumption of a successful unload. Restricting to any work outcome can only decrease this joint mass.

## Finite signs and spectral checks

[The four-sector calculation](../experiments/two_continuous_clocks_for_the_retained_native_sat_walk.py) at `eb40f2807` recovers the 38,760 and 51,000-clause controls. It uses the received phase $`e^{i\pi E/4}`$ and both cell weights. It verifies the exact rational lower bound on $z$, checks the isolated parity projector on three phases, and compares direct full-arc evolution with a spectral sum. The following numerical values are for 31 reversed targets on the repeated mask and the colder kernel.

For one copy the mean and variance of $H$ are about .08698544 and 3.73713904. For $`b'`$ independent copies both quantities scale by $`b'`$, with a single scan uniform on all $`61b'`$ bits. Use $`t=61b'`$ and measure the first sector of the first copy. If the mean per site is $a$, the heuristic two opposite times are $`\pm 1/(2\sqrt{a(1-a/4)})`$, by differentiating the spectral angle. Their first-sector probabilities are .87928415 and .99463538. The table uses all arcs. The last column is the largest absolute discrepancy over the four sectors from that equal mixture.

| Copies | First sector | Discrepancy |
| ---: | ---: | ---: |
| 1 | .94034034 | .00338058 |
| 8 | .91584918 | .02111059 |
| 32 | .94644963 | .00948986 |
| 96 | .93793264 | .00117642 |

For the sum, condition on the spectral labels of all other copies, grouped by their multiplicities. The two loaded terms use the site observable, the two swapped terms use its one-step average, and the cross terms use the discriminant eigenvalues. The code also checks zero reversals. There the hot-kernel discrepancy at 96 copies is still .0208454. These numbers motivate retaining a range of continuous times.

On either actual one-copy print, by the [exact sector counts](what-a-fixed-site-walk-can-read-on-a-signed-sat-restriction.md#what-the-rejected-outcome-measures) every sector has measured-orientation native passage within $`91182/2^{59}`$ of every other one. A retained-syndrome phase and the walk preserve uniformity inside those fibers. Thus the gain over direct hot sampling, or over ordinary scans from the same law, is at most that amount on the finite comparison. The earlier public sign propagation achieves zero cost. The copies in the table above one serve only to test the local spectral estimate. The proof for typical genuine lifts uses the expansion and thinning estimates, not these repeated-mask examples.

The clean archive at `8a26c231a` reproduced the Python output byte for byte. In the archived `lean` directory run Lean 4.19 with `LEAN_PATH=.` and `--trust=0` on `ShortParityBoundary.lean` and `FiniteAffineProjectionFourier.lean` in that order, using `-o` to write the corresponding `.olean` files, then on `GaugeOnRetainedPatches.lean`. All four new reports use only `propext`, `Classical.choice` and `Quot.sound` or a subset. The analytic estimates, physical preparation and typical-input assumptions are separate from these finite lemmas.
