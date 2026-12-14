# A second long walk after releasing the signed SAT arc

[Recomputing the score between walks](a-second-score-can-restore-hot-overlap-in-a-signed-sat-walk.md) allows the same passage bound for a repeated phase. Reversing the phase can restore hot overlap at short first times.

[A growing sequence of raw releases](growing-numbers-of-released-partners-in-a-signed-sat-walk.md) is covered at sublogarithmic total continuous time by a multiplicative moment estimate on disjoint verifier balls.

**Two near-linear powers still give negligible native passage on the typical noisy lift.** Use the hot state with the public eighth-root phase, load a fresh walk for each power, and take either of the two adjacent temperatures at each stage. Retaining the partner word, replacing it by the move direction, and unloading the first row can give very different second inputs. We price all three, including measured return and failure.

## Procedure and scope

Use the [original hot preparation, printed verifier and near-kernel repair](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#scope-and-input-costs) on the same joint typical event as `f0b54f490`. Let $N$ be the exterior site count. The input has positive amplitudes proportional to $`a^{E(x)/2}`$ for retained signed error count $E$, with $`a=3124503/134217728`$. Write $`b=780069/33554432`$. Start with the phase $`\exp(i\pi E/4)`$ from one reversible count. No new phase is used. A completely dephased start is also covered.

At each stage choose $`w\in\{a,b\}`$, load $`T_w|x\rangle=\sum_y\sqrt{P_w(x,y)}|x,y\rangle`$ for the lazy uniform single-site conditional redraw and apply $`U_w^t`$ with $`U_w=S(2T_wT_w^\dagger-I)`$ and swap $S$. Each length is $`o(N\log N)`$. The second load uses fresh work at the site register of the first output. The first work may remain untouched in memory or be traced. Immediately before that release we allow the following alternatives.

- Keep the actual partner $y$.
- Record instead $i$ with $`y=x^i`$, where zero denotes holding and the other indices denote the flipped bit.
- In direction coordinates use the public reflection that sends the loaded unit vector $`d(x)=(\sqrt{P_w(x,x^i)})_i`$ to the hold label. Include every output or test for the clean label.
- Test the projector $`T_w T_w^\dagger`$. On return uncompute the row. On failure retain the residual with its original partner, or use the direction convention.

Take the site outcome with all second work allowed. Choosing the second clock or temperature by measuring first work is allowed among the polynomially many choices. For a fixed choice the subnormalized input obtained by that work-only selection is bounded in positive order by the whole released site density. Sum the resulting bounds over choices. This also covers postselection charged at its joint probability. A work operation controlled by the site beyond the specified releases can change the preparation and is outside this argument.

Computing the phase and the two sets of probabilities, direction encoding and the specified row reflection cost polynomial time. A unitary preparing the normalized sum of hold and $`d(x)`$ implements the reflection by conjugation. Charge preparation and uncomputation, both controls, both walks and all output checks on either promise. Enforce a polynomial cap including on malformed instances. The asymptotic bound below is $`N^{-\omega(1)}`$ for ideal gates. Add total implementation error, negligible at polynomial precision on the stated event. Stopping at the initial or first-stage word is already covered by the [single-power comparison](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md). Polynomially many attempts preserve the obstruction.

## The original partner permits a measured comparison

Let $`\rho`$ be the released density, including only the desired mass if it came from a measured failure. Given $y$ and any purification index, at most $`N+1`$ sites $x$ have nonzero amplitude. This support property survives projection onto the loaded space and its complement. Thus
```math
 \rho\preceq(N+1)\Delta\rho ,
```
where $`\Delta`$ is complete site dephasing. For any output row apply Cauchy–Schwarz to its amplitude on those sites and sum over partners and purification indices. This works on the actual incoming state regardless of its temperature or prior coherence. One cannot apply the same argument to the direction label alone.

A computational word has exponentially small overlap with the low-energy sector of $`H_w=2N(I-T_w^\dagger S T_w)`$, uniformly in the word. For example, on the linearly many [isolated checks](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#isolated-rows-at-the-two-true-weights) the product word has independent component energies in $`[0,60]`$ with means at least $`60w/(1+w)`$. Their complement commutes and is positive. Alternatively the [banded comparison at `cc1214e8`](a-spectral-cutoff-for-the-public-walk-without-isolated-rows.md#moving-the-bound-to-the-full-energy) applies without isolation. In its packed sum $G$, center excitations on the word are independent with probabilities at least $`w^{128}/(1+w^{128})`$. Indeed the commuting terms act on distinct centers given all their diagonal controls, which are fixed. Thus its lower tail and the same high-$G$, low-$`H_w`$ overlap estimate give exponential suppression. This avoids ordering exponentials of noncommuting sums.

For $`\Delta\rho`$ this permits the second [two-arc Fourier cutoff](a-spectral-cutoff-for-the-public-walk-without-isolated-rows.md#one-cutoff-for-all-arc-outputs) by linearity. The original partner therefore costs only a polynomial against a genuinely measured comparison, even on a changed bath. We prove its final verifier bound below.

## Coherent work can keep large ground overlap on small inputs

Write $`H_1,H_2`$ for the two energies. Use the same cutoff on the **first** walk with its actual phased input. At equal heat the phase matters, and at unequal heat the modulus comparison suffices. On a dephased input one can instead apply the preceding word bound. In either case the first output, up to negligible norm, is a sum with polynomial total absolute weight of terms
```math
 T_1 e^{is_1 H_1}\psi,\qquad S T_1 e^{is_1 H_1}\psi,\qquad |s_1|=o(\log N),
```
where $`\psi`$ includes the initial phase or is a purification of the dephased state. For an optional projector test the two loaded projections use $I$ and $`I-H_1/(2N)`$, respectively, before reloading. The latter is a sum of bounded local contractions with bounded total absolute coefficients.

### Releasing one direction

At direction $i$ the displayed terms give $`D_i`$ and $`X_iD_i`$ on the evolved data, with $`D_i(x)=d_i(x)`$, $`X_i`$ the corresponding flip and $`X_0=I`$. For nonzero $i$, $`D_i`$ is supported on its site and the incident retained equations. Put
```math
 R=\sum_{i>0}D_i^2,\qquad D_0=\sqrt{1-R},\qquad
 W_{ij}=\frac{(d_i+\delta_{i0})(d_j+\delta_{j0})}{1+d_0}-\delta_{ij}.
```
Here $W$ is the specified reflection. Each $`D_i^2`$ with $`i>0`$ has norm at most $`1/(2N)`$. Expand $`\sqrt{1-R}`$ and $`(1+\sqrt{1-R})^{-1}=(1-\sqrt{1-R})/R`$ by the binomial series with continuous value at zero. The coefficients have modulus at most one. After expanding each power of $R$ into ordered products of norm-one-or-smaller local factors, the total absolute coefficient at degree $j$ is at most $`2^{-j}`$.

Truncate at $`\lceil\log^2 N\rceil`$. The direction, clean and unloaded terms are thus sums of contractions $L$ supported on $`O(\log^2 N)`$ sites, with polynomial total absolute coefficient over **all** records. The neglected norm is negligible. This is an analytical expansion. The circuit uses the actual reflection. In particular the self-loop amplitude must not be treated as a single local function.

### The second edge on these terms

On each untouched isolated retained check with either sign, the initial pure factor in the two parity directions is proportional to $`(1,e^{i\pi/4}\sqrt a)`$. Each $`H_j`$ on that plane is sixty times the excited projector orthogonal to $`(1,\sqrt{w_j})`$. The first physical evolution preserves the first excited norm. Its square is at least
```math
 \frac{4b\sin^2(\pi/8)}{(1+a)^2}>.013 .
```
The squared distance in operator norm between the excited projectors is at most $`(a-b)^2/(4b)<.00000004`$. These follow by the two-dimensional determinant and $`\sqrt2<1.41422`$. Thus the second excited norm stays above .113 for **every** first physical time. The monomial $L$ touches only $`O(\log^2 N)`$ isolated checks. The rest remain independent and hence have exponentially small low-energy mass. Their total probability is multiplied by at most one by the remaining contraction. On the dephased start each untouched isolated density is full rank with a fixed lower eigenvalue. Its evolution preserves that lower bound, so the same exponential conclusion follows. This last argument concerns the subnormalized term, with no division by the probability of a selected work history.

Consequently the second Fourier reduction applies term by term to $`L e^{is_1 H_1}\psi`$. The two uses of spectral exclusion allow a single change between the two cells. The proof for these coherent releases uses the typical isolated checks. The first-stage comparison on a general connected component alone does not guarantee the second edge.

## The final event

Use the [packed test and edits](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#the-native-cutoff-including-repair) of `f0b54f490`. A passing original word at strict cutoff $`45P/16`$, even after changing $`10^{-8}m`$ of the $m$ retained syndrome coordinates, choosing any preimage and editing $`N/200000`$ sites, has a translate of its starting readout costing at most $`2.8135P`$. This includes an extra bit for the last swapped arc. Use $`P=59522N`$ and optimize pivots and private names on both original printers. A packing of $`\ell=\lfloor N^{1/3}\rfloor`$ omitted stars detects such a translate at mean at most 2.815 with constant probability. We can exclude $`o(N)`$ more stars from sampling, since the upper mean from $`2.8135P`$ is strictly below 2.814 even after removing the retained rows and these exclusions for large $N$.

For a fixed monomial and the second physical time $`s_2`$, consider
```math
 e^{is_2H_2} L e^{is_1H_1}\psi.
```
Choose the packing away from the support of $L$ by a radius large enough to contain the second truncated evolution. The [short-time estimate](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#evolution-for-a-short-physical-time) permits radius $`c\log N`$ for arbitrarily small fixed $`c>0`$, since both times are $`o(\log N)`$. The excluded count is $`o(N)`$. In the Heisenberg picture truncate the second evolution on the packed passing test, taking the entire union over translations as one positive contraction $O$. The truncated observable commutes with $L$. Thus $`L^\dagger O L\preceq O`$, paying the norm error only once. We can discard $L$ in this upper bound. Each monomial has its own valid test for the same global hit, so the global projected norms can subsequently be summed.

In the original partner case use the diagonal comparison instead. Pull the second truncated positive test back by $`\Delta`$, which is self-adjoint, contractive and does not enlarge the support. Applied to the first loaded terms its site effects are the resulting diagonal test and its one-step classical average under $`P_1`$, respectively. The latter enlarges the support only by the local neighborhoods of those sites, since all other updates leave the value fixed. For a projected failure expand $`T_1 T_1^\dagger`$ as above, so the same local $L$ argument applies before the first load. This reasoning can be done for each fixed second Fourier term by bounding the positive test on the first density, then summing output norms. It pays the factor $`N+1`$ from dephasing without assuming a classical first-stage law.

Finally truncate the first physical evolution around this enlarged support. Choose both radii small enough that all sites and incident checks together use at most $`N^{1/2}`$ sites. The [local translations](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#extending-the-flips-used-by-the-verifier) preserving the incident parities commute with both truncated evolutions and the classical conditional update, and act covariantly through $`\Delta`$. The hot patch is invariant under them up to exponentially small trace error. Equivalently, with the local contractions removed the resulting packed outcome law is within negligible total variation of its average under all even flips per star. Conditional on packed parities this averaged law is independent uniform on the prescribed parity classes. Mean optimized loss exceeds 2.8171 on each class. The earlier Hoeffding and translation count bound now gives negligible probability of the packed event. Both truncation errors were charged for the whole union. Summing projected norms with polynomial total coefficients and squaring proves the claimed joint bound.

## Measured controls

[The numerical replay](../experiments/which_record_survives_a_second_signed_sat_walk.py) at `0d3e8774f` uses a signed path of two checks on three sites first. Nine hot powers and fourteen cold powers give the following joint probabilities. The last two rows are alternative treatments of the same failure.

| First release | Mass | Incoming cold ground component | Final zero-error mass |
| --- | ---: | ---: | ---: |
| Partner | 1 | .467565 | .605148 |
| Direction | 1 | .977265 | .933251 |
| Clean return | .983117 | .974132 | .928463 |
| Failure with partner | .016883 | .005306 | .009363 |
| Failure after reflection | .016883 | .006545 | .008567 |

At equal hot weights the first two zero-error probabilities are .604893 and .933155. A single uninterrupted 23-step cold walk gives .952676. The ordinary classical scans give .955073 with the change of weight. The first ground test is a finite diagnostic. A large value on a small path is consistent with asymptotic exclusion on the growing lift.

The [two numbered inputs](what-a-fixed-site-walk-can-read-on-a-signed-sat-restriction.md) have 61 data bits, two syndrome bits and $`h=59`$ free bits. In free character $k$, the shared flip contribution has sign mean $`g_k=1-2|k|/h`$. Retaining the direction preserves the character. For a raw partner, Fourier transform its free word before tracing. Given outgoing character $l$, the partner character is $`k\oplus l`$. For shared flips the loaded term is multiplied by $`g_{k\oplus l}`$, the swapped term by $`g_l`$, each with the multiplicity square root relative to the aggregated load. At fixed weights, averaging the first factor over $l$ gives mean $`g_k g_l`$ and variance $`(1-g_k^2)(1-g_l^2)/(h-1)`$ by sampling without replacement, zero variance when $`h=1`$. Hold and the two private flips have sign one. This computes the reduced density, including the variance lost by a naive four-state release. Ninety full word comparisons through five sites agreed within $`10^{-11}`$. Two single-step releases also recovered the [ordinary path law](when-a-fresh-quantum-walk-step-selects-a-classical-sat-word.md).

Both 38,760- and 51,000-clause prints were recovered and scored. With 31 target reversals and lengths 61 and 122 at the hot then cold cells, the ground mass before the second scan is about $`1.66\cdot10^{-18}`$ with the partner and .969544 with the direction. Final first-sector probabilities are .544266 and .916237. Yet both give native passage about .473188. The exact four passing fractions differ by at most $`91182/2^{59}`$ on each layout, before any optional complement. Clean and flagged failure contribute .461298 and .011890. Dephasing the start changes these to .144080 and .329108. The checker also runs zero damage, equal temperatures and the unphased pure state. Stopping immediately and classical scanning give the same six-place native probability. The earlier public propagation returns actual zero-loss words on both. These repeated-scope controls test normalization and the release convention outside the growing theorem.

[PartnerReload](../lean/PartnerReload.lean) at `87193ad84` checks the partner domination against arbitrary complex output rows and the scalar separation of the two excitations. In the Mathlib environment compile `OrderedSweepProjection.lean` to `OrderedSweepProjection.olean` and run `lean --trust=0 PartnerReload.lean` from `lean/` with that directory on `LEAN_PATH`. Lean 4.19 reported only `propext`, `Classical.choice` and `Quot.sound`. The spectral and propagation estimates are mathematical arguments outside Lean.

This covers the stated releases. A general row unloader could add a data-dependent phase on failure. No bound on such interventions or arbitrary quantum algorithms follows.
