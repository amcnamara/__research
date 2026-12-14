# Wall locations distinguish the physical equality cycle

Consider one cycle of $n$ zero-sign equalities at the original fixed IS ring strengths. Give each equality its two allocated clause slots and keep the physical wiring fixed. At each edge we may exchange which slot receives $`(\neg x_i\lor x_j\lor x_j)`$ and which receives $`(x_i\lor\neg x_j\lor\neg x_j)`$. Both encodings require the same equality. Write $`\xi\in\{0,1\}^n`$ for these choices and $`\pi_\xi`$ for the full normalized target. For any proposed source law $q$, the proposal with the exact target conditional for all remaining sites has relative second moment

```math
 C(\pi_\xi,Q)=\sum_x\frac{\pi_{\xi,X}(x)^2}{q(x)}.
```

**Theorem.** For each sufficiently large $n$ some legal slot ordering gives $`C\ge\exp(c_0 n)`$, with $`c_0>0`$ depending only on the fixed strengths, for every mixture of the following source laws.

- The wall set is uniform conditional on its size. Its size distribution and the choice of a global spin lift may depend on the whole input.
- The passive homogeneous product gives each source bit one-bit odds $`\lambda`$, or the proposal uses its global complement.

The mixture weights are arbitrary. This covers every positive number of ordinary Swendsen–Wang sweeps from either monochromatic phase, including an exact draw from the homogeneous active cycle. Even using the *true physical histogram* of the total number of walls in the first component gives the bound. At sufficiently long **constant** spacer length $K$ the same conclusion holds for every ordering. The first claim uses every choice of constants permitted by the original compiler. The second gives a sufficient condition for any prescribed layout. [Active sweep law](swendsen-wang-burn-in-on-an-equality-cycle.md) · [Fixed-strength compiler](interior-selector-marginal.md)

### Moving one wall past a fixed interval of pins

Write $`\rho=b_+/b_-`$ for the bridge ratio and $a$ for the fixed number of repetitions of each body clause. Flipping the truth of a single repeated clause from true to false changes its isolated weight by $`\lambda`$. If $j$ private pair controls change, the ratio contributed by integrated bridges lies in $`[\rho^{-2j},\rho^{2j}]`$ by deleting the bridges incident to those pairs. Set

```math
 \beta_-=\lambda\rho^{-2a},\quad \beta_+=\lambda\rho^{2a},\quad D=\beta_-^{-20}.
```

The compiler gives $`\lambda\le2^{-96}`$ and $`\rho^{2D_1}\le2`$ for $`D_1=a(B+2J\Delta)+1`$, where $J$ is the equality multiplicity, $`\Delta=8`$ the maximum selector degree and $B=5$ the work-clause bound. In particular $`0<\beta_-\le\beta_+<1`$. At fixed source word, clause slots and other Boolean variables, a named selector has conditional probability at least

```math
 c=\frac{\lambda^{B+2J\Delta}}{2+\lambda^{B+2J\Delta}}>0
```

of being inactive. Indeed flipping it changes at most $`B+2J\Delta`$ isolated body clauses and at most $`D_1`$ private pair controls, including the neutral probe. In the active-majority sector each particular selector has inactive probability at most $1/32$, even conditional on the source and all other **nonselector** Boolean variables. Flipping its connected inactive component keeps it in that sector, and the compiler's component counting bound is uniform under this conditioning. The full YES target gives active majority probability at least $31/32$. [Local bridge comparison and minority-component proof](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

Temporarily sum the unnormalized weights over all $2^n$ slot orderings. The resulting normalized law is a mixture of the $`\pi_\xi`$ with weights proportional to their partitions. Fix all source sites outside an interval of $L$ spins, with left neighbor zero and right neighbor one. Compare the interior words $0^L$ and $1^L$. Both put exactly one wall between the two neighbors. When changing the interior, also exchange the two clause slots on every edge internal to the interval. This is a bijection of the orderings, its own inverse. At fixed selectors, gates and rewards, every Boolean gate input in the internal slots has precisely its former value. Only the two boundary edges and the source pins can change. The former use at most 20 body clauses altogether. At a source pin the change from zero to one creates exactly one failed body clause when its selector is inactive. If $I$ of the $L$ pin selectors are inactive, the ratio of complete Boolean weights after ternary integration lies between $`D^{-1}\beta_-^I`$ and $`D\beta_+^I`$.

Dividing the summed weights of $1^L$ and $0^L$ expresses their odds as an expectation under the zero-interior law. Successively exposing the pin selectors, their uniform finite-energy lower bound gives $`\mathbb E[\beta_+^I]\le(1-c(1-\beta_+))^L`$. In the active-majority sector, $`\mathbb E[I]\le L/32`$ and Jensen gives $`\mathbb E[\beta_-^I]\ge\beta_-^{L/32}`$. The bijection leaves all selectors fixed. Consequently the **full** odds are at most $`U_L`$, and the **active-majority** odds are at least $`V_L`$, where

```math
 U_L=D(1-c(1-\beta_+))^L,\qquad V_L=D^{-1}\beta_-^{L/32}.
```

These statements hold for every fixed exterior source assignment. Since $`\beta_-\ge\lambda/2`$ and $`\lambda\le2^{-96}`$, $`\beta_-^{1/32}>\lambda`$. Choose a constant $L$ divisible by 32 so large that $`U_L<1`$, $`V_L>\lambda^L`$, and $`V_L/(1+V_L)<1/4`$. Thus the full law disfavors an all-one interior relative to the fair choice, while the active-majority law assigns it higher odds than the passive product. The separating constants can be extremely small.

### An event on wall positions with exponential separation

Take $`m=\lfloor n/(L+2)\rfloor`$ disjoint windows of $L+2$ spins. A window is eligible if its endpoints are $0,1$ in that order and its $L$ interior spins are constant. Record all source spins except for the interior orientations of the eligible windows, together with their indices. Given this record, every choice of the missing orientations has exactly the same total number of walls. A spin-complement-symmetric lift of any wall-count law makes those orientations independent fair bits. The passive product gives them independent one probabilities $`p_0=\lambda^L/(1+\lambda^L)`$, and its complement gives $`1-p_0`$.

A fixed eligible pattern has conditional probability at least $`\eta=2^{-(L+2)}\beta_-^{21(L+2)}>0`$ under the physical law, for every exterior, ordering, and choice of the other Boolean variables. To see this, changing one source spin affects its pin and at most four five-clause gates. Comparing the proposed fixed pattern to every other pattern gives the stated lower bound after summing. The comparison also holds in the active-majority sector. Thus the number $M$ of eligible windows stochastically dominates $`\mathop{\mathrm{Bin}}\nolimits(m,\eta)`$ by successive conditional sampling.

Put $`v=V_L/(1+V_L)`$ and $`u=U_L/(1+U_L)`$. Fix numbers $`p_0\lt A_0\lt v`$ and $`u\lt B_0<1/2`$ with $`A_0\lt B_0`$, possible by the choice of $L$ (one can take $`A_0<1/4`$ and $`B_0>1/4`$). Let $E$ require $`M\ge\eta m/2`$ and a fraction in $`[A_0,B_0]`$ of eligible interiors equal to one. Conditional on the record and previously exposed orientations, the one probability is at most $u$ under the full summed law and at least $v$ under its active-majority law. The same odds inequalities persist when integrating the unspecified orientations. Binomial tail bounds, applied separately to these two laws, give the summed physical law probability at least $`31/32-\exp(-\Omega(n))`$ for $E$. The lower-tail error uses the active-majority mass; the upper-tail error uses the full law.

Let $`E^{\pm}`$ accept if either spin lift is in $E$. This is a test of the **wall set alone**. Each wall-count law gives it probability at most $`2\exp(-\Omega(n))`$ by using its symmetric lift and the fair orientations. For the passive product, the two lifts in this union use the two biases $`p_0`$ and $`1-p_0`$ on their respective records. Both lie outside the acceptance interval by a fixed margin. These bounds apply at each ordering and to every allowed mixture, even with input-dependent weights.

Some fixed $`\xi`$ has $`\pi_\xi(E^{\pm})`$ at least the average under the partition-weighted mixture. Cauchy–Schwarz on this event proves the exponential lower bound. The argument gives an existence result among encodings of the same cycle. For example, an exhaustive deterministic definition selects the first ordering maximizing its physical event probability, using exact finite partitions and rational choices of the thresholds. Efficient construction of that ordering at every allowed spacer length is open.

**An evaluable source proposal that passes the event.** Give a spin word weight $`t^{\#\mathrm{walls}}v^{\#\mathrm{ones}}`$ with rational $`v\in(\lambda,1)`$ chosen so that $`A_0\lt v^L/(1+v^L)\lt B_0`$. Such a choice exists since $`p_0\lt A_0\lt B_0<1/2`$. Given an eligible-window record the missing orientations are now independent with exactly this intermediate one probability. Every fixed eligible pattern has conditional probability at least $`2^{-(L+2)}\lambda^{3(L+2)}\ge\eta`$, since changing one spin affects one field and two edges. This proposal therefore gives $`E^{\pm}`$ probability $`1-\exp(-\Omega(n))`$. Two-state transfer with entries $`T_{ij}=t^{[i\ne j]}v^j`$ evaluates its probabilities and samples on the cycle by conditioning on the first spin. The field calibrates this statistic. A later balanced-cut argument gives exponential physical second moment for every field on every layout at sufficiently long fixed spacers. The field cost at shorter compiler-permitted spacers remains open. [Full source bound](balanced-cuts-of-the-physical-cycle-source.md)

### A sufficient constant spacer length for every ordering

One can omit the slot exchanges if the fixed bridge perturbation is small enough. At fixed source and selectors sum the isolated private gates and rewards first. On each internal aligned edge the two gate factors multiply to the same $`A=(1+\lambda)(1+\lambda^2)`$ in both interiors, for any settings of its two selectors. At a wall the additional factor is either one or $t$ according to the selector of its violated direction. The isolated likelihood ratio is therefore in $`[t^2\lambda^I,t^{-2}\lambda^I]`$. [Gate factors](sampler-counterexamples.md#a-connected-source-with-two-concentrated-phases)

To compare actual integrated bridges, exclude all pairs belonging to either complete gate on the $L+1$ touched edges, and the $L$ pin groups. At most $a(10(L+1)+L)$ pairs are excluded. Without their incident bridges the remaining bridge expectation is identical at the two source words. Each excluded gate's private bit and all factors sharing it were excluded together. Restoring the bridges costs at most $`\rho^{42a(L+2)}`$ in either direction, a conservative bound. The preceding argument now gives upper odds at most $`t^{-2}\rho^{84a}[\rho^{42a}(1-c(1-\lambda))]^L`$ and active-majority lower odds at least $`t^2\rho^{-84a}[\rho^{-42a}\lambda^{1/32}]^L`$. Choose $K$ so that

```math
 \rho^{42a}(1-c(1-\lambda))<1,\qquad
 \rho^{-42a}\lambda^{1/32}>\lambda .
```

For fixed $a,J$ both strict inequalities hold for all sufficiently large constant $K$ because $`\rho\to1`$. Then the same windows work for every fixed assignment of clause slots and every ordering of the physical pairs, at all sufficiently large $n$.

The checker verifies all 128 internal gate-slot identities and 64 exact integer transfer comparisons on complete Boolean words with 16 Margulis selectors and shuffled physical wiring. On a three-site cycle it sums all clause-slot choices, nine selectors, six private gates, nine rewards and the ternary ring. With the literal 341/342 tables and small control parameters $a=J=1,K=2$, the two-wall words 011 and 001 have odds $`0.9998047066\ldots`$, strictly between the passive odds and one. The asymptotic theorem uses the compiler's stated low-temperature bounds. The finite controls check its local comparisons and the wall-location effect. [Reproducer](../experiments/physical_cycle_wall_locations.py)

    python3 -B experiments/physical_cycle_wall_locations.py
