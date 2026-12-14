# Entanglement needed to sample the physical selectors

Use the original fixed-strength positive ring with its square Margulis selector graph and disjoint sites for the source variables and clauses. Let $X$ be the original source word, $T$ the $N$ selectors and $`\pi`$ the full joint law on all Boolean and ternary variables. The following bounds apply to every compiled gap instance, on both YES and NO inputs. They use the thermal law of the selectors at the prescribed finite strengths. [Compiler and parameter choices](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

A proposal has $R$ components. In each component two parties share a finite-dimensional pure state. Local measurements produce a partition of $(X,T)$ between them, with each party receiving between $N/3$ and $2N/3$ selectors. The cut, state, measurements and weights may depend on every printed clause and may differ between components. The parties can use private randomness, local ancillas and hidden outcomes. Shared resources enter through the state or mixture label. All remaining physical variables may have arbitrary conditional completion. This model also covers local measurements that output the entire physical configuration. Write $`S_j`$ for the von Neumann entropy in bits of one reduced state, and $`\bar S=\sum_j w_j S_j`$. [Local measurement model and the Schatten bound](sampler-counterexamples.md#from-a-product-affinity-to-a-bound-for-quantum-measurements)

**Theorem.** Let $`D_1=a(5+2J\Delta)+1`$, $`\Delta=8`$, $`\eta=(341/342)^{2D_1}/4`$, $`\delta=\eta^2/9`$, and
```math
             g=\frac{N}{960}\log_2\frac1{1-\delta}.
```
For $`1/2\le\beta<1`$, if every component's squared Schmidt coefficients have Rényi entropy of order $`\beta`$ at most $h$, then the full relative second moment satisfies
```math
        C(\pi,Q)\ \ge\ R^{-1}2^{(g-h)(1-\beta)/\beta}.
```
At $`\beta=1/2`$, a Schmidt rank bound $d$ gives $`C\ge2^g/(Rd)`$. For polynomial $R$, sublinear entanglement entropy at any fixed order below one therefore gives exponential cost. For orders below $1/2$, use monotonicity of Rényi entropy and the bound at $1/2$.

For order one there is a sharp tradeoff. At every polynomial moment budget $`1\le B\le N^{O(1)}`$, the minimum $`\bar S`$ permitting $`C(\pi,Q)\le B`$ with polynomially many components is
```math
                                \Theta(N/B).
```
In particular a bounded second moment requires linear mean von Neumann entropy, while $B=N^2$ permits entropy tending to zero. The upper bound is a representation that may use the exact target in its state preparation.

The same measured-state transfer now applies to a separate guarded matching law on every balanced split of its individual binary and ternary registers. Its actual directed guard order realizes the expanding connections, and its six-entry conditional tables have sharp worst low-temperature power $B+1$ at original occurrence degree $B$. [Native matching-guard theorem](balanced-cuts-of-the-native-thermal-matching-guard.md)

## Product affinity on every balanced cut

Fix a placement and let $`P=\pi_{X,T}`$. Across this cut let $L$ be the operator norm of the entrywise square root of its probability matrix. This equals the maximum affinity with a product law because the maximum in the bilinear form of a nonnegative matrix is attained by nonnegative unit vectors. We prove $`L\le2^{-g/2}`$.

For an arbitrary product across the parties, pin its recorded source word $x$. If this event has positive proposal probability, the two selector subvectors are still independent because the restrictions on $X$ are local to their respective parties. In the physical target conditioned on $x$, every printed clause at a work site has only its own selector and its private gate or reward bits left. Its final clause, even when it omits the selector, is included among the local gate factors. Equality edges on the selector expander are the only clauses linking two such sites. Thus the two-site bridge deletion and finite-energy estimate apply at every $x$, regardless of literal signs and of whether $x$ satisfies any clause. The private-edge count $`2(D_1+a)`$ covers two sites with complete work groups, including the probe. After cutting their incident bridges, the local two-site weights factor as unary terms times $`\lambda^{Jm[\,b\ne c\,]}`$ for internal edge multiplicity $`m\ge1`$. Restoring the bridges loses at most $`\rho^{16D_1}`$ on the odds ratio. With $`\lambda\le2^{-96}`$ and $`\rho^{2D_1}\le2`$, the restored odds exceed two, and all four probabilities are at least $`\eta`$. These estimates hold after summing all still-unexposed gates, selectors and physical spins when the neighboring exterior selectors are fixed. [Local proof and determinant estimate](sampler-counterexamples.md#independent-selector-defects-after-exact-ladder-sampling)

The balanced cut has at least $(9/20)N/3$ crossing edges. Greedy deletion of both endpoints and their neighbors in the whole selector graph charges at most 144 crossing edges per retained pair. It yields an induced crossing matching of size $`\ell\ge N/960`$. Expose its exterior then its pairs. Under the product proposal each current pair has independent endpoints at every reachable prefix, even though its earlier sites may be correlated with it within either party. Under the target the square-root table of each current pair has squared largest singular value at most $`1-\delta`$ by the preceding two-site calculation. Backward summation gives conditional affinity at most $`(1-\delta)^{\ell/2}`$. Averaging over $x$ costs at most the affinity of the two source marginals, which is at most one. This proves the norm bound. The argument charges no probability for pinning one particular source or phase. [Expansion and conditioning across repeated blocks](sampler-counterexamples.md#how-large-a-selector-block-must-be)

The same bound on $L$ holds if other physical variables are also assigned to the parties, since local marginalization preserves products and increases affinity. In particular the normalized coherent state with amplitudes $`\sqrt{\pi(\omega)}`$ has largest squared Schmidt coefficient at most $`2^{-g}`$ on every such cut. A binary tree tensor network with one measured variable at each leaf has an edge balancing the $N$ selector leaves. At a centroid for their unit weights, the at most three branches each have weight at most $N/2$ and some branch has weight at least $N/3$. Thus even allowing an arbitrary tree per mixture component, polynomial bond dimensions give exponential full cost.

## Local measurements and the entropy budget

For a component with a pure shared state, local measurement isometries group its amplitude matrix into outcome blocks $`M_{j,v}`$ whose squared Frobenius norms are $`Q_j(v)`$, with $v$ denoting the shared observed record $(X,T)$. The isometries preserve the singular values. Applying the Schatten affinity bound to $`L\le2^{-g/2}`$ gives $`H(P,Q_j)\le (2^{(h-g)/2})^{(1-\beta)/\beta}`$. The square-root mixture costs at most $`\sqrt R`$ in affinity. Projection to $(X,T)$ and the inequality $`C\ge1/H^2`$ give the first theorem. [Derivation for arbitrary local effects](sampler-counterexamples.md#from-a-product-affinity-to-a-bound-for-quantum-measurements)

For the von Neumann bound choose any integer $`D\ge2`$. Split each amplitude matrix into its first $D$ Schmidt terms $`A_j`$ and its tail $`F_j`$, with $`\|F_j\|_F^2=p_j`$. A subnormalized state of rank at most $D$ and Frobenius norm at most one has affinity with $P$ at most $`\sqrt D\,L`$. This follows by summing its Schmidt coefficients in the operator-norm inequality at order $1/2$. For each observed record the triangle inequality in the direct sum of all components' outcome blocks gives
```math
 \sqrt{Q_{X,T}(v)}
 \ \le\ \left(\sum_j w_j\|A_{j,v}\|_F^2\right)^{1/2}
       +\left(\sum_j w_j\|F_{j,v}\|_F^2\right)^{1/2}.
```
In the first sum use square-root subadditivity and the rank bound for each cut. In the second sum keep the mixture together and use Cauchy–Schwarz over $v$ against $`\sqrt{P(v)}`$. This bounds the total affinity by $`\sqrt{RD}\,2^{-g/2}+\sqrt{\sum_j w_jp_j}`$. Every squared Schmidt coefficient beyond index $D$ is at most $1/D$, so $`S_j\ge p_j\log_2 D`$. Since $`C(\pi,Q)^{-1/2}\le H(P,Q_{X,T})`$, it follows that
```math
       \bar S\ \ge\ \log_2 D
       \left(C(\pi,Q)^{-1/2}-\sqrt{RD}\,2^{-g/2}\right)_+^2 .
```
Take $`D=2^{\lfloor g/2\rfloor}`$ for sufficiently large $N$. If $R,B$ are polynomial and $`C\le B`$, the second term in parentheses is at most $`1/(2\sqrt B)`$. This gives $`\bar S\ge\lfloor g/2\rfloor/(4B)`$.

For the matching upper bound, choose any balanced cut and any product output word. Prepare orthogonal flags on both sides in a superposition of the product branch of weight $`1-\epsilon`$ and the coherent full target of weight $`\epsilon=1/B`$. Measuring the output words and ignoring the local flags gives a law $`Q\ge\epsilon\pi`$ and hence $`C\le B`$. Orthogonality of the flags gives $`S=h_2(\epsilon)+\epsilon S(\sqrt\pi)`$. The full physical output has $O(N)$ Boolean and ternary symbols at these fixed strengths, so $`S(\sqrt\pi)=O(N)`$. The binary entropy satisfies $`h_2(\epsilon)\le\epsilon\log_2(e/\epsilon)`$, proving $S=O(N/B)$ for polynomial $B$, including $B=1$. The construction requires access to the exact target amplitudes. Efficient preparation on arbitrary gap inputs and estimation of a single named observable remain separate questions.

On a miniature interleaved ring using the 341/342 factors, 40 conditional determinants were positive. Rational operator-norm certificates verified the conditional bound across all 16 tested cuts, including placements with the source split between the parties. The smallest certified squared-norm deficit exceeded $`2.14\cdot10^{-8}`$ on that fixture. The checker also tested 36 weighted Schmidt truncations with signed amplitudes and hidden measurement outcomes, and 256 flagged exact-target comparisons. The original-strength asymptotic constant is the $g$ in the theorem. [Exact controls](../experiments/physical_selector_born_cuts.py)

    python3 -B experiments/physical_selector_born_cuts.py
