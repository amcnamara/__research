# Summing all signed star representatives at dense syndromes

At the fixed row probability $`\rho=2^{-17}`$, the signed sum over every representative of an address gives a normalized state whose Fourier output passes 51% of the actual star checks with probability at least $`1-\exp(-P/320000)`$ on a successful complete YES lift. Every such output supplies a native word. On good NO its passing probability is zero. Independent mask collisions and uniform-character rejection both cost exponential time on either promise. Keeping only the sign of each amplitude can destroy the useful Fourier tail on a connected signed print even when the squared-amplitude law passes overwhelmingly at exactly this $`\rho`$. A separate sign-balanced interpolation replaces normalization by the distribution of one specified parity bit. [Reduction and native rounder](rounding-four-residue-signed-star-profiles-on-the-complete-folded-sat-test.md) · [One physical prefix query](one-weak-parity-marginal-on-a-sign-balanced-path-between-sat-prints.md)

## Fourier law and its normalization

For the received binary even-output matrix $A$, write $`E=\mathop{\mathrm{im}}\nolimits A\subseteq\mathbb F_2^P`$, $`T=\mathop{\mathrm{im}}\nolimits A^\top`$, and $`r=\dim E`$. Each character of $T$ is indexed by a unique word of $E$. Put $`q=1-2\rho=65535/65536`$, $`\lambda=-2\log q`$ and $`d_h(y)=|h+y|`$ for a specified target $h$. Draw the $P$ row bits of $e$ independently with probability $`\rho`$. At every address define
```math
  m(s)=\Pr[A^\top e=s],\qquad
  g_h(s)=\mathbb E[(-1)^{e\cdot h}{\bf1}_{A^\top e=s}].
```
For the character of $`y=A\theta`$, the unnormalized transform of $`g_h`$ is $`\sum_s g_h(s)(-1)^{s\cdot\theta}=q^{d_h(y)}`$. Each disagreeing row gives $`1-2\rho`$ and each agreeing row gives one. The squared Fourier probabilities and their partition function are therefore
```math
  \mu_h(y)=e^{-\lambda d_h(y)}/Z(h),\qquad
  Z(h)=\sum_{y\in E}e^{-\lambda d_h(y)}.
```
These are finite Fourier identities for the actual code, an application of code partition-function duality. Forney's published normal-graph formulation covers finite abelian groups and cyclic factor graphs. All factors used here are expanded above. [Forney, IEEE Transactions on Information Theory 2011, manuscript v4](https://arxiv.org/abs/0911.5508) · [Received signed generator](which-even-outputs-are-attainable-on-the-signed-four-residue-sat-lift.md)

For the constant-one target let $`d_*=\min_{y\in E}d_h(y)`$ and $`\epsilon_0=30\cdot2^{-50}`$. On good YES $`d_*<\epsilon_0P`$. Good NO has $`d_*>0.4965P`$. The actual rank is $r=N=P/59522$. A single best word in the denominator bounds the normalized weight of all words missing more than $0.49P$ checks by
```math
  2^r e^{-\lambda(0.49P-d_*)}\lt e^{-P/320000}
  \quad\hbox{on good YES}.
```
Use $`2/65536\le\lambda\le2/65535`$ and $`\log 2<0.7`$. On good NO the passing set is empty. On any print Gaussian elimination decodes an output with 51% agreement and one can score its actual physical word. The complete regular lift supplies the strict $3(30P)/32$ guarantee only on its stated good event. [Lift probability and rounding bounds](rounding-four-residue-signed-star-profiles-on-the-complete-folded-sat-test.md)

For two independent masks, the probability that their syndromes coincide is $`2^{-r}Z(0)`$. Conditional on coincidence, the product of the two signed reports has mean
```math
 R(h)=Z(h)/Z(0),\qquad
 e^{-\lambda d_*}\le R(h)\le \min\{1,2^r e^{-\lambda d_*}\}.
```
Parseval gives the ratio of squared norms, and $`|g_h|\le m`$ gives its upper bound of one. Translating every codeword by a minimizer of $`d_h`$ proves the lower bound. The remaining upper bound uses the zero word in $Z(0)$. On good YES, $`-P^{-1}\log R(h)\le\lambda\epsilon_0<10^{-18}`$. On good NO it exceeds $1/300000$. Direct iid signs conditional on a return have variance $1-R(h)^2$, so their sample mean has relative mean-square error $(1-R(h)^2)/(nR(h)^2)$ for $n$ returns. Even a perfect positive conditional sampler has an exponential relative-precision cost for this estimator on good NO. The YES lower bound on $R$ can itself decay with $P$.

Choose $r$ independent row directions. Under uniform $`y\in E`$, their bits are independent fair bits. It follows for any $h$ that
```math
  2^{-r}e^{-\lambda d_*}\le 2^{-r}Z(h)
      \le\big((1+q^2)/2\big)^r .
```
This prices direct uniform-codeword rejection for $`\mu_h`$ on both promises. At $h=0$ it also prices the independent-mask collision probability before any sign is read. Direct enumeration of the $2^r$ characters gives a deterministic exponential-time amplitude evaluator at any long address and a sampler for the positive spectrum by rational counting. All integer weights have $O(P+r)$ bits after common rescaling. A bounded-time draw to error $`\xi`$ uses $`O(P+r+\log(1/\xi))`$ random bits by approximating cumulative intervals. Thus the costs and the passing law refer to the same finite state. [Short-address counterexample and sound nonlocal readout](short-pair-products-and-long-triangle-audits-on-signed-sat-stars.md)

For the flattened sign phase $`f_h(s)=\mathop{\mathrm{sgn}}\nolimits g_h(s)`$, choose either sign consistently on zeros. Its genuine NO passing mass is zero. On good YES its passing mass admits the direct lower bound
```math
   \mu_{f_h}(\text{pass})\ \ge\space
     \frac{e^{-\lambda d_*}}{Z(h)}
     (1-e^{-P/640000})^2 .
```
In fact $`\sum_s f_h(s)g_h(s)=\sum_s|g_h(s)|\ge q^{d_*}`$ by the best character. Express this inner product as $`\sum_{y\in E}\widehat f_h(y)q^{d_h(y)}`$ using normalized coefficients of $`f_h`$. Cauchy–Schwarz bounds the failing summands by $`\sqrt{2^r e^{-\lambda\cdot0.49P}}`$, at most $`q^{d_*}e^{-P/640000}`$. A second Cauchy–Schwarz bound on the passing set gives the result. The prefactor is at least $`2^{-r}`$, and equals the mass of one optimum character in the unflattened law. It is also exponentially small on the genuine coherent lift. Indeed $N-c$ independent binary columns have weight $D$ each. Flipping any subset of them increases $`d_h`$ by at most $D$ per flip, giving $`Z(h)e^{\lambda d_*}\ge(1+e^{-\lambda D})^{N-c}`$, where $`c=O(P^{1/5})`$. This estimate supplies no inverse-polynomial guarantee for the flattened phase. The actual tail could be larger on the genuine family.

## When the dense sign is evaluable

Suppose the binary row kernel has a basis of pairwise disjoint dependency supports. Elimination identifies the rows outside the basis and their fundamental circuits. For a direct sum of disjoint circuits and independent rows these are exactly the circuit blocks. For a supplied address, solve once for a representative $e$. On a block the only other representative is its complement. A block of even size gives the same sign in both terms. On an odd block of length $n$, the smaller representative has greater weight in the product measure. The sign there is
```math
 (-1)^{|e_{\rm block}|}\mathop{\mathrm{sgn}}\nolimits(n-2|e_{\rm block}|).
```
The product of these factors with the independent row parities gives an input-derived phase on every issued address, whatever the hidden representative. It uses polynomial-time elimination and comparisons.

On an odd block this formula shifts the Boolean majority spectrum by the all-ones character. The error set of the sampled codeword therefore has the ordinary squared Walsh law of majority. The integer coefficient for an error set of size $l$ is obtained by summing $`(-1)^i\binom li\binom{n-l}j\mathop{\mathrm{sgn}}\nolimits(n-2(i+j))`$ over $i,j$, before division by $2^n$. These $n+1$ layers and unranking a subset give an exact classical draw in polynomial time, with $2n$ fair bits. The mean number of missed rows is $`n c_n`$, $`c_n=2^{1-n}\binom{n-1}{(n-1)/2}`$. A given coordinate is influential exactly when every other vote ties, and the probability of containing that coordinate under the squared Fourier law equals its influence by Parseval. Its first-level coefficient is also $`c_n`$ by pairing its two possible votes. Hence the exact probability of an optimum word on one odd circuit is $`n c_n^2`$, tending to $`2/\pi`$. When every odd circuit has size at least five, $`c_n\le3/8`$, so at least $1-(3/8)/0.49=23/98$ of the full law clears 51% on any union of such circuits. Independent rows and even circuits give only correct bits. Growing products of triples fall outside this positive guarantee. [Dense phase evaluation and exact classical Fourier sampler](../experiments/signed_thermal_fibers_of_disjoint_star_dependencies.py)

If a type occurs $`R_i`$ times as the same augmented row, its selected parity is an independent bit with mean sign $`q^{R_i}`$, and its contribution to the target phase is the parity of that bit. Collapse identical rows first. The score comparing a mask to its complement in an odd block is weighted majority with weights $`\log[(1+q^{R_i})/(1-q^{R_i})]`$, strictly decreasing in $`R_i`$. Equal multiplicities give ordinary majority. On a triple with multiplicities $(a,a,R)$, $`R\ge a`$, the two largest weights tie. If their votes differ, the last vote decides. If they agree, they dominate it. Thus ordinary majority still gives the exact dense sign at every positive activity below $1/2$. Its Fourier error is one of the three singletons or all three, each with probability $1/4$. Each row type is missed with probability $1/2$, even when the multiplicities differ by an arbitrary factor. On $j$ independent blocks of the same multiplicities, the weighted agreement fractions are independent variables in $`[0,1]`$ with mean $1/2$. The flattened 51% tail is at most $`e^{-j/5000}`$ by Hoeffding.

## Two connected controls for loss of the Fourier tail

Take a cycle of $`j\ge3`$ cells with three pivot types in each cell. The three directed edges of the cyclically oriented type triangle index the three even pairs of types. Between adjacent cells use five distinct exterior names for every ordered pair of triangle edges. Each name occurs at the tail and head of its designated edge in each of its cells, with opposite signs. Each pivot type sees thirty outgoing positive and thirty incoming negative exterior slots. Pair the two lists to make thirty clauses with fifteen pivots of either sign. All sixty names at a pivot are distinct. Use $`R_i`$ distinct pivots with these slots per type, and for even $`R_i`$ negate all exterior signs on alternate copies. This preserves the divided even row, since negating an even residue preserves it modulo four. It makes every exterior sign quota exact, including for unequal repetitions.

Before repetition, every even-output profile is even in each type triangle because each column sums to zero within each cell. The binary column span contains every even type vector on each individual cell. Fix the edge type on the neighboring cell and xor columns with two different types here. Their neighbor contributions cancel, and the differences of the three local pairs span the local even code. Multiplicities replicate the three coordinates without further restrictions. The full code is therefore the product of the indicated repeated even triples, although the literal incidence graph is connected.

* At $`R_i=R=D/4=892830`$, every exterior has precisely the registered degree $D$, every pivot has thirty clauses, and $N/P=60/D$. The unflattened mean agreement per cell is $`2/(3+q^{4R})>0.6`$. This follows by summing the weight of one zero type word and three weight-two type words. Independence gives an exponentially small failing tail in $j$. The flattened phase has exponentially small passing mass on these same signed inputs at the same activity. The best agreement here is $2/3$.
* At $`(2,2,2^{47})`$, the optimum misses only $`2/(2^{47}+4)<\epsilon_0`$ of the checks. The all-odd sector already attains this optimum. Rank per pivot is $`2/(2^{47}+4)<1/59522`$, so the original exponential unflattened tail estimate applies. The flattened tail still falls exponentially. This family has a different bounded exterior-degree sequence. Neither control has the genuine repaired lift's short-row expansion.

Six independent hidden physical prints of disjoint circuits were solved through the dense phase. The 61-pivot prints sampled 60 and 56 agreements. On two further three-cell rings at multiplicities $(2,2,2)$ the sampled words had 12 and 4 agreements of 18. At $(2,2,10)$ they had 28 and 16 of 42. Every sampled profile was realized using the even binary columns. Solving the observed pair equations made the two exterior literal truths opposite at each ordinary row, and all ten reconstructed words scored zero on their original microscopic clauses. Thus low profile coverage on these controls is compatible with passing the native verifier. Seventy-two rational Fourier and collision comparisons, 42 majority layers and 96 unequal-replication likelihood comparisons also passed. The full-degree asymptotic examples use the stated formulas. [Disjoint circuits and native tests](../experiments/check_dense_thermal_fibers_and_majority_star_phases.py) · [Repeated connected triangles at the same activity](../experiments/check_flattening_dense_sums_on_repeated_signed_triangles.py)

Lean 4.19.0 checks **signedTransform** for arbitrary integer weights and the actual finite list of hit and missed target bits. A clean **--trust=0 -DwarningAsError=true** build reports only **propext** and **Quot.sound**. The cost and concentration bounds are paper proofs. [Formal Fourier factor](../lean/DenseStarThermalParity.lean)
