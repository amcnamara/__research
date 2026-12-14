# Testing native witness parities with paired forward calls

The [one-copy parity extractor](reading-witnesses-from-random-guard-parity-tests.md) uses coherent mask choices and the inverse of a tester. When the physical experiment can be repeated, a different decision algorithm needs only classical mask inputs and two independently initialized forward calls per trial. Each mask table in each trial is marginally uniform. The calls have a prescribed correlation between their table differences. This also covers programs that prepare a different side state at every classical mask table, with no coherent control of that preparation.

## Which measurements suffice

Let $R$ consist of $`k\ge2`$ independent uniform $n$-bit rows under the target experiment. For a given $R$ let $`M_R`$ be the induced address effect after any mask-dependent initialization of the apparatus and side state. The apparatus may be a fresh independent draw from a distribution specified at $R$, in which case use its mean effect. Let $`a_x=\mathbb E_R \mathrm{Tr}[M_R(|c_R(x)\rangle\langle c_R(x)|-B_R)]`$ as in the original readout. The hardware only needs to accept a classical table and indices $`i\ne j`$, measure a supplied address state $`(|i\rangle+(-1)^b|j\rangle)/\sqrt2`$, and return one bit $A$.

For a prescribed difference $s$, choose a uniform ordered distinct pair $i,j$ and a random table conditional on $`r_i+r_j=s`$ by filling all but one of these two rows freely. Choose $b$ fairly. Define the bounded observation $`Y=\mathbf1_{s\ne0}(-1)^b A`$. The two possible acceptances are $`(M_{ii}+M_{jj})/2\pm\mathop{\mathrm{Re}}\nolimits M_{ij}`$. Thus the mean response $f(s)$ is precisely the ordered-pair average of the real off-diagonal element, set to zero at the origin. With normalized Walsh transform one has
```math
                             \widehat f(x)=a_x/(k-1).
```
Indeed each unequal-row off-diagonal term of the centered matrix is $`k^{-1}(-1)^{(r_i+r_j)\cdot x}`$, and every pair difference is uniform. Independently reinitializing both tests gives
```math
  \mathbb E_{s}\,\mathbb E[Y(s)Y'(s+h)\mid s,h]
       =\mathbb E_s f(s)f(s+h)
       =\sum_x |\widehat f(x)|^2 (-1)^{h\cdot x}
```
for uniform $s$ independent of $h$. Fresh indices, signs and conditional tables are used in the two calls. Both marginal tables are uniform even at fixed $h$. Trials producing zero difference can still be run and their numerical weight set to zero. A reproducible correlated drift within a pair needs a separate bound on its contribution to this identity.

Assume the squared signal on exact representative witnesses is at least a known inverse polynomial on every YES. For polynomial $k$ let $`\mu`$ be the resulting inverse-polynomial lower bound for their mass in $`|\widehat f|^2`$. Parseval bounds its total mass by one. Fix $t$ independent draws from native constant-arity tests of NO loss at least $`\gamma`$, with $`(1-\gamma)^t<\mu/3`$ and $`t=O(\log n)`$. For one such tuple, its simultaneous pass predicate $G(x)$ depends on the explicit set $J$ of at most $O(t)$ bits. Compute its local Walsh coefficients by enumeration, draw $h$ as a uniform subset of $J$, and return $`2^{|J|}\widehat G(h)Y(s)Y'(s+h)`$. Its conditional mean is $`\sum_x |\widehat f(x)|^2 G(x)`$. On YES the unconditioned mean is at least $`\mu`$, and on NO it is at most $`(1-\gamma)^t`$. The bounded observation has polynomial magnitude. Polynomially many independent trials decide with bounded error. All pairs can be scheduled nonadaptively on a given input. A constant raw-loss margin in place of exact success can instead use the centered repeated-test statistic of the [entropy comparison](native-witness-search-with-one-coherent-sample.md). Public constructor coins shared by the two calls can be drawn independently per trial when the squared mass guarantee is averaged over those coins.

Under uniform quantum implementations this is a BQP decision procedure, so the external premise P=BQP would imply P=NP. A classical forward implementation with the same signal gives SAT in BPP, hence in RP by self-reduction and checking full assignments. This operational version of the earlier classical Fourier-moment calculation dispenses with a classical simulator for a quantum effect. Its distinct physical cost is repeatable preparations at paired classical tables; the original coherent extractor still consumes only one copy of its side state. Repeating independent recorded trials can be useful only if their required correlations can actually be evaluated. [Single-copy coherent calculation](reading-witnesses-from-random-guard-parity-tests.md) · [Earlier shift moments](relative-orientations-of-sampler-labels.md)

## One coherent mask seed when the side state is single-use

The single-copy coherent extractor has a second implementation that preserves the original independent-mask performance. Sample $k$ independent classical offset rows $`b_i`$ once per run, then use a single uniform coherent $n$-bit seed $u$. Choose binary linear maps $`T_i`$ such that $`T_i+T_j`$ is invertible for every distinct $i,j$, and set $`r_i=b_i+T_i u`$. At fixed offsets the table is highly correlated. At fixed $u$ the table is uniform over the offsets, exactly the law assumed in the original theorem.

Here is a uniform construction of the maps. Put $`s=\lceil\log_2 k\rceil`$. If $`n\lt s`$ the entire original word range has size less than $k$ and can be enumerated. Otherwise divide the $n$ coordinates into blocks of size $s$, merging any remainder into the last block, whose size is at most $2s-1$. In a block of size $m$ construct $`\mathbb F_{2^m}`$ by exhaustive search for an irreducible polynomial; the search and arithmetic are polynomial in $k$. For each block take $k$ distinct multipliers indexed by the address. $`T_i`$ acts componentwise by those multipliers. Each difference is invertible by field division. The individual $`T_i`$ are allowed to be singular.

For fixed offsets let $`a_x(b)`$ be the centered acceptance averaged just over $u$ with these rows. Use the maximally entangled pair of addresses and accept-sign reflection on the test and its side state as in the original algorithm. After reading the input and output address labels $i,j$ coherently, retain only $`i\ne j`$ and $`r_i+r_j\ne0`$. Conditional on the labels, reversibly replace $u$ by $`r_i+r_j=(T_i+T_j)u+b_i+b_j`$. It is an $n$-bit bijection. A Hadamard transform on this one register suffices. The conditional amplitude at $x,i,j$ is $`-2/\sqrt k`$ times
```math
 \mathbb E_u\left[\mathbf1_{r_i\ne r_j}\,(-1)^{(r_i+r_j)\cdot x}
             (E_R)_{ij}|\psi\rangle\right].
```
There are no other uniform mask registers to postselect on zero. Summing squared norms and applying Cauchy–Schwarz over address pairs again gives output probability at least $`4|a_x(b)|^2/(k-1)`$. Since $`\mathbb E_b a_x(b)=a_x`$, the average output probability retains the original lower bound for every word, including for diffuse witness sets. For original witness score $`\sigma=\sum_{x\in W}|a_x|^2>0`$, at least a fraction $`2\sigma/(k-1)`$ of offset tables have $`\sum_{x\in W}|a_x(b)|^2\ge\sigma/2`$, since this last sum is always at most $(k-1)/4$. This gives reusable classical layouts when the physical tester can compute their mask-dependent operations. The $n$ qubits here count coherent mask randomness. The original possibly larger tester, compiler workspace, address records, and circuit for computing masks still have to be implemented. Full uniformity of a specified pair difference entails at least $n$ random bits in that conditional layout.

## Why independent passive tables can miss the entire signal

Here is a black-box stop test for using a repository of unpaired experiments. Take $k=2$ and $s=(e,z)$ with $e$ one bit, $z$ uniform on $n-1$ bits. Fix a fair sign $g(z)$ independently for each nonzero $z$ and set $g(0)=0$. For a hidden bit $u$ use the address effect
```math
                 M_R=\tfrac12(I+(-1)^{u e}g(z)X),\qquad s=r_1+r_2 .
```
It is a valid effect, including at the zero difference. Here $`f(e,z)=(-1)^{ue}g(z)/2`$. Its entire squared Fourier mass $`(1-2^{1-n})/4`$ lies on word labels with first bit $u$. This is a statement about a fixed one-bit word predicate and the observation model. It gives no native SAT hardness reduction.

Even giving a passive algorithm the complete effect at each independent uniformly drawn table fails to identify which half contains that mass with constant advantage in $`o(2^{(n-1)/2})`$ queries. Conditional on no repetition among observed nonzero $z$, each displayed nonzero sign is an independent fair bit under either value of $u$, even after disclosing both rows. The exceptional probability is at most $`\binom{T}{2}2^{1-n}`$ for $T$ observations. In contrast, choose a shared nonzero $z$ and opposite $e$ in the two calls. An $X$-basis plus-state at each table reads the two signs deterministically and their product determines $u$. A uniform first difference gives the same conclusion except at the known zero-suffix event. This compares passive access with paired control of the same forward device. The full printed circuit could itself disclose its hidden table. The separation does not apply to arbitrary white-box analysis.

The [control](../experiments/paired_forward_tests_for_native_witness_parities.py) evaluates the centered responses on complex effects, compares repeated native-test moments, and exactly counts the distributions of paired and passive observations on a hidden-sign example.
