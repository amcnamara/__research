# Selecting a source word by coherent comparisons of raw losses

The integer number of failed clauses can identify an entire source word in a constant number of coherent queries, even on an image where arbitrary coherent access to the single pass/fail bit requires exponentially many queries. This is a measurement comparison on a specified family. If the signed clauses themselves are supplied, Gaussian elimination already solves the family in polynomial time. The construction also separates coherent changes that can travel between folded witnesses from those that only reweight them.

## A raw loss whose coherent differences reveal the signs

Let $`a_1,\ldots,a_m`$ be known distinct nonempty binary row supports of width at most $k$, with each site in at most $D$ rows. The signs $`b_j`$ in the equations $`a_j\cdot u=b_j`$ are hidden from the oracle algorithm. Suppose there is a publicly computable reversible encoding of any candidate $u$ on which the total raw clause loss is
```math
 R_b(u)=G(u)+\sum_j [a_j\cdot u\ne b_j],
```
where $G$ and the unsigned reference $`R_0`$ are known. A raw query returns the **integer** loss into a work register. XORing or subtracting this known reference gives the signed statistic
```math
 g(u)=R_b(u)-R_0(u)=\sum_j b_j(-1)^{a_j\cdot u}.
```
Repeated coherent evaluation at known translations is allowed; storing and reversing the intermediate evaluations uncomputes all query work.

First label the sites by vectors $`\ell_i\in\mathbb F_2^r`$ so the row hashes $`h_j=\sum_{i\in a_j}\ell_i`$ differ whenever two rows intersect. Every intersecting pair gives the condition that the sum on its nonempty symmetric difference be nonzero. Process sites in index order. A condition forbids just one label when the last site of its symmetric difference is processed. Each site is in at most $Dk(D-1)$ such differences, by first choosing an incident row, then one of its sites and a different row on it. Thus $`2^r>Dk(D-1)`$ choices suffice, with $r=0$ allowed when there are no intersecting pairs. Greedy construction takes polynomial time. Every hash class is now a matching.

Write $`(Vv)_i=\ell_i\cdot v`$. For each hash $c$ form the exact integer
```math
 g_c(u)=2^{-r}\sum_{v\in\mathbb F_2^r}(-1)^{c\cdot v}g(u+Vv)
       =\sum_{j:h_j=c} b_j(-1)^{a_j\cdot u}.
```
The identity is character orthogonality. Starting with the uniform superposition over $u$, apply the phase $`i^{g_c(u)}`$ and Hadamards to all source bits. Since $`i^{(-1)^z}=i(-1)^z`$, the measured word is exactly
```math
  z_c=\bigoplus_{j:h_j=c,\ b_j=1}a_j .
```
For each row of the matching, any one of its sites in $`z_c`$ returns its unknown bit $`b_j`$. Computing and uncomputing all phases takes at most $`2\cdot4^r`$ raw loss queries for the whole source and polynomial other work at fixed $k,D$. The projected phase can also be applied when its integer exponent is negative. A single unfiltered phase would return $`A^\mathsf{T}b`$, which can vanish for every consistent target. If the recovered system is consistent, elimination produces a solution; any additional known constraints $G$ must still be imposed. In particular full column rank and consistency determine the word exactly.

## One ordinary proper formula with two different oracle interfaces

For a connected explicit family, take complete ternary parity systems on six-site blocks, with consecutive blocks sharing one site and otherwise disjoint. Use new distinct connector sites for the two neighboring blocks. The matrix has full column rank. Within a block the difference of two triples sharing two sites gives any chosen pair, and an odd triple extends the span of all even vectors to the full six-site space. The union spans every site. But $`A^\mathsf{T}A=0`$ over $`\mathbb F_2`$: in one block each site occurs ten times and each pair four times. The maximum occurrence in parity rows is twenty. Take any $`w\in\{0,1\}^n`$ and $b=Aw$. Printing the four forbidden proper ternaries per parity test gives exactly one failed clause per incorrect equation. All-pass has unique word $w$. The phase comparisons recover it deterministically in the sense of success probability one, although the unfiltered output is always zero.

The public positive control can also run on the many-representative extension. Replace each source bit by three shares with occurrence majority outputs and private equality partners. Optionally append the unique affine folded encoder to this proper source. Keep a fixed order of ports in each old parity packet, changing only literal signs with $b$. A candidate $u$ has a publicly computable canonical assignment on this layout: set each share and its partners to $`u_i`$, each occurrence output to its parent's bit, and compute all affine probe and copy values. All added tests pass for every $u$ regardless of the unknown signs. The old loss is precisely $`R_b(u)`$ with $G=0$. After learning $b$, regenerate the canonical representative of the recovered $w$. This chooses one actual satisfying physical word among the $4^n$ presentations without being given one in advance. [Majority and folded encoders](witness-preserving-pins.md)

Now expose only the pass predicate of the same layout, as a reversible bit or controlled phase oracle. Allow arbitrary unitaries, ancillary registers, multiple candidate registers and adaptive measurements. If the auxiliary constraints fail there is no accepting signing. Otherwise the vote word is fixed by the physical assignment, and only its own signing can accept it, since $A$ has full column rank. The accepting subspaces $`P_w`$ for different $w$ are therefore mutually orthogonal. With $T$ queries and an output list of at most $L$ candidate **old words**, success for uniform $w$ is bounded by
```math
                       (2T+\sqrt L)^2/2^n.
```
Indeed, purify the computation and compare with the always-false oracle. At query $t$ let its state on that reference computation be $`\phi_t`$. The hybrid bound on the final state difference for signing $w$ is at most $`2\sum_t\|P_w\phi_t\|`$. Summing its square over $w$ gives at most $4T^2$ by Cauchy and orthogonality. On the reference output the sum of success probabilities over $w$ is at most $L$. The triangle inequality in the direct sum of the signing-indexed successful-output spaces gives the display. Joint comparisons implemented using multiple query registers pay the number of underlying calls. The bound also gives a worst-case signing. It neither limits a reader of the signed clauses nor assumes the query states are confined to valid candidates.

On the calibrated folded layout the same bound applies to a polynomial weak-advice list after replacing $L$ by the polynomial root count of the appropriate decoder. Probe positions, field operations and code generator are independent of $b$ in this public layout. List all decoder roots before checking the unknown old clauses, then compute their vote words. An exact or supported canonical or noncanonical message for $w$ lists that vote. The literal-margin result fixes the output exponent before choosing the compiler. The one-call whole-word result uses its stated greater-than-two-thirds agreement-surplus exponent. [Literal decoder](folded-literal-advice.md) · [Whole-word decoder](weak-literal-advice.md)

A classical decision tree querying the integer raw loss has at most $(M+1)^T$ transcripts if the printed formula has $M$ clauses. Even queries outside the canonical assignments have values in $`0,\ldots,M`$. For a uniform hidden $w$, averaging over classical coins gives list success at most $L(M+1)^T/2^n$. Thus classical raw queries cost $`\Omega(n/\log M)`$ at constant success and polynomial list size. This oracle distinction does not turn the explicit parity system into a hard classical SAT instance. For a general proper ternary loss, classical queries on all assignments of Hamming weight at most three already recover its real multilinear expansion by finite differences. An unconditional exponential lower bound on exact-loss query count for arbitrary postprocessing could not follow merely from the difficulty of finding a minimizing word.

## Paying for coherent motion between distinct valid physical words

Consider any raw formula whose set $C$ of satisfying physical words has minimum Hamming distance $d$. For example use the specified unique-extension folded layout's proved probe distance. Let the system start supported on a subset $`A\subseteq C`$ and let $`p_*`$ be its final probability on $`C\setminus A`$. Allow arbitrary work registers and mixed states. In one step require only that every transition operator have zero computational-basis matrix elements between physical words farther than $k$ apart, for $`k\ge1`$. This includes coherent sums over many alternative $k$-site changes, arbitrary diagonal raw-cost queries, and outcome-dependent channels with a classical history register. A simultaneous parallel operation that can move many sites must be charged at its actual range.

If $`\rho_t`$ is the state before step $t+1$ and $`P_{\rm bad}`$ tests positive raw loss, then
```math
 \sum_{t=0}^{T-1}\mathop{\mathrm{tr}}\nolimits(P_{\rm bad}\rho_t)
       \ \ge\ \left\lfloor\frac{d-1}{k}\right\rfloor p_* .
```
To see this write $`D(x)=\min_{a\in A}|x+a|`$. An output with $`D\ge r`$ can only receive amplitude from inputs with $`D\ge r-k`$. For a trace-preserving channel the adjoint image of its output threshold projector is positive, bounded by identity, and supported on that input region. Hence the increase in threshold probability in a step is bounded by the pre-step probability in $`r-k\le D\lt r`$. Take the disjoint intervals $r=jk+1$, $`1\le j\le\lfloor(d-1)/k\rfloor`$. They all lie strictly between distance zero and $d$, hence contain only invalid physical words. Across all steps each threshold gains at least $`p_*`$. Summing proves the inequality. With postselection, count the unconditional probability of successful arrival and keep the failure flag in the channel. With a bound $`\eta`$ on every pre-step bad probability this gives $`T\eta\ge\lfloor(d-1)/k\rfloor p_*`$. It applies also to a tensor product of valid copies under physical Hamming distance on their combined sites. The left side is an integrated probability; it does not assume an actual intermediate measurement or assert exponential slowdown.

The canonical inference circuit above avoids that motion restriction by working in candidate registers, computing and reversing full encodings during a raw query, then generating the selected physical word. It makes no zero-loss-path assumption about intermediate hardware configurations. [Folded distance](witness-preserving-pins.md#long-distance-physical-repairs-from-short-residual-changes) · [Exact controls](../experiments/quantum_witness_selection.py)
