# The exact clock threshold with hidden keys

**CLOCK, r1852.** The [ordinary packing theorem](one-verifier-against-every-padded-polynomial-clock.md#pack-the-old-word-including-the-low-bits-of-the-length) has an exact endpoint. One can realize every positive rational threshold even if classical machines simulate quantum ones with bounded error. This is a relative result.

For each rational $`C\gt0`$ there is a recursive oracle $A$ for which

```math
\mathrm P^A=\mathrm{BQP}^A
\subsetneq \mathrm{UP}^A\cap\mathrm{coUP}^A,\qquad
\mathrm E^A=\mathrm{NE}^A,\qquad
\mathcal C^A(\alpha)\ \Longleftrightarrow\ \alpha\ge 1/C
\quad(\alpha\in\mathbb Q_{>0}).
```

Here $`\mathcal C(\alpha)`$ means coverage of every program and every positive integer clock $k$ on its own column by a single NP verifier. Up to $`\lfloor\alpha k\lfloor\log N\rfloor\rfloor`$ terminal bits of the tail are free at actual input length $N$. All other tail bits are zero. The budget is $`(N+2)^k`$ steps. All logarithms are binary. In this construction every nondeterministic $`2^{o(n)}`$ time language has deterministic time $`2^{(C+\epsilon)n}`$ for every $`\epsilon\gt0`$, yet one linear-time unambiguous language with an unambiguous complement evades even deterministic time $`2^{Cn}`$ with any constant multiplier.

The [upward separation comparison by Allender, pages 3 and 9–11](https://people.cs.rutgers.edu/~allender/papers/mst.upsep.pdf#page=3) credits Dekhtyar and Wilson for the first collapse of exponential time with polynomial separation relative to oracles. Its Theorem 1 uses a longer, self-referential summary tag and counts entire response vectors for a double-exponential collapse. Grant both precedents. [Fortnow and Rogers, version 1, Theorem 4.2](https://arxiv.org/pdf/cs/9811023v1#page=9) already obtain the quantum collapse and unambiguous separation. Here the rate demands a full vector of hard labels at each chosen length. There are exponentially many keys there, so the [sparse extension result](sparse-extensions-preserve-deterministic-promise-quantum-simulation.md) does not supply the quantum step. We prove both estimates needed for the same table. We make no priority claim.

## Access and upper rate

Use disjoint fixed query tags for ordinary TQBF, a key table $G$, and a summary $Y$. Each bit of an address must be written. Invalid queries return zero. Set

```math
D=\lceil C\rceil+3,\qquad a=1+\lfloor1/C\rfloor,
\qquad n_0=4,\qquad n_{i+1}=2^{D n_i}.
```

For each $`x\in\{0,1\}^n`$, $`n\ge1`$, exactly one key $`w_x`$ of $Dn$ bits is valid. Query $`G(x,w)`$ by concatenation. Off the tower the key is all zeroes. On a tower length we shall choose all keys at once. Take $`H(x)`$ equal to the first key bit, with $`H(\epsilon)=0`$. Guessing the full key verifies either sign unambiguously.

For each nonempty word $z$ of length $`\ell`$ reserve a single summary bit at the address $z$ extended with zeroes to length

```math
R(\ell)=\ell+2^{\lceil C\ell\rceil+\lceil\sqrt{\ell}\rceil}.
```

This is strictly increasing. Parse $`z=\widehat e\,1^{at}0x`$ with $`\widehat e=1^{|e|}0e`$. The bit says that the nondeterministic oracle program $e$ accepts $x$ on at least one branch by step $`2^t`$. All queries including recursive calls are strictly shorter since $`aC\gt1`$. This defines $Y$ by length once $G$ is given.

For each fixed NE machine on $n$ bits one can take $t=O(n)$ and ask this query in E. For subexponential time take $`t=\lceil\delta n\rceil+O(1)`$ for arbitrarily small rational $`\delta\gt0`$, enlarging the constant for early lengths. Then $`\ell=n+at+O_e(1)`$. Even allowing a polylogarithmic factor for writing the query, the limiting upper coefficient in the time exponent is at most $`C(1+a\delta)`$. This proves the upper bounds.

## How many vectors can one program predict?

Fix a length $n$ on the tower and write $`M=2^n`$. First give the program any fixed response vector for every accessible summary bit. Fix earlier keys as well. Concatenate all $M$ runs, with time limit $q$ each, in lexical order. If $q$ is shorter than the next tower length the only unknown values are exact guesses of keys at length $n$. This is a deterministic tree of at most $`Q=Mq`$ adaptive probes. It can retain every prior answer. Malformed inputs, clocks, TQBF calls and arbitrary internal calculations can be included in the tree at no extra information cost.

Choose the table uniformly, with one independent uniform key per row. Each key has a Boolean label and $`T=2^{Dn-1}`$ possible tails. Suppose each terminal prediction allows at most $V$ label vectors. If a set of cells is already fixed and $m$ remain, then the number of winning completions below any subtree of depth $j$ is at most

```math
V T^m (1+1/T)^j.
```

At a leaf, choose the labels and then the tails of the unfixed cells. A probe of a fixed cell only follows one branch. Otherwise upper bound the negative branch by forgetting its restriction and the positive branch by fixing the cell. This gives the factor $`1+1/T`$. The proof permits repeated successful probes.

At most $`M/4`$ errors means at least $`3M/4`$ agreements. Give a match weight three and a miss weight one. The product summed over all vectors is $`4^M`$. Hence the fraction of tables that can be this well predicted is at most

```math
2^{-M}\frac{4^M}{3^{3M/4}}\,(1+1/T)^Q
\ \le\ 2^{-M/8}(1+1/T)^Q,
\qquad 2^8/3^6\lt1/2.
```

If up to $s$ auxiliary bits may depend arbitrarily on the table, multiply by $`2^s`$ by a union bound. This is uniform over the choice of vector, including summaries that themselves ask about the current table. Independence of the actual advice would be an incorrect assumption here.

At tower stage $i$ target a deterministic program and positive integer multiplier $b$, visiting every such pair infinitely often. Take

```math
q=2^{\lceil Cn\rceil+\lceil\log b\rceil},\qquad
s=\sum_{\ell\ge1:\ R(\ell)\le q}2^\ell .
```

For fixed $b$ every visible $`\ell`$ is at most $`n-\Omega_C(\sqrt n)`$ eventually. Indeed below $`n/2`$ this is automatic, and above it the square-root term already costs at least $`\sqrt{n/2}`$. So $s=o(M)$. Also $`Q/T\to0`$ since $`D\gt C+1`$. Impose the prediction failure whenever $`q\lt 2^{Dn}`$, $`16s\lt M`$, $`4Q\le T`$, and $`M\ge64`$. Under these checks the excluded fraction is less than a quarter, using $`(1+1/T)^Q\le\sum_{j\ge0}(Q/T)^j\lt2`$. All checks eventually pass for each pair. At shorter lengths impose only the quantum condition below.

## One dictionary for a reference computation

For the moment fix one quantum circuit description with at most $r$ queries, $`r\ge64`$. Only membership in the $n$-bit rows of $G$ is unresolved. Other access, classical data and the input are fixed. Allow arbitrary fixed gates between queries. For each set $d$ of known true addresses use a reference circuit which answers one exactly on $d$ on the unresolved tag. Let $`p_d(u)`$ be the query probability at the valid address $u$, averaged over the unresolved query instants in the reference. These nonnegative weights sum to at most one. Use zero weights for no queries.

Set $`\tau=r^{-6}`$. For a table $g$ of true addresses, start with $`d=\varnothing`$. While some true unseen address has weight at least $`\tau`$, add one and recompute. A table is bad for the description if **any** choices can reach either event below.

* The reference adds $r$ true addresses.
* After $`j\lt r`$ additions, all remaining true addresses have weight at most $`\tau`$, but their total weight is at least $`(r-j)\tau`$.

To bound the probability, consider a tree of guesses that does not know $g$. Begin with a reference dictionary and an identical set of recorded addresses, both empty. At each of $r$ steps guess an address according to the current weights, failing on missing probability or a repeated address. Record it and flip a fair coin to decide whether also to add it to the dictionary. At the end check whether **all** guesses are true. This tree is fixed independently of $g$. Each leaf with $r$ distinct addresses has probability at most $`2^{-Dnr}`$ of being right, since guessing two different keys for the same row is impossible.

Conversely, on a bad table the tree succeeds with probability at least $`(\tau/2)^r`$. Follow one witnessing sequence of heavy choices, adding each. At the second event keep the dictionary unchanged for the remaining steps. Before the last guess there is still mass at least $`\tau`$ on fresh true addresses, since each recorded one removed at most $`\tau`$. Thus for each fixed description

```math
\Pr[\text{bad}]\le(2r^6 2^{-Dn})^r .
```

The proof works with any initial set $`d_0\subseteq g`$ when giving the lower bound on success for a bad table, always insisting on fresh guesses. The independence upper bound is applied to a fixed guessing procedure. It would not follow by conditioning on an arbitrary dictionary chosen from $g$.

### Choosing one table

Test every binary description of length $r$ on the specified input, with the input included in the $r$ bits, for every $`r\ge64`$ satisfying $`n\gt16\log r`$. Use an explicit finite gate encoding with at most $r$ unresolved queries and at most polynomially many qubits and gates in $r$. For the auxiliary gates one may include coherent TQBF. Work with Hadamard and reversible classical gates, so the required probabilities are computable exactly as rationals. Other fixed gate conventions for BQP can be compiled to this one to constant precision within the amplified error margin.

There are at most $`2^r`$ descriptions, so the total excluded fraction is at most

```math
\sum_{r\ge64:\ n\gt16\log r}(4r^6 2^{-Dn})^r
\le \sum_{r\ge64}(4r^{-10})^r\lt 1/4 .
```

A description may encode a vector chosen using the table. Taking all descriptions accounts for this dependence. For fixed $n$ the actual tests are finite. Take the lexicographically first table passing them and the earlier prediction test whenever applicable, against **all** short summary vectors. The two discarded fractions sum to less than one. Earlier stages stay fixed. The construction is recursive, with no efficient table generator asserted. The private label language now disagrees on more than a quarter of the words at infinitely many lengths against every proposed clock at rate $C$.

### Implementing the deterministic simulation

On a uniform quantum computation take a polynomial size bound $S$ covering all wires, gates and written addresses. Resolve the summary tag by explicitly reading the bit for each possible $z$ through length $S$ of the **address**. This costs polynomial time since $`R(\ell)\ge 2^{C\ell}`$, with fixed $C$. Implement a coherent lookup of these data with reversible gates. Off-tower key queries are equally explicit. The tower lengths through $S$ can be generated by saturated arithmetic. If $n$ is the largest such length, every smaller tower length $m$ satisfies $`2^{Dm}\le S`$. Thus the entire earlier key tables can be read and compiled as well, at cost polynomial in $S$. Tags on superposed queries can be separated by computing the tag and length, performing controlled lookups and uncomputing. A dummy address outside the tag can instead be handled by an enabling bit. An enabled membership query and its inverse are both charged.

After this preprocessing form the reference description of polynomial length $`r\ge64`$. If there is no unresolved length, compute the acceptance probability directly. If $`n\le16\log r`$, read even this last table in polynomial time in $r$ since $D$ is fixed. Otherwise apply the guaranteed property of its description.

For a known dictionary and any address prefix, the total reference query weight on that prefix can be compared exactly to $`\tau`$ in polynomial space. At a query instant one may enumerate pairs of computational paths with the same basis endpoint satisfying the prefix test, add the signed products of amplitudes and average over instants. At most polynomially many bits suffice for the counters, dyadic numerators, common denominator and the factor from averaging. Ordinary TQBF gates are evaluable in reusable polynomial space. A polynomial-time reduction to the TQBF tag implements each comparison, and likewise any final acceptance test on the reference.

Extend the surviving prefixes by one bit, retaining just those of weight at least $`\tau`$. At most $`r^6`$ survive per depth. Ask $G$ directly on all resulting unknown heavy addresses, add one true hit if present and repeat. The table condition guarantees fewer than $r$ additions. At termination the average query weight on the remaining true addresses is below $`r\tau`$.

For the last comparison use the [query magnitude hybrid of Bennett, Bernstein, Brassard and Vazirani, Theorem 3.3](https://arxiv.org/pdf/quant-ph/9701001#page=7). In detail, telescope the difference between the two final states, with the reference circuit run before the changed query and the actual circuit afterwards. Each term has norm at most twice the square root of the query weight on the differing addresses. Cauchy–Schwarz and at most $r$ queries bound the vector error by $`2r\sqrt{r\tau}`$. The error in acceptance probability is at most twice that, hence at most $`4r^{-3/2}\lt 1/6`$. Decide at one half on the reference, after amplification if necessary. This even separates the two promised probability ranges in deterministic polynomial time.

Together with the upper and lower rates, the ordinary packing argument applied with this oracle proves the stated equivalence. A coefficient exactly $`1/C`$ works even though larger deterministic rates than $C$ are available. The construction gives no oracle-free hard language.

## Verification

The following files address the two information estimates independently.

* [Adaptive prediction](../lean/AdaptiveClockedKeyPredictions.lean) at `ded650dc5` proves the tree bound, the menu correction and the volume inequality as `ClockPredictions.adaptive`, `advice` and `ball_bound`. Take the required number of agreements to be $`3M/4`$ and give one tree per short summary vector.
* [Weighted guesses](../lean/ManyHiddenClockedKeys.lean) at `0d4bf4ce6` proves `HiddenClockKeys.Probe.count_bad`. It assumes the upper bound on simultaneous inclusion for every fixed set of distinct addresses. The independent row choice verifies that assumption by the fresh-key calculation above. Both files passed Lean 4.19.0 with `--trust=0 -DwarningAsError=true` and standard axioms, using mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The machine simulation, realization of the oracle tags and hybrid comparison are by hand.
* [Finite tests](../experiments/check_hidden_keys_at_the_clock_threshold.py) at `35af41f67` use the standard library. A clean signed replay checked 640 address budgets, four early exclusions, sixteen usable counts and 25 hybrid budgets. Over 65,536 tables on four rows the two individual prediction trees were perfect on 4,886 and 3,087. Choosing the better tree on each table gave 7,972 perfect predictions. The runs made 57,344 repeated hits. There were 196,608 reference-weight trials, including an actual two-query interference calculation and a test that turns from a heavy hit to several light keys.

```sh
python3 -B experiments/check_hidden_keys_at_the_clock_threshold.py
# Run from a matching mathlib project, with PNP pointing to this checkout.
lake env lean --trust=0 -DwarningAsError=true "$PNP/lean/AdaptiveClockedKeyPredictions.lean"
lake env lean --trust=0 -DwarningAsError=true "$PNP/lean/ManyHiddenClockedKeys.lean"
```
