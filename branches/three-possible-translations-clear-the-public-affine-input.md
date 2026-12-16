# Three possible translations clear the supplied affine input

December 16, 2026. QBIAS, family 947. We test a preparation that can read **two simultaneous lists of the original signed clause failures**. The second translation has a coherent choice of three values on each block. It supplies a reversible orientation of the data register, with all control computed from the public clauses. At two choices per block even a solver handed an answer cannot put a verified word there with appreciable probability on the growing inputs below.

The comparison is about this information access and the actual **verified output**. The coefficient of a hidden scalar cannot be read by treating a classical random choice as a coherent control. The operation here produces unit amplitude on a specified word, on a high-probability set of the forced histories. It still costs work to specify a passing word. We give an unconditional application and a transfer identifying the exact remaining question for arbitrary bounded-occurrence inputs.

## Input and operation

Use $b$ blocks. A block has five anchors numbered from zero and one private leaf $`y_{ij}`$ for each of the ten pairs of anchors. At a pair $`i,j`$ put the clause on $`(a_i,a_j,\neg y_{ij})`$ and its simultaneous negation of literals. For each triple of anchors forbid its six nonconstant patterns. Extra proper ternary constraints may use anchors only. Thus the local valid words are the two constants. All signs, names and orders may be scrambled. The cost is constant per block before the extra constraints.

Recover the blocks from the input. The leaves have degree two and the anchors have larger degree. Check the complete pair graph in each component and undo relative anchor signs by solving the edge parities from the degree-two rows, choosing one gauge bit arbitrarily in each component. A leaf on an equal pair must then have their common value in normalized coordinates, which fixes its polarity. Check the six required clauses on each triple, retaining any extras. In particular, normalization does **not** select which orientation can pass the extra constraints. The preparation can fail fairly if this parsing fails.

Use the [registered public law](one-witness-from-the-average-over-forced-histories.md#one-activated-input) at $`N=15b`$ including the entire affine list, parity index, sign and both trials. On inconsistent affine rows decline. On consistent rows the data start in the uniform pure state on the supplied affine slice of the original $N$ coordinates. This costs ordinary binary elimination and a reversible affine circuit from fair qubits. Normalized coordinates denote a change of labels. The fixed XORs for it are charged.

1. Select translations independently of this data state. All choices can depend arbitrarily on public information, including the affine rows and clauses. On each address branch read the two translated violation vectors, leaving the computational data word unchanged. Translation means XORing a known vector before evaluating the same signed clauses. A work state, including phases, may be any function of these reports. Keep the orthogonal address record through this step. The second address is fixed before either report. All work, including coherent flags, counts.
2. Apply a mixer on data and work commuting with each individual data-bit flip $X$. It can act freely on work and be controlled by the data in the $X$ basis. Measure the actual word and verify it against the source **and** the supplied affine rows, with any additional success flag. Use that word's true public mask sign on success and a fair bit otherwise. The score given forcing is exactly the verified probability. One can run the signed computation as a phase followed by the complete adjoint.

In the lower bound we grant direct read of every anchor during the reports and drop commutation on the anchors. In the upper bound we use neither grant. A choice called measured has a copy outside the final mixer, so probabilities must be averaged over it. The address restriction below applies separately in each such classical branch.

The distinction from [a single signed report](preparing-a-verified-witness-from-the-signed-public-input.md#what-a-single-report-can-change) and [the flow for independent triggers](coupling-dependent-reveal-sets-to-a-verified-signed-output.md) is the common, reversible selection of translated row addresses before any word information. Here the inactive edges are cuts of a clique and the input can already carry a dense affine constraint. Grant the Fourier comparison for [collective corrections](collective-source-updates.md#one-evaluation-with-arbitrarily-coupled-clause-responses). The measurement also has the symmetry of abelian coset identification. [Copeland and Pommersheim, Quantum 5, 403 (2021), Theorems 2.1 and 5.1](https://quantum-journal.org/papers/q-2021-03-07-403/pdf/) optimize with a group representation as the oracle. The two clause vectors here are functions of a word, with a prescribed law on controls. They do not give arbitrary input amplitudes on the characters. The reference does not make the adaptive control at the end of this note parallel.

## The simultaneous upper

The first address is untranslated. In each block use two fair qubits for $`d=0,1,2,3`$ and three more for $`j=0,\ldots,7`$, all coherent. The second address translates the anchor word by

```math
 D_d=(3,12,24,24)_d ,
```

with the least significant bit at site zero. The leaves are unchanged. There are two scans of the whole formula and their inverses. The work rules below can be made by fixed finite reversible Boolean tables. They are independent of any word that would pass.

One anchor pattern of the two is nonconstant. In such a scan every anchor belongs to a nonconstant triple whose firing row names all three values. Recover the five-bit word $a$ by undoing the known shift on those bits. A leaf bit can be read whenever its endpoints agree in either scan. The active pair then tells the leaf from the common anchor value and whether a failure occurred. The values of all other leaves are unavailable.

**Permutation.** There is a bijection

```math
 (d,a,j)\longmapsto S,\qquad S\subseteq \binom{\{0,1,2,3,4\}}{2}
```

such that every edge of $S$ can be read at those addresses. The [finite certificate](../lean/ThreeChoicesForAShift.lean) gives the forward and inverse tables. In lexicographic edge order, edges $`03`$ and $`13`$ are always exposed. Use the last two bits of $j$ directly there. For the remaining eight bits make a bipartite graph between the 256 inputs and the 256 subsets, joining each input to subsets of its exposed edges. Augment to a perfect matching. The literal certificate independently checks both directions of the resulting permutation and the ten exposure implications on each of the 1,024 inputs. No existence assumption about an augmenting algorithm is needed. Use these maps in parallel across blocks.

Retain $S$ in work, phase by $`(-1)^{S\cdot y}`$ using the read leaves, and uncompute the scratch and reports. Retain $`d,j`$ too. This is a normalized controlled operation. Only the mixer is left.

### Removing the hash phase

Concatenate the block coordinates. In normalized variables write the $m$ equations as

```math
 H y = c+G a .
```

All sums on words are binary. Decline if the $m$ rows of $H$ are dependent. Otherwise $a$ is uniform in the initial slice. Thus the triples indexing $S$ are uniform. The $X$-frequency $K$ on the leaves, after the phase at that triple, is in the normalized superposition

```math
 2^{-m/2}\sum_{f\in\{0,1\}^m}
 (-1)^{f\cdot(c+G a)} |S+H^\top f\rangle_X .
```

This follows by summing the character on any translate of the kernel. The equation includes the relative phase of every affine row.

Using the table inverse controlled by $S$, XOR out $`d,a,j`$. The physical anchors are cleared by ordinary controlled flips. At label $K$, recover $f$ from $`K+S`$ by a fixed binary left inverse of $`H^\top`$, and cancel the scalar using $a$ recomputed from $S$. XOR out $S$ using $`K,f`$. The bijection $`(S,f)\leftrightarrow(K,f)`$ now leaves the uniform product of the $`K,f`$ registers with all coefficients positive. Hadamards on $f$ clear it, and the equal superposition of the $X$-basis labels is the computational zero on the leaves. Every mixer operation commutes with the individual data flips. For example, controlling a work circuit in the $X$ basis can be compiled by Hadamard conjugation. The commutation condition is on the complete operation.

This produces **clean zero on the data and work**. A computational candidate in independent work, possibly entangled with additional work, can now control flips from zero. Measuring the data gives its distribution. A signed response uses the verification flag and returns with the entire inverse. Copying a basis value coherently suffices and does not require erasing an unknown state. Account for the public parsing, rank test and affine loader, two actual controlled scans and their uncomputations, the candidate procedure and its inverse, the final verifier, tag and failure coin. All except the candidate take polynomial time on all inputs, including dead ones. Repetition or amplification uses the entire attempt and its inverse each time.

On $`m\le 5b`$, row dependence in $H$ costs at most $`2^{m-10b}`$ before conditioning. For larger $m$ the probability of any survivor is at most $`2^{b-m}`$, since the source has at most $`2^b`$ words. Dividing by the [lower bound on forcing](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced) $`3/(32q_N)`$, where $`q_N`$ is the registered width range, still gives exponentially small loss on every satisfiable source of this form.

## Why two possible partitions fail

Within a block let $D$ be the difference of the two anchor addresses. Its equal-bit classes form a partition into at most two parts. The two original addresses may both be nonzero and may translate any leaves. Assume in every block there are at most **two partitions** across all coherent addresses of the branch. Their choices across blocks can be arbitrarily dependent. This includes fully measured simultaneous choices and also a single report with arbitrary coherent translations, by duplicating its address.

We bound success first at a fixed public input with a uniform start on **all** physical words. Fix an address and the anchor data just in the analysis. Within each class, two anchors unequal after the first translation remain unequal after the second one. Such a leaf is inactive. Its bit does not occur in any other clause. The work state is independent of that bit, so that edge has zero frequency with certainty. A hypothetical $X$-basis measurement of all leaves before mixing therefore gives an edge set contained in the exposed set. The address and anchor labels are still orthogonal, and conditional on the address the translated anchor bits are independent fair bits. The following event tests use no conditioning on favored output branches.

**Local tests.** Select one increasing event on frequency labels in each block. Write $`\mu`$ for its probability on independent fair edges and $`\nu`$ for an upper bound on its probability on the exposed graph at each address.

* If a triple in one partition class and a triple in a class of the other partition can share at least two vertices, require both triples to induce connected graphs. Reuse one partition if only one is allowed. A triangle is connected with probability $`1/2`$. For distinct triples condition on their shared edge, giving $`\mu=((3/4)^2+(1/4)^2)/2=5/16`$. For the same triple $`\mu=1/2`$. For either address the corresponding triple can only be connected on exposure if its three translated anchors agree. Thus $`\nu=1/4`$.
* Otherwise both partitions have parts of sizes two and three with disjoint two-element parts. Indeed a part of size four intersects any triple in at least two vertices, and for two parts of size three their overlap must be just one. Require connectivity inside all four parts. For fair edges both pair edges must occur and the fifth vertex must join each pair. Hence $`\mu=(1/2)^2(3/4)^2=9/64`$. Each address requires agreement within both its own parts, so $`\nu=1/8`$.

Each event uses at most six of the ten edges. This last property allows all block orientations to remain unknown.

### Counting every admissible pattern at once

Let $`p_S`$ be the probability of frequency set $S$ on all the leaves. For a nonnegative weight

```math
 w(S)=\prod_{i=1}^b r_i^{[E_i(S)]},\qquad r_i\ge 1 ,
```

with the events just chosen, the moment satisfies

```math
 \sum_S p_S w(S)\le\prod_i(1-\nu_i+\nu_i r_i).
```

Indeed the product can only increase on replacing each label by its exposed set. At a fixed address those sets are generated by independent block anchors. Work and label choices need not factor. Average over addresses to finish.

For success the physical leaves must be constant in each normalized block. Group frequencies by their vector of block parities $u$, with classes $`C_u`$ of size $`2^{9b}`$. The computational projector onto all blockwise constants in the $X$ basis has entries $`1/|C_u|`$ inside a class and zero between classes, by summing over the two orientations in each block. Fixed polarity changes can also be kept as unit-modulus factors. After any permitted mixer the norm in each individual sector remains $`\sqrt{p_S}`$, including all work. Drop any further tests. By the triangle inequality and weighted Cauchy–Schwarz, success is at most

```math
 \sum_u\frac1{|C_u|}\left(\sum_{S\in C_u}\sqrt{p_S}\right)^2
 \le
 \sum_u\left(\sum_{S\in C_u}p_S w(S)\right)
 \frac1{|C_u|}\sum_{S\in C_u}\frac1{w(S)} .
```

For uniform labels given any $u$, the edges used by the tests are still independent fair bits. At least one edge per block remains to absorb the parity. The last average is thus $`\prod_i(1-\mu_i+\mu_i/r_i)`$ independently of $u$. Taking $`r_i=\sqrt{\mu_i(1-\nu_i)/(\nu_i(1-\mu_i))}`$, we get the upper bound

```math
 \prod_i \left(\sqrt{\mu_i\nu_i}+\sqrt{(1-\mu_i)(1-\nu_i)}\right)^2
 \ \le\ (1-1/2000)^b .
```

The largest of the three possible factors is $`(394+6\sqrt{385})/512`$, below the stated bound by squaring. With a measured address we can use the same triangle twice, giving $`((2+\sqrt3)/4)^b`$. The estimate avoids a union bound over an exponential number of possible true answers.

### Starting on the real slice

A consistent system of rank $`k\le m`$ on all physical variables has a uniform solution state equal to a sum of $`2^k`$ full-word characters with coefficient moduli $`2^{-k/2}`$. These are the row-space frequencies with phases given by any particular affine solution. The preceding bound holds for each character start. It translates the leaf labels by one fixed frequency vector, which the tests subtract. The parity classes are permuted, and the anchors still have the uniform address-conditional law. Keep the circuit fixed for all the terms. Summing projected amplitudes and squaring therefore costs a factor at most $`2^m`$. This argument permits the mixer and both simultaneous addresses to know the entire affine list. It does not allow another data read of the hash before the mixer.

For a concrete growing separation suppose the number of valid words is at most $`2^{b/2048}`$. If $`m\le 5b/8192`$, then

```math
 2^m (1-1/2000)^b
 \le \exp\left(-b\left(\frac1{2000}-\frac{5\ln 2}{8192}\right)\right)
```

is exponentially small. At larger $m$, any survivor has probability at most $`2^{-b/8192}`$ by the count. Thus even on the **actual conditional forced law** the total score is exponentially small, by the lower bound on forcing. This includes all measured choices and mixtures satisfying the local two-partition condition. On a fully general coherent superposition of at most $J$ global addresses the measured bound incurs at most a factor $J$ by Cauchy–Schwarz. Polynomial global support is therefore inadequate as well.

The clock pays even for an attempt that is later discarded. A polynomial number of ordinary trials cannot remove this obstruction. Nor can ordinary amplitude amplification of the same attempt with its full inverse, by the [bounded clock comparison](preparing-a-verified-witness-from-the-signed-public-input.md#time-and-verification). These are conclusions about the attempt and its specified amplification. They do not bound coherent feedback between different report stages.

## Getting the word

For an immediate positive case let the extra constraints impose binary linear equations on the block words, for example arbitrary parity checks on three distinct blocks by their four forbidden rows. Recover the checks by grouping their scopes in normalized coordinates and recognizing the parity cosets. Repeated constraints can be deduplicated. Two-variable equalities and single-block pins can also be checked by their truth tables on those scopes. Gaussian elimination on this system and the supplied affine rows finds an extension on every live history. This is actual public computation on unknown orientations. The three-choice circuit therefore has conditional score $`1-2^{-\Omega(b)}`$ or better. There is a direct classical algorithm on these same inputs. Taking a path of equalities or identifying groups of 2,048 blocks first gives connected examples in the lower-bound range. One can connect many group variables by sparse ternary parity checks, allowing exponentially many answers.

More generally take **any** proper source $F$ on $n$ used names of bounded occurrence. Replace each bit by 2,048 blocks joined by equalities, for $`b=2048n`$. At a bridge of a chain enforce equality between two representatives by two binary clauses, replacing each binary clause by its two opposite extensions on a third distinct anchor of the earlier block. Insert the original signed constraints on representatives. Occurrence stays bounded and parsing in the displayed order is uniform. One may use a fixed public change of names and signs. The solution map is an affine injection $`x\mapsto A x+v`$, with exactly one extension per source word and no other solutions. This puts every satisfiable lift in the exponential failure range of the two-partition lower bound.

Here is the residual question precisely. An inverse-polynomial signed preparation on the original family with the [original coherent access and clock](what-one-inverse-at-the-original-forced-hash-recovers.md) suffices for an inverse-polynomial verified preparation in the three-choice model on all these lifts, and conversely. This comparison does not give the starting bias on arbitrary $F$.

* First use the [same-hash extraction, equation (1)](what-one-inverse-at-the-original-forced-hash-recovers.md) in the direction that needs it. At signed mean $`\delta`$ its conditional verified rate is at least of order $`\delta^2/(1+\log_2(1+\log_2(1/\delta)))`$. It keeps the supplied width and rows, uses fresh masks and polarities coherently and pays for both calls. The candidate probability now depends only on the seed, **independently of the actual mask**. This distinction permits a change of tag alphabet.
* At common widths restrict each affine row along the injection. This sends a uniform lifted row to a uniform old row, since $A$ has full column rank. In reverse, sample a uniform preimage by binary elimination. Fill unused rows independently according to each format, and sample the otherwise unused width coins conditionally on that width. At width zero the latter means a uniform choice from $`5q-4`$ pairs at range $q$. Bounded rejection with fresh binary strings of the next dyadic length costs at most a further exponentially small error using linearly many rounds. Pin either polarity or use a fresh one as required by the original procedure. Generate each public trial and all of its data at the correct size.
* On a common bucket of $X$ survivors, the two **fractions** of forcing masks agree to negligible error. To see this, take $t$ to be the smaller registered odd-power parameter, of order $`\log^2 n`$. Any $t$ or fewer distinct tags are linearly independent. A zero sum would give vanishing power sums on the distinct labels in degrees zero through $`t-1`$, using the initial one and squaring odd powers. Vandermonde inversion forbids the all-ones coefficient vector in this kernel. Thus the fractions are both zero on empty buckets, both $`2^{1-X}`$ for $`1\le X\le t`$, and at most $`2^{1-t}`$ otherwise.
* The mass of a common width at range $q$ is $`(q-4)/q^2+(4/q)[m=0]`$, between $`1/(2q)`$ and $`5/q`$. Total forcing lies between $`3/(32q)`$ and $`18/q`$. Consequently a mask-independent verified probability transfers in conditional expectation up to constant factors and negligible additive loss. For the reverse direction, lifted widths $`m\ge q_n`$ have negligible forced mass. A bounded-occurrence formula using all names has a linear-sized packing of disjoint clauses by greed, so its solution count is at most $`2^{(1-\epsilon)n}`$ for some constant $`\epsilon\gt0`$. Use the survivor bound at those widths. In the forward direction the affine rank exclusions of the simultaneous upper cost exponentially little.

The independent candidate computation runs in work. It loads the lifted candidate by controlled XOR after the data have been cleared. In reverse, one runs the lifted preparation in ordinary work and projects a verified output back to the original representatives. Both directions reverify the destination word, including the destination affine rows, and return its destination sign or a fair failure bit. All steps can be reversed. The additional address result therefore concerns the *physical restriction* on readout. It leaves the ordinary public candidate on arbitrary $F$ as the missing operation.

## Controls

The [signed replay](../experiments/erasing_three_public_shifts_on_the_supplied_affine_slice.py) covers every pair of partitions. Of the 256 ordered pairs, 30 use the four-part test, 192 use different intersecting triples and 34 reuse one triple. It computes every signed report needed by the permutation on a scrambled block and tests the phased response on $`2^{20}`$ combinations of word, selector and extra work values. Integer Walsh transforms evaluate the entire state and its adjoint at widths zero, one, three, six, nine and ten. These controls deliberately fix full leaf rank. At width ten omission of the affine phase gives zero probability at the clean target but $`1/32`$ total probability at that word when every work state counts. Including the phase gives clean probability one.

Dephasing the three actual translations gives exactly $`3/8`$ at the target for a block in this circuit. More generally, at fixed full rank, freeze a branch of the dephasing by retaining just some selector values. Just before clearing $f$, this inserts their indicator at the inverse-table address of $`S=K+H^\top f`$. For each fixed $f$ their fraction over uniform $K$ is their initial weight. Projecting the leaves to zero therefore multiplies the clean amplitude by this weight, independently of $f$. Sum the squares over dephasing branches. The fractions $`1/4,1/4,1/2`$ give $`3/8`$. The replay also checks two equal groups and four equal groups, giving $`1/2`$ and $`1/4`$ with all work outcomes included. Independent translation measurements multiply these probabilities across blocks.

The complete signed trials use both polarities, a two-word source, both single pins and contradictory pins. All 96 tests on 19,197 activated names with 73,847 to 73,849 base clauses match, including empty and mixed buckets. For the single-word source forcing at width $m$ has probability $`u=2^{-m}`$. For the two-word source it has probability $`2u-3u^2/2`$. These remain the fractions after fixing the leaf columns, since the two words differ on anchors and the affine constants are independent. Multiply by the full leaf rank probability $`\prod_{i=0}^{m-1}(1-2^{i-10})`$ up to width ten and zero thereafter, and average over the width law. The resulting conditional scores at this fixed size are $`0.9986025767`$ and $`0.9959413869`$, respectively.

Run `PYTHONPATH=experiments python3 experiments/erasing_three_public_shifts_on_the_supplied_affine_slice.py`. From the sibling Mathlib workspace, `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/ThreeChoicesForAShift.lean` checks `ThreeChoicesForAShift.permutation` under Lean 4.19.0 with only `propext` and `Quot.sound`. This formal check covers the finite permutation and exposure. The affine character calculation, concentration bound and transfer are handwritten.

### Why simultaneity matters

Allow the second address to depend on the first report. For each nonconstant anchor word the first failures give all five anchors, so translate them to zero in the second scan. On constant blocks the first scan already exposes every leaf. In that case use a nonconstant second shift to identify the anchors. This sequential rule recovers every bit at the two reports. It can copy the word into work, XOR it off the data and invert the known affine-state preparation on the work copy. There is no two-partition obstruction with such feedback. Direct access to the physical word would also change the test.

The earlier [single-slope theorem](the-cost-of-using-only-clause-reflections-at-the-supplied-hash.md#a-comparison-of-algorithms) can separately compile the entire successful ordinary computation to controlled tilted reflections with its stated price. A simultaneous translated violation scan is a charged reversible computation on the original word. The two-scan restriction does not describe arbitrary sequences of those reflections. The separation supplies neither a lower bound on unrestricted quantum search nor a proof of QBIAS.
