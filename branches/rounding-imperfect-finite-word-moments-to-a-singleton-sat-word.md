# Rounding imperfect finite word moments to a singleton SAT word

Let $M$ be the clause count of a proper ternary formula with exactly five occurrences per variable. If level $`t\ge2M`$ of the three-device singleton word hierarchy has mean rejection $`\delta`$, there is an ordinary assignment with fractional loss at most

```math
     K_M\delta,\qquad K_M=3\big[3/2+9(1+\sqrt{2(M-1)})^2\big].
```

In fact the construction gives this bound in expectation. Thus at this finite level the expanding $15360n$-clause hard print has rejection at least $`1/(17694720 K_M)`$ for every feasible functional. This is an inverse-linear lower bound. At levels through $`\lfloor w/6\rfloor`$ the same input has feasible zero rejection. The sharper threshold for excluding *exact* perfection is the first infeasible classical clause level. [Lower construction](the-first-detecting-quantum-moment-level-for-singleton-clause-answers.md) · [Exact level correspondence](perfect-three-device-moments-and-classical-clause-moments-at-the-same-level.md)

The reader chooses a uniform device $C$, fixes two independent uniform clauses as the second and third questions, and measures the three bits of the first clause for all $M$ possible first clauses in uniform random order. Each stored triple satisfies its own row. Use the genuine projective completions on $`H_t`$ from the exact correspondence, grouping the outcomes of the fine measurement into first-clause triples. The other devices $A,B$ serve as references. The quantum readout proof for a supplied tripartite state used globally commuting measurements on different parties. Here the availability of the operators, their shallow commutations and the construction of a genuine agreement projection at the boundary all need justification. [Original successive measurement proof](reading-a-reusable-sat-table-from-three-quantum-clause-responders.md)

## Two comparisons from the first two moments

Write $`e_{ij}(x)`$ for first-clause triple disagreement at the same complete question $x$. On a random line and uniform first clause write $`\bar e`$ for its mean over device pairs. Write $`\delta_{\rm line}`$ for the reference first-site mismatch when the last two right clauses are equal and the first two are sampled independently conditional on a shared first site. On averaging the reference pairs and the lines,

```math
                   \bar e\le (9/2)\delta,\qquad
                   \delta_{\rm line}\le(3/2)\delta .
```

These comparisons use only root Gram vectors. At a hidden tuple, concatenate the vectors of the projected first-bit effects for each device. Their cross-party inner products give agreement on independent completions. Coupling all completions to be equal increases the mean disagreement over three pairs by at most $3/2$, by the centered vector identity. Different first-clause triples disagree at at least one of the three equiprobable hidden first sites. This gives the first bound. For the second, average each projected-bit vector over its own first incident clause before applying the same inequality to the shared parameter of the last two clauses. This retains independent first clauses in the partly coupled test. The squared-norm deficits of the averaged vectors are nonnegative and have identical means under both couplings. These are moment identities on $`H_t`$ at the root. [Full centered calculation and line coupling](sharp-same-question-agreement-for-three-quantum-clause-devices.md)

## Paying for the two projectors per previous read

For an earlier question $`x_i`$ introduce a fresh pointer. Write $`C`$'s coarsened answer into it by XOR, then XOR the answer from $B$ at that question into the same register. Each write is a unitary obtained as a sum of single projectors tensored with classical pointer translations. On a prefix of $`r\le M-1`$ earlier questions let $`\Phi`$ be the state after all $2r$ writes. The probability of a mismatch between $A,C$ at the next question equals its probability after the $C$-only writes. To see this, retain the fresh output of the final comparison, commute all earlier $B$ writes past the later $C$ writes and the final $A,C$ writes, and use unitarity of the resulting $B$ operations on the past registers and common Hilbert space. Distinct step pointers commute, and each interchange of different parties is made in a vector word on $`\psi`$ with at most $`2r+2\le2M`$ letters. Discarding all past pointers now gives the claimed equality. This argument still works when individual past read results are recorded for the final table and marginalized for this particular comparison.

Construct a genuine orthogonal projector $`P_i`$ as follows. For labels $a,b$ take the span of $`|B_{x_i}^a C_{x_i}^b u\rangle`$ over $`|u|\le t-2`$. Distinct label pairs give orthogonal spans by the scalar identities up to length $2t$. Define $`P_i`$ to project onto the sum of the equal-label spans. On a word $u$ of length at most $t-2$ this projection has exactly the action $`\sum_a B_{x_i}^a C_{x_i}^a |u\rangle`$, by completeness. Consequently the all-zero past-pointer block of $`\Phi`$ is $`v_r=P_r\cdots P_1\psi`$. Each previous application increases the represented degree by at most two. Also $`\|(1-P_i)\psi\|^2=e_{BC}(x_i)`$.

Put $`p=1-\|v_r\|^2`$, $`a=\sum_{i=1}^r e_{BC}(x_i)`$ and $`v_0=\psi`$. Orthogonality gives $`p=\sum_i\|(1-P_i)v_{i-1}\|^2`$. Telescoping the inner product with $`\psi`$ and applying Cauchy–Schwarz gives

```math
  p/2\ \le\ 1-\sqrt{1-p}\ \le\space
  1-\mathop{\mathrm{Re}}\nolimits\langle\psi,v_r\rangle
  \ \le\ \sqrt{ap}.
```

Thus $`\|\Phi-\psi\otimes|0\cdots0\rangle\|\le2\sqrt a`$. A final mismatch, implemented by two pointer writes and projection onto the unequal outcomes, is a contraction on the *whole* completed space. If it initially had probability $b$, its new probability is at most $`(\sqrt b+2\sqrt a)^2`$. This bound uses an orthogonal projection to realize the zero block on shallow prefixes and a final projection on the classical answers. Separately completing individual measurements on $`H_t`$ alone does not make all their products projections.

## One record gives an ordinary assignment

For fixed ordinary endpoints $R,S$ on the line, the outcomes of measuring $`A_R,B_S`$ together with the complete reader word have a true joint distribution on $`H_t`$. Place the two reference writes before the $M$ reader writes. Moving them to the end of the scan or immediately beside the corresponding read uses at most $`M+2\le2M`$ letters on any vector path. Ignoring the reader leaves the original $A,B$ pair probabilities. Ignoring the references leaves the actual sequentially sampled table. Later reader writes do not affect the classical mismatch flag for an earlier read. The previous section therefore bounds each of the two reference-to-stored disagreements in this joint distribution.

At $R$ the initial mismatch is $`e_{AC}(R)`$. The expected sum of preceding $`e_{BC}`$ is $`(M-1)\mathbb E_x e_{BC}(x)/2`$. Cauchy–Schwarz bounds the mean mismatch by $`(\sqrt{\mathbb E e_{AC}}+\sqrt{2(M-1)\mathbb E e_{BC}})^2`$. At $S$ the roles of $A,B$ exchange. Summing and averaging the reader choice bounds the two costs together by $`2(1+\sqrt{2(M-1)})^2\bar e`$. Add $`\delta_{\rm line}`$ for the direct reference mismatch. Majority rounding at each site loses a clause only if at least one of its stored bits disagrees with that site's majority. The minority frequency is at most the probability of disagreement between two independent incident clauses. Regularity makes the random row and random hidden site have the required incidence law. Therefore three times the stored first-site disagreement bounds expected fractional clause loss, giving $`K_M\delta`$.

The rounding above uses a representation of a supplied matrix indexed by words through level $2M$. Its existence gives a sound objective bound for that semidefinite problem. The number of word indices at this level can be exponential or larger in $M$. A uniform polynomial-size preparation of a useful quantum strategy on arbitrary YES input remains a separate requirement for the conditional complexity route.

An independent finite realization uses rational qubit projectors and completed shifts on a truncated Boolean cube. All 192 zero-pointer blocks matched the separately extended agreement projection. In 96 prefixes, 46 changed the final mismatch probability, and all 96 preserved equality of the mirrored and reader-only comparisons. Twelve had positive total cost with $`4a<1`$. All 93 boundary inputs passed projection idempotence, while squaring the product of individually completed observables failed on 45. These are tests of the finite-depth argument and its use of the joint extension. [Exact pointer and boundary computations](../experiments/check_finite_depth_pointers_in_the_singleton_clause_reader.py)
